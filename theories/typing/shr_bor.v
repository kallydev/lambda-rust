From iris.proofmode Require Import tactics.
From lrust.typing Require Export type.
From lrust.typing Require Import lft_contexts.
Set Default Proof Using "Type".

Section shr_bor.
  Context `{!typeG Σ}.

  Program Definition shr_bor_tyl (κ:lft) (ty:typelike) : typelike :=
    {| tyl_size := 1;
       tyl_own b tid l :=
         match b with
         | Owned wl => ▷?wl ∃ (l' : loc), l ↦#l' ∗ ▷ ty.(tyl_own) (Shr κ) tid l'
         | Uniq κ' => |={lftE}=> &{κ'}(∃ (l' : loc), l ↦#l' ∗ ▷ ty.(tyl_own) (Shr κ) tid l')
         (* TODO this double later seems like it will be a problem, can we avoid it ?*)
         | Shr κ' => ∃ (l' : loc), &frac{κ'}(λ q, l↦{q}#l') ∗ ▷ ▷ ty.(tyl_own) (Shr κ) tid l'
         end%I;
    |}%I.
  Next Obligation. done. Qed.
  Next Obligation. by iIntros (????) "?". Qed.
  Next Obligation.
    intros κ0 ty κ κ' tid l => /=. iIntros "#Hκ #H".
    iDestruct "H" as (l') "[Hfb Hvs]".
    iExists _. iFrame "Hvs".
    by iApply frac_bor_shorten.
  Qed.

  Lemma shr_tyl_mono' κ ty1 ty2:
    typelike_eq ty1 ty2 -∗ typelike_eq (shr_bor_tyl κ ty1) (shr_bor_tyl κ ty2).
  Proof.
    iDestruct 1 as "(_ & #Ho)".
    iSplit => //. iIntros "!#" (b tid l). move: b => [wl|κ'|κ'] /=.
    (* TODO: these proofs are horrible, find a nicer way to do them *)
    - by iSplit; iDestruct 1 as (?) "[? ?]"; iExists _; iFrame; iApply "Ho".
    - iSplit; iIntros ">H"; iApply (bor_iff with "[] H"); iIntros "!# !#"; iSplit; iDestruct 1 as (?) "[? ?]"; iExists _; iFrame; by iApply "Ho".
    - iSplit; iDestruct 1 as (?) "[H Hshr]"; iExists _; iFrame "H"; by iApply "Ho".
  Qed.

  Global Instance shr_tyl_mono κ E L :
    Proper (eqtypelike E L ==> eqtypelike E L) (shr_bor_tyl κ).
  Proof.
    move => ty1 ty2 Hty. iIntros (?) "HL".
    iDestruct (Hty with "HL") as "#Hty".
    iIntros "!# #LFT #HE". iApply shr_tyl_mono'. by iApply "Hty".
  Qed.

  Program Definition shr_bor (κ:lft) (ty:type) : type :=
    {| ct_size := (shr_bor_tyl κ (◁ ty)).(tyl_size);
       ct_own := (shr_bor_tyl κ (◁ ty)).(tyl_own) (Owned false);
       ct_shr κ' := (shr_bor_tyl κ (◁ ty)).(tyl_own) (Shr κ');
    |}%I.
  Next Obligation.
    iIntros (????) "Hl /=". iDestruct "Hl" as (?) "[? ?]". iExists [_].
    rewrite heap_mapsto_vec_singleton. iFrame.
    iSplit => //. iIntros (?) "?". iExists _. rewrite heap_mapsto_vec_singleton. by iFrame.
  Qed.
  Next Obligation.
    move=> κ ty N κ' l tid ?? /=. iIntros "#LFT Hshr Htok".
    iMod (bor_exists with "LFT Hshr") as (l') "Hb"; first solve_ndisj.
    iMod (bor_sep with "LFT Hb") as "[Hb1 Hb2]"; first solve_ndisj.
    iMod (bor_persistent with "LFT Hb2 Htok") as "[Hown $]"; first solve_ndisj.
    iMod (bor_fracture (λ q, l ↦{q} #l')%I with "LFT Hb1") as "Hb1"; first solve_ndisj.
    iFrame. iExists l'. by iFrame.
  Qed.
  Next Obligation. iIntros (??????). iApply tyl_shr_mono. Qed.

  Global Instance shr_bor_wf κ ty `{!TyWf ty} : TyWf (shr_bor κ ty) :=
    { ty_lfts := [κ]; ty_wf_E := ty.(ty_wf_E) ++ ty_outlives_E ty κ }.

  Lemma shr_type_incl κ1 κ2 ty1 ty2 :
    κ2 ⊑ κ1 -∗ type_incl ty1 ty2 -∗ type_incl (shr_bor κ1 ty1) (shr_bor κ2 ty2).
  Proof.
    iIntros "#Hκ #[_ [_ #Hty]]".
    iSplit => //. iSplit; iModIntro.
    - iIntros (tid l). iDestruct 1 as (l') "[? ?]". iExists _. iFrame. iApply "Hty".
      by iApply (ty1.(ty_shr_mono) with "Hκ").
    - iIntros (κ' tid l). iDestruct 1 as (l') "[? ?]". iExists _. iFrame. iApply "Hty".
      by iApply (ty1.(ty_shr_mono) with "Hκ").
  Qed.

  Global Instance shr_mono E L :
    Proper (flip (lctx_lft_incl E L) ==> subtype E L ==> subtype E L) shr_bor.
  Proof.
    intros κ1 κ2 Hκ ty1 ty2 Hty.
    iIntros (?) "/= HL". iDestruct (Hκ with "HL") as "#Hincl".
    iDestruct (Hty with "HL") as "#Hty". iIntros "!# #HE".
    iApply shr_type_incl.
    - by iApply "Hincl".
    - by iApply "Hty".
  Qed.
  Global Instance shr_mono_flip E L :
    Proper (lctx_lft_incl E L ==> flip (subtype E L) ==> flip (subtype E L)) shr_bor.
  Proof. intros ??????. by apply shr_mono. Qed.
  Global Instance shr_proper E L :
    Proper (lctx_lft_eq E L ==> eqtype E L ==> eqtype E L) shr_bor.
  Proof. intros ??[] ??[]. by split; apply shr_mono. Qed.

  (* TODO fix this proof and make solve_type_proper work*)
  Global Instance shr_type_contractive κ : Contractive (shr_bor κ).
  Proof.
      repeat intros ?;
             try (apply ty_of_ct_ne || apply ty_of_st_ne);
        constructor.
      solve_proper_core ltac:(fun _ => eapply ct_size_ne || eapply ty_size_ne || f_contractive || f_equiv).
      solve_proper_core ltac:(fun _ => eapply ct_size_ne || eapply ty_size_ne || f_contractive || f_equiv).
      simpl. intros. do 3 f_equiv. f_contractive. do 2 f_equiv. done.
  Qed.

  Global Program Instance shr_copy κ ty : Copy (shr_bor κ ty).
  Next Obligation.
    iIntros (κ ty tid l). iDestruct 1 as (vl) "[Hmt #Hown]". iExists [_].
    rewrite heap_mapsto_vec_singleton. iFrame. iModIntro.
    iSplit => //. iIntros (?) "?". iExists _. rewrite heap_mapsto_vec_singleton. by iFrame.
  Qed.
  Next Obligation.
    iIntros (κ ty κ' tid E ? l q ? HF) "#LFT #Hshr Htok Hlft".
    iDestruct (na_own_acc with "Htok") as "[$ Htok]"; first solve_ndisj.
    iDestruct "Hshr" as (vl) "[Hf Hown]".
    iMod (frac_bor_acc with "LFT Hf Hlft") as (q') "[>Hmt Hclose]"; first solve_ndisj.
    iModIntro. iExists _, [_]. rewrite heap_mapsto_vec_singleton. iFrame. iSplitR.
    - iModIntro. iSplit => //. iIntros (?) "?". iExists _. rewrite heap_mapsto_vec_singleton. by iFrame.
    - iIntros "Htl Hl". iMod ("Hclose" with "Hl") as "$". by iApply "Htok".
  Qed.

  Global Instance shr_send κ ty :
    Sync ty → Send (shr_bor κ ty).
  Proof.
    move => Hsync. apply send_ct => tid1 tid2 l /=.
    iDestruct 1 as (?) "[? ?]". iExists _. iFrame.
    by iApply Hsync.
  Qed.

  Global Instance shr_sync κ ty :
    Sync ty → Sync (shr_bor κ ty).
  Proof.
    move => Hsync κ' tid1 tid2 l.
    iDestruct 1 as (?) "[? ?]". iExists _. iFrame.
    by iApply Hsync.
  Qed.

End shr_bor.
(* Otherwise class search for FoldTypelike diverges. *)
Hint Opaque shr_bor shr_bor_tyl : typeclass_instances lrust_typing.

Notation "&shr{ κ }" := (shr_bor κ) (format "&shr{ κ }") : lrust_type_scope.
Notation "!shr{ κ }" := (shr_bor_tyl κ) (format "!shr{ κ }") : lrust_type_scope.

(* Section typing. *)
(*   Context `{!typeG Σ}. *)

(*   Lemma shr_mono' E L κ1 κ2 ty1 ty2 : *)
(*     lctx_lft_incl E L κ2 κ1 → subtype E L ty1 ty2 → *)
(*     subtype E L (&shr{κ1}ty1) (&shr{κ2}ty2). *)
(*   Proof. by intros; apply shr_mono. Qed. *)
(*   Lemma shr_proper' E L κ ty1 ty2 : *)
(*     eqtype E L ty1 ty2 → eqtype E L (&shr{κ}ty1) (&shr{κ}ty2). *)
(*   Proof. by intros; apply shr_proper. Qed. *)

(*   Lemma read_shr E L κ ty p: *)
(*     Copy ty → lctx_lft_alive E L κ → *)
(*     typed_read E L [p ◁ &shr{κ}ty] (!p) ty [p ◁ &shr{κ}ty]. *)
(*   Proof. *)
(*     move => Hcopy Halive. apply typed_read_deref => //. *)
(*     iIntros (tid F qL l ?) "#LFT #HE Htl HL Hl". *)
(*     iDestruct "Hl" as ([|[[|l'|]|] []]) "/= [Hmt #Hshr]" => //. *)
(*     iMod (Halive with "HE HL") as (q) "[Hκ Hclose]"; first solve_ndisj. *)
(*     rewrite heap_mapsto_vec_singleton. iModIntro. iExists _, _. iFrame "Hmt". do 2 iModIntro. *)
(*     iMod (copy_shr_acc with "LFT Hshr [$Htl] [$Hκ]") as (q' vl) "(Htl & H↦ & Hvl & Hcl)"; first solve_ndisj. *)
(*     { rewrite ->shr_locsE_shrN. solve_ndisj. } *)
(*     iModIntro. iExists _,_. iFrame. iIntros "Hl !# !# Hl'". *)
(*     iMod ("Hcl" with "Htl [$]") as "[$ Hκ]". *)
(*     iMod ("Hclose" with "Hκ") as "$". iModIntro. *)
(*     rewrite -heap_mapsto_vec_singleton. iExists _. by iFrame. *)
(*   Qed. *)

(*   Definition typed_borrow_shr (E : elctx) (L : llctx) (T1 : tctx) (p : place) (κ : lft) (ty : type) (T2 : tctx) : iProp Σ := *)
(*     (□ ∀ Φ tid F qL, ⌜lftE ∪ ↑lrustN ⊆ F⌝ → *)
(*       lft_ctx -∗ elctx_interp E -∗ na_own tid F -∗ llctx_interp L qL -∗ tctx_interp tid T1 -∗ *)
(*        (∀ (l : loc), ▷ ty.(ty_shr) κ tid l -∗ na_own tid F -∗ *)
(*                               llctx_interp L qL -∗ tctx_interp tid T2 -∗ Φ #l) -∗ *)
(*        WP p @ F {{ Φ }})%I. *)

(*   Lemma type_borrow_shr {E L} p ty T T' T1 T2 κ: *)
(*     typed_borrow_shr E L T1 p κ ty T2 → *)
(*     tctx_extract_ctx E L T1 T T' → *)
(*     typed_val_expr E L T p (&shr{κ} ty) (T2 ++ T'). *)
(*   Proof. *)
(*     unfold tctx_extract_ctx. iIntros (Hbor -> Φ tid qL) "#HLFT #HE Htl HL HT HΦ". *)
(*     rewrite tctx_interp_app. iDestruct "HT" as "[HT1 HT']". *)
(*     iApply (Hbor with "[] [$] [$] [$] [$] [$]") => //. iIntros (l) "Hl Htl HL HT2". *)
(*     iApply ("HΦ" with "[$] [$] [Hl]") => //. rewrite tctx_interp_app; by iFrame. *)
(*   Qed. *)

(*   Lemma type_reborrow_shr E L κ κ' ty p: *)
(*     lctx_lft_incl E L κ' κ → *)
(*     typed_borrow_shr E L [p ◁ &shr{κ}ty] !p κ' ty [p ◁ &shr{κ}ty]. *)
(*   Proof. *)
(*     iIntros (Hκκ' Φ tid F qL ?) "!# #LFT #HE Htl HL HT HΦ". *)
(*     iDestruct (Hκκ' with "HL HE") as "#Hκκ'". *)
(*     rewrite ->tctx_interp_singleton. wp_bind p. *)
(*     iApply (wp_hasty with "[$]"). iIntros (l) "% Hv Hf". *)
(*     iDestruct "Hv" as ([|[[|l'|]|] []]) "[Hl' #Hb]" => //=. rewrite heap_mapsto_vec_singleton. *)
(*     iApply wp_fupd. wp_read. *)
(*     iDestruct (ty_shr_mono with "Hκκ' Hb") as "Hκ'". *)
(*     iModIntro. iApply ("HΦ" with "[$] [$] [$]"). *)
(*     rewrite tctx_interp_singleton. iExists _. iSplit => //. iFrame. *)
(*     iExists _. rewrite -heap_mapsto_vec_singleton. by iFrame. *)
(*   Qed. *)
(* End typing. *)

(* Hint Resolve shr_mono' shr_proper' type_reborrow_shr read_shr : lrust_typing. *)
