From iris.proofmode Require Import tactics.
From lrust.lang Require Import heap.
From lrust.typing Require Export type.
From lrust.typing Require Import util lft_contexts.
Set Default Proof Using "Type".

Section uniq_bor.
  Context `{!typeG Σ}.

  Program Definition uniq_bor_tyl (κ:lft) (ty:typelike) : typelike :=
    {| tyl_size := 1;
       tyl_own b tid l :=
         match b with
         | Owned wl => ▷?wl ∃ (l' : loc), l ↦#l' ∗ ty.(tyl_own) (Uniq κ) tid l'
         | Uniq κ' => |={lftE}=> &{κ'}(∃ (l' : loc), l ↦#l' ∗ ty.(tyl_own) (Uniq κ) tid l')
         | Shr κ' => ∃ (l' : loc), &frac{κ'}(λ q, l↦{q}#l') ∗
         □ ∀ (F : coPset) (q : Qp),
             ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ (q).[κ⊓κ'] ={F,F ∖ ↑shrN}▷=∗ ty.(tyl_own) (Shr (κ⊓κ')) tid l' ∗ (q).[κ⊓κ']
         end%I;
    |}%I.
  Next Obligation. done. Qed.
  Next Obligation. by iIntros (????) "?". Qed.
  Next Obligation.
    intros κ0 ty κ κ' tid l => /=. iIntros "#Hκ #H".
    iDestruct "H" as (l') "[Hfb Hvs]". iAssert (κ0⊓κ' ⊑ κ0⊓κ)%I as "#Hκ0".
    { iApply lft_intersect_mono. iApply lft_incl_refl. done. }
    iExists l'. iSplit. by iApply (frac_bor_shorten with "[]").
    iIntros "!# * % Htok". iApply (step_fupd_mask_mono F _ _ (F∖↑shrN)); try solve_ndisj.
    iMod (lft_incl_acc with "Hκ0 Htok") as (q') "[Htok Hclose]"; first solve_ndisj.
    iMod ("Hvs" with "[%] Htok") as "Hvs'"; first solve_ndisj. iModIntro. iNext.
    iMod "Hvs'" as "[#Hshr Htok]". iMod ("Hclose" with "Htok") as "$".
    by iApply (tyl_shr_mono with "Hκ0").
  Qed.

  Lemma uniq_tyl_mono' κ ty1 ty2:
    typelike_eq ty1 ty2 -∗ typelike_eq (uniq_bor_tyl κ ty1) (uniq_bor_tyl κ ty2).
  Proof.
    iDestruct 1 as "(_ & #Ho)".
    iSplit => //. iIntros "!#" (b tid l). move: b => [wl|κ'|κ'] /=.
    (* TODO: these proofs are horrible, find a nicer way to do them *)
    - by iSplit; iDestruct 1 as (?) "[? ?]"; iExists _; iFrame; iApply "Ho".
    - iSplit; iIntros ">H"; iApply (bor_iff with "[] H"); iIntros "!# !#"; iSplit; iDestruct 1 as (?) "[? ?]"; iExists _; iFrame; by iApply "Ho".
    - iSplit; iDestruct 1 as (?) "[H #Hshr]"; iExists _; iFrame "H";
        iIntros "!#" (F q ?) "Hq"; iMod ("Hshr" with "[//] Hq") as "Hshr2";
         iIntros "!# !#"; iMod "Hshr2" as "[? $]"; by iApply "Ho".
  Qed.

  Global Instance uniq_tyl_mono κ E L :
    Proper (eqtypelike E L ==> eqtypelike E L) (uniq_bor_tyl κ).
  Proof.
    move => ty1 ty2  Hty. iIntros (?) "HL".
    iDestruct (Hty with "HL") as "#Hty".
    iIntros "!# #LFT #HE". iApply uniq_tyl_mono'. by iApply "Hty".
  Qed.

  Program Definition uniq_bor (κ:lft) (ty:type) : type :=
    {| ct_size := (uniq_bor_tyl κ (◁ ty)).(tyl_size);
       ct_own := (uniq_bor_tyl κ (◁ ty)).(tyl_own) (Owned false);
       ct_shr κ' := (uniq_bor_tyl κ (◁ ty)).(tyl_own) (Shr κ');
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
    iFrame. iExists l'.
    iMod (bor_fracture (λ q, l ↦{q} #l')%I with "LFT Hb1") as "$"; first solve_ndisj.
    iApply delay_sharing_nested; try done. iApply lft_incl_refl.
  Qed.
  Next Obligation. iIntros (??????). iApply tyl_shr_mono. Qed.

  Global Instance uniq_bor_wf κ ty `{!TyWf ty} : TyWf (uniq_bor κ ty) :=
    { ty_lfts := [κ]; ty_wf_E := ty.(ty_wf_E) ++ ty_outlives_E ty κ }.

  Global Instance uniq_mono E L :
    Proper (flip (lctx_lft_incl E L) ==> eqtype E L ==> subtype E L) uniq_bor.
  Proof.
    move => κ1 κ2 Hκ ty1 ty2 /eqtype_unfold Hty. iIntros (?) "HL".
    iDestruct (Hty with "HL") as "#Hty". iDestruct (Hκ with "HL") as "#Hκ".
    iIntros "!# #HE". iDestruct ("Hty" with "HE") as "(_ & #Hp & #Hs)"; [done..|clear Hty].
    iSpecialize ("Hκ" with "HE"). iSplit => //. iSplit; iModIntro.
    - iIntros (? l) "H /=". iDestruct "H" as (l') "[Hmt Hbor]". iExists _. iFrame.
      iApply (bor_shorten with "Hκ"). by iApply bor_iff.
    - iIntros (κ ??) "H". iAssert (κ2 ⊓ κ ⊑ κ1 ⊓ κ)%I as "#Hincl'".
      { iApply lft_intersect_mono. done. iApply lft_incl_refl. }
      iDestruct "H" as (l') "[Hbor #Hupd]". iExists l'. iIntros "{$Hbor}!# %%% Htok".
      iMod (lft_incl_acc with "Hincl' Htok") as (q') "[Htok Hclose]"; first solve_ndisj.
      iMod ("Hupd" with "[%] Htok") as "Hupd'"; try done. iModIntro. iNext.
      iMod "Hupd'" as "[H Htok]". iMod ("Hclose" with "Htok") as "$".
      iApply ty_shr_mono; [done..|]. by iApply "Hs".
  Qed.
  Global Instance uniq_mono_flip E L :
    Proper (lctx_lft_incl E L ==> eqtype E L ==> flip (subtype E L)) uniq_bor.
  Proof. intros ??????. apply uniq_mono. done. by symmetry. Qed.
  Global Instance uniq_proper E L :
    Proper (lctx_lft_eq E L ==> eqtype E L ==> eqtype E L) uniq_bor.
  Proof. intros ??[]; split; by apply uniq_mono. Qed.

  Global Instance uniq_contractive κ : Contractive (uniq_bor κ).
  Proof. solve_type_proper. Qed.

  Global Instance uniq_send κ ty :
    Send ty → Send (uniq_bor κ ty).
  Proof.
    move => Hsend. apply send_ct => /=.
    iIntros (tid1 tid2 l). iDestruct 1 as (?) "[??]". iExists _. iFrame.
    iApply bor_iff; last done. iNext. iAlways.
    iApply bi.equiv_iff. by iSplit; iApply send_place_change_tid.
  Qed.

  Global Instance uniq_sync κ ty :
    Sync ty → Sync (uniq_bor κ ty).
  Proof.
    iIntros (Hsync κ' tid1 tid2 l). iDestruct 1 as (l') "[Hm #Hshr]".
    iExists l'. iFrame "Hm". iAlways. iIntros (F q) "% Htok".
    iMod ("Hshr" with "[] Htok") as "Hfin"; first done. iClear "Hshr".
    iModIntro. iNext. iMod "Hfin" as "[Hshr $]". iApply Hsync. done.
  Qed.

End uniq_bor.

(* Otherwise class search for FoldTypelike diverges. *)
Hint Opaque uniq_bor uniq_bor_tyl : typeclass_instances lrust_typing.

Notation "&uniq{ κ }" := (uniq_bor κ) (format "&uniq{ κ }") : lrust_type_scope.
Notation "!uniq{ κ }" := (uniq_bor_tyl κ) (format "!uniq{ κ }") : lrust_type_scope.


(* Section typing. *)
(*   Context `{!typeG Σ}. *)

(*   Lemma uniq_mono' E L κ1 κ2 ty1 ty2 : *)
(*     lctx_lft_incl E L κ2 κ1 → eqtype E L ty1 ty2 → *)
(*     subtype E L (&uniq{κ1}ty1) (&uniq{κ2}ty2). *)
(*   Proof. by intros; apply uniq_mono. Qed. *)
(*   Lemma uniq_proper' E L κ ty1 ty2 : *)
(*     eqtype E L ty1 ty2 → eqtype E L (&uniq{κ}ty1) (&uniq{κ}ty2). *)
(*   Proof. by intros; apply uniq_proper. Qed. *)

(*   Lemma read_uniq E L κ ty p: *)
(*     Copy ty → lctx_lft_alive E L κ → typed_read E L [p ◁ &uniq{κ}ty] (!p) ty [p ◁ &uniq{κ}ty]. *)
(*   Proof. *)
(*     move => Hcopy Halive. apply typed_read_deref => //. *)
(*     iIntros (tid F qL l ?) "#LFT #HE Htl HL". *)
(*     iDestruct 1 as (l') "[Hl' Hown]". *)
(*     iMod (fupd_intro_mask' _ lftE) as "Hc"; first solve_ndisj. *)
(*     iMod "Hown". iMod "Hc" as "_". *)
(*     iMod (Halive with "HE HL") as (q) "[Hκ Hclose]"; first solve_ndisj. *)
(*     iMod (bor_acc with "LFT Hown Hκ") as "[Hp Hclose']"; first solve_ndisj. *)
(*     iExists _, _. iFrame. iIntros "!# !# !# !#". *)
(*     iDestruct (copy_own with "Hp") as (vl) "[H↦ #Hvl]". *)
(*     iExists _, _. iFrame "Hvl∗". iIntros "Hl !# !# Hl'". *)
(*     iMod ("Hclose'" with "[Hl']") as "[Hown Htok]". by iApply (ty_ref with "Hl'"). *)
(*     iMod ("Hclose" with "Htok") as "($ & $ & $)". *)
(*     iModIntro. iExists _. by iFrame. *)
(*   Qed. *)

(*   Lemma write_uniq E L κ ty p: *)
(*     lctx_lft_alive E L κ → typed_write E L [p ◁ &uniq{κ}ty] (!p) ty [p ◁ &uniq{κ}ty]. *)
(*   Proof. *)
(*     iIntros (Halive). apply typed_write_deref => //. *)
(*     iIntros (tid F qL ??) "#LFT #HE HL". *)
(*     iDestruct 1 as (l') "[Hl' Hown]". *)
(*     iMod (fupd_intro_mask' _ lftE) as "Hc"; first solve_ndisj. *)
(*     iMod "Hown". iMod "Hc" as "_". *)
(*     iMod (Halive with "HE HL") as (q) "[Hκ Hclose]"; first solve_ndisj. *)
(*     iMod (bor_acc with "LFT Hown Hκ") as "[Hp Hclose']"; first solve_ndisj. *)
(*     iModIntro. iExists _, _. iFrame. iModIntro. *)
(*     iDestruct (ty_deref with "Hp") as (vl) "[H↦ Hvl]". *)
(*     iDestruct (ty_size_eq with "Hvl") as "#Heq". *)
(*     iExists _. iFrame "Heq ∗". iIntros "!# !# Hmt !# !# Hown". *)
(*     iMod ("Hclose'" with "Hown") as "[Hown Htok]". *)
(*     iMod ("Hclose" with "Htok") as "($ & $ & $)". *)
(*     iModIntro. iExists _. by iFrame. *)
(*   Qed. *)

(*   Definition typed_borrow_uniq (E : elctx) (L : llctx) (T1 : tctx) (p : place) (κ : lft) (ty : type) (T2 : tctx) : iProp Σ := *)
(*     (□ ∀ Φ tid F qL, ⌜lftE ∪ ↑lrustN ⊆ F⌝ → *)
(*       lft_ctx -∗ elctx_interp E -∗ na_own tid F -∗ llctx_interp L qL -∗ tctx_interp tid T1 -∗ *)
(*        (∀ (l : loc), &{κ}(ty.(ty_own_place) tid l) -∗ na_own tid F -∗ *)
(*                               llctx_interp L qL -∗ tctx_interp tid T2 -∗ Φ #l) -∗ *)
(*        WP p @ F {{ Φ }})%I. *)

(*   Lemma type_borrow_uniq {E L} p ty T T' T1 T2 κ: *)
(*     typed_borrow_uniq E L T1 p κ ty T2 → *)
(*     tctx_extract_ctx E L T1 T T' → *)
(*     typed_val_expr E L T p (&uniq{κ} ty) (T2 ++ T'). *)
(*   Proof. *)
(*     unfold tctx_extract_ctx. iIntros (Hbor -> Φ tid qL) "#HLFT #HE Htl HL HT HΦ". *)
(*     rewrite tctx_interp_app. iDestruct "HT" as "[HT1 HT']". *)
(*     iApply (Hbor with "[] [$] [$] [$] [$] [$]") => //. iIntros (l) "Hl Htl HL HT2". *)
(*     iApply ("HΦ" with "[$] [$] [Hl]"). 2: rewrite tctx_interp_app; by iFrame. *)
(*     iSplit => //=. iIntros (l') "Hl'". rewrite heap_mapsto_vec_singleton. eauto with iFrame. *)
(*   Qed. *)

(*   Program Definition blocked (κ:lft) (ty:type) : type := *)
(*     {| ty_size := ty.(ty_size); *)
(*        ty_own_val tid vl := False; *)
(*        ty_own_place tid l := [†κ] ={lftE}=∗ ▷ ty.(ty_own_place) tid l; *)
(*        ty_uniq κ' tid l := [†κ] ={lftE}=∗ ty.(ty_uniq) κ' tid l; *)
(*        ty_shr κ' tid l := False; *)
(*        ty_min_lfts := []; *)
(*     |}%I. *)
(*   Next Obligation. Admitted. *)
(*   Next Obligation. Admitted. *)
(*   Next Obligation. Admitted. *)
(*   Next Obligation. *)
(*     iIntros (κ ty E l κ' tid ?) "#LFT Hlfts". *)
(*   Admitted. *)
(*   Next Obligation. *)
(*     iIntros (κ ty E l κ' tid ?) "#LFT Hlfts". *)
(*   Admitted. *)
(*   Next Obligation. Admitted. *)
(*   Next Obligation. Admitted. *)
(*   Next Obligation. Admitted. *)
(*   Next Obligation. Admitted. *)

(*   Lemma type_borrow_path_uniq {E L} p ty κ: *)
(*     ([∗ list]κ'∈ty.(ty_min_lfts), κ'⊑κ) -∗ *)
(*     typed_borrow_uniq E L [p ◁ ty] p κ ty [p ◁ blocked κ ty]. *)
(*   Proof. *)
(*     iIntros "#Hlfts !#" (Φ tid F qL ?) "#LFT #HE Htl HL HT HΦ". *)
(*     rewrite tctx_interp_singleton. iApply wp_fupd. *)
(*     iApply (wp_hasty with "[$]"). iIntros (l) "% Hv Hf". *)
(*     iApply (fupd_mask_mono lftE); first solve_ndisj. *)
(*     iMod (bor_create _ κ with "[//] Hv") as "[Hbor Hend]"; first solve_ndisj. *)
(*     iMod (ty_to_uniq with "LFT Hlfts Hbor") as "Hbor"; first solve_ndisj. *)
(*     iApply ("HΦ" with "[$] [$] [$]"). *)
(*     rewrite tctx_interp_singleton. iExists _. by iFrame. *)
(*   (* TODO: ask ralf there is a better way to prove this without adding a later to tctx_elt_interp *) *)
(*   Qed. *)

(*   Lemma type_reborrow_uniq E L κ κ' ty p: *)
(*     lctx_lft_incl E L κ' κ → *)
(*     ([∗ list]κ''∈ty.(ty_min_lfts), κ''⊑κ') -∗ *)
(*     typed_borrow_uniq E L [p ◁ &uniq{κ}ty] !p κ' ty [p ◁ &uniq{κ} (blocked κ' ty)]. *)
(*   Proof. *)
(*     move => Hκκ'. iIntros "#Hlfts" (Φ tid F qL ?) "!# #LFT #HE Htl HL HT HΦ". *)
(*     iDestruct (Hκκ' with "HL HE") as "#Hκκ'". *)
(*     rewrite tctx_interp_singleton. wp_bind p. *)
(*     iApply (wp_hasty with "[$]"). iIntros (l) "% Hv Hf". *)
(*     iDestruct "Hv" as (l') "[Hl' Hb]". iApply wp_fupd. wp_read. *)
(*     iApply (fupd_mask_mono lftE); first solve_ndisj. *)
(*     iMod (ty_from_uniq with "LFT Hb") as "[Hbor #?]"; first solve_ndisj. *)
(*     iMod (rebor' with "LFT Hκκ' Hbor") as "[Hbor Hext]"; first solve_ndisj. *)
(*     iMod (ty_to_uniq with "LFT Hlfts Hbor") as "Hbor"; first solve_ndisj. *)
(*     iModIntro. iApply ("HΦ" with "[$] [$] [$]"). *)
(*     rewrite tctx_interp_singleton. iExists _. iSplit => //. iFrame. *)
(*     iExists _. iFrame. *)
(*     iIntros "Hdead". *)
(*     iMod ("Hext" with "Hdead") as "Hbor". *)
(*     by iApply (ty_to_uniq). *)
(*   Qed. *)

(*   Lemma type_reborrow_uniq2 E L κ1 κ2 κ3 ty p: *)
(*     lctx_lft_alive E L κ1 → *)
(*     lctx_lft_incl E L κ3 κ2 → *)
(*     ([∗ list]κ''∈ty.(ty_min_lfts), κ''⊑κ3) -∗ *)
(*     typed_borrow_uniq E L [p ◁ &uniq{κ1}(&uniq{κ2}ty)] (! !p) κ3 ty [p ◁ &uniq{κ1}(&uniq{κ2} (blocked κ3 ty))]. *)
(*   Proof. *)
(*     move => Hκ1 Hκκ'. iIntros "#Hlfts" (Φ tid F qL ?) "!# #LFT #HE Htl HL HT HΦ". *)
(*     iApply (wp_mask_mono _ lftE); first solve_ndisj. *)
(*     iDestruct (Hκκ' with "HL HE") as "#Hκκ'". *)
(*     iMod (Hκ1 with "HE HL") as (q) "[Htok Hclose1]"; first solve_ndisj. *)
(*     rewrite tctx_interp_singleton. wp_bind p. *)
(*     iApply (wp_hasty with "[$]"). iIntros (l) "% Hv Hf". *)
(*     iDestruct "Hv" as (l') "[Hl' >[#? Hb]]". *)
(*     iApply wp_fupd. *)
(*     iMod (bor_acc_strong with "LFT Hb Htok") as (κ') "(#? & Hbor & Hclose2)"; first solve_ndisj. *)
(*     wp_read. *)
(*     iDestruct "Hbor" as (l'') "[Hl'' Hbor]". wp_read. *)
(*     iMod (ty_from_uniq with "LFT Hbor") as "[Hbor #?]"; first solve_ndisj. *)
(*     iMod (rebor' with "LFT Hκκ' Hbor") as "[Hbor Hext]"; first solve_ndisj. *)
(*     iMod (ty_to_uniq with "LFT Hlfts Hbor") as "Hbor"; first solve_ndisj. *)
(*     iMod ("Hclose2" $! (∃ l2 : loc, l' ↦ #l2 ∗ (blocked κ3 ty).(ty_uniq) κ2 tid l2)%I with "[] [Hl'' Hext]") as "[H2 Htok]". *)
(*     { *)
(*       iIntros "!# H #Hdead !# !#". iDestruct "H" as (l2) "[Hmt Hblocked]". iExists _. iFrame. *)
(*       iApply ty_uniq_mask. *)
(*       iMod (lft_incl_dead _ κ3 with "[Hκκ'] Hdead"); first solve_ndisj; last by iApply "Hblocked". *)
(*       iApply lft_incl_trans; first done. by iApply lft_incl_trans. *)
(*     } *)
(*     { *)
(*       iModIntro. iExists _. iFrame. iIntros "Hdead". *)
(*       iMod ("Hext" with "Hdead") as "Hbor". *)
(*         by iApply (ty_to_uniq). *)
(*     } *)
(*     iMod ("Hclose1" with "Htok"). *)
(*     iApply ("HΦ" with "[$] [$] [$]"). *)
(*     rewrite tctx_interp_singleton. iExists _. iFrame. iSplitR => //. *)
(*     iExists _. iFrame. iSplitR => //. do 2 iModIntro. *)
(*     by iApply bor_shorten. *)
(*   Qed. *)

(*   Class UnblockTctxUniq (κ : lft) (ty1 ty2 : type) : Prop := *)
(*     unblock_tctx_uniq : ∀ κ' l tid, [†κ] -∗ ty1.(ty_uniq) κ' l tid ↔ ty2.(ty_uniq) κ' l tid. *)

(*   Global Instance unblock_uniq ty1 ty2 T1 T2 p κ κ' : *)
(*     UnblockTctx κ T1 T2 → *)
(*     UnblockTctxUniq κ ty1 ty2 → *)
(*     UnblockTctx κ ((p ◁ &uniq{κ'} ty1)::T1) ((p ◁ &uniq{κ'}ty2)::T2). *)
(*   Proof. *)
(*     iIntros (H12 Huniq tid) "#H†". rewrite !tctx_interp_cons. iIntros "[H HT1]". *)
(*     iMod (H12 with "H† HT1") as "$". iDestruct "H" as (v) "[% [H Hf]]". *)
(*     iExists (v). iFrame. iSplitR => //. *)
(*     iDestruct "H" as (l) "[Hmt Hbor]". do 2 iModIntro. iExists _. iFrame. *)
(*     by iApply unblock_tctx_uniq. *)
(*   Qed. *)

(*   Global Instance unblock_uniq_uniq ty1 ty2 κ κ' : *)
(*     UnblockTctxUniq κ ty1 ty2 → *)
(*     UnblockTctxUniq κ (&uniq{κ'}ty1) (&uniq{κ'}ty2). *)
(*   Proof. *)
(*     iIntros (Huniq κ'' l tid) "#Hdead". *)
(*     iSplit; iIntros ">[$ Hm]"; iModIntro; iApply (bor_iff with "[] Hm"); iIntros "!# !#"; *)
(*       iSplit; iDestruct 1 as (?) "[? ?]"; iExists _; iFrame; by iApply unblock_tctx_uniq. *)
(*   Qed. *)

(*   Global Instance unblock_uniq_blocked ty κ : *)
(*     UnblockTctxUniq κ (blocked κ ty) ty. *)
(*   Proof. *)
(*     iIntros (κ' l tid) "#Hdead". *)
(*     iSplit; iIntros "H"; last by iIntros "?". *)
(*     iApply ty_uniq_mask. *)
(*     by iApply "H". *)
(*   Qed. *)

(*   Example test κ κ1 κ2 ty p : *)
(*     UnblockTctx κ [p ◁ &uniq{κ1}(&uniq{κ2} (blocked κ ty))] [p ◁ &uniq{κ1}(&uniq{κ2} ty)]. *)
(*   Proof. by apply _. Abort. *)

(* End typing. *)

(* Hint Resolve uniq_mono' uniq_proper' write_uniq read_uniq type_borrow_path_uniq type_reborrow_uniq : lrust_typing. *)
