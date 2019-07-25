From iris.proofmode Require Import tactics.
From lrust.lang Require Import heap.
From lrust.typing Require Export type.
From lrust.typing Require Import util lft_contexts type_context programs.
Set Default Proof Using "Type".

Section uniq_bor.
  Context `{!typeG Σ}.

  Program Definition uniq_bor (κ:lft) (ty:type) :=
    {| ct_size := 1;
       ct_own tid l := ∃ (l' : loc), l ↦∗[ #l'] ∗ &{κ} (ty.(ty_own_place) tid l');
       ct_shr κ' tid l :=
         ∃ l':loc, &frac{κ'}(λ q', l ↦{q'} #l') ∗
           □ ∀ F q, ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ q.[κ⊓κ']
               ={F, F∖↑shrN}▷=∗ ty.(ty_shr) (κ⊓κ') tid l' ∗ q.[κ⊓κ']
    |}%I.
  Next Obligation.
    iIntros (????) "Hl /=". iDestruct "Hl" as (?) "[? ?]". iExists _. iFrame.
    iSplit => //. iIntros (?) "?". iExists _. by iFrame.
  Qed.
  Next Obligation.
    move=> κ ty N κ' l tid ??/=. iIntros "#LFT Hshr Htok".
    iMod (bor_exists with "LFT Hshr") as (l') "Hb"; first solve_ndisj.
    iMod (bor_sep with "LFT Hb") as "[Hb1 Hb2]"; first solve_ndisj.
    iFrame. iExists l'. rewrite heap_mapsto_vec_singleton.
    iMod (bor_fracture (λ q, l ↦{q} #l')%I with "LFT Hb1") as "$"; first solve_ndisj.
    iApply delay_sharing_nested; try done. iApply lft_incl_refl.
  Qed.
  Next Obligation.
    intros κ0 ty κ κ' tid l. iIntros "#Hκ #H".
    iDestruct "H" as (l') "[Hfb Hvs]". iAssert (κ0⊓κ' ⊑ κ0⊓κ)%I as "#Hκ0".
    { iApply lft_intersect_mono. iApply lft_incl_refl. done. }
    iExists l'. iSplit. by iApply (frac_bor_shorten with "[]").
    iIntros "!# * % Htok". iApply (step_fupd_mask_mono F _ _ (F∖↑shrN)); try solve_ndisj.
    iMod (lft_incl_acc with "Hκ0 Htok") as (q') "[Htok Hclose]"; first solve_ndisj.
    iMod ("Hvs" with "[%] Htok") as "Hvs'"; first solve_ndisj. iModIntro. iNext.
    iMod "Hvs'" as "[#Hshr Htok]". iMod ("Hclose" with "Htok") as "$".
    by iApply (ty_shr_mono with "Hκ0").
  Qed.

  Global Instance uniq_bor_wf κ ty `{!TyWf ty} : TyWf (uniq_bor κ ty) :=
    { ty_lfts := [κ]; ty_wf_E := ty.(ty_wf_E) ++ ty_outlives_E ty κ }.

  Global Instance uniq_mono E L :
    Proper (flip (lctx_lft_incl E L) ==> eqtype E L ==> subtype E L) uniq_bor.
  Proof.
    move => κ1 κ2 Hκ ty1 ty2 /eqtype_unfold_place Hty. iIntros (?) "HL".
    iDestruct (Hty with "HL") as "#Hty". iDestruct (Hκ with "HL") as "#Hκ".
    iIntros "!# #HE". iDestruct ("Hty" with "HE") as "(_ & #Hp & #Hs)"; [done..|clear Hty].
    iSpecialize ("Hκ" with "HE"). iApply type_incl_ct => //; iModIntro.
    - iIntros (? l) "H /=". iDestruct "H" as (l') "[Hmt Hbor]". iExists _. iFrame.
      iApply (bor_shorten with "Hκ"). by iApply bor_iff.
    - iIntros (κ ??) "H". iAssert (κ2 ⊓ κ ⊑ κ1 ⊓ κ)%I as "#Hincl'".
      { iApply lft_intersect_mono. done. iApply lft_incl_refl. }
      simpl. (* TODO: why is this simpl needed? It is not necessary after rewrite /uniq_bor. *)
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

  (* TODO: what to prove here? *)
  (* Global Instance uniq_type_contractive κ : TypeContractive (uniq_bor κ). *)
  (* Proof. solve_type_proper. Qed. *)

  (* Global Instance uniq_ne κ : Contractive (uniq_bor κ). *)
  (* Proof. apply type_contractive_ne, _. Qed. *)

  Global Instance uniq_send κ ty :
    Send ty → Send (uniq_bor κ ty).
  Proof.
    move => Hsend. apply send_ct.
    iIntros (tid1 tid2 l). simpl. iDestruct 1 as (?) "[??]". iExists _. iFrame.
    iApply bor_iff; last done. iNext. iAlways.
    iApply bi.equiv_iff. by iSplit; iApply send_place_change_tid.
  Qed.

  Global Instance uniq_sync κ ty :
    Sync ty → Sync (uniq_bor κ ty).
  Proof.
    iIntros (Hsync κ' tid1 tid2 l). simpl. iDestruct 1 as (l') "[Hm #Hshr]".
    iExists l'. iFrame "Hm". iAlways. iIntros (F q) "% Htok".
    iMod ("Hshr" with "[] Htok") as "Hfin"; first done. iClear "Hshr".
    iModIntro. iNext. iMod "Hfin" as "[Hshr $]". iApply Hsync. done.
  Qed.
End uniq_bor.

Notation "&uniq{ κ }" := (uniq_bor κ) (format "&uniq{ κ }") : lrust_type_scope.

Section typing.
  Context `{!typeG Σ}.

  Lemma uniq_mono' E L κ1 κ2 ty1 ty2 :
    lctx_lft_incl E L κ2 κ1 → eqtype E L ty1 ty2 →
    subtype E L (&uniq{κ1}ty1) (&uniq{κ2}ty2).
  Proof. by intros; apply uniq_mono. Qed.
  Lemma uniq_proper' E L κ ty1 ty2 :
    eqtype E L ty1 ty2 → eqtype E L (&uniq{κ}ty1) (&uniq{κ}ty2).
  Proof. by intros; apply uniq_proper. Qed.

  Lemma type_path {E L} p ty T T' κ:
    tctx_extract_hasty E L p ty T T' →
    typed_val_expr E L T p (&uniq{κ} ty) ((p ◁{κ} ty) :: T').
  Proof.
    unfold tctx_extract_hasty. iIntros (-> Φ tid qL) "#HLFT #HE Htl HL HT HΦ".
    rewrite tctx_interp_cons. iDestruct "HT" as "[Hp HT']". iApply wp_fupd.
    iApply (wp_hasty with "[$]"). iIntros (l) "% Hv".
    iMod (bor_create _ κ with "[//] Hv") as "[Hbor Hend]" => //.
    iApply ("HΦ" with "[$] [$] [Hbor] [Hend HT']").
    - iSplit => //. iIntros (l') "Hl' /=". iExists _. by iFrame.
    - rewrite tctx_interp_cons. iFrame. iExists _. iSplit => //.
  (* TODO: ask ralf how to prove this or add a later to tctx_elt_interp *)
  Admitted.

  (* TODO: implement reborrowing as a typed val expr or as a typed_read? probably should be typed_read *)
  (* Lemma type_reborrow_uniq {E L} p ty T T': *)
  (*   lctx_lft_incl E L κ' κ → tctx_extract_hasty E L p ty T T' → *)
  (*   typed_val_expr E L T p (&uniq{κ} ty) T'. *)
  (* Proof. *)
  (*   unfold tctx_extract_hasty. iIntros (-> Φ tid qL) "_ _ Htl HL HT HΦ". *)
  (*   rewrite tctx_interp_cons. iDestruct "HT" as "[Hp HT']". *)
  (*   (* $$ [? _]". *) *)
  (*   iApply (wp_hasty with "[$]"). iIntros (l) "_ Hv". *)
  (*   iApply ("HΦ" with "[$] [$] [Hv] HT'"). *)
  (*   iDestruct (ty_deref with "Hv") as "?". *)
  (*   rewrite tctx_interp_singleton. iExists v. iFrame. by rewrite eval_path_of_val. *)
  (* Qed. *)


  (* Lemma tctx_reborrow_uniq E L p ty κ κ' : *)
  (*   lctx_lft_incl E L κ' κ → *)
  (*   tctx_incl E L [p ◁ &uniq{κ}ty] [p ◁ &uniq{κ'}ty; p ◁{κ'} &uniq{κ}ty]. *)
  (* Proof. *)
  (*   iIntros (Hκκ' tid ?) "#LFT HE HL H". iDestruct (Hκκ' with "HL HE") as "#Hκκ'". *)
  (*   iFrame. rewrite tctx_interp_singleton tctx_interp_cons tctx_interp_singleton. *)
  (*   iDestruct "H" as (l) "[% Hb]"; try done. simpl. *)
  (*   iDestruct "Hb" as (l') "[? Hb]". *)
  (*   iMod (rebor with "LFT Hκκ' Hb") as "[Hb Hext]". done. iModIntro. *)
  (*   iSplitL "Hb"; iExists _; iSplit; auto. *)
  (* Qed. *)

  (* Lemma tctx_extract_hasty_reborrow E L p ty ty' κ κ' T : *)
  (*   lctx_lft_incl E L κ' κ → eqtype E L ty ty' → *)
  (*   tctx_extract_hasty E L p (&uniq{κ'}ty) ((p ◁ &uniq{κ}ty')::T) *)
  (*                      ((p ◁{κ'} &uniq{κ}ty')::T). *)
  (* Proof. *)
  (*   intros. apply (tctx_incl_frame_r _ [_] [_;_]). rewrite tctx_reborrow_uniq //. *)
  (*   by apply (tctx_incl_frame_r _ [_] [_]), subtype_tctx_incl, uniq_mono'. *)
  (* Qed. *)

  Lemma read_uniq E L κ ty p:
    Copy ty → lctx_lft_alive E L κ → typed_read E L [p ◁ &uniq{κ}ty] (!p) ty [p ◁ &uniq{κ}ty].
  Proof.
    iIntros (Hcopy Halive) "!#".
    iIntros (Φ tid F qL ?) "#LFT #HE Htl HL Hown HΦ". rewrite ->tctx_interp_singleton.
    wp_bind p. iApply (wp_hasty with "Hown"). iIntros (l ?). simpl. iDestruct 1 as (l') "[Hl' Hown]".
    iMod (Halive with "HE HL") as (q) "[Hκ Hclose]"; first solve_ndisj.
    iMod (bor_acc with "LFT Hown Hκ") as "[Hp Hclose']"; first solve_ndisj.
    rewrite heap_mapsto_vec_singleton.
    wp_read. iDestruct (copy_own with "Hp") as (vl) "[H↦ #Hvl]".
    iApply ("HΦ" with "[$] [$]"). iIntros "!# H↦". iFrame.
    iMod ("Hclose'" with "[H↦]") as "[? Htok]". by iApply (ty_ref with "H↦").
    iMod ("Hclose" with "Htok") as "($ & $ & $)".
    iModIntro. rewrite tctx_interp_singleton. iExists _. iSplit => //. simpl. iExists _. iFrame.
    by rewrite heap_mapsto_vec_singleton.
  Qed.

  Lemma write_uniq E L κ ty p:
    lctx_lft_alive E L κ → typed_write E L [p ◁ &uniq{κ}ty] (!p) ty [p ◁ &uniq{κ}ty].
  Proof.
    iIntros (Halive) "!#".
    iIntros (Φ tid F qL ?) "#LFT #HE HL Hown HΦ". rewrite ->tctx_interp_singleton.
    wp_bind p. iApply (wp_hasty with "Hown"). iIntros (l ?). simpl. iDestruct 1 as (l') "[Hl' Hown]".
    iMod (Halive with "HE HL") as (q) "[Hκ Hclose]"; first solve_ndisj.
    iMod (bor_acc with "LFT Hown Hκ") as "[Hp Hclose']"; first solve_ndisj.
    rewrite heap_mapsto_vec_singleton.
    wp_read. iDestruct (ty_deref with "Hp") as (vl) "[H↦ Hvl]".
    iDestruct (ty_size_eq with "Hvl") as %?.
    iApply ("HΦ" with "[//] [$]"). iIntros "!# H↦".
    iMod ("Hclose'" with "H↦") as "[? Htok]".
    iMod ("Hclose" with "Htok") as "($ & $ & $)".
    iModIntro. rewrite tctx_interp_singleton. iExists _. iSplit => //. simpl. iExists _. iFrame.
    by rewrite heap_mapsto_vec_singleton.
  Qed.
End typing.

Hint Resolve uniq_mono' uniq_proper' write_uniq read_uniq : lrust_typing.
(* Hint Resolve tctx_extract_hasty_reborrow | 10 : lrust_typing. *)
