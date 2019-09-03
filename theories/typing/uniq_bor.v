From iris.proofmode Require Import tactics.
From lrust.lang Require Import heap.
From lrust.typing Require Export type.
From lrust.typing Require Import util lft_contexts type_context programs.
Set Default Proof Using "Type".

Section uniq_bor.
  Context `{!typeG Σ}.

  Program Definition uniq_bor (κ:lft) (ty:type) : type :=
    {| ty_size := 1;
       ty_own_val tid l := False;
       ty_own_place tid l := ∃ γ (l' : loc), l ↦#l' ∗ (1/2).@[l'@γ] ∗ ty.(ty_uniq) κ tid γ;
       ty_uniq κ' tid γ := ∃ γ1, &{κ'}(∃ l l', (1/2).@[l@γ] ∗ (1/2).@[l'@γ1] ∗ l ↦#l') ∗ ty.(ty_uniq) (κ ⊓ κ') tid γ1;
       ty_shr κ' tid l := ∃ l':loc, &frac{κ'}(λ q', l ↦{q'} #l') ∗ ty.(ty_shr) (κ⊓κ') tid l'
    |}%I.
  Next Obligation. Admitted.
  Next Obligation. Admitted.
  Next Obligation. Admitted.
  (* Next Obligation. *)
  (*   iIntros (????) "Hl". iDestruct "Hl" as (?) "[? ?]". iExists [_]. *)
  (*   rewrite heap_mapsto_vec_singleton. iFrame. *)
  (*   iSplit => //. iIntros (?) "?". iExists _. rewrite heap_mapsto_vec_singleton. by iFrame. *)
  (* Qed. *)
  Next Obligation.
    iIntros (κ ty E l γ κ' tid ?) "#LFT H Hγ".
    iDestruct "H" as (γ1 l') "(Hmt & Hγ1 & Hbor)".
    iMod (ty_reborrow with "LFT Hbor") as "[Hbor Hinh]"; first solve_ndisj.
    iMod (bor_create _ _ (∃ l l', (_).@[l@γ] ∗ (_).@[l'@γ1] ∗ l↦#l')%I with "LFT [Hγ Hγ1 Hmt]") as "[Hborγ Hinhγ]"; [solve_ndisj | iExists l, l'; iFrame |].
    iSplitL "Hbor Hborγ"; first by iExists _; iFrame.
    iIntros "!# #Hκ". iMod ("Hinhγ" with "Hκ") as (??) "(? & ? & ?)".
    iMod ("Hinh" with "Hκ"). do 2 iModIntro. iExists _. eauto with iFrame.
  Qed.
  Next Obligation.
    iIntros (κ ty E γ κ' κ'' tid ?) "#LFT".
    iDestruct 1 as (γ1) "(Hbor & Hown)". rewrite assoc.
    iMod (ty_reborrow with "LFT Hown") as "[Hown Hinh]"; first solve_ndisj.
    iMod (rebor with "LFT Hbor") as "[Hbor Hinhb]"; first solve_ndisj.
    iSplitL "Hbor Hown"; first by iExists _; iFrame.
    iIntros "!# #Hκ". iMod ("Hinh" with "Hκ").
    iMod ("Hinhb" with "Hκ"). do 2 iModIntro. iExists _. eauto with iFrame.
  Qed.
  Next Obligation.
    iIntros (κ ty E tid γ κ' q ?) "#LFT Hbor [Htok1 Htok2]".
    iDestruct "Hbor" as (γ1) "(Hγ & Hbor)".
    iMod (bor_acc with "LFT Hγ Htok1") as "[Hγ Hcγ]"; first solve_ndisj.
    iDestruct "Hγ" as (l l') "(>Hγ & >Hγ1 & >Hmt)".
    iExists _. iFrame "Hγ".
    iMod (ty_uniq_acc with "LFT Hbor [Htok2]") as (l1) "(H1 & >Hγ1' & Hc1)"; first solve_ndisj.


  Qed.
  Next Obligation.
    move=> κ ty N κ' l tid ??. iIntros "#LFT Hshr Htok".
    iMod (bor_exists with "LFT Hshr") as (l') "Hb"; first solve_ndisj.
    iMod (bor_sep with "LFT Hb") as "[Hb1 Hb2]"; first solve_ndisj.
    iFrame. iExists l'.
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

  Lemma read_uniq E L κ ty p:
    Copy ty → lctx_lft_alive E L κ → typed_read E L [p ◁ &uniq{κ}ty] (!p) ty [p ◁ &uniq{κ}ty].
  Proof.
    move => Hcopy Halive. apply typed_read_deref => //.
    iIntros (tid F qL l ?) "#LFT #HE Htl HL".
    iDestruct 1 as (l') "[Hl' Hown]".
    iMod (Halive with "HE HL") as (q) "[Hκ Hclose]"; first solve_ndisj.
    iMod (bor_acc with "LFT Hown Hκ") as "[Hp Hclose']"; first solve_ndisj.
    iExists _, _. iFrame. iIntros "!# !# !# !#".
    iDestruct (copy_own with "Hp") as (vl) "[H↦ #Hvl]".
    iExists _, _. iFrame "Hvl∗". iIntros "Hl !# !# Hl'".
    iMod ("Hclose'" with "[Hl']") as "[? Htok]". by iApply (ty_ref with "Hl'").
    iMod ("Hclose" with "Htok") as "($ & $ & $)".
    iModIntro. iExists _. by iFrame.
  Qed.

  Lemma write_uniq E L κ ty p:
    lctx_lft_alive E L κ → typed_write E L [p ◁ &uniq{κ}ty] (!p) ty [p ◁ &uniq{κ}ty].
  Proof.
    iIntros (Halive). apply typed_write_deref => //.
    iIntros (tid F qL ??) "#LFT #HE HL".
    simpl. iDestruct 1 as (l') "[Hl' Hown]".
    iMod (Halive with "HE HL") as (q) "[Hκ Hclose]"; first solve_ndisj.
    iMod (bor_acc with "LFT Hown Hκ") as "[Hp Hclose']"; first solve_ndisj.
    iModIntro. iExists _, _. iFrame. iModIntro.
    iDestruct (ty_deref with "Hp") as (vl) "[H↦ Hvl]".
    iDestruct (ty_size_eq with "Hvl") as "#Heq".
    iExists _. iFrame "Heq ∗". iIntros "!# !# Hmt !# !# Hown".
    iMod ("Hclose'" with "Hown") as "[? Htok]".
    iMod ("Hclose" with "Htok") as "($ & $ & $)".
    iModIntro. iExists _. by iFrame.
  Qed.

  Definition typed_borrow_uniq (E : elctx) (L : llctx) (T1 : tctx) (p : place) (κ : lft) (ty : type) (T2 : tctx) : iProp Σ :=
    (□ ∀ Φ tid F qL, ⌜lftE ∪ ↑lrustN ⊆ F⌝ →
      lft_ctx -∗ elctx_interp E -∗ na_own tid F -∗ llctx_interp L qL -∗ tctx_interp tid T1 -∗
       (∀ (l : loc), &{κ}(ty.(ty_own_place) tid l) -∗ na_own tid F -∗
                              llctx_interp L qL -∗ tctx_interp tid T2 -∗ Φ #l) -∗
       WP p @ F {{ Φ }})%I.

  Lemma type_borrow_uniq {E L} p ty T T' T1 T2 κ:
    typed_borrow_uniq E L T1 p κ ty T2 →
    tctx_extract_ctx E L T1 T T' →
    typed_val_expr E L T p (&uniq{κ} ty) (T2 ++ T').
  Proof.
    unfold tctx_extract_ctx. iIntros (Hbor -> Φ tid qL) "#HLFT #HE Htl HL HT HΦ".
    rewrite tctx_interp_app. iDestruct "HT" as "[HT1 HT']".
    iApply (Hbor with "[] [$] [$] [$] [$] [$]") => //. iIntros (l) "Hl Htl HL HT2".
    iApply ("HΦ" with "[$] [$] [Hl]"). 2: rewrite tctx_interp_app; by iFrame.
    iSplit => //=. iIntros (l') "Hl'". rewrite heap_mapsto_vec_singleton. eauto with iFrame.
  Qed.

  Lemma type_borrow_path_uniq {E L} p ty κ:
    typed_borrow_uniq E L [p ◁ ty] p κ ty [p ◁{κ} ty].
  Proof.
    iIntros "!#" (Φ tid F qL ?) "#HLFT #HE Htl HL HT HΦ".
    rewrite tctx_interp_singleton. iApply wp_fupd.
    iApply (wp_hasty with "[$]"). iIntros (l) "% Hv Hf".
    iMod (bor_create _ κ with "[//] Hv") as "[Hbor Hend]"; first solve_ndisj.
    iApply ("HΦ" with "[$] [$] [$]").
    rewrite tctx_interp_singleton. iExists _. iFrame. iSplitR => //. iIntros "!# ?".
    iApply (fupd_mask_mono F) => //. by iApply ("Hend" with "[$]").
  (* TODO: ask ralf there is a better way to prove this without adding a later to tctx_elt_interp *)
  Qed.

  Lemma type_reborrow_uniq E L κ κ' ty p:
    lctx_lft_incl E L κ' κ →
    typed_borrow_uniq E L [p ◁ &uniq{κ}ty] !p κ' ty [p ◁{κ'} &uniq{κ}ty].
  Proof.
    iIntros (Hκκ' Φ tid F qL ?) "!# #LFT #HE Htl HL HT HΦ".
    iDestruct (Hκκ' with "HL HE") as "#Hκκ'".
    rewrite tctx_interp_singleton. wp_bind p.
    iApply (wp_hasty with "[$]"). iIntros (l) "% Hv Hf".
    iDestruct "Hv" as (l') "[Hl' Hb]". iApply wp_fupd. wp_read.
    iMod (rebor with "LFT Hκκ' Hb") as "[Hb Hext]"; first solve_ndisj.
    iModIntro. iApply ("HΦ" with "[$] [$] [$]").
    - rewrite tctx_interp_singleton. iExists _. iSplit => //. iFrame.
      iIntros "Hdead". iApply (fupd_mask_mono F) => //.
      iMod ("Hext" with "Hdead") as "?". iIntros "!# !#".
      iExists _. iFrame.
  Qed.

End typing.

Hint Resolve uniq_mono' uniq_proper' write_uniq read_uniq type_borrow_path_uniq type_reborrow_uniq : lrust_typing.
