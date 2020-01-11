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

  (* The annotation [: type] is important as it makes the coercion
  from [complex_type] to [type] part of [uniq_bor]. Otherwise
  iDestruct and f_equiv stop working properly. *)
  Program Definition uniq_bor (qp : pin_state) (κ:lft) (ty:type) : type :=
    {| ct_size := 1;
       ct_own tid ps l := ∃ (l' : loc), l ↦#l' ∗ |={lftE}=> &{κ} (ty.(ty_own_place) tid qp l');
       ct_shr κ' tid ps l :=
         ∃ l':loc, &frac{κ'}(λ q', l ↦{q'} #l') ∗
           □ ∀ F q, ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ q.[κ⊓κ']
               ={F, F∖↑shrN}▷=∗ ty.(ty_shr) (κ⊓κ') tid qp l' ∗ q.[κ⊓κ']
    |}%I.
  Next Obligation.
    iIntros (?????) "Hl". iDestruct "Hl" as (?) "[? ?]". iExists [_].
    rewrite heap_mapsto_vec_singleton. iFrame.
    iSplit => //. iIntros (?) "?". iExists _. rewrite heap_mapsto_vec_singleton. by iFrame.
  Qed.
  Next Obligation. done. Qed.
  Next Obligation.
    move=>qp κ ty N κ' l tid ps ??. iIntros "#LFT Hshr Htok".
    iMod (bor_exists with "LFT Hshr") as (l') "Hb"; first solve_ndisj.
    iMod (bor_sep with "LFT Hb") as "[Hb1 Hb2]"; first solve_ndisj.
    iFrame. iExists l'.
    iMod (bor_fracture (λ q, l ↦{q} #l')%I with "LFT Hb1") as "$"; first solve_ndisj.
    iApply delay_sharing_nested; try done. iApply lft_incl_refl.
  Qed.
  Next Obligation.
    intros qp κ0 ty κ κ' tid ps l. iIntros "#Hκ #H".
    iDestruct "H" as (l') "[Hfb Hvs]". iAssert (κ0⊓κ' ⊑ κ0⊓κ)%I as "#Hκ0".
    { iApply lft_intersect_mono. iApply lft_incl_refl. done. }
    iExists l'. iSplit. by iApply (frac_bor_shorten with "[]").
    iIntros "!# * % Htok". iApply (step_fupd_mask_mono F _ _ (F∖↑shrN)); try solve_ndisj.
    iMod (lft_incl_acc with "Hκ0 Htok") as (q') "[Htok Hclose]"; first solve_ndisj.
    iMod ("Hvs" with "[%] Htok") as "Hvs'"; first solve_ndisj. iModIntro. iNext.
    iMod "Hvs'" as "[#Hshr Htok]". iMod ("Hclose" with "Htok") as "$".
    by iApply (ty_shr_mono with "Hκ0").
  Qed.
  Next Obligation. done. Qed.

  Global Instance uniq_bor_wf qp κ ty `{!TyWf ty} : TyWf (uniq_bor qp κ ty) :=
    { ty_lfts := [κ]; ty_wf_E := ty.(ty_wf_E) ++ ty_outlives_E ty κ }.

  Global Instance uniq_mono E L :
    Proper (eq ==> flip (lctx_lft_incl E L) ==> eqtype E L ==> subtype E L) uniq_bor.
  Proof.
    move => qp1 qp2 -> κ1 κ2 Hκ ty1 ty2 /eqtype_unfold Hty. iIntros (?) "HL".
    iDestruct (Hty with "HL") as "#Hty". iDestruct (Hκ with "HL") as "#Hκ".
    iIntros "!# #HE". iDestruct ("Hty" with "HE") as "(_ & #Hp & #Hs)"; [done..|clear Hty].
    iSpecialize ("Hκ" with "HE"). iSplit => //. iSplit; iModIntro.
    - iIntros (?? l) "H /=". iDestruct "H" as (l') "[Hmt Hbor]". iExists _. iFrame.
      iApply (bor_shorten with "Hκ"). by iApply bor_iff.
    - iIntros (κ ???) "H". iAssert (κ2 ⊓ κ ⊑ κ1 ⊓ κ)%I as "#Hincl'".
      { iApply lft_intersect_mono. done. iApply lft_incl_refl. }
      iDestruct "H" as (l') "[Hbor #Hupd]". iExists l'. iIntros "{$Hbor}!# %%% Htok".
      iMod (lft_incl_acc with "Hincl' Htok") as (q') "[Htok Hclose]"; first solve_ndisj.
      iMod ("Hupd" with "[%] Htok") as "Hupd'"; try done. iModIntro. iNext.
      iMod "Hupd'" as "[H Htok]". iMod ("Hclose" with "Htok") as "$".
      iApply ty_shr_mono; [done..|]. by iApply "Hs".
  Qed.
  Global Instance uniq_mono_flip E L :
    Proper (eq ==> lctx_lft_incl E L ==> eqtype E L ==> flip (subtype E L)) uniq_bor.
  Proof. intros ?????????. by apply uniq_mono. Qed.
  Global Instance uniq_proper E L :
    Proper (eq ==> lctx_lft_eq E L ==> eqtype E L ==> eqtype E L) uniq_bor.
  Proof. intros ?????[]; split; by apply uniq_mono. Qed.

  Global Instance uniq_contractive qp κ : Contractive (uniq_bor qp κ).
  Proof. solve_type_proper. Qed.

  Global Instance uniq_send qp κ ty :
    Send ty → Send (uniq_bor qp κ ty).
  Proof.
    move => Hsend. apply send_ct => /=.
    iIntros (tid1 tid2 l). iDestruct 1 as (?) "[??]". iExists _. iFrame.
    iApply bor_iff; last done. iNext. iAlways.
    iApply bi.equiv_iff. by iSplit; iApply send_place_change_tid.
  Qed.

  Global Instance uniq_sync qp κ ty :
    Sync ty → Sync (uniq_bor qp κ ty).
  Proof.
    iIntros (Hsync κ' tid1 tid2 l). iDestruct 1 as (l') "[Hm #Hshr]".
    iExists l'. iFrame "Hm". iAlways. iIntros (F q) "% Htok".
    iMod ("Hshr" with "[] Htok") as "Hfin"; first done. iClear "Hshr".
    iModIntro. iNext. iMod "Hfin" as "[Hshr $]". iApply Hsync. done.
  Qed.

  Global Instance uniq_unpin qp κ ty : Unpin (uniq_bor qp κ ty).
  Proof. done. Qed.

End uniq_bor.

(* Otherwise class search for FoldTypelike diverges. *)
Hint Opaque uniq_bor uniq_bor_tyl : typeclass_instances lrust_typing.

Notation "&uniq{ κ }" := (uniq_bor NotPinned κ) (format "&uniq{ κ }") : lrust_type_scope.
Notation "&pin_uniq{ κ }" := (uniq_bor Pinned κ) (format "&pin_uniq{ κ }") : lrust_type_scope.
Notation "!uniq{ κ }" := (uniq_bor_tyl κ) (format "!uniq{ κ }") : lrust_type_scope.
