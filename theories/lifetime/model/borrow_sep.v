From lrust.lifetime Require Export primitive.
From lrust.lifetime Require Export faking reborrow.
From iris.algebra Require Import csum auth frac gmap agree.
From iris.base_logic Require Import big_op.
From iris.proofmode Require Import tactics.
Set Default Proof Using "Type".

Section borrow.
Context `{invG Σ, lftG View Σ}.
Implicit Types κ : lft.

Lemma upred_and_split (P Q1 Q2 : iProp Σ) :
  P ∧ (Q1 ∗ Q2) -∗ ∃ P1 P2, □ (P1 ∗ P2 → P) ∗ (Q1 ∧ P1) ∗ (Q2 ∧ P2).
Proof.
  uPred.unseal. split. intros ? x ?[HP(a1&a2&Hx&HQ1&HQ2)].
  exists (uPred_ownM a1), (uPred_ownM a2). uPred.unseal.
  eexists ∅, _. rewrite left_id. split; [done|]. split.
  { intros ? x' ?? Hx'v (a1'&a2'& Hx' &(?&Ha1')&(?&Ha2')).
    rewrite Hx' Ha1' Ha2' assoc [_ ⋅ a2]comm assoc [a2 ⋅ a1]comm.
    eapply dist_le in Hx; last done. rewrite -Hx -assoc.
    eapply uPred_mono, cmra_includedN_l. eapply uPred_holds_ne, HP; try done.
      by eapply cmra_validN_le. }
  exists a1, a2. split; [done|].
  split; (split; [done|]); exists ∅; by rewrite right_id.
Qed.

Lemma bor_sep E κ P Q V :
  ↑lftN ⊆ E →
  lft_ctx -∗ (&{κ} vProp_sep P Q) V ={E}=∗ (&{κ} P) V ∗ (&{κ} Q) V.
Proof.
  iIntros (HE) "#LFT Hbor". iInv mgmtN as (A I) "(>HA & >HI & Hinv)" "Hclose".
  rewrite {1}/bor. iDestruct "Hbor" as (κ') "[#Hκκ' Hbor]".
  rewrite /raw_bor /idx_bor_own. iDestruct "Hbor" as (s) "[Hbor Hslice]".
  iDestruct "Hslice" as (P') "[#HPP' Hslice]".
  iDestruct "Hbor" as (V') "[HVV' Hbor]". iDestruct "HVV'" as %HVV'.
  iDestruct (own_bor_auth with "HI Hbor") as %Hκ'.
  rewrite big_sepS_later big_sepS_elem_of_acc //
          /lfts_inv /lft_inv /lft_inv_dead /lft_alive_in.
  iDestruct "Hinv" as "[Hinv Hclose']".
  iDestruct "Hinv" as (Vκ) "[>% [[Hinv >%]|[Hinv >%]]]"; last first.
  { iDestruct "Hinv" as (Pinh Vinh) "(>% & Hdead & Hcnt & Hinh)".
    iMod (raw_bor_fake with "Hdead") as "[Hdead Hbor1]"; first solve_ndisj.
    iMod (raw_bor_fake with "Hdead") as "[Hdead Hbor2]"; first solve_ndisj.
    iMod ("Hclose" with "[-Hbor1 Hbor2]") as "_".
    { iExists A, I. iFrame. rewrite big_sepS_later. iApply "Hclose'".
      auto 10 with iFrame. }
    simpl. iSplitL "Hbor1"; eauto. }
  rewrite lft_inv_alive_unfold /lft_bor_alive.
  iDestruct "Hinv" as (Pb Pi) "(H & Hvs & Hinh)".
  iDestruct "H" as (B) "(Hbox & >Hown & HB)".
  iDestruct (own_bor_valid_2 with "Hown Hbor")
      as %[EQB%to_borUR_included _]%auth_valid_discrete_2.
  iAssert (▷ ⌜V' ⊑ Vκ⌝)%I with "[#]" as ">%".
  { iNext. iDestruct (@big_sepM_lookup with "HB") as "H"; [done|]. by simpl. }
  iMod (slice_delete_full _ _ true with "Hslice Hbox")
    as (Pb0) "(HP' & #HPb0 & Hbox)"; [solve_ndisj| |].
  { rewrite lookup_fmap EQB //. }
  iAssert (▷ (P' V' ∧ (P V ∗ Q V)))%I with "[HP']" as "HP'".
  { iNext. iSplit; [done|]. iApply "HPP'"; [done|]. by assert (V' ⊑ V) as ->. }
  rewrite upred_and_split. iDestruct "HP'" as (P0 Q0) "(#? & HP & HQ)".
  simple refine (let P' : vProp _ _ := (λ V'', P (V ⊔ V'') ∧ (P0 ∨ ⌜V ⊑ V''⌝))%I ↾ _ in _);
    try apply _. solve_proper.
  simple refine (let Q' : vProp _ _ := (λ V'', Q (V ⊔ V'') ∧ (Q0 ∨ ⌜V ⊑ V''⌝))%I ↾ _ in _);
    try apply _. solve_proper.
  iMod (slice_insert_full _ _ _ _ _ P' V' with "[HP] Hbox")
    as (γP) "(HγP & #? & Hbox)". solve_ndisj.
  { rewrite /P' /= semilattice_le_join_l //. iSplit; [by iDestruct "HP" as "[$ _]"|].
    iLeft. by iDestruct "HP" as "[_ $]". }
  iDestruct "HγP" as %HγP.
  iMod (slice_insert_full _ _ _ _ _ Q' V' with "[HQ] Hbox")
    as (γQ) "(HγQ & #? & Hbox)". solve_ndisj.
  { rewrite /Q' /= semilattice_le_join_l //. iSplit; [by iDestruct "HQ" as "[$ _]"|].
    iLeft. by iDestruct "HQ" as "[_ $]". }
  iDestruct "HγQ" as %HγQ.
  iMod (own_bor_update_2 with "Hown Hbor") as "Hbor".
  { etrans; last etrans.
    - apply auth_update_dealloc. by apply delete_singleton_local_update, _.
    - apply auth_update_alloc,
         (alloc_singleton_local_update _ γP (1%Qp, to_agree (Bor_in V'))); last done.
      rewrite /to_borUR -fmap_delete lookup_fmap fmap_None
              -fmap_None -lookup_fmap fmap_delete //.
    - apply cmra_update_op; last done.
      apply auth_update_alloc,
        (alloc_singleton_local_update _ γQ (1%Qp, to_agree (Bor_in V'))); last done.
      revert HγQ. change (Some V') with (bor_filled (Bor_in V')).
      by rewrite -!fmap_delete -!fmap_insert !lookup_fmap !fmap_None. }
  rewrite !own_bor_op. iDestruct "Hbor" as "[[H● H◯Q] H◯P]".
  iAssert ((&{κ}P)V)%I with "[H◯P]" as "$".
  { rewrite /bor /raw_bor /idx_bor_own /=. iExists κ'. iFrame "Hκκ'". iExists γP.
    iSplitL; [by auto with iFrame|]. iExists _. iFrame "#". iNext. iAlways.
    iIntros (??). rewrite /P' /= semilattice_le_join_r //.
    iSplit; [by iIntros "[$ _]"|auto]. }
  iAssert ((&{κ}Q)V)%I with "[H◯Q]" as "$".
  { rewrite /bor /raw_bor /idx_bor_own /=. iExists κ'. iFrame "Hκκ'". iExists γQ.
    iSplitL; [by auto with iFrame|]. iExists _. iFrame "#". iNext. iAlways.
    iIntros (??). rewrite /Q' /= semilattice_le_join_r //.
    iSplit; [by iIntros "[$ _]"|auto]. }
  iApply "Hclose". iExists A, I. iFrame. rewrite big_sepS_later.
  iApply "Hclose'". iExists Vκ. iSplit; [done|]. iLeft. iFrame "%".
  rewrite lft_inv_alive_unfold /lft_bor_alive. iExists _, Pi. iSplitR "Hvs Hinh".
  - iExists (<[γQ := Bor_in V']>(<[γP := Bor_in V']>(delete s B))).
    rewrite /to_borUR !fmap_insert !fmap_delete !big_sepM_insert /=.
    + iFrame. rewrite (big_sepM_delete _ _ _ _ EQB) /=. iDestruct "HB" as "[>% $]". auto.
    + by rewrite -fmap_None -lookup_fmap fmap_delete.
    + by rewrite -(fmap_None bor_filled) -lookup_fmap fmap_insert fmap_delete.
  - iFrame "Hinh". iNext. iApply (lft_vs_cons with "[] Hvs").
    iIntros (V'' ?) "$ (HQ & HP & ?) _". iModIntro. iNext. iRewrite "HPb0".
    iFrame. rewrite /P' /Q' /= !uPred.and_or_l.
    iDestruct "HP" as "[HP|[HP %]]"; iDestruct "HQ" as "[HQ|[HQ %]]".
    + iDestruct "HP" as "[_ HP]". iDestruct "HQ" as "[_ HQ]".
      assert (V' ⊑ V'') as <- by by etrans. iApply "HP'". iFrame.
    + iDestruct "HP" as "[HP _]". iApply ("HPP'" $! V'' with "[//]").
      rewrite semilattice_le_join_r //. iFrame.
    + iDestruct "HQ" as "[HQ _]". iApply ("HPP'" $! V'' with "[//]").
      rewrite semilattice_le_join_r //. iFrame.
    + iApply ("HPP'" $! V'' with "[//]"). rewrite semilattice_le_join_r //. iFrame.
Qed.

Lemma bor_combine E κ P Q V :
  ↑lftN ⊆ E →
  lft_ctx -∗ (&{κ} P) V -∗ (&{κ} Q) V ={E}=∗ (&{κ} (vProp_sep P Q)) V.
Proof.
  iIntros (?) "#LFT HP HQ". rewrite {1 2}/bor.
  iDestruct "HP" as (κ1) "[#Hκ1 Hbor1]". iDestruct "HQ" as (κ2) "[#Hκ2 Hbor2]".
  iMod (raw_bor_shorten _ _ (κ1 ⊓ κ2) with "LFT Hbor1") as "Hbor1".
    done. by apply gmultiset_union_subseteq_l.
  iMod (raw_bor_shorten _ _ (κ1 ⊓ κ2) with "LFT Hbor2") as "Hbor2".
    done. by apply gmultiset_union_subseteq_r.
  iInv mgmtN as (A I) "(>HA & >HI & Hinv)" "Hclose". unfold raw_bor, idx_bor_own.
  iDestruct "Hbor1" as (j1) "[Hbor1 Hslice1]". iDestruct "Hbor2" as (j2) "[Hbor2 Hslice2]".
  iDestruct "Hbor1" as (V1) "[% Hbor1]". iDestruct "Hbor2" as (V2) "[% Hbor2]".
  iDestruct "Hslice1" as (P') "[#HPP' Hslice1]".
  iDestruct "Hslice2" as (Q') "[#HQQ' Hslice2]".
  iDestruct (own_bor_auth with "HI Hbor1") as %Hκ'.
  rewrite big_sepS_later big_sepS_elem_of_acc  //
          /lfts_inv /lft_inv /lft_inv_dead /lft_alive_in.
  iDestruct "Hinv" as "[Hinv Hclose']".
  iDestruct "Hinv" as (Vκ) "[>% [[Hinv >%]|[Hinv >%]]]"; last first.
  { iDestruct "Hinv" as (Pinh Vinh) "(>% & Hdead & Hcnt & Hinh)".
    iMod (raw_bor_fake with "Hdead") as "[Hdead Hbor]"; first solve_ndisj.
    iMod ("Hclose" with "[-Hbor]") as "_".
    { iExists A, I. iFrame. rewrite big_sepS_later. iApply "Hclose'".
      auto 10 with iFrame. }
    unfold bor. iExists _. iFrame. iApply (lft_incl_glb with "Hκ1 Hκ2"). }
  rewrite lft_inv_alive_unfold /lft_bor_alive.
  iDestruct "Hinv" as (Pb Pi) "(H & Hvs & Hinh)".
  iDestruct "H" as (B) "(Hbox & >Hown & HB)".
  iDestruct (own_bor_valid_2 with "Hown Hbor1")
      as %[EQB1%to_borUR_included _]%auth_valid_discrete_2.
  iDestruct (own_bor_valid_2 with "Hown Hbor2")
      as %[EQB2%to_borUR_included _]%auth_valid_discrete_2.
  iAssert ⌜j1 ≠ j2⌝%I with "[#]" as %Hj1j2.
  { iIntros (->).
    iDestruct (own_bor_valid_2 with "Hbor1 Hbor2") as %Hj1j2%auth_valid_discrete.
    exfalso. revert Hj1j2. rewrite /= op_singleton singleton_valid.
    by intros [[]]. }
  iMod (slice_combine _ _ true with "Hslice1 Hslice2 Hbox")
    as (γ) "(% & Hslice & Hbox)"; first solve_ndisj.
  { done. }
  { by rewrite lookup_fmap EQB1. }
  { by rewrite lookup_fmap EQB2. }
  iCombine "Hown" "Hbor1" as "Hbor1". iCombine "Hbor1" "Hbor2" as "Hbor".
  rewrite -!own_bor_op. iMod (own_bor_update with "Hbor") as "Hbor".
  { etrans; last etrans.
    - apply cmra_update_op; last done.
      apply auth_update_dealloc. by apply delete_singleton_local_update, _.
    - apply auth_update_dealloc. by apply delete_singleton_local_update, _.
    - apply auth_update_alloc,
         (alloc_singleton_local_update _ γ (1%Qp, to_agree (Bor_in (V1 ⊔ V2)))); last done.
      rewrite /to_borUR -!fmap_delete lookup_fmap fmap_None
              -fmap_None -lookup_fmap !fmap_delete //. }
  rewrite own_bor_op. iDestruct "Hbor" as "[H● H◯]".
  iAssert ((&{κ}vProp_sep P Q) V)%I with "[H◯ Hslice]" as "$".
  { rewrite /bor /raw_bor /idx_bor_own. iExists (κ1 ⊓ κ2).
    iSplit; first by iApply (lft_incl_glb with "Hκ1 Hκ2").
    iExists γ. iSplit.
    - iExists _. auto using semilattice_join_lub with iFrame.
    - iExists _. iFrame. iNext. iIntros "!# **".
      by iSplit; iIntros "[HP HQ]"; iSplitL "HP"; (iApply "HPP'" || iApply "HQQ'"). }
  iApply "Hclose". iExists A, I. iFrame. rewrite big_sepS_later.
  iApply "Hclose'". iExists _. iSplit; [done|]. iLeft. iSplit; [|done].
  rewrite lft_inv_alive_unfold /lft_bor_alive. iExists Pb, Pi. iFrame. iExists _.
  rewrite -!fmap_delete -!fmap_insert. iFrame "H●".
  rewrite !fmap_insert !fmap_delete /=. iFrame "Hbox".
  rewrite !big_sepM_insert /=; last first.
  { by rewrite -fmap_None -lookup_fmap !fmap_delete. }
  rewrite (big_sepM_delete _ _ _ _ EQB1)
          (big_sepM_delete _ (delete j1 _) j2 (Bor_in V2)) /=; first last.
  { rewrite lookup_delete_ne //. }
  iDestruct "HB" as "(>% & >% & $)". iPureIntro. by apply semilattice_join_lub.
Qed.
End borrow.