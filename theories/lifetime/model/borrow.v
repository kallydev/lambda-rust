From lrust.lifetime Require Export primitive.
From lrust.lifetime Require Export faking.
From iris.algebra Require Import csum auth frac gmap agree gset.
From iris.base_logic Require Import big_op.
From iris.proofmode Require Import tactics.
Set Default Proof Using "Type".

Section borrow.
Context `{invG Σ, lftG View Σ}.
Implicit Types κ : lft.

Lemma raw_bor_create E κ (P : vProp _ _) V :
  ↑lftN ⊆ E →
  lft_ctx -∗ ▷ P V ={E}=∗ raw_bor κ P V ∗
     (∀ V', ⌜V ⊑ V'⌝ -∗ [†κ] V' ={E}=∗ ▷ P V').
Proof.
  iIntros (HE) "#LFT HP". iInv mgmtN as (A I) "(>HA & >HI & Hinv)" "Hclose".
  iMod (ilft_create _ _ κ with "HA HI Hinv") as (A' I') "(Hκ & HA & HI & Hinv)".
  iDestruct "Hκ" as %Hκ. iDestruct (@big_sepS_later with "Hinv") as "Hinv".
  iDestruct (big_sepS_elem_of_acc _ _ κ with "Hinv") as "[Hinv Hclose']"; [done|].
  rewrite /lft_inv.
  iDestruct "Hinv" as (Vκ) "[>% [[Hinv >%]|[Hinv >%]]]"; last first.
  { iApply fupd_frame_r. iSplitR "HP"; [|iIntros (? ->); auto].
    rewrite {1}/lft_inv_dead. iDestruct "Hinv" as (Pinh Vinh) "(>% & Hdead & Hcnt & Hinh)".
    iMod (raw_bor_fake with "Hdead") as "[Hdead Hbor]"; first solve_ndisj.
    iFrame. iApply "Hclose". iExists _, _. iFrame. rewrite big_sepS_later /lft_inv.
    iApply "Hclose'". iNext. iExists _. iSplit; [done|]. iRight.
    rewrite /lft_inv_dead. iFrame. eauto. }
  rewrite {1}lft_inv_alive_unfold;
    iDestruct "Hinv" as (Pb Pi) "(Halive & Hvs & Hinh)".
  rewrite /lft_bor_alive; iDestruct "Halive" as (B) "(HboxB & >HownB & HB)".
  set (P' := vProp_restrict P V).
  iMod (lft_inh_extend _ _ P' with "Hinh")
    as "(Hinh & HIlookup & Hinh_close)"; first solve_ndisj.
  iMod (slice_insert_full _ _ true _ _ P' ∅ with "[HP] HboxB")
    as (γB) "(HBlookup & HsliceB & HboxB)"; first by solve_ndisj.
  { by rewrite /P' /= right_id. }
  rewrite lookup_fmap. iDestruct "HBlookup" as %HBlookup.
  rewrite -(fmap_insert bor_filled _ _ (Bor_in ∅)).
  iMod (own_bor_update with "HownB") as "[HB● HB◯]".
  { eapply auth_update_alloc,
      (alloc_singleton_local_update _ γB (Excl (Bor_in ∅))); last done.
    rewrite lookup_fmap. case:(B !! γB) HBlookup; done. }
  rewrite -fmap_insert.
  iSpecialize ("Hclose'" with "[Hvs Hinh HboxB HB● HB]").
  { iNext. iExists _. iFrame "%". iLeft. rewrite lft_inv_alive_unfold /lft_inv.
    iExists (vProp_sep P' Pb)%I, (vProp_sep P' Pi)%I.
    iFrame "Hinh". iSplitL "HboxB HB● HB"; last by iApply lft_vs_frame.
    rewrite /lft_bor_alive. iExists _. iFrame "HboxB HB●".
    iApply @big_sepM_insert; first by destruct (B !! γB).
    simpl. iFrame. iPureIntro. apply semilattice_bottom. }
  iMod ("Hclose" with "[HA HI Hclose']") as "_".
  { iExists _, _.  iFrame. by rewrite big_sepS_later /lft_inv. }
  iSplitL "HB◯ HsliceB".
  + rewrite /bor /raw_bor /idx_bor_own. iModIntro. iExists γB. iSplitL "HB◯".
    * iExists ∅. iFrame. iPureIntro. apply semilattice_bottom.
    * iExists P'. iFrame. iIntros "!>!# **".
      by rewrite /P' /= semilattice_le_join_r // -uPred.iff_refl.
  + clear -HE. iIntros "!> * % H†".
    iInv mgmtN as (A I) "(>HA & >HI & Hinv)" "Hclose".
    iDestruct ("HIlookup" with "HI") as %Hκ.
    iDestruct (big_sepS_elem_of_acc _ _ κ with "Hinv") as "[Hinv Hclose']"; [done|].
    rewrite /lft_dead; iDestruct "H†" as (Λ V'') "[[%%] #H†]".
    iDestruct (own_alft_auth_agree A Λ (false, V'') with "HA H†") as %EQAΛ.
    rewrite {1}/lft_inv; iDestruct "Hinv" as (Vκ) "[>HVκ [[_ >%]|[Hinv >%]]]".
    { unfold lft_alive_in in *. apply (f_equal (fmap fst)) in EQAΛ. naive_solver. }
    iDestruct "HVκ" as %HVκ.
    rewrite /lft_inv_dead; iDestruct "Hinv" as (Pinh Vinh) "(>% & Hdead & >Hcnt & Hinh)".
    iMod ("Hinh_close" $! Vinh Pinh with "Hinh") as (Pinh') "(? & HP & ?)".
    iMod ("Hclose" with "[-HP]") as "_".
    * iExists A, I. iFrame. iNext. iApply "Hclose'". rewrite /lft_inv. iExists _.
      iFrame "%". iRight. iFrame "%". rewrite /lft_inv_dead. iExists Pinh', Vinh.
      by iFrame.
    * rewrite /P' /=. assert (V ⊔ Vinh ⊑ V') as ->; last done.
      apply semilattice_join_lub; [done|]. transitivity V''; last done.
      transitivity Vκ; first done. specialize (HVκ Λ). rewrite EQAΛ /= in HVκ. auto.
Qed.

Lemma bor_create E κ (P : vProp _ _) V :
  ↑lftN ⊆ E →
  lft_ctx -∗ ▷ P V ={E}=∗ (&{κ}P) V ∗ (∀ V', ⌜V ⊑ V'⌝ -∗ [†κ] V' ={E}=∗ ▷ P V').
Proof.
  iIntros (?) "#LFT HP". iMod (raw_bor_create with "LFT HP") as "[HP $]"; [done|].
  rewrite /bor. iExists _. iFrame. iApply lft_incl_refl.
Qed.

(* Lemma bor_change_view E κ (P : vProp _ _) V : *)
(*   ↑lftN ⊆ E → *)
(*   lft_ctx -∗ (&{κ}P)V ={E}=∗ ∃ V', ⌜V' ⊑ V⌝ ∗ (&{κ}P)V *)

End borrow.
