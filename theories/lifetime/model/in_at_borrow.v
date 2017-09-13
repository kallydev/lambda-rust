From iris.algebra Require Import auth.
From lrust.lifetime Require Import borrow accessors.
From iris.proofmode Require Import tactics.
Set Default Proof Using "Type".

(** Internal atomic persistent borrows. *)
(* They are like atomic persistent borrows, but use lftN as their
   namespace. They are essential to define fractured borrows.
   Contrary to the non-view lifetime logic, it seems like the view
   lifetime logic cannot define them outside of the logic by using
   fractionnal borrow tokens. The reason is that a fraction of the
   borrow token would not have a synchronizing (e.g., with tokens)
   accessor, which is needed to give the full ownership of the payload
   of the borrow. TODO: is there any way of taking this out of the
   internal lifetime logic?  *)

Definition in_atN : namespace := lftN .@ "in_at".

Program Definition in_at_bor `{invG Σ, lftG View Σ} κ (P : vProp _ _) : vProp _ _ :=
  λ V,
    (∃ (P' : vProp _ _) i, (κ ⊑ (i.1)) V
                 ∗ ▷ □ (∀ V', ⌜V ⊑ V'⌝ -∗ P' V' ↔ P V') ∗ slice borN (i.2) P'
                 ∗ inv in_atN (∃ V', idx_bor_own i V'))%I.
Next Obligation. solve_proper. Qed.
Notation "&in_at{ κ }" := (in_at_bor κ) (format "&in_at{ κ }") : uPred_scope.
Instance in_at_bor_params : Params (@in_at_bor) 5.

Section in_at.
Context `{invG Σ, lftG View Σ}.

Global Instance in_at_bor_ne κ n : Proper (dist n ==> dist n) (in_at_bor κ).
Proof. solve_proper. Qed.
Global Instance in_at_bor_contractive κ : Contractive (in_at_bor κ).
Proof. solve_contractive. Qed.
Global Instance in_at_bor_proper : Proper ((≡) ==> (≡)) (in_at_bor κ).
Proof. solve_proper. Qed.
Global Instance in_at_bor_persistent V : PersistentP (&in_at{κ}P V) := _.

Lemma in_at_bor_iff κ (P P' : vProp _ _) V :
  ▷ □ (∀ V', ⌜V ⊑ V'⌝ -∗ P V' ↔ P' V') -∗ &in_at{κ}P V -∗ &in_at{κ}P' V.
Proof.
  iIntros "#HPP' H". iDestruct "H" as (P0 i) "#(? & HPP0 & ? & ?)".
  iExists P0, i. iFrame "#%". iNext. iIntros "!# **". iSplit; iIntros.
  - iApply ("HPP'" with "[//]"). by iApply "HPP0".
  - iApply ("HPP0" with "[//]"). by iApply "HPP'".
Qed.

Lemma in_at_bor_share E κ P V : &{κ}P V ={E}=∗ &in_at{κ}P V.
Proof.
  rewrite bor_unfold_idx /idx_bor. iDestruct 1 as (i) "[[? H] Hown]".
  iDestruct "H" as (P') "[HPP' Hs]". iExists P', i. iFrame "∗%".
  iApply (inv_alloc with "[Hown]"). by iExists _.
Qed.

Lemma in_at_bor_acc E q κ P V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &in_at{κ}P V -∗ q.[κ] V ={E,E∖↑lftN}=∗ ∃ Vb, ⌜V ⊑ Vb⌝ ∗
    ▷ P Vb ∗ (∀ V', ⌜V ⊑ V'⌝ -∗ ▷ P (V' ⊔ Vb) ={E∖↑lftN,E}=∗ q.[κ] V').
Proof.
  iIntros (?) "#LFT Hb Htok".
  iDestruct "Hb" as (P' [κ' s]) "#(? & HPP' & Hs & ?)".
  iMod (lft_incl_acc with "[//] Htok") as (q') "[Htok Hclose]". done.
  iInv in_atN as (V0) ">Hown" "Hclose'".
  iMod (idx_bor_acc_internal with "LFT Hs Hown Htok") as (V0') "(% & HP & Hclose'')".
    solve_ndisj. solve_ndisj.
  iMod fupd_intro_mask' as "Hclose'''"; last iModIntro. solve_ndisj.
  iExists (V ⊔ V0'). iSplit. by auto using semilattice_join_le_l. iSplitL "HP".
  { iApply "HPP'".
      by rewrite -semilattice_join_le_l. by rewrite -semilattice_join_le_r. }
  iIntros (V' HV') "HP".
  rewrite (assoc_L join) (semilattice_le_join_l V' V) //.
  iMod "Hclose'''" as "_".
  iMod ("Hclose''" with "[//] [HP]") as "[Hown Htok]".
  { iApply ("HPP'" with "[] HP"). by rewrite -semilattice_join_le_l. }
  iMod ("Hclose'" with "[Hown]") as "_"; [by auto|].
  by iApply "Hclose".
Qed.

Lemma in_at_bor_shorten κ κ' P V : (κ ⊑ κ') V -∗ &in_at{κ'}P V -∗ &in_at{κ}P V.
Proof.
  iIntros "#H⊑ H". iDestruct "H" as (P' i) "(? & ?)".
  iExists P', i. iFrame "%∗". by iApply lft_incl_trans.
Qed.
End in_at.
