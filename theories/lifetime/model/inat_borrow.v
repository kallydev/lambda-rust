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

Definition inatN : namespace := lftN .@ "inat".

Program Definition inat_bor `{invG Σ, lftG View Σ} κ (P : vProp _ _) : vProp _ _ :=
  λ V,
    (∃ (P' : vProp _ _) i, (κ ⊑ (i.1)) V
                 ∗ ▷ □ (∀ V', ⌜V ⊑ V'⌝ -∗ P' V' ↔ P V') ∗ slice borN (i.2) P'
                 ∗ inv inatN (∃ V', idx_bor_own i V'))%I.
Next Obligation. solve_proper. Qed.
Notation "&inat{ κ }" := (inat_bor κ) (format "&inat{ κ }") : uPred_scope.
Instance inat_bor_params : Params (@inat_bor) 5.

Section inat.
Context `{invG Σ, lftG View Σ}.

Global Instance inat_bor_ne κ n : Proper (dist n ==> dist n) (inat_bor κ).
Proof. solve_proper. Qed.
Global Instance inat_bor_contractive κ : Contractive (inat_bor κ).
Proof. solve_contractive. Qed.
Global Instance inat_bor_proper : Proper ((≡) ==> (≡)) (inat_bor κ).
Proof. solve_proper. Qed.
Global Instance inat_bor_persistent V : PersistentP (&inat{κ}P V) := _.

Lemma inat_bor_iff κ (P P' : vProp _ _) V :
  ▷ □ (∀ V', ⌜V ⊑ V'⌝ -∗ P V' ↔ P' V') -∗ &inat{κ}P V -∗ &inat{κ}P' V.
Proof.
  iIntros "#HPP' H". iDestruct "H" as (P0 i) "#(? & HPP0 & ? & ?)".
  iExists P0, i. iFrame "#%". iNext. iIntros "!# **". iSplit; iIntros.
  - iApply ("HPP'" with "[//]"). by iApply "HPP0".
  - iApply ("HPP0" with "[//]"). by iApply "HPP'".
Qed.

Lemma inat_bor_share E κ P V : &{κ}P V ={E}=∗ &inat{κ}P V.
Proof.
  rewrite bor_unfold_idx /idx_bor. iDestruct 1 as (i) "[[? H] Hown]".
  iDestruct "H" as (P') "[HPP' Hs]". iExists P', i. iFrame "∗%".
  iApply (inv_alloc with "[Hown]"). by iExists _.
Qed.

Lemma inat_bor_acc_notok E κ P V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &inat{κ}P V ={E,E∖↑lftN}=∗
      (∃ P' Vb, ▷(P' ∧ P Vb) ∗ (▷P' ={E∖↑lftN,E}=∗ True)) ∨
      (obj [†κ] ∗ |={E∖↑lftN,E}=> True).
Proof.
  iIntros (?) "#LFT Hb".
  iDestruct "Hb" as (P' [κ' s]) "#(? & HPP' & Hs & ?)".
  iInv inatN as (V') ">Hown" "Hclose".
  iMod (internal_idx_bor_atomic_acc with "LFT Hs Hown") as "[H|[H† Hclose']]".
    solve_ndisj. solve_ndisj.
  - iLeft. iDestruct "H" as (V'') "(% & HP & Hclose')".
    iMod fupd_intro_mask' as "Hclose''"; last iModIntro.
      by auto with ndisj solve_ndisj. (* FIXME : solve_ndisj does not work here. *)
    iExists (P' V''), (V ⊔ V''). iSplitL "HP".
    { iSplit; [done|]. iApply "HPP'".
        by rewrite -semilattice_join_le_l. by rewrite -semilattice_join_le_r. }
    iIntros "HP". iMod "Hclose''" as "_".
    iMod ("Hclose'" with "HP") as "Hown". iApply "Hclose". auto.
  - iRight. iMod "Hclose'" as "Hown". iMod ("Hclose" with "[Hown]") as "_". auto.
    iMod (lft_incl_dead with "[//] H†") as "$". done. iApply fupd_intro_mask'.
    solve_ndisj.
Qed.

Lemma inat_bor_acc E q κ P Vtok :
  ↑lftN ⊆ E →
  lft_ctx -∗ &inat{κ}P Vtok -∗ q.[κ] Vtok ={E,E∖↑lftN}=∗ ∃ Vb, ▷ P Vb ∗
      (∀ Vtok', ⌜Vtok ⊑ Vtok'⌝ -∗ ▷ P (Vtok' ⊔ Vb) ={E∖↑lftN,E}=∗ q.[κ] Vtok').
Proof.
  iIntros (?) "#LFT Hb Htok".
  iDestruct "Hb" as (P' [κ' s]) "#(? & HPP' & Hs & ?)".
  iMod (lft_incl_acc with "[//] Htok") as (q') "[Htok Hclose]". done.
  iInv inatN as (V) ">Hown" "Hclose'".
  iMod (internal_idx_bor_acc with "LFT Hs Hown Htok") as (V') "(% & HP & Hclose'')".
    solve_ndisj. solve_ndisj.
  iMod fupd_intro_mask' as "Hclose'''"; last iModIntro. solve_ndisj.
  iExists (Vtok ⊔ V'). iSplitL "HP".
  { iApply "HPP'".
      by rewrite -semilattice_join_le_l. by rewrite -semilattice_join_le_r. }
  iIntros (Vtok' HVtok') "HP".
  rewrite (assoc_L join) (semilattice_le_join_l Vtok' Vtok) //.
  iMod "Hclose'''" as "_".
  iMod ("Hclose''" with "[//] [HP]") as "[Hown Htok]".
  { iApply ("HPP'" with "[] HP"). by rewrite -semilattice_join_le_l. }
  iMod ("Hclose'" with "[Hown]") as "_"; [by auto|].
  by iApply "Hclose".
Qed.

Lemma inat_bor_shorten κ κ' P V : (κ ⊑ κ') V -∗ &inat{κ'}P V -∗ &inat{κ}P V.
Proof.
  iIntros "#H⊑ H". iDestruct "H" as (P' i) "(? & ?)".
  iExists P', i. iFrame "%∗". by iApply lft_incl_trans.
Qed.
End inat.
