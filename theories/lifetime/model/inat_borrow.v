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

Program Definition inat_bor `{invG Σ, lftG View Σ} κ (P : iProp Σ) : vProp View Σ :=
  λ V,
    (∃ V' (P' : vProp _ _) i, ⌜V' ⊑ V⌝ ∗ (κ ⊑ (i.1)) V
                 ∗ ▷ □ (P' V' ↔ P) ∗ slice borN (i.2) P'
                 ∗ inv inatN (idx_bor_own i V'))%I.
Next Obligation. solve_proper. Qed.
Notation "&inat{ κ }" := (inat_bor κ) (format "&inat{ κ }") : uPred_scope.
Instance inat_bor_params : Params (@inat_bor) 5.

Section reborrow.
Context `{invG Σ, lftG View Σ}.

Global Instance inat_bor_ne κ n : Proper (dist n ==> dist n) (inat_bor κ).
Proof. solve_proper. Qed.
Global Instance inat_bor_contractive κ : Contractive (inat_bor κ).
Proof. solve_contractive. Qed.
Global Instance inat_bor_proper : Proper ((≡) ==> (≡)) (inat_bor κ).
Proof. solve_proper. Qed.

Lemma inat_bor_iff κ P P' V : ▷ □ (P ↔ P') -∗ &inat{κ}P V -∗ &inat{κ}P' V.
Proof.
  iIntros "#HPP' H". iDestruct "H" as (V' P0 i) "#(% & ? & HPP0 & ? & ?)".
  iExists V', P0, i. iFrame "#%". iNext. iIntros "!# **". iSplit; iIntros.
  - iApply "HPP'". by iApply "HPP0".
  - iApply "HPP0"=>//. by iApply "HPP'".
Qed.

Global Instance inat_bor_persistent V : PersistentP (&inat{κ}P V) := _.

Lemma inat_bor_share E κ P V :
  &{κ}(vProp_const P) V ={E}=∗ &inat{κ}P V.
Proof.
  rewrite bor_unfold_idx /idx_bor. iDestruct 1 as (i) "[[? H] Hown]".
  iDestruct "H" as (P') "[#HPP' Hs]". iExists V,  P', i. iFrame "∗%".
  iMod (inv_alloc with "Hown") as "$". iModIntro. iSplit. done.
  iNext. iAlways. by iSplit; iIntros; iApply "HPP'".
Qed.

Lemma inat_bor_acc_notok E κ P V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &inat{κ}P V ={E,E∖↑lftN}=∗
      (∃ P', ▷(P' ∧ P) ∗ (▷P' ={E∖↑lftN,E}=∗ True)) ∨
      (obj [†κ] ∗ |={E∖↑lftN,E}=> True).
Proof.
  iIntros (?) "#LFT Hb".
  iDestruct "Hb" as (V' P' [κ' s]) "#(% & ? & HPP' & Hs & ?)".
  iInv inatN as ">Hown" "Hclose".
  iMod (internal_idx_bor_atomic_acc with "LFT Hs Hown") as "[H|[H† Hclose']]".
    solve_ndisj. solve_ndisj.
  - iLeft. iDestruct "H" as (V'') "(% & HP & Hclose')".
    iMod fupd_intro_mask' as "Hclose''"; last iModIntro.
      by auto with ndisj solve_ndisj. (* FIXME : solve_ndisj does not work here. *)
    iExists (P' V''). iSplitL "HP".
    { iSplit; [done|]. iApply "HPP'". by assert (V'' ⊑ V') as ->. }
    iIntros "HP". iMod "Hclose''" as "_".
    iMod ("Hclose'" with "HP") as "Hown". by iApply "Hclose".
  - iRight. iMod "Hclose'" as "Hown". iMod ("Hclose" with "Hown") as "_".
    iMod (lft_incl_dead with "[//] H†") as "$". done. iApply fupd_intro_mask'.
    solve_ndisj.
Qed.

Lemma inat_bor_acc_tok E q κ P V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &inat{κ}P V -∗ q.[κ] V ={E,E∖↑lftN}=∗ ▷P ∗ (▷P ={E∖↑lftN,E}=∗ q.[κ] V).
Proof.
  iIntros (?) "#LFT Hb Htok".
  iDestruct "Hb" as (V' P' [κ' s]) "#(% & ? & HPP' & Hs & ?)".
  iMod (lft_incl_acc with "[//] Htok") as (q') "[Htok Hclose]". done.
  rewrite -(Qp_div_2 q'). iDestruct (lft_tok_split_emp with "Htok") as "[Htok0 Htok]".
  rewrite semilattice_bottom.
  iInv inatN as ">Hown" "Hclose'".
  iMod (internal_idx_bor_acc with "LFT Hs Hown Htok") as (V'') "(% & HP & Hclose'')".
    solve_ndisj. solve_ndisj.
  iMod fupd_intro_mask' as "Hclose'''"; last iModIntro. solve_ndisj.
  iSplitL "HP".
  { iApply "HPP'". by assert (V'' ⊑ V') as ->. }
  iIntros "HP". iMod "Hclose'''" as "_".
  iMod ("Hclose''" $! V' with "[//] [HP]") as "[Hown Htok]".
  { rewrite semilattice_le_join_l //. by iApply "HPP'". }
  rewrite semilattice_le_join_l //.
  iMod ("Hclose'" with "Hown") as "_". iApply "Hclose"; [done|].
  iFrame. iClear "#". by assert (V' ⊑ V) as <-.
Qed.

Lemma inat_bor_shorten κ κ' P V : (κ ⊑ κ') V -∗ &inat{κ'}P V -∗ &inat{κ}P V.
Proof.
  iIntros "#H⊑ H". iDestruct "H" as (V' P' i) "(? & ? & ?)".
  iExists V', P', i. iFrame "%∗". by iApply lft_incl_trans.
Qed.
End reborrow.