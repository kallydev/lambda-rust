From lrust.lifetime Require Export lifetime.
From gpfsl.logic Require Export na_invariants.
From iris.proofmode Require Import proofmode.
From iris.prelude Require Import options.

Definition na_bor {View} `{!invGS Σ, !lftG Σ View userE, na_invG View bot Σ}
           (κ : lft) (tid : na_inv_pool_name) (N : namespace) (P : monPred _ _) :=
  (∃ i, &{κ,i}P ∗ na_inv tid N (idx_bor_own i))%I.

Notation "&na{ κ , tid , N }" := (na_bor κ tid N)
    (format "&na{ κ , tid , N }") : bi_scope.

Section na_bor.
  Context {View} `{!invGS Σ, !lftG Σ View userE, na_invG View bot Σ}
          (tid : na_inv_pool_name) (N : namespace).

  Global Instance na_bor_ne κ n : Proper (dist n ==> dist n) (na_bor κ tid N).
  Proof. unfold na_bor. solve_proper. Qed.
  Global Instance na_bor_contractive κ : Contractive (na_bor κ tid N).
  Proof. unfold na_bor. solve_contractive. Qed.
  Global Instance na_bor_proper κ : Proper ((⊣⊢) ==> (⊣⊢)) (na_bor κ tid N).
  Proof. unfold na_bor. solve_proper. Qed.

  Lemma na_bor_iff κ P P' :
    ▷ □ (P ↔ P') -∗ &na{κ, tid, N} P -∗ &na{κ, tid, N} P'.
  Proof.
    iIntros "HPP' H". iDestruct "H" as (i) "[HP ?]". iExists i. iFrame.
    iApply (idx_bor_iff with "HPP' HP").
  Qed.

  Global Instance na_bor_persistent κ P: Persistent (&na{κ,tid,N} P) := _.

  Lemma bor_na κ E P : ↑lftN ⊆ E → &{κ}P ={E}=∗ &na{κ,tid,N}P.
  Proof.
    iIntros (?) "HP". rewrite bor_unfold_idx. iDestruct "HP" as (i) "[#? Hown]".
    iExists i. iFrame "#". iApply (na_inv_alloc tid E N with "[Hown]"). auto.
  Qed.

  Lemma na_bor_acc q κ E F P :
    ↑lftN ⊆ E → ↑N ⊆ E → ↑N ⊆ F →
    ⎡lft_ctx⎤ -∗ &na{κ,tid,N}P -∗ q.[κ] -∗ na_own tid F ={E}=∗
              ▷P ∗ na_own tid (F ∖ ↑N) ∗
              (▷P -∗ na_own tid (F ∖ ↑N) ={E}=∗ q.[κ] ∗ na_own tid F).
  Proof.
    iIntros (???) "#LFT#HP Hκ Hnaown".
    iDestruct "HP" as (i) "(#Hpers&#Hinv)".
    iMod (na_inv_acc with "Hinv Hnaown") as "(>Hown&Hnaown&Hclose)"; try done.
    iMod (idx_bor_acc_sync with "LFT Hpers Hown Hκ") as "[HP Hclose']"; [done|].
    iIntros "{$HP $Hnaown} !> HP Hnaown".
    iMod ("Hclose'" with "HP") as "[Hown $]". iApply "Hclose". by iFrame.
  Qed.

  Lemma na_bor_shorten κ κ' P : κ ⊑ κ' -∗ &na{κ',tid,N}P -∗ &na{κ,tid,N}P.
  Proof.
    iIntros "Hκκ' H". iDestruct "H" as (i) "[H ?]". iExists i. iFrame.
    iApply (idx_bor_shorten with "Hκκ' H").
  Qed.

  Lemma na_bor_fake E κ P : ↑lftN ⊆ E → ⎡lft_ctx⎤ -∗ <subj> [†κ] ={E}=∗ &na{κ,tid,N}P.
  Proof.
    iIntros (?) "#LFT#H†". iApply (bor_na with "[>]"); first done.
    by iApply (bor_fake with "LFT H†").
  Qed.
End na_bor.

Global Typeclasses Opaque na_bor.
