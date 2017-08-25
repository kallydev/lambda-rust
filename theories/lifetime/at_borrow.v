From iris.algebra Require Import gmap auth frac.
From iris.proofmode Require Import tactics.
From lrust.lifetime Require Export lifetime.
Set Default Proof Using "Type".

(** Atomic persistent borrows  *)
(* JH : at_bor has to depend on the view. Otherwise, we could open
   them at a view which is earlier than the one at which it has been
   created, and the payload could be weakened without synchronizing
   with the end of the lifetime (remember that the underlying payload
   is not necessarily independent of the view for views older than V). *)
Program Definition at_bor `{invG Σ, lftG View Σ} κ N (P : vProp _ _) : vProp _ _ :=
  λ V,
    (∃ i, ⌜N ⊥ lftN⌝ ∗ &{κ,i}P V ∗ inv N (∃ V', idx_bor_own i V'))%I.
Next Obligation. solve_proper. Qed.
Notation "&at{ κ , N }" := (at_bor κ N) (format "&at{ κ , N }") : uPred_scope.

Section atomic_bors.
  Context `{invG Σ, lftG View Σ} (P : vProp View Σ) (N : namespace).

  Global Instance at_bor_ne κ n : Proper (dist n ==> dist n) (at_bor κ N).
  Proof. solve_proper. Qed.
  Global Instance at_bor_contractive κ : Contractive (at_bor κ N).
  Proof. solve_contractive. Qed.
  Global Instance at_bor_proper : Proper ((≡) ==> (≡)) (at_bor κ N).
  Proof. solve_proper. Qed.

  Lemma at_bor_iff κ (P' : vProp _ _) V :
    ▷ □ (∀ V', ⌜V ⊑ V'⌝ -∗ P V' ↔ P' V') -∗ &at{κ, N}P V -∗ &at{κ, N}P' V.
  Proof.
    iIntros "#HPP' H". iDestruct "H" as (i) "#(% & HP & ?)".
    iExists i. iFrame "#%". iApply (idx_bor_iff with "[HPP'] HP")=>/=. auto.
  Qed.

  Global Instance at_bor_persistent V : PersistentP (&at{κ, N}P V) := _.

  Lemma bor_share E κ V :
    N ⊥ lftN → &{κ}P V ={E}=∗ &at{κ, N}P V.
  Proof.
    iIntros (HN) "HP". rewrite bor_unfold_idx. iDestruct "HP" as (i) "(#?&Hown)".
    iExists i. iFrame "#%". iApply (inv_alloc with "[Hown]"). by iExists V.
  Qed.

  Lemma at_bor_acc E q κ Vtok :
    ↑lftN ⊆ E → ↑N ⊆ E →
    lft_ctx -∗ &at{κ,N}P Vtok -∗ q.[κ] Vtok ={E,E∖↑N}=∗
      ∃ Vb, ▷ P Vb ∗
         (∀ Vtok', ⌜Vtok ⊑ Vtok'⌝ -∗ ▷ P (Vtok' ⊔ Vb) ={E∖↑N,E}=∗ q.[κ] Vtok').
  Proof.
    iIntros (??) "#LFT #HP Htok".
    iDestruct "HP" as (i) "#(% & Hidx & Hinv)".
    iInv N as (V) ">Hi" "Hclose".
    iMod (idx_bor_acc_weaksync with "LFT Hidx Hi Htok")
      as (V') "(% & HP & Hclose')". solve_ndisj.
    iExists V'. iFrame "HP". iModIntro. iIntros (Vtok' HVtok') "HP".
    iMod ("Hclose'" with "[//] HP") as "[Hown $]". iApply "Hclose". auto.
  Qed.

  Lemma at_bor_shorten κ κ' V : (κ ⊑ κ') V -∗ &at{κ',N}P V -∗ &at{κ,N}P V.
  Proof.
    iIntros "#H⊑ H". iDestruct "H" as (i) "(% & ? & ?)".
    iExists i. iFrame "%∗". by iApply idx_bor_shorten.
  Qed.

  Lemma at_bor_fake E κ V :
    ↑lftN ⊆ E → N ⊥ lftN → lft_ctx -∗ obj [†κ] ={E}=∗ &at{κ,N}P V.
  Proof.
    iIntros (??) "#LFT#H†". iApply (bor_share with "[>]"); try done.
    by iApply (bor_fake with "LFT H†").
  Qed.
End atomic_bors.

Typeclasses Opaque at_bor.
