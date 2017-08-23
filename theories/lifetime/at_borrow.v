From iris.algebra Require Import gmap auth frac.
From iris.proofmode Require Import tactics.
From lrust.lifetime Require Export lifetime.
Set Default Proof Using "Type".

(** Atomic persistent bors  *)
(* JH : at_bor has to depend on the view. Otherwise, we could open
   them at a view which is earlier than the one at which it has been
   created, and the payload could be weakened without synchronizing
   with the end of the lifetime (remember that the underlying payload
   is not necessarily independent of the view for views older than V). *)
Program Definition at_bor `{invG Σ, lftG View Σ} κ N (P : iProp Σ) : vProp View Σ :=
  λ V,
    (∃ i V' κ', ⌜V' ⊑ V⌝ ∗ ⌜N ⊥ lftN⌝ ∗ (κ ⊑ κ') V ∗ &{κ',i}(vProp_const P) V'
                 ∗ inv N (idx_bor_own i V'))%I.
Next Obligation. solve_proper. Qed.
Notation "&at{ κ , N }" := (at_bor κ N) (format "&at{ κ , N }") : uPred_scope.

Section atomic_bors.
  Context `{invG Σ, lftG View Σ} (P : iProp Σ) (N : namespace).

  Global Instance at_bor_ne κ n : Proper (dist n ==> dist n) (at_bor κ N).
  Proof. solve_proper. Qed.
  Global Instance at_bor_contractive κ : Contractive (at_bor κ N).
  Proof. solve_contractive. Qed.
  Global Instance at_bor_proper : Proper ((≡) ==> (≡)) (at_bor κ N).
  Proof. solve_proper. Qed.

  Lemma at_bor_iff κ P' V : ▷ □ (P ↔ P') -∗ (&at{κ, N}P)V -∗ (&at{κ, N}P') V.
  Proof.
    iIntros "#HPP' H". iDestruct "H" as (i V' κ') "#(% & % & ? & HP & ?)".
    iExists i, V', κ'. iFrame "#%". iApply (idx_bor_iff with "[HPP'] HP")=>/=. auto 10.
  Qed.

  Global Instance at_bor_persistent V : PersistentP ((&at{κ, N} P) V) := _.

  Lemma bor_share E κ V :
    ↑lftN ⊆ E → N ⊥ lftN → &{κ}(vProp_const P) V ={E}=∗ &at{κ, N}P V.
  Proof.
    iIntros (? HN) "HP". rewrite bor_unfold_idx. iDestruct "HP" as (i) "(#?&Hown)".
    iExists i, V, κ. iFrame "#%". iMod (inv_alloc with "Hown") as "$".
    iSplitL. done. iApply lft_incl_refl.
  Qed.

  Lemma at_bor_acc E q κ V :
    ↑lftN ⊆ E → ↑N ⊆ E →
    lft_ctx -∗ (&at{κ,N}P) V -∗ q.[κ] V ={E,E∖↑N}=∗ ▷P ∗ (▷P ={E∖↑N,E}=∗ q.[κ] V).
  Proof.
    iIntros (??) "#LFT #HP Htok".
    iDestruct "HP" as (i V' κ') "#(% & % & Hκ' & Hidx & Hinv)".
    iInv N as ">Hi" "Hclose".
    iMod (lft_incl_acc with "Hκ' Htok") as (q') "[Htok Hcloseκ]". solve_ndisj.
    rewrite -(Qp_div_2 q'). iDestruct (lft_tok_split_emp with "Htok") as "[Htok0 Htok]".
    rewrite semilattice_bottom.
    iMod (idx_bor_acc with "LFT Hidx Hi Htok") as "[$ Hclose']". solve_ndisj.
    iIntros "!> H". iMod ("Hclose'" $! V' with "[//] H") as "[Hb Htok]".
    iMod ("Hcloseκ" with "[//] [$Htok0 Htok]") as "$"; [by iApply vProp_mono|].
    by iApply "Hclose".
  Qed.

  Lemma at_bor_shorten κ κ' V : (κ ⊑ κ') V -∗ &at{κ',N}P V -∗ &at{κ,N}P V.
  Proof.
    iIntros "#H⊑ H". iDestruct "H" as (i V' κ0) "(% & % & ? & ?)".
    iExists i, V', κ0. iFrame "%∗". by iApply lft_incl_trans.
  Qed.

  Lemma at_bor_fake E κ V :
    ↑lftN ⊆ E → N ⊥ lftN → lft_ctx -∗ obj [†κ] ={E}=∗ &at{κ,N}P V.
  Proof.
    iIntros (??) "#LFT#H†". iApply (bor_share with "[>]"); try done.
    by iApply (bor_fake with "LFT H†").
  Qed.
End atomic_bors.

Typeclasses Opaque at_bor.
