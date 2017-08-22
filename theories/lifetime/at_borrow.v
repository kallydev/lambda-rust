From iris.algebra Require Import gmap auth frac.
From iris.proofmode Require Import tactics.
From lrust.lifetime Require Export lifetime.
Set Default Proof Using "Type".

(** Atomic persistent bors  *)
(* JH : I think at_bor could be made independent of the view: since the
   payload has to be independent of the view, there is no reason for
   opening an atomic persistent borrow to happen at a later view than
   creating it. (This does not cause issues with the inheritance,
   because opening the borrow would anyway synchronize with then end
   of the lifetime.) However, this cannot be done with the current
   interface for indexed borrows.

   TODO : It seems like we could get rid of this silly restriction by
   adding the following primitive rule to the lifetime logic :
        (&{κ}P) V ={↑lftN}=∗ ∃ V', ⌜V' ⊑ V⌝ ∗ &{κ}(λ V'', P(V'' ⊔ V')) ∅
   Then, in at_bor, we will only speak about the borrows at the ∅ View.
   However, this rule is not particularly pretty, because it cannot be
   expressed in iGPS without exposing views... Moreover, it would only
   be used for atomic persistent borrows.
*)
Program Definition at_bor `{invG Σ, lftG View Σ} κ N (P : iProp Σ) : vProp View Σ :=
  λ V,
    (∃ i V', ⌜V' ⊑ V⌝ ∗ ⌜N ⊥ lftN⌝ ∗ &{κ,i}(vProp_const P) V' ∗
              inv N (idx_bor_own i V'))%I.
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
    iIntros "#HPP' H". iDestruct "H" as (i V') "#(% & % & HP & ?)". iExists i, V'.
    iFrame "#%". iApply (idx_bor_iff with "[HPP'] HP")=>/=. auto 10.
  Qed.

  Global Instance at_bor_persistent V : PersistentP ((&at{κ, N} P) V) := _.

  Lemma bor_share E κ V :
    ↑lftN ⊆ E → N ⊥ lftN → &{κ}(vProp_const P) V ={E}=∗ &at{κ, N}P V.
  Proof.
    iIntros (? HN) "HP". rewrite bor_unfold_idx. iDestruct "HP" as (i) "(#?&Hown)".
    iExists i, V. iFrame "#%". by iMod (inv_alloc with "[Hown]") as "$"; auto.
  Qed.

  Lemma at_bor_acc E q κ V :
    ↑lftN ⊆ E → ↑N ⊆ E →
    lft_ctx -∗ (&at{κ,N}P) V -∗ q.[κ] V ={E,E∖↑N}=∗ ▷P ∗ (▷P ={E∖↑N,E}=∗ q.[κ] V).
  Proof.
    iIntros (??) "#LFT #HP Hκ". iDestruct "HP" as (i V') "#(% & % & Hidx & Hinv)".
    iInv N as ">Hi" "Hclose".
    rewrite -(Qp_div_2 q). iDestruct (lft_tok_split_emp with "Hκ") as "[$ Hκ]".
    assert (V' ⊑ V) as <- by done. rewrite semilattice_bottom.
    iMod (idx_bor_acc with "LFT Hidx Hi Hκ") as "[$ Hclose']". solve_ndisj.
    iIntros "!> H". iMod ("Hclose'" $! V' with "[//] H") as "[? $]".
    by iApply "Hclose".
  Qed.

  Lemma at_bor_shorten κ κ' V : κ ⊑ κ' -∗ &at{κ',N}P V -∗ &at{κ,N}P V.
  Proof.
    iIntros "#H⊑ H". iDestruct "H" as (i V') "(% & % & ? & ?)". iExists i, V'.
    iFrame "%∗". by iApply (idx_bor_shorten with "H⊑").
  Qed.

  Lemma at_bor_fake E κ V :
    ↑lftN ⊆ E → N ⊥ lftN → lft_ctx -∗ obj [†κ] ={E}=∗ &at{κ,N}P V.
  Proof.
    iIntros (??) "#LFT#H†". iApply (bor_share with "[>]"); try done.
    by iApply (bor_fake with "LFT H†").
  Qed.
End atomic_bors.

Typeclasses Opaque at_bor.
