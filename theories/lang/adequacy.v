From iris.program_logic Require Export adequacy weakestpre.
From iris.algebra Require Import auth.
From lrust.lang Require Export heap.
From lrust.lang Require Import proofmode notation.
Set Default Proof Using "Type".

Definition lrustΣ : gFunctors := #[invΣ; heapΣ].
Local Hint Extern 10 (subG _ _) => solve_subG_with heapΣ : typeclass_instances.
Local Hint Extern 10 (subG _ _) => solve_subG_with lrustΣ : typeclass_instances.

Definition lrust_adequacy Σ `{!subG lrustΣ Σ} e σ φ :
  (∀ `{!lrustG Σ}, True ⊢ WP e {{ v, ⌜φ v⌝ }}) →
  adequate NotStuck e σ (λ v _, φ v).
Proof.
  intros Hwp; eapply (wp_adequacy _ _); iIntros (??).
  iMod (own_alloc (● to_heap σ)) as (vγ) "Hvγ".
  { apply (auth_auth_valid (to_heap _)), to_heap_valid. }
  iMod (own_alloc (● (∅ : heap_freeableUR))) as (fγ) "Hfγ"; first done.
  set (Hheap := HeapG _ _ vγ fγ).
  iModIntro. iExists (λ σ _, heap_ctx σ). iSplitL.
  { iExists ∅. by iFrame. }
  by iApply (Hwp (LRustG _ _ Hheap)).
Qed.
