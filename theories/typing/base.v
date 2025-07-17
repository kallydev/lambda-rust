From stdpp Require Import namespaces.
From gpfsl.base_logic Require Import na.

(* Last, so that we make sure we shadow the definition of delete for
   sets coming from the prelude. *)
From lrust.lang Require Export new_delete.
From iris.prelude Require Import options.

Open Scope Z_scope.

Definition lft_userN : namespace := nroot .@ "lft_usr".

(* The "user mask" of the lifetime logic. This needs to be disjoint with ↑lftN.

   If a client library desires to put invariants in lft_userE, then it is
   encouraged to place it in the already defined lft_userN. On the other hand,
   extensions to the model of RustBelt itself (such as gpfsl for
   the weak-mem extension) can require extending [lft_userE] with the relevant
   namespaces. In that case all client libraries need to be re-checked to
   ensure disjointness of [lft_userE] with their masks is maintained where
   necessary. *)
Definition lft_userE : coPset := ↑lft_userN ∪ ↑histN.

Create HintDb lrust_typing.
Create HintDb lrust_typing_merge.

(* We first try to solve everything without the merging rules, and
   then start from scratch with them.

   The reason is that we want we want the search proof search for
   [tctx_extract_hasty] to suceed even if the type is an evar, and
   merging makes it diverge in this case. *)
Ltac solve_typing :=
  (typeclasses eauto with lrust_typing typeclass_instances core; fail) ||
  (typeclasses eauto with lrust_typing lrust_typing_merge typeclass_instances core; fail).

Global Hint Constructors Forall Forall2 list_elem_of : lrust_typing.
Global Hint Resolve submseteq_cons submseteq_inserts_l submseteq_inserts_r
  : lrust_typing.

Global Hint Extern 1 (@eq nat _ (Z.to_nat _)) =>
  (etrans; [symmetry; exact: Nat2Z.id | reflexivity]) : lrust_typing.
Global Hint Extern 1 (@eq nat (Z.to_nat _) _) =>
  (etrans; [exact: Nat2Z.id | reflexivity]) : lrust_typing.

Global Hint Resolve <- elem_of_app : lrust_typing.

(* done is there to handle equalities with constants *)
Global Hint Extern 100 (_ ≤ _) => simpl; first [done|lia] : lrust_typing.
Global Hint Extern 100 (@eq Z _ _) => simpl; first [done|lia] : lrust_typing.
Global Hint Extern 100 (@eq nat _ _) => simpl; first [done|lia] : lrust_typing.

(* Compatibility layer between lrust and gpfsl. *)

Notation "x '+ₗ' y" := (location.shift x y)
  (at level 50, left associativity) : stdpp_scope.

Notation shift_loc_0 := shift_0.
Notation shift_loc_assoc := shift_lblock_assoc.
Notation shift_loc_assoc_nat := shift_nat_assoc.

Notation heap_pointsto_agree := own_loc_na_agree.

Notation heap_pointsto_vec := own_loc_na_vec.
Notation heap_pointsto_vec_nil := own_loc_na_vec_nil.
Notation heap_pointsto_vec_cons := own_loc_na_vec_cons.
Notation heap_pointsto_vec_singleton := own_loc_na_vec_singleton.
Notation heap_pointsto_vec_app := own_loc_na_vec_app.
Notation heap_pointsto_vec_combine := own_loc_na_vec_combine.

Notation heap_pointsto_pred_wand := own_loc_na_pred_wand.
Notation heap_pointsto_pred_combine := own_loc_na_pred_combine.
Notation heap_pointsto_pred_iff_proper := own_loc_na_pred_iff_proper.
