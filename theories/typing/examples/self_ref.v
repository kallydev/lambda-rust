From iris.proofmode Require Import tactics.
(* TODO: make this work with typing and Import pin *)
(* From lrust.typing Require Import typing. *)
From lrust.typing Require Export lib.pin.
From lrust.typing Require Import int.
Set Default Proof Using "Type".

Section self_ref.
  Context `{!typeG Σ}.

  (* struct SelfReferential { data: i32, self_ref: *const i32, } *)
  Program Definition self_ref : type :=
    {| ct_size := 2%nat;
       ct_own tid ps l := ((ty_own_place int tid ps l) ∗
            match ps with
            | Pinned => (l +ₗ 1) ↦ #0 ∨ (l +ₗ 1) ↦ #l
            | NotPinned => (l +ₗ 1) ↦ #0
            end)%I;
       (* Even a NotPinned shared reference can have (l +ₗ 1) ↦{q} #l,
       because you can move from ty_shr Pinned to ty_shr NotPinned *)
       ct_shr κ tid ps l := (ty_shr int κ tid ps l ∗
                             (&frac{κ} (λ q, (l +ₗ 1) ↦{q} #0) ∨
                             &frac{κ} (λ q, (l +ₗ 1) ↦{q} #l)))%I
    |}.
  Next Obligation.
    iIntros (tid l) "[Hop Hl1↦]".
    iDestruct "Hop" as ([|[[]|][]]) "[Hl↦ T]"=>//=. iClear "T".
    iExists [ #n ; #0 ]. rewrite !heap_mapsto_vec_cons !heap_mapsto_vec_nil.
    iDestruct "Hl↦" as "[Hl↦ _]". iFrame. iSplit=>//=.
    iIntros (l0) "H↦". rewrite heap_mapsto_vec_cons heap_mapsto_vec_singleton.
    iDestruct "H↦" as "[Hl↦ $]". iExists _. rewrite -heap_mapsto_vec_singleton.
    by iFrame.
  Qed.
  Next Obligation.
    iIntros (tid l) "[Hop Hl1↦]".
    iDestruct "Hop" as ([|[[]|][]]) "[Hl↦ T]"=>//=. iClear "T".
    iSplitR "Hl1↦"; last by iLeft.
    by iExists _; iFrame.
  Qed.
  Next Obligation.
    iIntros (E κ l tid ps q ?) "#LFT H Htok".
    iMod (bor_sep with "LFT H") as "[H1 H2]"=>//=.
    iMod (bor_exists with "LFT H1") as "H/="=>//=.
    iDestruct "H" as (vl) "H1".
    iMod (bor_sep with "LFT H1") as "[H1 Hp]"=>//=.
    iMod (bor_persistent with "LFT Hp Htok") as "[Hp Htok]"=>//=.
    { by destruct vl as [|[[]|][]]; apply _. }
    iMod (bor_fracture (λ q : Qp, (l ↦∗{q} vl)%I) with "LFT [H1]") as "H1"=>//=.
    destruct ps.
    - iMod (bor_or with "LFT H2") as "H2"=>//=.
      iFrame. iSplitL "H1 Hp"; first by iExists _; iFrame.
      iDestruct "H2" as "[H | H]";
      iMod (bor_fracture (λ q : Qp, (_ ↦{q} _)%I) with "LFT [H]")=>//=;
        by [iLeft | iRight].
    - iFrame. iSplitR "H2"; first by iExists _; iFrame.
      by iMod (bor_fracture (λ q : Qp, (_ ↦{q} _)%I) with "LFT [H2]")=>//=; iLeft.
  Qed.
  Next Obligation.
    iIntros (?? tid ps l) "#Hord [#H1 #H2]".
    iSplit; first by iApply ty_shr_mono.
    by iDestruct "H2" as "[H2 | H2]"; [iLeft | iRight]; iApply frac_bor_shorten.
  Qed.
  Next Obligation.
    About ty_shr_unpin.
    iIntros (???) "[#H1 #H2]".
    by iSplitL; first by iApply ty_shr_unpin.
  Qed.

End self_ref.
