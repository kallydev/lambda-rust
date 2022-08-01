From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type.
From lrust.typing Require Import bool int programs.
From iris.prelude Require Import options.

Section bounded_int.
  Context `{!typeGS Σ}.

  Program Definition bounded_int (lb : Z) (incr : nat) : type :=
    {| st_own tid vl :=
         match vl return _ with
         | [ #(LitInt z)] => ⌜ lb <= z <= lb + incr  ⌝
         | _ => False
         end%I |}.
  Next Obligation. iIntros (lb incr _ [| [[]|] [|]]); auto. Qed.
  Next Obligation. intros ? ? _ [|[[]|] [|]]; apply _. Qed.

  Lemma bounded_int_inversion lb incr tid vl :
    (bounded_int lb incr).(ty_own) tid vl ⊣⊢ ∃ (z : Z), ⌜ vl = [ # z ] ⌝ ∗ ⌜ lb <= z <= lb + incr ⌝.
  Proof.
    iSplit; iIntros "H".
    - destruct vl as [ | [ [ | | ] | ] [] ]; simpl; auto.
    - iDestruct "H" as "(%z & -> & %Hz)".
      auto.
  Qed.

  Definition bounded_int_wf lb incr : TyWf (bounded_int lb incr) :=
    {| ty_lfts := []; ty_wf_E := [] |}.

  Lemma bounded_int_send lb incr : Send (bounded_int lb incr).
  Proof. done. Qed.


  Lemma subtype_bounded_int_relax lb1 lb2 (incr1 incr2 : nat) E L :
    lb2 <= lb1 ->
    lb1 + incr1 <= lb2 + incr2 ->
    subtype E L (bounded_int lb1 incr1) (bounded_int lb2 incr2).
  Proof.
    iIntros (Hlb Hincr qmax qL) "_ !> _".
    unfold type_incl.
    repeat iSplit; auto; iModIntro.
    -  iIntros (? vl).
       destruct vl as [| [[]|] [|]]; auto.
       iIntros "%H". simpl.
       iPureIntro. lia.
    - simpl.
      iIntros (? ? l) "(%vl & Hf & Hvl)".
      destruct vl as [| [[]|] [|]]; auto.
      iExists _. iFrame.
      iNext.
      iDestruct "Hvl" as "%Hvl".
       iPureIntro. lia.
  Qed.

  Lemma subtype_bounded_int_int lb incr E L :
    subtype E L (bounded_int lb incr) int.
  Proof.
    iIntros (qmax qL) "_ !> _".
    unfold type_incl.
    repeat iSplit; auto; iModIntro.
    -  iIntros (? vl).
       destruct vl as [| [[]|] [|]]; auto.
    - simpl.
      iIntros (? ? l) "(%vl & Hf & Hvl)".
      destruct vl as [| [[]|] [|]]; auto.
  Qed.

End bounded_int.

Section typing.
  Context `{!typeGS Σ}.

  Lemma type_bounded_int_instr lb (incr : nat) z :
    lb <= z <= lb + incr ->
    typed_val #z (bounded_int lb incr).
  Proof.
    iIntros (Hrange E L tid ?) "_ _ $ $ _". iApply wp_value.
    by rewrite tctx_interp_singleton tctx_hasty_val' //.
  Qed.

  Lemma type_bounded_int lb (incr : nat) (z : Z) E L C T x e :
    lb <= z <= lb + incr ->
    Closed (x :b: []) e →
    (∀ (v : val), typed_body E L C ((v ◁ bounded_int lb incr) :: T) (subst' x v e)) -∗
    typed_body E L C T (let: x := #z in e).
  Proof. iIntros. iApply type_let; [apply type_bounded_int_instr|solve_typing|done]; trivial. Qed.

  Lemma type_le_bounded_int_instr lb incr E L p1 p2 :
    ⊢ typed_instruction_ty E L [p1 ◁ bounded_int lb incr; p2 ◁ bounded_int lb incr] (p1 ≤ p2) bool.
  Proof.
    iIntros (tid ?) "_ _ $ $ [Hp1 [Hp2 _]]".
    wp_apply (wp_hasty with "Hp1"). iIntros ([[]|]) "_ H1"; try done.
    wp_apply (wp_hasty with "Hp2"). iIntros ([[]|]) "_ H2"; try done.
    wp_op; case_bool_decide; by rewrite tctx_interp_singleton tctx_hasty_val' //.
  Qed.

  Lemma type_bounded_int_le lb incr E L C T T' p1 p2 x e :
    Closed (x :b: []) e →
    tctx_extract_ctx E L [p1 ◁ bounded_int lb incr; p2 ◁ bounded_int lb incr] T T' →
    (∀ (v : val), typed_body E L C ((v ◁ bool) :: T') (subst' x v e)) -∗
    typed_body E L C T (let: x := p1 ≤ p2 in e).
  Proof. iIntros. iApply type_let; [apply type_le_bounded_int_instr|solve_typing|done]. Qed.

  Lemma type_eq_bounded_int_instr lb incr E L p1 p2 :
    ⊢ typed_instruction_ty E L [p1 ◁ bounded_int lb incr; p2 ◁ bounded_int lb incr] (p1 = p2) bool.
  Proof.
    iIntros (tid ?) "_ _ $ $ [Hp1 [Hp2 _]]".
    wp_apply (wp_hasty with "Hp1"). iIntros ([[]|]) "_ H1"; try done.
    wp_apply (wp_hasty with "Hp2"). iIntros ([[]|]) "_ H2"; try done.
    wp_op; case_bool_decide; by rewrite tctx_interp_singleton tctx_hasty_val' //.
  Qed.

  Lemma type_bounded_int_eq lb incr E L C T T' p1 p2 x e :
    Closed (x :b: []) e →
    tctx_extract_ctx E L [p1 ◁ bounded_int lb incr; p2 ◁ bounded_int lb incr] T T' →
    (∀ (v : val), typed_body E L C ((v ◁ bool) :: T') (subst' x v e)) -∗
    typed_body E L C T (let: x := p1 = p2 in e).
  Proof. iIntros. iApply type_let; [apply type_eq_bounded_int_instr|solve_typing|done]. Qed.

End typing.
