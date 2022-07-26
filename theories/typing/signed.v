From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type.
From lrust.typing Require Import bool programs.
From iris.prelude Require Import options.

Section signed.
  Context `{!typeGS Σ}.

  Program Definition signed (n : nat) : type :=
    {| st_own tid vl :=
         match vl return _ with
         | [ #(LitInt z)] => ⌜ - Z.shiftl 1 n <= z <= (Z.shiftl 1 n - 1)  ⌝
         | _ => False
         end%I |}.
  Next Obligation. iIntros (n _ [| [[]|] [|]]); auto. Qed.
  Next Obligation. intros ? _ [|[[]|] [|]]; apply _. Qed.

  Definition signed_wf (n : nat) : TyWf (signed n) :=
    {| ty_lfts := []; ty_wf_E := [] |}.

  Lemma signed_send (n : nat) : Send (signed n).
  Proof. done. Qed.

  (** specialization *)

  Definition s8 : type := signed 4.
  Definition s16 : type := signed 8.
  Definition s32 : type := signed 16.
  Definition s64 : type := signed 32.

  Global Instance s8_wf : TyWf s8 := signed_wf 4.
  Global Instance s16_wf : TyWf s16 := signed_wf 8.
  Global Instance s32_wf : TyWf s32 := signed_wf 16.
  Global Instance s64_wf : TyWf s64 := signed_wf 32.

  Global Instance s8_send : Send s8 := signed_send 4.
  Global Instance s16_send : Send s16 := signed_send 8.
  Global Instance s32_send : Send s32 := signed_send 16.
  Global Instance s64_send : Send s64 := signed_send 32.

  Lemma subtype_signed_le (n m : nat) E L :
    n <= m ->
    subtype E L (signed n) (signed m).
  Proof.
    iIntros (Hle qmax qL) "_ !> _".
    unfold type_incl.
    repeat iSplit; auto; iModIntro.
    -  iIntros (? vl).
       destruct vl as [| [[]|] [|]]; auto.
       iIntros "%H". simpl.
       iPureIntro.
       rewrite Z.shiftl_mul_pow2;
         [rewrite Z.shiftl_mul_pow2 in H |];
         try lia.
       pose proof (Z.pow_le_mono_r 2 n m ltac:(lia) Hle).
       lia.
    - simpl.
      iIntros (? ? l) "(%vl & Hf & Hvl)".
      destruct vl as [| [[]|] [|]]; auto.
      iExists _. iFrame.
      iNext.
      iDestruct "Hvl" as "%Hvl".
       iPureIntro.
       rewrite Z.shiftl_mul_pow2;
         [rewrite Z.shiftl_mul_pow2 in Hvl |];
         try lia.
       pose proof (Z.pow_le_mono_r 2 n m ltac:(lia) Hle).
       lia.
  Qed.

  Lemma subtype_s8_s16 E L : subtype E L s8 s16.
  Proof. apply subtype_signed_le; lia. Qed.

  Lemma subtype_s16_s32 E L : subtype E L s16 s32.
  Proof. apply subtype_signed_le; lia. Qed.

  Lemma subtype_s32_s64 E L : subtype E L s32 s64.
  Proof. apply subtype_signed_le; lia. Qed.

End signed.

Section typing.
  Context `{!typeGS Σ}.

  Lemma type_signed_instr (n : nat) (z : Z) :
    -Z.shiftl 1 n <= z <= Z.shiftl 1 n - 1 ->
    typed_val #z (signed n).
  Proof.
    iIntros (Hrange E L tid ?) "_ _ $ $ _". iApply wp_value.
    by rewrite tctx_interp_singleton tctx_hasty_val' //.
  Qed.

  Lemma type_signed (n : nat) (z : Z) E L C T x e :
    -Z.shiftl 1 n <= z <= Z.shiftl 1 n - 1 ->
    Closed (x :b: []) e →
    (∀ (v : val), typed_body E L C ((v ◁ signed n) :: T) (subst' x v e)) -∗
    typed_body E L C T (let: x := #z in e).
  Proof. iIntros. iApply type_let; [apply type_signed_instr|solve_typing|done]; trivial. Qed.

  Lemma type_le_signed_instr (n : nat) E L p1 p2 :
    ⊢ typed_instruction_ty E L [p1 ◁ signed n; p2 ◁ signed n] (p1 ≤ p2) bool.
  Proof.
    iIntros (tid ?) "_ _ $ $ [Hp1 [Hp2 _]]".
    wp_apply (wp_hasty with "Hp1"). iIntros ([[]|]) "_ H1"; try done.
    wp_apply (wp_hasty with "Hp2"). iIntros ([[]|]) "_ H2"; try done.
    wp_op; case_bool_decide; by rewrite tctx_interp_singleton tctx_hasty_val' //.
  Qed.

  Lemma type_signed_le (n : nat) E L C T T' p1 p2 x e :
    Closed (x :b: []) e →
    tctx_extract_ctx E L [p1 ◁ signed n; p2 ◁ signed n] T T' →
    (∀ (v : val), typed_body E L C ((v ◁ bool) :: T') (subst' x v e)) -∗
    typed_body E L C T (let: x := p1 ≤ p2 in e).
  Proof. iIntros. iApply type_let; [apply type_le_signed_instr|solve_typing|done]. Qed.

End typing.
