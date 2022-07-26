From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type.
From lrust.typing Require Import bool programs.
From iris.prelude Require Import options.

Section unsigned.
  Context `{!typeGS Σ}.

  Program Definition unsigned (n : nat) : type :=
    {| st_own tid vl :=
         match vl return _ with
         | [ #(LitInt z)] => ⌜ 0 <= z <= (Z.shiftl 1 n - 1)  ⌝
         | _ => False
         end%I |}.
  Next Obligation. iIntros (n _ [| [[]|] [|]]); auto. Qed.
  Next Obligation. intros ? _ [|[[]|] [|]]; apply _. Qed.

  Definition unsigned_wf (n : nat) : TyWf (unsigned n) :=
    {| ty_lfts := []; ty_wf_E := [] |}.

  Lemma unsigned_send (n : nat) : Send (unsigned n).
  Proof. done. Qed.

  (** specialization *)

  Definition u8 : type := unsigned 8.
  Definition u16 : type := unsigned 16.
  Definition u32 : type := unsigned 32.
  Definition u64 : type := unsigned 64.

  Global Instance u8_wf : TyWf u8 := unsigned_wf 8.
  Global Instance u16_wf : TyWf u16 := unsigned_wf 16.
  Global Instance u32_wf : TyWf u32 := unsigned_wf 32.
  Global Instance u64_wf : TyWf u64 := unsigned_wf 64.

  Global Instance u8_send : Send u8 := unsigned_send 8.
  Global Instance u16_send : Send u16 := unsigned_send 16.
  Global Instance u32_send : Send u32 := unsigned_send 32.
  Global Instance u64_send : Send u64 := unsigned_send 64.

  Lemma subtype_unsigned_le (n m : nat) E L :
    n <= m ->
    subtype E L (unsigned n) (unsigned m).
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

  Lemma subtype_u8_u16 E L : subtype E L u8 u16.
  Proof. apply subtype_unsigned_le; lia. Qed.

  Lemma subtype_u16_u32 E L : subtype E L u16 u32.
  Proof. apply subtype_unsigned_le; lia. Qed.

  Lemma subtype_u32_u64 E L : subtype E L u32 u64.
  Proof. apply subtype_unsigned_le; lia. Qed.

End unsigned.

Section typing.
  Context `{!typeGS Σ}.

  Lemma type_unsigned_instr (n : nat) (z : Z) :
    0 <= z <= Z.shiftl 1 n - 1 ->
    typed_val #z (unsigned n).
  Proof.
    iIntros (Hrange E L tid ?) "_ _ $ $ _". iApply wp_value.
    by rewrite tctx_interp_singleton tctx_hasty_val' //.
  Qed.

  Lemma type_unsigned (n : nat) (z : Z) E L C T x e :
    0 <= z <= Z.shiftl 1 n - 1 ->
    Closed (x :b: []) e →
    (∀ (v : val), typed_body E L C ((v ◁ unsigned n) :: T) (subst' x v e)) -∗
    typed_body E L C T (let: x := #z in e).
  Proof. iIntros. iApply type_let; [apply type_unsigned_instr|solve_typing|done]; trivial. Qed.

  Lemma type_le_unsigned_instr (n : nat) E L p1 p2 :
    ⊢ typed_instruction_ty E L [p1 ◁ unsigned n; p2 ◁ unsigned n] (p1 ≤ p2) bool.
  Proof.
    iIntros (tid ?) "_ _ $ $ [Hp1 [Hp2 _]]".
    wp_apply (wp_hasty with "Hp1"). iIntros ([[]|]) "_ H1"; try done.
    wp_apply (wp_hasty with "Hp2"). iIntros ([[]|]) "_ H2"; try done.
    wp_op; case_bool_decide; by rewrite tctx_interp_singleton tctx_hasty_val' //.
  Qed.

  Lemma type_unsigned_le (n : nat) E L C T T' p1 p2 x e :
    Closed (x :b: []) e →
    tctx_extract_ctx E L [p1 ◁ unsigned n; p2 ◁ unsigned n] T T' →
    (∀ (v : val), typed_body E L C ((v ◁ bool) :: T') (subst' x v e)) -∗
    typed_body E L C T (let: x := p1 ≤ p2 in e).
  Proof. iIntros. iApply type_let; [apply type_le_unsigned_instr|solve_typing|done]. Qed.

End typing.
