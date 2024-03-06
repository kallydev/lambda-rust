From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type.
From lrust.typing Require Import bool bounded_int programs.
From iris.prelude Require Import options.

Section unsigned.
  Context `{!typeGS Σ}.

  Definition unsigned (n : nat) : type := bounded_int 0 (shiftl 1 n - 1).

  Definition unsigned_wf (n : nat) : TyWf (unsigned n) := bounded_int_wf _ _.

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
    (n <= m)%nat ->
    subtype E L (unsigned n) (unsigned m).
  Proof.
    intros. apply subtype_bounded_int_relax; first lia.
    rewrite !Nat.shiftl_1_l.
    apply (Nat.pow_le_mono_r 2 _ _) in H; lia.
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
    intros. apply type_bounded_int_instr.
    rewrite Z.shiftl_1_l in H.
    rewrite Nat.shiftl_1_l Nat2Z.inj_sub; first rewrite Nat2Z.inj_pow.
    - lia.
    - replace 1%nat with (1 ^ n)%nat at 1 by apply Nat.pow_1_l.
      apply Nat.pow_le_mono_l.
      lia.
  Qed.

  Lemma type_unsigned (n : nat) (z : Z) E L C T x e :
    0 <= z <= Z.shiftl 1 n - 1 ->
    Closed (x :b: []) e →
    (∀ (v : val), typed_body E L C ((v ◁ unsigned n) :: T) (subst' x v e)) -∗
    typed_body E L C T (let: x := #z in e).
  Proof. iIntros. iApply type_let; [apply type_unsigned_instr|solve_typing|done]; trivial. Qed.

  Lemma type_le_unsigned_instr (n : nat) E L p1 p2 :
    ⊢ typed_instruction_ty E L [p1 ◁ unsigned n; p2 ◁ unsigned n] (p1 ≤ p2) bool.
  Proof. apply type_le_bounded_int_instr. Qed.

  Lemma type_unsigned_le (n : nat) E L C T T' p1 p2 x e :
    Closed (x :b: []) e →
    tctx_extract_ctx E L [p1 ◁ unsigned n; p2 ◁ unsigned n] T T' →
    (∀ (v : val), typed_body E L C ((v ◁ bool) :: T') (subst' x v e)) -∗
    typed_body E L C T (let: x := p1 ≤ p2 in e).
  Proof. apply type_bounded_int_le. Qed.

End typing.
