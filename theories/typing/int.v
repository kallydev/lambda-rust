From iris.proofmode Require Import tactics.
From lrust.typing Require Export type.
From lrust.typing Require Import bool programs.
Set Default Proof Using "Type".

Section int.
  Context `{!typeG Σ}.

  Program Definition int : type :=
    {| st_own tid vl :=
         match vl return _ with
         | [ #(LitInt z)] => True
         | _ => False
         end%I |}.
  Next Obligation. intros ? [|[[]|] []]; auto. Qed.
  Next Obligation. intros ? [|[[]|] []]; apply _. Qed.

  Global Instance int_wf : TyWf int := { ty_lfts := []; ty_wf_E := [] }.

  Global Instance int_send : Send int.
  Proof. done. Qed.
End int.

Section typing.
  Context `{!typeG Σ}.

  Lemma type_int (z : Z) : typed_val #z int.
  Proof.
    iIntros (E L Φ tid qL) "_ _ ? ? _ HΦ". iApply wp_value.
    iApply ("HΦ" with "[$] [$] [] []") => //.
    by rewrite tctx_interp_nil.
  Qed.

  Lemma type_plus E L e1 e2 T T' T1 T1' T2 T2' :
    (⊢ typed_val_expr E L T1 e1 int T1') →
    (⊢ typed_val_expr E L T2 e2 int T2') →
    tctx_extract_ctx E L (T1 ++ T2) T T' →
    ⊢ typed_val_expr E L T (e1 + e2) int (T1' ++ T2' ++ T').
  Proof.
    unfold tctx_extract_ctx => He1 He2 ->. iIntros (Φ tid qL) "#? #? ? ? [[HT1 HT2] HT'] HΦ".
    wp_apply (He1 with "[$] [$] [$] [$] [$]"). iIntros ([[| |n1]|]) "? ? Hv1 HT1'" => //.
    wp_apply (He2 with "[$] [$] [$] [$] [$]"). iIntros ([[| |n2]|]) "? ? Hv2 HT2'" => //.
    wp_op. iApply ("HΦ" with "[$] [$] [] [$]"). done.
  Qed.

  Lemma type_minus E L e1 e2 T T' T1 T1' T2 T2':
    (⊢ typed_val_expr E L T1 e1 int T1') →
    (⊢ typed_val_expr E L T2 e2 int T2') →
    tctx_extract_ctx E L (T1 ++ T2) T T' →
    ⊢ typed_val_expr E L T (e1 - e2) int (T1' ++ T2' ++ T').
  Proof.
    unfold tctx_extract_ctx => He1 He2 ->. iIntros (Φ tid qL) "#? #? ? ? [[HT1 HT2] HT'] HΦ".
    wp_apply (He1 with "[$] [$] [$] [$] [$]"). iIntros ([[| |n1]|]) "? ? Hv1 HT1'" => //.
    wp_apply (He2 with "[$] [$] [$] [$] [$]"). iIntros ([[| |n2]|]) "? ? Hv2 HT2'" => //.
    wp_op. iApply ("HΦ" with "[$] [$] [] [$]"). done.
  Qed.

  Lemma type_le_instr E L e1 e2 T T' T1 T1' T2 T2':
    (⊢ typed_val_expr E L T1 e1 int T1') →
    (⊢ typed_val_expr E L T2 e2 int T2') →
    tctx_extract_ctx E L (T1 ++ T2) T T' →
    ⊢ typed_val_expr E L T (e1 ≤ e2) bool (T1' ++ T2' ++ T').
  Proof.
    unfold tctx_extract_ctx => He1 He2 ->. iIntros (Φ tid qL) "#? #? ? ? [[HT1 HT2] HT'] HΦ".
    wp_apply (He1 with "[$] [$] [$] [$] [$]"). iIntros ([[| |n1]|]) "? ? Hv1 HT1'" => //.
    wp_apply (He2 with "[$] [$] [$] [$] [$]"). iIntros ([[| |n2]|]) "? ? Hv2 HT2'" => //.
    wp_op. iApply ("HΦ" with "[$] [$] [] [$]"). by case_bool_decide.
  Qed.

End typing.
