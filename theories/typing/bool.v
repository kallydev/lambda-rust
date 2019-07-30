From iris.proofmode Require Import tactics.
From lrust.typing Require Export type.
From lrust.typing Require Import programs.
Set Default Proof Using "Type".

Section bool.
  Context `{!typeG Σ}.

  Program Definition bool : type :=
    {| st_own tid vl :=
         match vl return _ with
         | [ #(LitInt (0|1))] => True
         | _ => False
         end%I |}.
  Next Obligation. intros ? [|[[| |[|[]|]]|] []]; auto. Qed.
  Next Obligation. intros ? [|[[| |[|[]|]]|] []]; apply _. Qed.

  Global Instance bool_wf : TyWf bool := { ty_lfts := []; ty_wf_E := [] }.

  Global Instance bool_send : Send bool.
  Proof. done. Qed.
End bool.

Section typing.
  Context `{!typeG Σ}.

  Lemma type_bool (b : Datatypes.bool) : typed_val #b bool.
  Proof.
    iIntros (E L Φ tid ?) "_ _ Htl HL ? HΦ". iApply wp_value.
    iApply ("HΦ" with "[$] [$] [] [$]"). by destruct b.
  Qed.

  Lemma type_if E L C T T' T1 T1' e1 e2 p:
    typed_val_expr E L T1 p bool T1' →
    tctx_extract_ctx E L T1 T T' →
    typed_body E L C (T1' ++ T') e1 -∗ typed_body E L C (T1' ++ T') e2 -∗
    typed_body E L C T (if: p then e1 else e2).
  Proof.
    unfold tctx_extract_ctx => Hp ->. iIntros "He1 He2".
    iIntros (tid) "#LFT #HE Htl HL HC HT".
    rewrite tctx_interp_app. iDestruct "HT" as "[HT1 HT']".
    wp_bind p. iApply (Hp with "[$] [$] [$] [$] [$]").
    iIntros ([[| |[|[]|]]|]) "Htl HL ? HT" => //; wp_case.
    - iApply ("He2" with "LFT HE Htl HL HC [$HT $HT']").
    - iApply ("He1" with "LFT HE Htl HL HC [$HT $HT']").
  Qed.
End typing.
