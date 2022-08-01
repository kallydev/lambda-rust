From iris.proofmode Require Import proofmode.
From lrust.typing Require Export type.
From lrust.typing Require Import programs.
From iris.prelude Require Import options.

Section bool.
  Context `{!typeGS Σ}.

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

  Lemma bool_ty_own tid vl :
    bool.(ty_own) tid vl ⊣⊢ ⌜ vl = [ #0 ] \/ vl = [ #1 ] ⌝.
  Proof.
    iSplit; iIntros "H".
    - destruct vl as [| [ [ | | ] | ] [ ]]; simpl; auto;
        destruct n as [ | [ | | ] | ];
        auto.
    - iDestruct "H" as %[H|H];
        subst;
        auto.
  Qed.

End bool.

Section typing.
  Context `{!typeGS Σ}.

  Lemma type_bool_instr (b : Datatypes.bool) : typed_val #b bool.
  Proof.
    iIntros (E L tid ?) "_ _ $ $ _". iApply wp_value.
    rewrite tctx_interp_singleton tctx_hasty_val' //. by destruct b.
  Qed.

  Lemma type_if_instr E L T1 T2 T p e1 e2 :
    typed_instruction_ty E L T1 p bool -∗
    typed_instruction_ty E L T2 e1 T -∗
    typed_instruction_ty E L T2 e2 T -∗
    typed_instruction_ty E L (T1 ++ T2) (if: p then e1 else e2) T.
  Proof.
    iIntros "Hp He1 He2".
    iIntros (tid qmax) "#LFT #HE Hna HL HT".
    rewrite tctx_interp_app.
    iDestruct "HT" as "[HT1 HT2]".
    iDestruct ("Hp" $! tid qmax with "LFT HE Hna HL HT1") as "Hp".
    wp_bind p.
    wp_apply (wp_wand with "Hp").
    iIntros (b) "(Hna & HL & Hb)".
    rewrite tctx_interp_singleton.
    rewrite tctx_hasty_val.
    rewrite bool_ty_own.
    iDestruct "Hb" as %[Hb | Hb];
      inversion Hb; subst; wp_case.
    - iApply ("He2" with "LFT HE Hna HL HT2").
    - iApply ("He1" with "LFT HE Hna HL HT2").
  Qed.

  Lemma type_bool (b : Datatypes.bool) E L C T x e :
    Closed (x :b: []) e →
    (∀ (v : val), typed_body E L C ((v ◁ bool) :: T) (subst' x v e)) -∗
    typed_body E L C T (let: x := #b in e).
  Proof. iIntros. iApply type_let; [apply type_bool_instr|solve_typing|done]. Qed.

  Lemma type_if E L C T e1 e2 p:
    p ◁ bool ∈ T →
    typed_body E L C T e1 -∗ typed_body E L C T e2 -∗
    typed_body E L C T (if: p then e1 else e2).
  Proof.
    iIntros (Hp) "He1 He2". iIntros (tid qmax) "#LFT #HE Htl HL HC HT".
    iDestruct (big_sepL_elem_of _ _ _ Hp with "HT") as "#Hp".
    wp_bind p. iApply (wp_hasty with "Hp").
    iIntros ([[| |[|[]|]]|]) "_ H1"; try done; wp_case.
    - iApply ("He2" with "LFT HE Htl HL HC HT").
    - iApply ("He1" with "LFT HE Htl HL HC HT").
  Qed.

  Lemma type_if_gen' E L C T1 T2 e1 e2 p:
    typed_instruction_ty E L T1 p bool -∗
    typed_body E L C T2 e1 -∗ typed_body E L C T2 e2 -∗
    typed_body E L C (T1 ++ T2) (if: p then e1 else e2).
  Proof.
    iIntros "Hp He1 He2".
    iIntros (tid qmax) "#LFT #HE Hna HL HC HT".
    rewrite tctx_interp_app.
    iDestruct "HT" as "[HT1 HT2]".
    iDestruct ("Hp" $! tid qmax with "LFT HE Hna HL HT1") as "Hp".
    wp_bind p.
    wp_apply (wp_wand with "Hp").
    iIntros (b) "(Hna & HL & Hb)".
    rewrite tctx_interp_singleton.
    rewrite tctx_hasty_val.
    rewrite bool_ty_own.
    iDestruct "Hb" as %[Hb | Hb];
      inversion Hb; subst; wp_case.
    - iApply ("He2" with "LFT HE Hna HL HC HT2").
    - iApply ("He1" with "LFT HE Hna HL HC HT2").
  Qed.

  Lemma type_if_gen E L C T T1 T2 e1 e2 p:
    (⊢ typed_instruction_ty E L T1 p bool) ->
    tctx_extract_ctx E L T1 T T2 →
    typed_body E L C T2 e1 -∗ typed_body E L C T2 e2 -∗
    typed_body E L C T (if: p then e1 else e2).
  Proof.
    unfold tctx_extract_ctx.
    iIntros (Hp ->).
    iApply type_if_gen'.
    iApply Hp.
  Qed.

  Lemma type_if_if' E L C T1 T2 T e1 e2 x e p :
    Closed (x :b: []) e →
    typed_instruction_ty E L T1 (if: p then e1 else e2) T -∗
    (∀ (v : val), typed_body E L C ((v ◁ T) :: T2) (subst' x v e)) -∗
    typed_body E L C (T1 ++ T2) (let: x := if: p then e1 else e2 in e).
  Proof.
    iIntros (Hclose) "Hif He".
    iIntros (tid qmax) "#LFT #HE Hna HL HC HT".
    iApply (type_let' with "Hif He LFT HE Hna HL HC");
      auto.
  Qed.

  Lemma type_if_if E L T T' T1 T1' C e1 e2 x e p :
    Closed (x :b: []) e →
    (⊢ typed_instruction_ty E L T1 (if: p then e1 else e2) T1') →
    tctx_extract_ctx E L T1 T T' →
    (∀ v : val, typed_body E L C ((v ◁ T1') :: T') (subst' x v e)) -∗
    typed_body E L C T (let: x := if: p then e1 else e2 in e).
  Proof.
    unfold tctx_extract_ctx. iIntros (? Hif ->) "?". iApply type_if_if'; last done.
    iApply Hif.
  Qed.


End typing.
