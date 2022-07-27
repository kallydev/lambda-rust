From iris.proofmode Require Import proofmode.
From lrust.typing Require Import typing array own.
From iris.prelude Require Import options.
From lrust.typing.lib Require Import panic.

Definition idx (sz : nat) : val :=
  λ: ["arr"; "i"],
    let: "off" := "i" * #sz in
    "arr" +ₗ  "off".

Section idx.
  Context `{!lrustGS Σ}.

  Lemma array_extract `{!lrustGS Σ} (n sz i : nat) vls (arr : loc):
      Forall (fun vl => List.length vl = sz) vls ->
      i < n ->
      List.length vls = n ->
      (arr ↦∗ concat vls ⊢ ∃ vl, ⌜ nth_error vls i = Some vl ⌝ ∗ shift_loc arr (i * sz) ↦∗ vl)%I.
  Proof.
    intro H. revert arr n i.
    induction H; simpl;
      iIntros (arr n i Hlt <-) "Harr"; first lia.
    rewrite heap_mapsto_vec_app.
    iDestruct "Harr" as "[Harr Harrp]".
    destruct i; simpl in *.
    - rewrite !Z.mul_0_l shift_loc_0.
      eauto.
    - iPoseProof (IHForall _ _ i with "Harrp") as (vl) "[%Hlkup Hm]";
        [ | reflexivity |]; first lia.
      iExists _; iSplit; first eauto.
      rewrite shift_loc_assoc H.
      replace (sz + i * sz) with (S i * sz) by lia.
      iFrame.
  Qed.

  Lemma idx_spec (n sz : nat) vls (i : nat) arr :
    Forall (fun vl => List.length vl = sz) vls ->
    i < n ->
    List.length vls = n ->
    {{{ arr ↦∗ concat vls }}}
      idx sz [ #arr; #i ]
      {{{ v, RET v; ∃ (l : loc) vl, ⌜ v = #l ⌝ ∗ ⌜ l = arr +ₗ i * sz ⌝ ∗ ⌜ nth_error vls i = Some vl ⌝ ∗ l ↦∗ vl}}}.
  Proof.
    iIntros (HForall Hlt Heq P) "Harr HP".
    wp_lam.
    wp_op.
    wp_let.
    wp_op.
    iApply "HP".
    iPoseProof (array_extract with "[Harr]") as (vl) "(%Hnth & Hoff)"; try eassumption; eauto.
    repeat iExists _.
    auto.
  Qed.

End idx.

Section array.
  Context `{!typeGS Σ}.

  Lemma type_idx_instr_own {E L} p m ty (i n : nat) :
    (i < n)%nat →
    ⊢ typed_instruction_ty E L [ p ◁ own_ptr m (array n ty) ] (idx ty.(ty_size) [ p ; #i ]%E) (own_ptr m ty).
  Proof.
    iIntros (Hlt tid qmax) "#LFT #HE Hna HL [Hp _]".
    wp_apply (wp_hasty with "Hp").
    iIntros (v Heq) "Hp".
    destruct v as [[ | l | ] |]; try done.
    wp_lam.
    wp_op.
    wp_let.
    iAssert (tctx_interp tid [ #l ◁ own_ptr m (array n ty)]) with "[Hp]" as "HT".
    - rewrite !tctx_interp_singleton tctx_hasty_val' //.
      simpl. auto.
    - iDestruct (llctx_interp_acc_noend with "HL") as "[HL HLclose]".
      iMod (tctx_access_own_array E L _ _ _ _ _ Hlt with "LFT HE HL HT") as "(HL & HT)".
      iDestruct ("HLclose" with "HL") as "HL".
      wp_op.
      iFrame.
      rewrite !tctx_interp_singleton //.
  Qed.

  Lemma type_idx_instr_uniq {E L} p ty (i n : nat) κ :
    (i < n)%nat →
    ⊢ typed_instruction_ty E L [ p ◁ &uniq{ κ } (array n ty) ] (idx ty.(ty_size) [ p ; #i ]%E) (&uniq{ κ } ty).
  Proof.
    iIntros (Hlt tid qmax) "#LFT #HE Hna HL [Hp _]".
    wp_apply (wp_hasty with "Hp").
    iIntros (v Heq) "Hp".
    destruct v as [[ | l | ] |]; try done.
    wp_lam.
    wp_op.
    wp_let.
    iAssert (tctx_interp tid [ #l ◁ &uniq{ κ } (array n ty)]) with "[Hp]" as "HT".
    - rewrite !tctx_interp_singleton tctx_hasty_val' //.
      simpl. auto.
    - iDestruct (llctx_interp_acc_noend with "HL") as "[HL HLclose]".
      iMod (tctx_access_uniq_array E L _ _ _ _ _ Hlt with "LFT HE HL HT") as "(HL & HT)".
      iDestruct ("HLclose" with "HL") as "HL".
      wp_op.
      iFrame.
      rewrite !tctx_interp_singleton //.
  Qed.

  Lemma type_idx_instr_shr {E L} p ty (i n : nat) κ :
    (i < n)%nat →
    ⊢ typed_instruction_ty E L [ p ◁ &shr{ κ } (array n ty) ] (idx ty.(ty_size) [ p ; #i ]%E) (&shr{ κ } ty).
  Proof.
    iIntros (Hlt tid qmax) "#LFT #HE Hna HL [Hp _]".
    wp_apply (wp_hasty with "Hp").
    iIntros (v Heq) "Hp".
    destruct v as [[ | l | ] |]; try done.
    wp_lam.
    wp_op.
    wp_let.
    iAssert (tctx_interp tid [ #l ◁ &shr{ κ } (array n ty)]) with "[Hp]" as "HT".
    - rewrite !tctx_interp_singleton tctx_hasty_val' //.
      simpl. auto.
    - iDestruct (llctx_interp_acc_noend with "HL") as "[HL HLclose]".
      iMod (tctx_access_shr_array E L _ _ _ _ _ Hlt with "LFT HE HL HT") as "(HL & HT)".
      iDestruct ("HLclose" with "HL") as "HL".
      wp_op.
      iFrame.
      rewrite !tctx_interp_singleton //.
  Qed.

  Definition idx_unwrap (n : nat) (ty : type) : val :=
    fn: ["arr"; "i"] :=
      let: "arr'" := ! "arr" in
      let: "i'" := !"i" in
      delete [ #1; "arr" ];; delete [ #1; "i" ];;
      let: "bound" := if: #0 ≤ "i'" then "i'" < #n else #false in
      if: "bound"
      then
        let: "off" := "i'" * #ty.(ty_size) in
        letalloc: "r" <- "arr'" +ₗ  "off"
        in return: [ "r" ]
      else
        let: "panic" := panic in
        letcall: "emp" := "panic" [] in
          case: !"emp" of [].

  Lemma idx_unwrap_type n ty `{!TyWf ty} :
    typed_val (idx_unwrap n ty) (fn(∀ α, ∅; &uniq{α} (array n ty), int) → &uniq{α}ty).
  Proof.
    intros E L. iApply type_fn.
    { auto. }
    iIntros "/= !>".
    iIntros (α ϝ ret p).
    inv_vec p => arr idx. simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (arr'); simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (i'); simpl_subst.
    iApply type_delete; [solve_typing..|].
    iApply type_delete; [solve_typing..|].
    iIntros (tid qmax) "#LFT #HE Hna HL HC (#Hidx & Harr & _)".
    rewrite !tctx_hasty_val.
    destruct i' as [[| |i']|]; try done.
    wp_op.
    rewrite bool_decide_decide.
    destruct (decide (0 ≤ i')) as [Hpos|Hneg]; last first.
    { wp_case. wp_let. wp_case.
      iApply (type_type _ _ _ []
            with "[] LFT HE Hna HL HC [-]"); last first.
      { rewrite tctx_interp_nil. done. }
      iApply type_let.
      { apply panic_type. }
      { solve_typing. }
      iIntros (panic). simpl_subst.
      iApply (type_letcall ()); [solve_typing..|].
      iIntros (r'). simpl_subst.
      iApply type_case_own; solve_typing.
    }

    destruct (Z_of_nat_complete _ Hpos) as [i ->]. clear Hpos.
    wp_case. wp_op.
    iDestruct (uniq_is_ptr with "Harr") as % [l ?]. simplify_eq.
    wp_op.
    rewrite bool_decide_decide.
    destruct (decide (i + 1 ≤ n)) as [Hle|Hgt].
    {
      wp_let. wp_case.
      repeat wp_op.
      wp_let.
      iApply (type_type _ _ _ [(#i)%E ◁ int; #l ◁ &uniq{α} (array n ty) ]
            with "[] LFT HE Hna HL HC [-]"); last first.
      {
        rewrite 2!tctx_interp_cons !tctx_hasty_val' //.
        iFrame. auto.
      }
      iApply (type_letalloc_1 (&uniq{α}ty) _ _ []); auto.
      - unfold tctx_extract_hasty.
        etransitivity.
        + apply contains_tctx_incl.
          apply singleton_submseteq_l.
          apply elem_of_list_further.
          constructor.
        + apply tctx_access_uniq_array.
          lia.
      - iIntros (r). simpl_subst.
        iApply type_jump; [solve_typing.. |].
        reflexivity.
    }

    wp_let. wp_case.
    iApply (type_type _ _ _ []
             with "[] LFT HE Hna HL HC [-]"); last first.
    { rewrite tctx_interp_nil. done. }
    iApply type_let.
    { apply panic_type. }
    { solve_typing. }
    iIntros (panic). simpl_subst.
    iApply (type_letcall ()); [solve_typing..|].
    iIntros (r'). simpl_subst.
    iApply type_case_own; solve_typing.
  Qed.

  Lemma idx_unwrap_spec `{!lrustGS Σ} (n : nat) ty (i : nat) (arr larr li : loc) (vls : list (list val)) E  P (ret : val):
      Forall (fun vl => List.length vl = ty.(ty_size)) vls ->
      i < n ->
      List.length vls = n ->
      (∀ (l ll : loc) vl,
          {{{ ⌜ ll = larr +ₗ i * ty.(ty_size) ⌝ ∗ ⌜ nth_error vls i = Some vl ⌝ ∗ l ↦ #ll ∗ ll ↦∗ vl ∗ † l … 1 }}}
            ret [(#l)%E] @ E
            {{{ v, RET v; P v }}}) -∗
      {{{ arr ↦ # larr ∗ larr ↦∗ concat vls ∗ li ↦ #i ∗ † arr … 1 ∗ † li … 1 }}}
      idx_unwrap n ty [ ret; #arr; #li ] @ E
        {{{ v, RET v; P v }}}.
  Proof.
    iIntros (HF Hlt <-) "#Hret %Phi !> (Harr & Hlarr & Hli & Farr & Fli) HPhi".
    wp_rec.
    do 2 (wp_read; wp_let).
    wp_apply (wp_delete _ _ _ [LitV (LitLoc larr)] with "[Harr Farr]"); auto.
    { rewrite heap_mapsto_vec_singleton //; iFrame. }
    iIntros "_". wp_seq.
    wp_apply (wp_delete _ _ _ [(#i : val)] with "[Hli Fli]"); auto.
    { rewrite heap_mapsto_vec_singleton //; iFrame. }
    iIntros "_". wp_seq.
    wp_op.
    rewrite bool_decide_decide.
    rewrite decide_True; last lia.
    wp_case.
    repeat wp_op.
    rewrite bool_decide_decide.
    rewrite decide_True; last lia.
    wp_let. wp_case.
    wp_op.
    wp_let.
    wp_apply (wp_new); auto; first lia.
    iIntros (r) "[Hkill Hr]".
    wp_let.
    wp_op.
    rewrite heap_mapsto_vec_singleton.
    wp_write.
    iDestruct (array_extract _ _ _ _ larr HF Hlt with "[Hlarr]")
      as (vl) "[Hlkup Hp]"; eauto.
    iApply ("Hret" with "[-HPhi]"); last iFrame.
    iDestruct "Hkill" as "[Hkill | %Contra]"; last lia.
    iFrame. auto.
  Qed.

End array.
