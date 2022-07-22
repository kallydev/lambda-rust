From iris.proofmode Require Import proofmode.
From lrust.typing Require Import typing option.
From iris.prelude Require Import options.
From lrust.typing.lib Require Import panic.

Section array.
  Context `{!typeGS Σ}.

  Definition option_unwrap τ : val :=
    fn: ["o"] :=
      case: !"o" of
              [ let: "panic" := panic in
                letcall: "emp" := "panic" [] in
                  case: !"emp" of [];

                letalloc: "r" <-{τ.(ty_size)} !("o" +ₗ #1) in
                  delete [ #(S τ.(ty_size)); "o"];;
                  return: ["r"]].

  Lemma option_unwrap_type (τ : type) `{!TyWf τ} :
    typed_val (option_unwrap τ) (fn(∅; option τ) → τ).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !>".
      iIntros ([] ϝ ret p). inv_vec p=>o. simpl_subst.
    iApply type_case_own; [solve_typing|]. constructor; last constructor; last constructor.
    + right. iApply type_let; [iApply panic_type|solve_typing|].
        iIntros (panic). simpl_subst.
      iApply (type_letcall ()); [solve_typing..|]. iIntros (r). simpl_subst.
      iApply type_case_own; solve_typing.
    + left. iApply type_letalloc_n; [solve_typing..|]. iIntros (r). simpl_subst.
      iApply (type_delete (Π[uninit _;uninit _;uninit _])); [solve_typing..|].
      iApply type_jump; solve_typing.
  Qed.


  Definition idx_unwrap (n : nat) (ty : type) : val :=
    fn: ["arr"; "i"] :=
      let: "r" := new [ #1 ] in
      let: "arr'" := ! "arr" in
      let: "i'" := !"i" in
      delete [ #1; "arr" ];; delete [ #1; "i" ];;
      let: "bound" := if: #0 ≤ "i'" then "i'" < #n else #false in
      if: "bound"
      then
        "r" <- "arr'" +ₗ  ("i'" * #ty.(ty_size));;
        return: [ "r" ]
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
    iApply type_new; [solve_typing..|]. iIntros (r); simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (arr'); simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (i'); simpl_subst.
    iApply type_delete; [solve_typing..|].
    iApply type_delete; [solve_typing..|].
    iIntros (tid qmax) "#LFT #HE Hna HL HC (#Hidx & Harr & Hr & _)".
    rewrite !tctx_hasty_val [[arr']]lock.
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
    iDestruct (uniq_is_ptr with "Harr") as % [l ?].
    unlock in H. simplify_eq.
    wp_op.
    rewrite bool_decide_decide.
    destruct (decide (i + 1 ≤ n)) as [Hle|Hgt].
    {
      wp_let. wp_case.
      repeat wp_op.
      iDestruct (ownptr_uninit_own with "Hr") as (lr vr) "(% & Hr & Hr†)".
      subst r. inv_vec vr=>?. rewrite heap_mapsto_vec_singleton.
      wp_write.
      iApply (type_type _ _ _ [(#lr)%E ◁ &uniq{α} ty; #i ◁ int; #l ◁ &uniq{α} (array n ty) ]
            with "[] LFT HE Hna HL HC [-]"); last first.
      { rewrite 2!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val' //.
        unlock. simpl. iFrame.

      }
      iApply type_assign; [solve_typing..|].

      iApply type_jump; try solve_typing.
      simpl.
    }

    bor
    uniq_bor

    iDestruct "Harr" as (m) "[Hghost Hmem]".
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "(Hβ & HL & Hclose)"; [solve_typing..|].
    iMod (frac_bor_acc with "LFT Hmem Hβ") as (qβ') "[>Hn'↦ Hcloseβ]"; first done.
    rewrite !heap_mapsto_vec_singleton.
    wp_read.
    iMod ("Hcloseβ" with "Hn'↦") as "Hβ".
    wp_op.
    rewrite bool_decide_decide.
    destruct (decide (i + 1 ≤ m)) as [Hle|Hoob]; last first.
    { wp_let. wp_case.
      iMod ("Hclose" with "Hβ HL") as "HL".
      iApply (type_type _ _ _ [ r ◁ box (uninit 2) ]
            with "[] LFT HE Hna HL Hk [-]"); last first.
      { rewrite tctx_interp_singleton tctx_hasty_val. done. }
      iApply (type_sum_unit (option (brandidx _))); [solve_typing..|].
      iApply type_jump; solve_typing. }
    wp_let. wp_case.
    iApply fupd_wp.
    iMod (at_bor_acc_tok with "LFT Hghost Hβ") as "[>Hidx Hcloseg]"; [solve_ndisj..|].
    iDestruct "Hidx" as (γ) "(#Hidx & Hown)".
    iAssert (|==> own γ (● (MaxNat m)) ∗ own γ (◯ (MaxNat m)))%I with "[Hown]" as "> [Hown Hlb]".
    { rewrite -own_op. iApply (own_update with "Hown"). apply auth_update_alloc.
      by apply max_nat_local_update. }
    iMod ("Hcloseg" with "[Hown]") as "Hβ".
    { iExists _. eauto with iFrame. }
    iMod ("Hclose" with "Hβ HL") as "HL".
    iApply (type_type _ _ _ [ r ◁ box (uninit 2); #i ◁ brandidx _ ]
            with "[] LFT HE Hna HL Hk [-]"); last first.
      { rewrite tctx_interp_cons tctx_interp_singleton tctx_hasty_val. iFrame.
        rewrite tctx_hasty_val'; last done.
        iExists _. iSplit; last done.
        iExists _. iFrame "Hidx".
        iApply base_logic.lib.own.own_mono; last done.
        apply: auth_frag_mono. apply max_nat_included. simpl. lia. }
    iApply (type_sum_assign (option (brandidx _))); [solve_typing..|].
    iApply type_jump; solve_typing.


    iDestruct (shr_is_ptr with "Hm") as %[lm ?]. simplify_eq.
    iDestruct (shr_is_ptr with "Hn") as %[ln ?]. simplify_eq.
    simpl in *.
    iDestruct "Hm" as (m) "[Hm Hmidx]".
    iDestruct "Hn" as (n) "[Hnidx Hn]".
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "((Hβ1 & Hβ2 & Hβ3) & HL & Hclose)"; [solve_typing..|].
    iMod (frac_bor_acc with "LFT Hn Hβ1") as (qβn) "[>Hn↦ Hcloseβ1]"; first solve_ndisj.
    iMod (frac_bor_acc with "LFT Hm Hβ2") as (qβm) "[>Hm↦ Hcloseβ2]"; first solve_ndisj.
    rewrite !heap_mapsto_vec_singleton.
    wp_read.
    wp_op.
    wp_read.
    wp_op.
    wp_case.
    iApply fupd_wp.
    iMod (at_bor_acc_tok with "LFT Hnidx Hβ3") as "[>Hnidx Hcloseβ3]"; [solve_ndisj..|].
    iDestruct (brandinv_brandidx_lb with "Hnidx Hmidx") as %Hle.
    iMod ("Hcloseβ3" with "Hnidx") as "Hβ3".
    iMod ("Hcloseβ2" with "Hm↦") as "Hβ2".
    iMod ("Hcloseβ1" with "Hn↦") as "Hβ1".
    iCombine "Hβ2 Hβ3" as "Hβ2".
    iMod ("Hclose" with "[$Hβ1 $Hβ2] HL") as "HL".
    rewrite bool_decide_true; last by lia.
    iApply (type_type _ _ _ []
            with "[] LFT HE Hna HL HC []"); last by rewrite tctx_interp_nil.
    iApply (type_new _); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_jump; solve_typing.



    iApply type_le.
    {

    }

    iApply type_bool.
    iApply type_if.
    {
      elem_of
    }
