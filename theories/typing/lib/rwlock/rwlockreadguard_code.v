From Coq.QArith Require Import Qcanon.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth csum frac agree.
From iris.bi Require Import fractional.
From lrust.lifetime Require Import at_borrow.
From lrust.typing Require Import typing.
From lrust.typing.lib.rwlock Require Import rwlock rwlockreadguard.
From gpfsl.gps Require Import middleware.
Set Default Proof Using "Type".

Section rwlockreadguard_functions.
  Context `{typeG Σ, rwlockG Σ}.

  (* Turning a rwlockreadguard into a shared borrow. *)
  Definition rwlockreadguard_deref : val :=
    funrec: <> ["x"] :=
      let: "x'" := !"x" in
      let: "r'" := !"x'" +ₗ #1 in
      letalloc: "r" <- "r'" in
      delete [ #1; "x"];; return: ["r"].

  Lemma rwlockreadguard_deref_type ty `{!TyWf ty} :
    typed_val rwlockreadguard_deref
      (fn(∀ '(α, β), ∅; &shr{α}(rwlockreadguard β ty)) → &shr{α} ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros ([α β] ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (x').
    iIntros (tid) "#LFT #HE Hna HL Hk HT". simpl_subst.
    rewrite tctx_interp_cons tctx_interp_singleton !tctx_hasty_val.
    iDestruct "HT" as "[Hx Hx']". destruct x' as [[|lx'|]|]; try done.
    iDestruct "Hx'" as (l') "#[Hfrac Hshr]".
    iMod (lctx_lft_alive_tok α with "HE HL") as (qα) "(Hα & HL & Hclose)"; [solve_typing..|].
    iMod (frac_bor_acc with "LFT Hfrac Hα") as (qlx') "[H↦ Hcloseα]". done.
    rewrite heap_mapsto_vec_singleton. wp_read. wp_op. wp_let.
    iMod ("Hcloseα" with "[$H↦]") as "Hα". iMod ("Hclose" with "Hα HL") as "HL".
    iDestruct (lctx_lft_incl_incl α β with "HL HE") as "#Hαβ"; [solve_typing..|].
    iApply (type_type _ _ _ [ x ◁ box (&shr{α}(rwlockreadguard β ty));
                              #(l' +ₗ 1) ◁ &shr{α}ty]
      with "[] LFT HE Hna HL Hk"); first last.
    { rewrite tctx_interp_cons tctx_interp_singleton tctx_hasty_val tctx_hasty_val' //.
      iFrame. iApply (ty_shr_mono with "[] Hshr"). iApply lft_incl_glb; first done.
      by iApply lft_incl_refl. }
    iApply (type_letalloc_1 (&shr{α}ty)); [solve_typing..|].
    iIntros (r). simpl_subst. iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.

  (* Dropping a rwlockreadguard and releasing the corresponding lock. *)
  Definition rwlockreadguard_drop : val :=
    funrec: <> ["x"] :=
      let: "x'" := !"x" in
    withcont: "loop":
      "loop" []
    cont: "loop" [] :=
      let: "n" := !ʳˡˣ"x'" in
      if: CAS "x'" "n" ("n" - #1) Relaxed Relaxed AcqRel then
        delete [ #1; "x"];;
        let: "r" := new [ #0] in return: ["r"]
      else "loop" [].

  Lemma rwlockreadguard_drop_type ty `{!TyWf ty} :
    typed_val rwlockreadguard_drop (fn(∀ α, ∅; rwlockreadguard α ty) → unit).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (x'). simpl_subst.
    iApply (type_cont [] [ϝ ⊑ₗ []] (λ _, [x ◁ _; x' ◁ _]));
      [iIntros (loop)|iIntros "/= !#"; iIntros (loop arg); inv_vec arg];
      simpl_subst.
    { iApply type_jump; solve_typing. }
    iIntros (tid) "#LFT #HE Hna HL Hk HT".
    rewrite tctx_interp_cons tctx_interp_singleton !tctx_hasty_val.
    iDestruct "HT" as "[Hx Hx']".
    destruct x' as [[|lx'|]|]; try done. simpl.
    iDestruct "Hx'" as (ν q γs β) "(Hx' & #Hαβ & Hν & H◯ & H† & Hinv)".
    iDestruct "Hinv" as (γ tyO tyS) "(R & (EqO & EqS) & #Hinv)".
    iDestruct "R" as (vR) "R".
    iMod (lctx_lft_alive_tok α with "HE HL") as (qα) "(Hα & HL & Hclose)"; [solve_typing..|].
    iMod (lft_incl_acc with "Hαβ Hα") as (qβ) "[Hβ Hcloseα]". done.
    wp_bind (!ʳˡˣ#lx')%E.
    iMod (at_bor_acc with "LFT Hinv Hβ") as (Vb) "[INV Hcloseβ]"; [done..|].
    iDestruct (GPS_SWSharedReader_RawReader with "R") as "#RR".
    iApply (GPS_SWRawReader_read with "[$RR $INV]"); [solve_ndisj|by left|..].
    { iNext. iIntros (? _). iLeft.
      iIntros "!>" (?). by iApply rwlock_interp_duplicable. }
    iNext. iIntros ([] v') "(_ & _ & INV & Int)".
    iDestruct (rwlock_interp_read_acq with "Int") as (st2) "Int".
    iDestruct "Int" as %?. subst v'.
    iMod ("Hcloseβ" with "INV") as "Hβ".
    iModIntro. wp_let. wp_op. wp_bind (CAS _ _ _ _ _ _).
    iMod (at_bor_acc with "LFT Hinv Hβ") as (Vb') "[INV Hcloseβ]"; [done..|].
    set P : vProp Σ := (rwown γs (reading_st q ν) ∗ (q).[ν])%I.
    set Q : () → vProp Σ := (λ _, True)%I.
    set R : () → lit → vProp Σ := (λ _ _, True)%I.
    set T : () → () → vProp Σ :=
      (λ _ _,
      □ (∀ κ q0 E0, ⌜lftE ⊆ E0⌝ -∗ &{κ} tyO -∗ (q0).[κ] ={E0}=∗ □ tyS κ ∗ (q0).[κ]) ∗
      ∃ ν q' st2, (q').[ν] ∗
        rwown γs (st_global st2) ∗
       □ tyS (β ⊓ ν) ∗
       □ ((1).[ν] ={↑lftN ∪ ↑histN,↑histN}▷=∗ [†ν]))%I.
    iApply (GPS_SWSharedWriter_CAS_int_strong (rwlock_interp γs β tyO tyS) _
              rwlock_noCAS _ _ _ _ #(Z_of_rwlock_st st2 - 1) () _ _ _
              P T Q R _ Vb' _ (⊤ ∖ ↑rwlockN)
              with "[$R $INV H◯ Hν]");
      [done|solve_ndisj|by left|done|by left|by right|iSplitL ""; last iSplitL ""|..].
    { iIntros "!> !>" (???). by iApply rwlock_interp_comparable. }
    { iIntros "!> !>" (???). by iApply rwlock_interp_duplicable. }
    { simpl. iSplitR "H◯ Hν"; last iFrame "∗".
      iNext. iIntros ([] _). iSplit; [|by iIntros (?) "_ _"]. iSplitL "".
      - iIntros "(H◯ & Hν)". iDestruct 1 as (st2') "[Eqst [g INT]]".
        iDestruct "Eqst" as %Eqst.
        iDestruct (rwown_global_reading_st with "g H◯") as %[q' [n Eqst2']].
        subst st2'. iDestruct 1 as (?) "[_ #Share]".
        iExists (). rewrite Eqst /=. iSplitL ""; [done|].
        admit.
      - iIntros ([] _) "T W R". iSplitL ""; [done|].


    wp_read.
    iMod ("Hcloseβ" with "[H↦ INV]") as "Hβ"; first by iExists _; iFrame.
    iModIntro. wp_let. wp_op. wp_bind (CAS _ _ _).
    iMod (at_bor_acc_tok with "LFT Hinv Hβ") as "[INV Hcloseβ]"; [done..|].
    iDestruct "INV" as (st') "(Hlx & >H● & Hst)".
    destruct (decide (Z_of_rwlock_st st = Z_of_rwlock_st st')) as [->|?].
    + iAssert (|={⊤ ∖ ↑rwlockN,⊤ ∖ ↑rwlockN ∖ ↑lftN}▷=>
               (lx' ↦ #(Z_of_rwlock_st st'-1) ==∗ rwlock_inv tid lx' γ β ty))%I
        with "[H● H◯ Hx' Hν Hst H†]" as "INV".
      { iDestruct (own_valid_2 with "H● H◯") as %[[[=]| (? & st0 & [=<-] & -> & [Heq|Hle])]
           %option_included Hv]%auth_valid_discrete_2.
        - destruct st0 as [|[[agν q']n]|]; try by inversion Heq. revert Heq. simpl.
          intros [[EQ <-%leibniz_equiv]%(inj2 pair) <-%leibniz_equiv]
                 %(inj Cinr)%(inj2 pair).
          iDestruct "Hst" as (ν' q') "(>EQν & _ & Hh & _ & >Hq & >Hν')".
          rewrite -EQ. iDestruct "EQν" as %<-%(inj to_agree)%leibniz_equiv.
          iCombine "Hν" "Hν'" as "Hν". iDestruct "Hq" as %->.
          iApply (step_fupd_mask_mono (↑lftN ∪ (⊤ ∖ ↑rwlockN ∖ ↑lftN)));
            last iApply (step_fupd_mask_frame_r _ ∅); [try set_solver..|];
            [apply union_least; solve_ndisj|].
          iMod ("H†" with "Hν") as "H†". iModIntro. iNext. iMod "H†".
          iMod ("Hh" with "H†") as "Hb". iIntros "!> Hlx". iExists None. iFrame.
          iApply (own_update_2 with "H● H◯"). apply auth_update_dealloc.
          rewrite -(right_id None op (Some _)). apply cancel_local_update_unit, _.
        - iApply step_fupd_intro. set_solver. iNext. iIntros "Hlx".
          apply csum_included in Hle.
          destruct Hle as [|[(?&?&[=]&?)|(?&[[agν q']n]&[=<-]&->&Hle%prod_included)]];
            [by subst|].
          destruct Hle as [[Hag [q0 Hq]]%prod_included Hn%pos_included].
          iDestruct "Hst" as (ν' q'') "(EQν & H†' & Hh & Hshr & Hq & Hν')".
          iDestruct "EQν" as %EQν. revert Hag Hq. rewrite /= EQν to_agree_included.
          intros <-%leibniz_equiv ->%leibniz_equiv.
          iExists (Some (Cinr (to_agree ν, q0, Pos.pred n))).
          iSplitL "Hlx"; first by destruct n.
          replace (q ⋅ q0 + q'')%Qp with (q0 + (q + q''))%Qp by
              by rewrite (comm _ q q0) assoc. iCombine "Hν" "Hν'" as "Hν".
          iSplitL "H● H◯"; last by eauto with iFrame.
          iApply (own_update_2 with "H● H◯"). apply auth_update_dealloc.
          assert (n = 1%positive ⋅ Pos.pred n) as EQn.
          { rewrite pos_op_plus -Pplus_one_succ_l Pos.succ_pred // =>?. by subst. }
          rewrite {1}EQn -{1}(agree_idemp (to_agree _)) -2!pair_op -Cinr_op Some_op.
          apply (cancel_local_update_unit (reading_st q ν)) , _. }
      iApply (wp_step_fupd with "INV"). done. set_solver.
      iApply (wp_cas_int_suc with "Hlx"); try done. iNext. iIntros "Hlx INV !>".
      iMod ("INV" with "Hlx") as "INV". iMod ("Hcloseβ" with "[$INV]") as "Hβ".
      iMod ("Hcloseα" with "Hβ") as "Hα". iMod ("Hclose" with "Hα HL") as "HL".
      iModIntro. wp_if.
      iApply (type_type _ _ _ [ x ◁ box (uninit 1)]
              with "[] LFT HE Hna HL Hk"); first last.
      { rewrite tctx_interp_singleton tctx_hasty_val //. }
      iApply type_delete; [solve_typing..|].
      iApply type_new; [solve_typing..|]. iIntros (r). simpl_subst.
      iApply type_jump; solve_typing.
    + iApply (wp_cas_int_fail with "Hlx"); try done. iNext. iIntros "Hlx".
      iMod ("Hcloseβ" with "[Hlx H● Hst]") as "Hβ". by iExists _; iFrame.
      iMod ("Hcloseα" with "Hβ") as "Hα". iMod ("Hclose" with "Hα HL") as "HL".
      iModIntro. wp_if.
      iApply (type_type _ _ _ [ x ◁ box (uninit 1); #lx' ◁ rwlockreadguard α ty]
              with "[] LFT HE Hna HL Hk"); first last.
      { rewrite tctx_interp_cons tctx_interp_singleton tctx_hasty_val
                tctx_hasty_val' //=; simpl. auto 10 with iFrame. }
      iApply type_jump; solve_typing.
  Qed.
End rwlockreadguard_functions.
