From Coq.QArith Require Import Qcanon.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth csum frac agree.
From iris.bi Require Import fractional.
From lrust.lifetime Require Import at_borrow.
From lrust.typing Require Import typing.
From lrust.typing.lib.rwlock Require Import rwlock rwlockreadguard.
From gpfsl.gps Require Import middleware protocols.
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
    iDestruct "Hx'" as (ν q γs β) "(#Hx' & #Hαβ & Hν & H◯ & #H† & Hinv)".
    iDestruct "Hinv" as (γ tyO tyS) "(R & (#EqO & #EqS & _) & #Hinv)".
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
    iApply (GPS_SWSharedWriter_CAS_int_strong (rwlock_interp γs β tyO tyS) _
              rwlock_noCAS _ _ _ _ #(Z_of_rwlock_st st2 - 1) () _ _ _
              P Q R _ Vb' _ ∅ with "[$R $INV H◯ Hν]");
      [solve_ndisj|solve_ndisj|by left|done|by left|by right
      |iSplitL ""; last iSplitL ""|..].
    { iIntros "!> !>" (???). by iApply rwlock_interp_comparable. }
    { iIntros "!> !>" (???). by iApply rwlock_interp_duplicable. }
    { simpl. iSplitR "H◯ Hν"; last iFrame "∗".
      iIntros ([] _). iSplit; [|by iIntros "!>" (?) "_ _"].
      iIntros "(H◯ & Hν) INT". iDestruct 1 as (?) "[_ #Share]".
      iDestruct "INT" as (st2') "[>Eqst [>H● INT]]". iDestruct "Eqst" as %Eqst.
      iDestruct (rwown_global_reading_st with "H● H◯") as %[q' [n [Eqst2' CASE]]].
      subst st2'. simpl in Eqst. iExists (). rewrite Eqst /=. iSplitL ""; [done|].
      iDestruct "INT" as "[$ INT]".
      iDestruct "INT" as (qr) "(_ & Hh & #Hshr & >Hqrq' & >Hqr & Rm)".
      iDestruct "Hqrq'" as %Hqrq'. iCombine "Hν" "Hqr" as "Hν".
      destruct CASE as [[??]|[[q0 ?] Eqn]]; [subst q' n|subst q'].
      - rewrite Hqrq'. iMod (rwown_update_read_dealloc_1 with "H● H◯") as "H●".
        iIntros "!> W R".
        iApply (step_fupd_mask_mono (↑lftN ∪ ↑histN) _ _ (↑histN));
          [solve_ndisj|apply union_least; solve_ndisj|..].
        iMod ("H†" with "Hν") as "Hν". iIntros "!> !>". iMod "Hν".
        iMod ("Hh" with "Hν") as "Hb". iModIntro.
        inversion Eqst as [Eqst1]. rewrite Eqst1 /=. iSplitL""; [done|].
        iSplitR ""; iExists None; [|by iFrame "Share"]. iSplitL ""; [done|].
        iFrame "H● Hb W". iDestruct "Rm" as (?) "Rm".
        iDestruct (GPS_SWSharedReaders_join with "R Rm") as "R".
        rewrite Hqrq'. by iExists _.
      - inversion Eqst as [Eqst1]. rewrite Eqn Qp_plus_comm Eqst1.
        iMod (rwown_update_read_dealloc with "H● H◯") as "H●".
        iIntros "!> W R". iApply step_fupd_intro; [solve_ndisj|].
        iIntros "!>". iSplitL ""; [done|].
        have Eqn': (Z.pos n - 1) = Z.pos (Pos.pred n).
        { rewrite Pos2Z.inj_pred => // ?. by subst n. } rewrite Eqn'.
        iSplitR ""; iExists (Some (inr (ν, q0, Pos.pred n))); [|by iFrame "Share"].
        iSplitL ""; [done|]. iFrame "H● W".
        iExists (q + qr)%Qp. iFrame "H† Hh Hshr Hν".
        iSplitR "R Rm"; [by rewrite Qp_plus_assoc (Qp_plus_comm q0)|].
        iDestruct "Rm" as (?) "Rm".
        iDestruct (GPS_SWSharedReaders_join with "R Rm") as "R". by iExists _. }

    iNext. iIntros (b v' []) "(INV & _ & CASE)".
    iDestruct "CASE" as "[[[% %] _]|[[% NE] [R' [_ [H◯ Hν]]]]]".
    - subst b v'. iMod ("Hcloseβ" with "INV") as "Hβ".
      iMod ("Hcloseα" with "Hβ") as "Hα". iMod ("Hclose" with "Hα HL") as "HL".
      iModIntro. wp_if.
      iApply (type_type _ _ _ [ x ◁ box (uninit 1)]
              with "[] LFT HE Hna HL Hk"); first last.
      { rewrite tctx_interp_singleton tctx_hasty_val //. }
      iApply type_delete; [solve_typing..|].
      iApply type_new; [solve_typing..|]. iIntros (r). simpl_subst.
      iApply type_jump; solve_typing.
    - subst b. iMod ("Hcloseβ" with "INV") as "Hβ".
      iMod ("Hcloseα" with "Hβ") as "Hα". iMod ("Hclose" with "Hα HL") as "HL".
      iModIntro. wp_if.
      iApply (type_type _ _ _ [ x ◁ box (uninit 1); #lx' ◁ rwlockreadguard α ty]
              with "[] LFT HE Hna HL Hk"); first last.
      { rewrite tctx_interp_cons tctx_interp_singleton tctx_hasty_val
                tctx_hasty_val' //=; simpl.
        iFrame "Hx". iExists _,_,_,_. iFrame "Hx' Hαβ Hν H◯ H†".
        iExists _,_,_. iSplitL "R'"; [by iExists _|]. iFrame "EqO EqS Hinv".
        iExists _. by iFrame "RR". }
      iApply type_jump; solve_typing.
  Qed.
End rwlockreadguard_functions.
