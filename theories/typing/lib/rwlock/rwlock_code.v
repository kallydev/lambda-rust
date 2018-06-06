From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth csum frac agree.
From iris.bi Require Import fractional.
From lrust.lang Require Import memcpy.
From lrust.lifetime Require Import at_borrow.
From lrust.typing Require Import typing option.
From lrust.typing.lib.rwlock Require Import rwlock rwlockreadguard rwlockwriteguard.
From gpfsl.gps Require Import middleware protocols.
Set Default Proof Using "Type".

(** SYNCHRONIZATION CONDITIONS of rwlock *)
(*  ---> stands for Release-Acquire synchronization.
  write_unlock  --->  read_lock
  read_unlock   --->  read_lock
  read_unlock   --->  write_lock

  This leads to the following C11 implementation:
  - write_unlock uses a release write
  - read_lock uses an acquire CAS
  - write_lock uses an acquire CAS
  - read_unlock uses a release CAS *)

Section rwlock_functions.
  Context `{typeG Σ, rwlockG Σ}.

  (* Constructing a rwlock. *)
  Definition rwlock_new ty : val :=
    funrec: <> ["x"] :=
      let: "r" := new [ #(S ty.(ty_size))] in
      "r" +ₗ #0 <- #0;;
      "r" +ₗ #1 <-{ty.(ty_size)} !"x";;
       delete [ #ty.(ty_size) ; "x"];; return: ["r"].

  Lemma rwlock_new_type ty `{!TyWf ty} :
    typed_val (rwlock_new ty) (fn(∅; ty) → rwlock ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (_ ret ϝ arg). inv_vec arg=>x. simpl_subst.
    iApply (type_new (S ty.(ty_size))); [solve_typing..|].
    iIntros (r tid) "#LFT HE Hna HL Hk HT". simpl_subst.
    rewrite tctx_interp_cons tctx_interp_singleton !tctx_hasty_val.
    iDestruct "HT" as "[Hr Hx]". destruct x as [[|lx|]|]; try done.
    iDestruct "Hx" as "[Hx Hx†]". iDestruct "Hx" as (vl) "[Hx↦ Hx]".
    destruct r as [[|lr|]|]; try done. iDestruct "Hr" as "[Hr Hr†]".
    iDestruct "Hr" as (vl') "Hr". rewrite uninit_own.
    iDestruct "Hr" as "[Hr↦ >SZ]". destruct vl' as [|]; iDestruct "SZ" as %[=].
    rewrite heap_mapsto_vec_cons. iDestruct "Hr↦" as "[Hr↦0 Hr↦1]". wp_op.
    rewrite shift_loc_0. wp_write. wp_op. iDestruct (ty.(ty_size_eq) with "Hx") as %Hsz.
    wp_apply (wp_memcpy with "[$Hr↦1 $Hx↦]"); [done||lia..|].
    iIntros "[Hr↦1 Hx↦]". wp_seq.
    iApply wp_hist_inv; [done|iIntros "HI"].
    iApply (type_type _ _ _ [ #lx ◁ box (uninit (ty_size ty)); #lr ◁ box (rwlock ty)]
        with "[] LFT HE Hna HL Hk [-]"); last first.
    { rewrite tctx_interp_cons tctx_interp_singleton !tctx_hasty_val' //=. iFrame.
      iSplitL "Hx↦".
      - iExists _. rewrite uninit_own. auto.
      - iExists (_::_). rewrite heap_mapsto_vec_cons. iFrame. simpl. iFrame. auto. }
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.

  (* The other direction: getting ownership out of a rwlock.
     Note: as we ignore poisonning, this cannot fail. *)
  Definition rwlock_into_inner ty : val :=
    funrec: <> ["x"] :=
      let: "r" := new [ #ty.(ty_size)] in
      "r" <-{ty.(ty_size)} !("x" +ₗ #1);;
       delete [ #(S ty.(ty_size)) ; "x"];; return: ["r"].

  Lemma rwlock_into_inner_type ty `{!TyWf ty} :
    typed_val (rwlock_into_inner ty) (fn(∅; rwlock ty) → ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (_ ret ϝ arg). inv_vec arg=>x. simpl_subst.
    iApply (type_new ty.(ty_size)); [solve_typing..|].
    iIntros (r tid) "#LFT HE Hna HL Hk HT". simpl_subst.
    rewrite tctx_interp_cons tctx_interp_singleton !tctx_hasty_val.
    iDestruct "HT" as "[Hr Hx]". destruct x as [[|lx|]|]; try done.
    iDestruct "Hx" as "[Hx Hx†]".
    iDestruct "Hx" as ([|[[]|]vl]) "[Hx↦ [HI Hx]]"; try iDestruct "Hx" as ">[]".
    destruct r as [[|lr|]|]; try done. iDestruct "Hr" as "[Hr Hr†]".
    iDestruct "Hr" as (vl') "Hr". rewrite uninit_own heap_mapsto_vec_cons.
    iDestruct "Hr" as "[Hr↦ >%]". iDestruct "Hx↦" as "[Hx↦0 Hx↦1]". wp_op.
    iDestruct "Hx" as "[% Hx]". iDestruct (ty.(ty_size_eq) with "Hx") as %Hsz.
    wp_apply (wp_memcpy with "[$Hr↦ $Hx↦1]"); [done||lia..|].
    iIntros "[Hr↦ Hx↦1]". wp_seq.
    iApply (type_type _ _ _ [ #lx ◁ box (uninit (S (ty_size ty))); #lr ◁ box ty]
        with "[] LFT HE Hna HL Hk [-]"); last first.
    { rewrite tctx_interp_cons tctx_interp_singleton !tctx_hasty_val' //. iFrame.
      iSplitR "Hr↦ Hx".
      - iExists (_::_). rewrite heap_mapsto_vec_cons uninit_own -Hsz. iFrame. auto.
      - iExists vl. iFrame. }
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.

  Definition rwlock_get_mut : val :=
    funrec: <> ["x"] :=
      let: "x'" := !"x" in
      "x" <- "x'" +ₗ #1;;
      return: ["x"].

  Lemma rwlock_get_mut_type ty `{!TyWf ty} :
    typed_val rwlock_get_mut (fn(∀ α, ∅; &uniq{α} (rwlock ty)) → &uniq{α} ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (x'). simpl_subst.
    iIntros (tid) "#LFT HE Hna HL HC HT".
    rewrite tctx_interp_cons tctx_interp_singleton !tctx_hasty_val.
    iDestruct "HT" as "[Hx Hx']". destruct x' as [[|lx'|]|];  try iDestruct "Hx'" as "[]".
    iAssert (&{α} (⎡ hist_inv ⎤ ∗ ∃ (z : Z), lx' ↦ #z ∗ ⌜-1 ≤ z⌝) ∗
        (&uniq{α} ty).(ty_own) tid [ #(lx' +ₗ 1)])%I with "[> Hx']" as "[_ Hx']".
    { iApply bor_sep; [done..|]. iApply (bor_proper with "Hx'"). iSplit.
      - iIntros "[H1 H2]". iDestruct "H1" as "[? H1]".
        iDestruct "H1" as (z) "[??]". iDestruct "H2" as (vl) "[??]".
        iExists (_::_). rewrite heap_mapsto_vec_cons. iFrame. iFrame.
      - iIntros "H". iDestruct "H" as ([|[[| |z]|]vl]) "[H↦ [HI H]]"; try done.
        rewrite heap_mapsto_vec_cons. iFrame "HI".
        iDestruct "H" as "[H1 H2]". iDestruct "H↦" as "[H↦1 H↦2]".
        iSplitL "H1 H↦1"; eauto. iExists _. iFrame. }
    destruct x as [[|lx|]|]; try done. iDestruct "Hx" as "[Hx Hx†]".
    iDestruct "Hx" as (vl) "[Hx↦ Hx]". rewrite uninit_own. wp_op.
    iApply (type_type _ _ _
            [ #lx ◁ box (uninit 1); #(lx' +ₗ 1) ◁ &uniq{α}ty]
            with "[] LFT HE Hna HL HC [-]"); last first.
    { rewrite tctx_interp_cons tctx_interp_singleton !tctx_hasty_val' //. iFrame.
      iNext. iExists _. rewrite uninit_own. iFrame. }
    iApply type_assign; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.

  (* Acquiring a read lock. *)
  Definition rwlock_try_read : val :=
    funrec: <> ["x"] :=
      let: "r" := new [ #2 ] in
      let: "x'" := !"x" in
    withcont: "k":
    withcont: "loop":
      "loop" []
    cont: "loop" [] :=
      let: "n" := !ʳˡˣ"x'" in
        if: "n" ≤ #-1 then
          "r" <-{Σ none} ();;
          "k" []
        else
          if: CAS "x'" "n" ("n" + #1) Relaxed AcqRel Relaxed then
            "r" <-{Σ some} "x'";;
            "k" []
          else "loop" []
    cont: "k" [] :=
      delete [ #1; "x"];; return: ["r"].

  Lemma rwlock_try_read_type ty `{!TyWf ty} :
    typed_val rwlock_try_read
        (fn(∀ α, ∅; &shr{α}(rwlock ty)) → option (rwlockreadguard α ty)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_new; [solve_typing..|]. iIntros (r). simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (x'). simpl_subst.
    iApply (type_cont [] [ϝ ⊑ₗ []] (λ _, [x ◁ box (&shr{α}(rwlock ty));
                                            r ◁ box (option (rwlockreadguard α ty))]));
      [iIntros (k)|iIntros "/= !#"; iIntros (k arg); inv_vec arg];
      simpl_subst; last first.
    { iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing. }
    iApply (type_cont [] [ϝ ⊑ₗ []] (λ _, [x ◁ _; x' ◁ _; r ◁ _]));
      [iIntros (loop)|iIntros "/= !#"; iIntros (loop arg); inv_vec arg];
      simpl_subst.
    { iApply type_jump; solve_typing. }
    iIntros (tid) "#LFT #HE Hna HL Hk HT".
    rewrite 2!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val.
    iDestruct "HT" as "(Hx & Hx' & Hr)". destruct x' as [[|lx|]|]; try done.
    iDestruct "Hx'" as (β) "#[Hαβ Hinv]".
    iMod (lctx_lft_alive_tok α with "HE HL") as (qα) "(Hα & HL & Hclose)";
      [solve_typing..|].
    iMod (lft_incl_acc with "Hαβ Hα") as (qβ) "[Hβtok Hclose']". done.
    iDestruct (lft_tok_split_unit (qβ/2) (qβ/2) β with "[Hβtok]")
      as "[Hβtok1 Hβtok2]". { by rewrite Qp_div_2. }
    iDestruct "Hinv" as (γ γs tyO tyS) "((EqO & EqS & R) & Hinv)".
    iDestruct "R" as (vR) "R".
    wp_bind (!ʳˡˣ(LitV lx))%E.
    iMod (at_bor_acc with "LFT Hinv Hβtok1") as (Vb) "[INV Hclose'']"; [done..|].
    iApply (GPS_SWRawReader_read with "[$R $INV]"); [solve_ndisj|by left|..].
    { iNext. iIntros (? _). iLeft.
      iIntros "!>" (?). by iApply rwlock_interp_duplicable. }
    iNext. iIntros ([] v') "(_ & #R' & INV & Int)".
    iDestruct (rwlock_interp_read_acq with "Int") as (st') "Int".
    iDestruct "Int" as %?. subst v'.
    iMod ("Hclose''" with "INV") as "Hβtok1".
    iModIntro. wp_let. wp_op; case_bool_decide as Hm1; wp_if.
    - iDestruct (monPred_objectively_elim with "Hβtok2") as "Hβtok2".
      iMod ("Hclose'" with "[$]") as "Hα". iMod ("Hclose" with "Hα HL") as "HL".
      iApply (type_type _ _ _
              [ x ◁ box (&shr{α}(rwlock ty)); r ◁ box (uninit 2) ]
              with "[] LFT HE Hna HL Hk"); first last.
      { rewrite tctx_interp_cons tctx_interp_singleton !tctx_hasty_val. iFrame. }
      iApply (type_sum_unit (option $ rwlockreadguard α ty));
        [solve_typing..|]; first last.
      simpl. iApply type_jump; solve_typing.
    - wp_op. wp_bind (CAS _ _ _ _ _ _).
      iMod (at_bor_acc with "LFT Hinv Hβtok1") as (Vb') "[INV Hclose'']"; [done..|].
      set Q : () → vProp Σ :=
        (λ _, (qβ / 2).[β] ∗
              (∃ qν ν, (qν).[ν] ∗
                 tyS (β ⊓ ν) ∗
                 rwown γs (reading_st qν ν) ∗
                 ((1).[ν] ={↑lftN ∪ ↑histN,↑histN}▷=∗ [†ν])))%I.
      set R : () → lit → vProp Σ := (λ _ _, True)%I.
      set P : vProp Σ := (<obj> (qβ / 2).[β])%I.
      set T : () → () → vProp Σ :=
        (λ _ _, (qβ / 2).[β] ∗
        ∃ ν n q q',
          ([†ν] ={↑lftN ∪ ↑histN}=∗ &{β} tyO) ∗
          (q').[ν] ∗
          GPS_SWSharedReader lx (() : unitProtocol) #(Z.pos n) q' γ ∗
          rwown γs (st_global (Some (inr (ν, (q + q' / 2)%Qp, (n + 1)%positive)))) ∗
          rwown γs (reading_st (q' / 2) ν))%I.
      iMod (rel_True_intro True%I tid with "[//]") as "#rTrue".
      iApply (GPS_SWSharedWriter_CAS_int (rwlock_interp γs β tyO tyS) _
                rwlock_noCAS _ _ _ (Z_of_rwlock_st st') #(Z_of_rwlock_st st' + 1)
                () _ _ P T Q R _ Vb' _ (⊤ ∖ ↑rwlockN)
        with "[$R' $INV Hβtok2 rTrue]");
        [done|solve_ndisj|by left|done|by right
        |by left|iSplitL ""; last iSplitL ""|..].
      { iIntros "!> !>" (???). by iApply rwlock_interp_comparable. }
      { iIntros "!> !>" (???). by iApply rwlock_interp_duplicable. }
      { simpl. iSplitL ""; last first.
        { rewrite -{2}(bi.True_sep' P).
          iApply (rel_sep_objectively with "[$rTrue Hβtok2]"). by iModIntro. }
        iNext. rewrite -(bi.True_sep' (∀ _ : (), _)%I).
        iApply (rel_sep_objectively with "[$rTrue]"). iModIntro.
        iIntros ([] _). iSplit; [|by iIntros (?) "_ _"].
        iSplit.
        { rewrite /rwlock_noCAS. iIntros "_" (Eq) "_".
          inversion Eq as [Eq1]. rewrite Eq1 in Hm1. exfalso. by apply Hm1. }
        iSplitL "".
        - iIntros "Hβtok2". iDestruct 1 as (st2) "[Eqst [g INT]]".
          iDestruct (monPred_objectively_elim with "Hβtok2") as "Hβtok2".
          iDestruct "Eqst" as %Eqst.
          destruct st2 as [[[]|[[ν q] n]]|].
          + exfalso. clear -Eqst Hm1. simpl in Eqst. inversion Eqst as [Eq1].
            rewrite Eq1 in Hm1. omega.
          + simpl in Eqst. iDestruct 1 as (?) "[_ #Share]".
            iDestruct "INT" as (q') "(#H† & Hh & #Hshr & Hqq' & Hν & W & Rs)".
            iDestruct "Hqq'" as %Hqq'. iExists (). iSplitL ""; [done|].
            iMod (rwown_update_read ν n q q' γs Hqq' with "g") as "[g rst]".
            have Eq: Z_of_rwlock_st st' + 1 = Z.pos (n + 1).
            { clear -Eqst. inversion Eqst as [Eq]. by rewrite Eq. }
            iModIntro. iFrame "Hβtok2". rewrite Eqst.
            iFrame "W". iExists ν,n,q,q'. iFrame "Hh Hν Rs g rst".
          +
            set st' : rwlock_st := (Some (inr (ν, (q + q' / 2)%Qp, (n + 1)%positive))).
            iSplitL "mst' rst Hν2"; [iSplitL "mst'"; [by iExists _|]|iSplitR ""].
            + iExists _, _. by iFrame "∗#".
            + iExists st'. simpl. iFrame "sst'". iSplitL ""; [by rewrite Eq|].
              iExists (q'/2)%Qp. iFrame "∗ H† Hshr".
              iPureIntro. by rewrite -Qp_plus_assoc Qp_div_2.
            + iExists st'. iFrame "Share". by rewrite Eq.
          - iDestruct "INT" as "[sst Hst]".
            iDestruct (rwown_main_sub_agree with "mst sst") as %Eqst2. subst st3.
            iDestruct 1 as (?) "[_ #Share]". iExists (). iSplitL ""; [done|].
            iMod (lft_create with "LFT") as (ν) "[[Htok1 Htok2] #Hhν]". solve_ndisj.
            set st': rwlock_st := Some (inr (ν, (1/2)%Qp, 1%positive)).
            iMod (rwown_update_write_read ν γs with "mst sst") as "(mst'&sst'& rst)".
            iDestruct (lft_intersect_acc with "Hβtok2 Htok2") as (q) "[Htok Hclose]".
            iApply (fupd_mask_mono (↑lftN ∪ ↑histN)).
            apply union_subseteq; split; solve_ndisj.
            iMod (rebor _ _ (β ⊓ ν) with "LFT [] Hst") as "[Hst Hh]";
              [apply union_subseteq_l|iApply lft_intersect_incl_l|].
            iMod ("Share" with "[%] Hst Htok") as "[#Hshr Htok]". apply union_subseteq_l.
            iDestruct ("Hclose" with "Htok") as "[$ Htok2]".
            iModIntro. iSplitL "mst' rst Htok2".
            { iSplitL "mst'"; [by iExists _|]. iExists _,_. by iFrame "Htok2 Hshr rst Hhν". }
            rewrite (_: Z_of_rwlock_st st2 + 1 = 1); last first.
            { clear -Eqst. inversion Eqst as [Eq]. by rewrite Eq. }
            iSplitR ""; iExists st'; [|by iFrame "Share"]. iSplitL ""; [done|].
            simpl. iFrame "sst'". iExists _. iFrame "Hhν Htok1 Hshr".
            rewrite Qp_div_2. iSplitL; last done.
            iIntros "Hν". iApply "Hh". rewrite -lft_dead_or. auto. }

      iNext. simpl.
      iIntros (b v' [])
              "(INV & _ &[([%%] & _ & mst & Hβtok2 & Hβ) | ([% Neq] & _ & _ & P)])".
      + subst b v'. iDestruct "Hβ" as (q' ν) "(Hν & Hshr & Hreading & H†)".
        iMod ("Hclose''" with "[mst INV]") as "Hβtok1".
        { iIntros "Vb'". iSpecialize ("INV" with "Vb'"). iFrame "INV".
          iDestruct "mst" as (?) "?". by iExists _. }
        iModIntro. wp_case.
        iMod ("Hclose'" with "[$]") as "Hα". iMod ("Hclose" with "Hα HL") as "HL".
        iApply (type_type  _ _ _
                   [ x ◁ box (&shr{α}(rwlock ty)); r ◁ box (uninit 2);
                     #lx ◁ rwlockreadguard α ty]
              with "[] LFT HE Hna HL Hk"); first last.
        { rewrite 2!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val
                  tctx_hasty_val' //. iFrame "Hx Hr".
          iExists _, _, _, _. iFrame "Hν Hreading H† Hαβ".
          iDestruct ("EqS" with "Hshr") as "Hshr".
          iSplitL "Hshr".
          - iApply ty_shr_mono; last done.
            iApply lft_intersect_mono; first done. iApply lft_incl_refl. 
          - iExists _,_,_. iFrame "EqO EqS Hinv". by iExists _. }
        iApply (type_sum_assign (option $ rwlockreadguard α ty)); [solve_typing..|].
        simpl. iApply type_jump; solve_typing.
      + subst b.
        iDestruct (rel_sep_elim with "P") as "[mst Hβtok2]".
        iDestruct (rel_exist with "mst") as (st') "mst".
        iDestruct (rel_embed_elim with "mst") as "mst".
        iDestruct (rel_objectively_elim with "Hβtok2") as "Hβtok2".
        iDestruct (monPred_objectively_elim with "Hβtok2") as "Hβtok2".
        iMod ("Hclose''" with "[INV mst]") as "Hβtok1".
        { iIntros "Vb'". iDestruct ("INV" with "Vb'") as "$". by iExists _. }
        iModIntro. wp_case. iMod ("Hclose'" with "[$]") as "Hα".
        iMod ("Hclose" with "Hα HL") as "HL".
        iSpecialize ("Hk" with "[]"); first solve_typing.
        iApply ("Hk" $! [#] with "Hna HL").
        rewrite 2!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val. iFrame.
        iExists _. iSplit. done. iExists _. iFrame "Hαβ". 
        iExists _,_,_,_. iFrame "EqO EqS Hinv". by iExists _.
  Qed.

  (* Acquiring a write lock. *)
  Definition rwlock_try_write : val :=
    funrec: <> ["x"] :=
    withcont: "k":
      let: "r" := new [ #2 ] in
      let: "x'" := !"x" in
      if: CAS "x'" #0 #(-1) Relaxed AcqRel Relaxed then
        "r" <-{Σ some} "x'";;
        "k" ["r"]
      else
        "r" <-{Σ none} ();;
        "k" ["r"]
    cont: "k" ["r"] :=
      delete [ #1; "x"];; return: ["r"].

  Lemma rwlock_try_write_type ty `{!TyWf ty} :
    typed_val rwlock_try_write
        (fn(∀ α, ∅; &shr{α}(rwlock ty)) → option (rwlockwriteguard α ty)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply (type_cont [_] [ϝ ⊑ₗ []] (λ r, [x ◁ box (&shr{α}(rwlock ty));
                                        r!!!0 ◁ box (option (rwlockwriteguard α ty))]));
      [iIntros (k)|iIntros "/= !#"; iIntros (k arg); inv_vec arg=>r];
      simpl_subst; last first.
    { iApply type_delete; [solve_typing..|]. iApply type_jump; solve_typing. }
    iApply type_new; [solve_typing..|]. iIntros (r). simpl_subst.
    iApply type_deref; [solve_typing..|].
    iIntros (x' tid) "#LFT #HE Hna HL Hk HT". simpl_subst.
    rewrite 2!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val.
    iDestruct "HT" as "(Hx & Hx' & Hr)". destruct x' as [[|lx|]|]; try done.
    iDestruct "Hx'" as (β) "#[Hαβ Hinv]".
    iDestruct "Hinv" as (γ γs tyO tyS) "((EqO & EqS & PP) & Hinv)".
    iDestruct "PP" as (vP) "PP".
    iMod (lctx_lft_alive_tok α with "HE HL") as (qα) "(Hα & HL & Hclose)"; [solve_typing..|].
    iMod (lft_incl_acc with "Hαβ Hα") as (qβ) "[Hβtok Hclose']". done.
    wp_bind (CAS _ _ _ _ _ _).
    iMod (at_bor_acc with "LFT Hinv Hβtok") as (Vb) "[INV Hclose'']"; try done.
    iDestruct (rwlock_proto_inv_split with "INV") as "[mst INV]".
    iDestruct (bi.later_exist_2 with "mst") as ">mst".
    set Q : () → vProp Σ :=
      (λ _, rwown γs (main_st (Some (inl ()))) ∗ rwown γs (sub_st (Some (inl ()))) ∗
             &{β}tyO ∗ rwown γs writing_st)%I.
    set R : () → lit → vProp Σ := (λ _ _, True)%I.
    set P : vProp Σ := ((∃ st, rwown γs (main_st st)))%I.
    iMod (rel_True_intro True%I tid with "[//]") as "#rTrue".
    iApply (GPS_PPRaw_CAS_int_simple (rwlock_interp γs β tyO tyS) _ _ _ _ _
                  0 #(-1) () P Q R _ _ Vb with "[$PP $INV mst rTrue]");
      [solve_ndisj|by left|done|by right|by left|iSplitL ""; last iSplitL ""|..].
    { iIntros "!> !>" (???). by iApply rwlock_interp_comparable. }
    { iIntros "!> !>" (???). by iApply rwlock_interp_duplicable. }
    { simpl. iSplitL ""; last first.
      { rewrite -{2}(bi.True_sep' P).
        iApply (rel_sep_objectively with "[$rTrue mst]"). iModIntro. by iFrame. }
      iNext. rewrite -(bi.True_sep' (∀ _ : (), _)%I).
      iApply (rel_sep_objectively with "[$rTrue]"). iModIntro.
      iIntros ([] _). iSplit; [|by iIntros (?) "_ _"].
      iDestruct 1 as (st) "mst".
      iDestruct 1 as (st') "[Eqst INT]". iDestruct "Eqst" as %Eqst.
      destruct st' as [[[]|[[ν q] n]]|]; [by inversion Eqst..|].
      iDestruct "INT" as "[sst Hst]".
      iDestruct 1 as (?) "[_ #Share]". iExists (). iSplitL ""; [done|].
      iDestruct (rwown_main_sub_agree with "mst sst") as %Eqst2. subst st.
      set st': rwlock_st := Some (inl ()).
      iMod (rwown_update_write γs with "mst sst") as "(mst'&sst'&wst)".
      iModIntro. iFrame "mst' sst' Hst wst".
      iSplitL ""; iExists st'; [done|by iFrame "Share"]. }

    iNext. simpl.
    iIntros (b v' [])
            "(INV & _ &[([%%] &_& mst & sst & Hβ & wst) | ([% Neq] & _ & _ & P)])".
    - subst b v'.
      iMod ("Hclose''" with "[mst INV]") as "Hβtok".
      { iIntros "Vb'". iDestruct ("INV" with "Vb'") as "$". by iExists _. }
      iMod ("Hclose'" with "Hβtok") as "Hα". iMod ("Hclose" with "Hα HL") as "HL".
      iModIntro. wp_case.
      iApply (type_type  _ _ _
                   [ x ◁ box (&shr{α}(rwlock ty)); r ◁ box (uninit 2);
                     #lx ◁ rwlockwriteguard α ty]
              with "[] LFT HE Hna HL Hk"); first last.
      { rewrite 2!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val
                tctx_hasty_val' //. iFrame "Hx Hr".
        iExists γs, β. iSplitL "Hβ"; [by iApply (bor_iff with "[$EqO] Hβ")|].
        iFrame "Hαβ wst sst".
        iExists _,_,_. iFrame "EqO EqS Hinv". by iExists _. }
      iApply (type_sum_assign (option $ rwlockwriteguard α ty)); [solve_typing..|].
      simpl. iApply type_jump; solve_typing.
    - subst b.
      iDestruct (rel_exist with "P") as (st') "mst".
      iDestruct (rel_embed_elim with "mst") as "mst".
      iMod ("Hclose''" with "[INV mst]") as "Hβtok".
      { iIntros "Vb'". iDestruct ("INV" with "Vb'") as "$". by iExists _. }
      iMod ("Hclose'" with "Hβtok") as "Hα". iMod ("Hclose" with "Hα HL") as "HL".
      iModIntro. wp_case.
      iApply (type_type _ _ _
              [ x ◁ box (&shr{α}(rwlock ty)); r ◁ box (uninit 2) ]
              with "[] LFT HE Hna HL Hk"); first last.
      { rewrite tctx_interp_cons tctx_interp_singleton !tctx_hasty_val. iFrame. }
      iApply (type_sum_unit (option $ rwlockwriteguard α ty));
        [solve_typing..|]; first last.
      rewrite /option /=. iApply type_jump; solve_typing.
  Qed.
End rwlock_functions.
