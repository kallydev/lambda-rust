From Coq Require Import Qcanon.
From iris.proofmode Require Import tactics.
From lrust.lang.lib Require Import new_delete memcpy.
From lrust.typing Require Export type.
From lrust.typing Require Import util uninit type_context programs.
Set Default Proof Using "Type".

Section own.
  Context `{!typeG Σ}.

  Program Definition freeable_sz (n : nat) (sz : nat) (l : loc) : iProp Σ :=
    match sz, n return _ with
    | 0%nat, _ => True
    | _, 0%nat => False
    | sz, n => †{mk_Qp (sz / n) _}l…sz
    end%I.
  Next Obligation. intros _ _ _ sz0 ? n ?. by apply Qcmult_pos_pos. Qed.
  Arguments freeable_sz : simpl never.
  Global Instance freable_sz_timeless n sz l : Timeless (freeable_sz n sz l).
  Proof. destruct sz, n; apply _. Qed.

  Lemma freeable_sz_full n l : freeable_sz n n l ⊣⊢ †{1}l…n ∨ ⌜Z.of_nat n = 0⌝.
  Proof.
    destruct n.
    - iSplit; iIntros "H /="; auto.
    - assert (Z.of_nat (S n) = 0 ↔ False) as -> by done. rewrite right_id.
      rewrite /freeable_sz (proj2 (Qp_eq (mk_Qp _ _) 1)) //= /Qcdiv Qcmult_inv_r //.
  Qed.

  Lemma freeable_sz_full_S n l : freeable_sz (S n) (S n) l ⊣⊢ †{1}l…(S n).
  Proof. rewrite freeable_sz_full. iSplit; auto. iIntros "[$|%]"; done. Qed.

  Lemma freeable_sz_split n sz1 sz2 l :
    freeable_sz n sz1 l ∗ freeable_sz n sz2 (l +ₗ sz1) ⊣⊢
                freeable_sz n (sz1 + sz2) l.
  Proof.
    destruct sz1; [|destruct sz2;[|rewrite /freeable_sz plus_Sn_m; destruct n]].
    - by rewrite left_id shift_loc_0.
    - by rewrite right_id Nat.add_0_r.
    - iSplit. by iIntros "[[]?]". by iIntros "[]".
    - rewrite heap_freeable_op_eq. f_equiv. apply Qp_eq; simpl.
      by rewrite -Qcmult_plus_distr_l -Nat.add_succ_l Nat2Z.inj_add -Z2Qc_inj_add.
  Qed.

  (* Make sure 'simpl' doesn't unfold. *)
  Global Opaque freeable_sz.

  Program Definition own_ptr' (qp : pin_state) (n : nat) (ty : type) : type :=
    {| ct_size := 1;
       ct_own tid ps l := (∃ (l' : loc),
         (* We put a later in front of the †{q}, because we cannot use
            [ty_size_eq] on [ty] at step index 0, which would in turn
            prevent us to prove [subtype_own].

            Since this assertion is timeless, this should not cause
            problems. *)
           l ↦ #l' ∗
             ▷ (ty.(ty_own_place) tid qp l' ∗ freeable_sz n ty.(ty_size) l'))%I;
       ct_shr κ tid ps l :=
         (∃ l':loc, &frac{κ}(λ q', l ↦{q'} #l') ∗
            □ (∀ F q, ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ q.[κ] ={F,F∖↑shrN}▷=∗
                            ty.(ty_shr) κ tid qp l' ∗ q.[κ]))%I |}.
  Next Obligation.
    iIntros (?????) "Hl /=". iDestruct "Hl" as (?) "[? ?]". iExists [_].
    rewrite heap_mapsto_vec_singleton. iFrame. iSplit => //.
    iIntros (?) "?". iExists _. rewrite heap_mapsto_vec_singleton. by iFrame.
  Qed.
  Next Obligation. done. Qed.
  Next Obligation.
    move=>qp n ty N κ l tid ps ?? /=. iIntros "#LFT Hshr Htok".
    iMod (bor_exists with "LFT Hshr") as (l') "Hb"; first solve_ndisj.
    iMod (bor_sep with "LFT Hb") as "[Hb1 Hb2]"; first solve_ndisj.
    rewrite bi.later_sep.
    iMod (bor_sep with "LFT Hb2") as "[Hb2 _]"; first solve_ndisj.
    iFrame. iExists l'.
    iMod (bor_fracture (λ q, l ↦{q} #l')%I with "LFT Hb1") as "$"; first solve_ndisj.
    iApply delay_sharing_later; done.
  Qed.
  Next Obligation.
    intros qp _ ty κ κ' tid ps l. iIntros "#Hκ #H".
    iDestruct "H" as (l') "[Hfb #Hvs]".
    iExists l'. iSplit. by iApply (frac_bor_shorten with "[]"). iIntros "!# *% Htok".
    iApply (step_fupd_mask_mono F _ _ (F∖↑shrN)); [solve_ndisj..|].
    iMod (lft_incl_acc with "Hκ Htok") as (q') "[Htok Hclose]"; first solve_ndisj.
    iMod ("Hvs" with "[%] Htok") as "Hvs'"; first solve_ndisj. iModIntro. iNext.
    iMod "Hvs'" as "[Hshr Htok]". iMod ("Hclose" with "Htok") as "$".
    by iApply (ty.(ty_shr_mono) with "Hκ").
  Qed.
  Next Obligation. done. Qed.

  Global Instance own_ptr_wf qp n ty `{!TyWf ty} : TyWf (own_ptr' qp n ty) :=
    { ty_lfts := ty.(ty_lfts); ty_wf_E := ty.(ty_wf_E) }.

  Lemma own_type_incl qp n m ty1 ty2 :
    ▷ ⌜n = m⌝ -∗ ▷ type_incl ty1 ty2 -∗ type_incl (own_ptr' qp n ty1) (own_ptr' qp m ty2).
  Proof.
    iIntros "#Heq (#Hsz & #Hp & #Hs)".
    iSplit => //. iSplit; iModIntro.
    - iIntros (? l).
      iDestruct 1 as (l') "[Hmt [Hmt2 H†]]". iExists _. iFrame.
      iNext. iDestruct ("Hsz") as %<-. iDestruct "Heq" as %->.
      iFrame. by iApply "Hp".
    - iIntros (????) "H". iDestruct "H" as (l') "[Hfb #Hvs]".
      iExists l'. iFrame. iIntros "!#". iIntros (F' q) "% Htok".
      iMod ("Hvs" with "[%] Htok") as "Hvs'" => //. iModIntro. iNext.
      iMod "Hvs'" as "[Hshr $]". iApply ("Hs" with "Hshr").
  Qed.

  Global Instance own_mono E L n :
    Proper (subtype E L ==> subtype E L) (own_ptr' qp n).
  Proof.
    intros qp ty1 ty2 Hincl. iIntros (qL) "HL".
    iDestruct (Hincl with "HL") as "#Hincl".
    iClear "∗". iIntros "!# #HE".
    iApply own_type_incl; first by auto. iApply "Hincl"; auto.
  Qed.
  Lemma own_mono' E L qp n1 n2 ty1 ty2 :
    n1 = n2 → subtype E L ty1 ty2 → subtype E L (own_ptr' qp n1 ty1) (own_ptr' qp n2 ty2).
  Proof. intros -> *. by apply own_mono. Qed.
  Global Instance own_proper E L n :
    Proper (eqtype E L ==> eqtype E L) (own_ptr' qp n).
  Proof. intros ???[]; split; by apply own_mono. Qed.
  Lemma own_proper' E L qp n1 n2 ty1 ty2 :
    n1 = n2 → eqtype E L ty1 ty2 → eqtype E L (own_ptr' qp n1 ty1) (own_ptr' qp n2 ty2).
  Proof. intros -> *. by apply own_proper. Qed.

  (* FIXME *)
  Global Instance own_contractive qp n : Contractive (own_ptr' qp n).
  Proof. (* solve_type_proper. Qed. *) Admitted.

  Global Instance own_send qp n ty :
    Send ty → Send (own_ptr' qp n ty).
  Proof.
    move => Hsend. apply send_ct => /=.
    iIntros (tid1 tid2 l). iDestruct 1 as (?) "[?[??]]".
    iExists _. iFrame. iNext. by iApply send_place_change_tid.
  Qed.

  Global Instance own_sync qp n ty :
    Sync ty → Sync (own_ptr' qp n ty).
  Proof.
    iIntros (Hsync κ tid1 tid2 ps l) "H".
    iDestruct "H" as (l') "[Hm #Hshr]".
    iExists _. iFrame "Hm". iAlways. iIntros (F q) "% Htok".
    iMod ("Hshr" with "[] Htok") as "Hfin"; first done. iModIntro. iNext.
    iMod "Hfin" as "{Hshr} [Hshr $]". by iApply Hsync.
  Qed.

  Global Instance own_unpin qp n ty : Unpin (own_ptr' qp n ty).
  Proof. done. Qed.

  Definition own_ptr n ty := own_ptr' NotPinned n ty.
End own.

Section box.
  Context `{!typeG Σ}.

  Definition box' qp ty := own_ptr' qp ty.(ty_size) ty.

  Global Instance box_wf ty `{!TyWf ty} : TyWf (box ty) :=
  { ty_lfts := ty.(ty_lfts); ty_wf_E := ty.(ty_wf_E) }.

  Lemma box_type_incl qp ty1 ty2 :
    ▷ type_incl ty1 ty2 -∗ type_incl (box' qp ty1) (box' qp ty2).
  Proof.
    iIntros "#Hincl". iApply own_type_incl; last done.
    iDestruct "Hincl" as "(? & _ & _)". done.
  Qed.

  Global Instance box_mono E L :
    Proper (eq ==> subtype E L ==> subtype E L) box'.
  Proof.
    intros qp1 qp2 -> ty1 ty2 Hincl. iIntros (qL) "HL".
    iDestruct (Hincl with "HL") as "#Hincl".
    iClear "∗". iIntros "!# #HE".
    iApply box_type_incl. iApply "Hincl"; auto.
  Qed.
  Lemma box_mono' E L qp ty1 ty2 :
    subtype E L ty1 ty2 → subtype E L (box' qp ty1) (box' qp ty2).
  Proof. intros. by apply box_mono. Qed.
  Global Instance box_proper E L :
    Proper (eq ==> eqtype E L ==> eqtype E L) box'.
  Proof. intros ??->??[]; split; by apply box_mono. Qed.
  Lemma box_proper' E L qp ty1 ty2 :
    eqtype E L ty1 ty2 → eqtype E L (box' qp ty1) (box' qp ty2).
  Proof. intros. by apply box_proper. Qed.

  (* FIXME *)
  Global Instance box_contractive qp : Contractive (box' qp).
  Proof. (* solve_type_proper. Qed. *) Admitted.

  Definition box ty := box' NotPinned ty.
  Definition pin_box ty := box' Pinned ty.
End box.

Section util.
  Context `{!typeG Σ}.

  (* TODO: see if these lemmas are still useful *)
  (* Lemma ownptr_own n ty tid v : *)
  (*   (own_ptr n ty).(ty_own) tid [v] ⊣⊢ *)
  (*      ∃ (l : loc) (vl : vec val ty.(ty_size)), *)
  (*        ⌜v = #l⌝ ∗ ▷ l ↦∗ vl ∗ ▷ ty.(ty_own) tid vl ∗ ▷ freeable_sz n ty.(ty_size) l. *)
  (* Proof. *)
  (*   iSplit. *)
  (*   - iIntros "Hown". destruct v as [[|l|]|]; try done. *)
  (*     iExists l. iDestruct "Hown" as "[Hown $]". rewrite heap_mapsto_ty_own. *)
  (*     iDestruct "Hown" as (vl) "[??]". eauto with iFrame. *)
  (*   - iIntros "Hown". iDestruct "Hown" as (l vl) "(% & ? & ? & ?)". subst v. *)
  (*     iFrame. iExists _. iFrame. *)
  (* Qed. *)

  (* Lemma ownptr_uninit_own n m tid v : *)
  (*   (own_ptr n (uninit m)).(ty_own) tid [v] ⊣⊢ *)
  (*        ∃ (l : loc) (vl' : vec val m), ⌜v = #l⌝ ∗ ▷ l ↦∗ vl' ∗ ▷ freeable_sz n m l. *)
  (* Proof. *)
  (*   rewrite ownptr_own. apply bi.exist_proper=>l. iSplit. *)
  (*   (* FIXME: The goals here look rather confusing:  One cannot tell that we are looking at *)
  (*      a statement in Iris; the top-level → could just as well be a Coq implication. *) *)
  (*   - iIntros "H". iDestruct "H" as (vl) "(% & Hl & _ & $)". subst v. *)
  (*     iExists vl. iSplit; done. *)
  (*   - iIntros "H". iDestruct "H" as (vl) "(% & Hl & $)". subst v. *)
  (*     iExists vl. rewrite /= vec_to_list_length. *)
  (*     eauto with iFrame. *)
  (* Qed. *)
End util.

Section typing.
  Context `{!typeG Σ}.

  (** Typing *)
  Lemma write_own {E L} p ty ty' n :
    ty.(ty_size) = ty'.(ty_size) → typed_write E L [p ◁ own_ptr n ty'] (!p) ty [p ◁ own_ptr n ty].
  Proof.
    move => Hsz. apply typed_write_deref => //.
    iIntros (tid F qL l ?) "_ _ $ Hown !#".
    iDestruct "Hown" as (l') "[Hmt [HT Hfree]]".
    iExists _, _. iFrame. do 3 iModIntro.
    iDestruct (ty_deref with "HT") as (vl) "[Hmt Hvl]".
    iDestruct (ty_size_eq with "Hvl") as %?. iExists _. iFrame. iIntros "Hl !#".
    iSplit; first by iPureIntro; congruence.
    iIntros "!# Hp !#". iExists _. iFrame. by rewrite Hsz.
  Qed.

  Lemma read_own_copy E L ty n p `{!Copy ty} :
     typed_read E L [p ◁ own_ptr n ty] !p ty [p ◁ own_ptr n ty].
  Proof.
    apply typed_read_deref => //.
    iIntros (tid F qL l ?) "_ _ $ $ Hown !#".
    iDestruct "Hown" as (l') "[Hmt [HT Hfree]]".
    iExists _, _. iFrame. do 3 iModIntro.
    iDestruct (copy_own with "HT") as (vl) "[Hmt #Hvl]".
    iExists _, _. iFrame "Hvl∗".
    iIntros "Hl !# !# Hl' !#". iExists _. iFrame.
    by iApply (ty_ref with "Hl' Hvl").
  Qed.

  Lemma read_own_move E L ty n p:
     typed_read E L [p ◁ own_ptr n ty] !p ty [p ◁ own_ptr n $ uninit ty.(ty_size)].
  Proof.
    apply typed_read_deref => //.
    iIntros (tid F qL l ?) "_ _ $ $ Hown !#".
    iDestruct "Hown" as (l') "[Hmt [HT Hfree]]".
    iExists _, _. iFrame. do 3 iModIntro.
    iDestruct (ty_deref with "HT") as (vl) "[Hmt Hvl]".
    iDestruct (ty_size_eq with "Hvl") as %?.
    iExists _, _. iFrame "Hvl∗".
    iIntros "Hl !# !# Hl' !#". iExists _. iFrame.
    iExists _. by iFrame.
  Qed.

  Lemma type_new {E L} (n : Z) n' T :
    0 ≤ n →
    n' = Z.to_nat n →
    typed_val_expr E L T (new [ #n ]%E) (own_ptr n' (uninit n')) T.
  Proof.
    iIntros (?? Φ tid ?) "#LFT #HE Htl HL HT HΦ".
    iApply wp_new; try done. iModIntro.
    iIntros (l) "(H† & Hlft)".
    iApply ("HΦ" with "[$] [$] [H† Hlft] [$]").
    iSplit => //=. iIntros (l') "Hl'". rewrite heap_mapsto_vec_singleton.
    iExists _. iFrame. iNext. subst n'.
    rewrite freeable_sz_full Z2Nat.id //. iFrame.
    iExists (repeat #☠ (Z.to_nat n)). iFrame. by rewrite /= repeat_length.
  Qed.

  (* Lemma type_new_subtype ty E L C T x (n : Z) e : *)
  (*   Closed (x :b: []) e → *)
  (*   0 ≤ n → *)
  (*   let n' := Z.to_nat n in *)
  (*   subtype E L (uninit n') ty → *)
  (*   (∀ (v : val), typed_body E L C ((v ◁ own_ptr n' ty) :: T) (subst' x v e)) -∗ *)
  (*   typed_body E L C T (let: x := new [ #n ] in e). *)
  (* Proof. *)
  (*   iIntros (????) "Htyp". iApply type_let; [by apply type_new_instr|solve_typing|]. *)
  (*   iIntros (v). iApply typed_body_mono; last iApply "Htyp"; try done. *)
  (*   by apply (tctx_incl_frame_r _ [_] [_]), subtype_tctx_incl, own_mono. *)
  (* Qed. *)

  Lemma type_delete {E L} ty (n : Z) (n' : nat) p T T' :
    Z.of_nat (ty.(ty_size)) = n → n = n' →
    tctx_extract_hasty E L p (own_ptr n' ty) T T' →
    typed_val_expr E L T (delete [ #n; !p])%E (uninit 1) ((p ◁ uninit 1) :: T').
  Proof.
    unfold tctx_extract_hasty => ? ? ->.
    iIntros ( Φ tid ?) "#LFT #HE Htl HL HT HΦ".
    rewrite tctx_interp_cons. iDestruct "HT" as "[Hp HT']".
    wp_bind p. iApply (wp_hasty with "Hp"). iIntros (l) "% Hown Hf"; try done.
    iDestruct "Hown" as (l') "[Hl' [Hown H†]]". wp_read.
    iDestruct (ty_deref with "Hown") as (vl) "[Hl Hvl]".
    iDestruct (ty_size_eq with "Hvl") as %Hvl.
    iApply (wp_delete with "[$Hl H†]"). congruence.
    - simplify_eq. rewrite Hvl. by iApply freeable_sz_full.
    - iIntros "!# _". iApply ("HΦ" with "[$] [$] [//]").
      rewrite tctx_interp_cons. iFrame. rewrite tctx_hasty_loc' //. iFrame.
      iExists [_]. rewrite heap_mapsto_vec_singleton. by iFrame.
  Qed.

  (* Lemma type_letalloc_1 {E L} ty C T T' (x : string) p e : *)
  (*   Closed [] p → Closed (x :b: []) e → *)
  (*   tctx_extract_hasty E L p ty T T' → *)
  (*   ty.(ty_size) = 1%nat → *)
  (*   (∀ (v : val), typed_body E L C ((v ◁ own_ptr 1 ty)::T') (subst x v e)) -∗ *)
  (*   typed_body E L C T (letalloc: x <- p in e). *)
  (* Proof. *)
  (*   iIntros (??? Hsz) "**". iApply type_new. *)
  (*   - rewrite /Closed /=. rewrite !andb_True. *)
  (*     eauto 10 using is_closed_weaken with set_solver. *)
  (*   - done. *)
  (*   - solve_typing. *)
  (*   - iIntros (xv) "/=". rewrite -Hsz. *)
  (*     assert (subst x xv (x <- p ;; e)%E = (xv <- p ;; subst x xv e)%E) as ->. *)
  (*     { (* TODO : simpl_subst should be able to do this. *) *)
  (*       unfold subst=>/=. repeat f_equal. *)
  (*       - by rewrite bool_decide_true. *)
  (*       - eapply is_closed_subst. done. set_solver. } *)
  (*     iApply type_assign; [|solve_typing|by eapply write_own|solve_typing]. *)
  (*     apply subst_is_closed; last done. apply is_closed_of_val. *)
  (* Qed. *)

  (* Lemma type_letalloc_n {E L} ty ty1 ty2 C T T' (x : string) p e : *)
  (*   Closed [] p → Closed (x :b: []) e → *)
  (*   tctx_extract_hasty E L p ty1 T T' → *)
  (*   typed_read E L ty1 ty ty2 → *)
  (*   (∀ (v : val), *)
  (*       typed_body E L C ((v ◁ own_ptr (ty.(ty_size)) ty)::(p ◁ ty2)::T') (subst x v e)) -∗ *)
  (*   typed_body E L C T (letalloc: x <-{ty.(ty_size)} !p in e). *)
  (* Proof. *)
  (*   iIntros. iApply type_new. *)
  (*   - rewrite /Closed /=. rewrite !andb_True. *)
  (*     eauto 10 using is_closed_of_val, is_closed_weaken with set_solver. *)
  (*   - lia. *)
  (*   - done. *)
  (*   - iIntros (xv) "/=". *)
  (*     assert (subst x xv (x <-{ty.(ty_size)} !p ;; e)%E = *)
  (*             (xv <-{ty.(ty_size)} !p ;; subst x xv e)%E) as ->. *)
  (*     { (* TODO : simpl_subst should be able to do this. *) *)
  (*       unfold subst=>/=. repeat f_equal. *)
  (*       - eapply (is_closed_subst []). apply is_closed_of_val. set_solver. *)
  (*       - by rewrite bool_decide_true. *)
  (*       - eapply is_closed_subst. done. set_solver. } *)
  (*     rewrite Nat2Z.id. iApply type_memcpy. *)
  (*     + apply subst_is_closed; last done. apply is_closed_of_val. *)
  (*     + solve_typing. *)
  (*     + (* TODO: Doing "eassumption" here shows that unification takes *forever* to fail. *)
  (*          I guess that's caused by it trying to unify typed_read and typed_write, *)
  (*          but considering that the Iris connectives are all sealed, why does *)
  (*          that take so long? *) *)
  (*       by eapply (write_own ty (uninit _)). *)
  (*     + solve_typing. *)
  (*     + done. *)
  (*     + done. *)
  (* Qed. *)
End typing.

Hint Resolve own_mono' own_proper' box_mono' box_proper'
             write_own read_own_copy : lrust_typing.
(* By setting the priority high, we make sure copying is tried before
   moving. *)
Hint Resolve read_own_move | 100 : lrust_typing.
