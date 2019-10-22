From Coq Require Import Qcanon.
From iris.proofmode Require Import tactics.
From lrust.lang.lib Require Import new_delete memcpy.
From lrust.typing Require Export type.
From lrust.typing Require Import util.
Set Default Proof Using "Type".

Section own.
  Context `{!typeG Σ}.

  Program Definition box_tyl (ty:typelike) : typelike :=
    {| tyl_size := 1;
       tyl_own b tid l :=
         match b with
         | Owned wl => ▷?wl ∃ (l' : loc),
         (* We put a later in front of the †{q}, because we cannot use
            [ty_size_eq] on [ty] at step index 0, which would in turn
            prevent us to prove [subtype_own].

            Since this assertion is timeless, this should not cause
            problems. *)
           l ↦ #l' ∗ ▷ freeable l' ty.(tyl_size) ∗ |={lftE}=> ty.(tyl_own) (Owned true) tid l'
         | Uniq κ => |={lftE}=> &{κ}(∃ (l' : loc), l ↦#l' ∗ ▷ freeable l' ty.(tyl_size) ∗ |={lftE}=> ty.(tyl_own) (Owned true) tid l')
         | Shr κ => ∃ (l' : loc), &frac{κ}(λ q, l↦{q}#l') ∗
         □ ∀ (F : coPset) (q : Qp),
             ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ (q).[κ] ={F,F ∖ ↑shrN}▷=∗ ty.(tyl_own) (Shr (κ)) tid l' ∗ (q).[κ]
         end%I;
    |}%I.
  Next Obligation. done. Qed.
  Next Obligation. by iIntros (???) "?". Qed.
  Next Obligation.
    intros ty κ κ' tid l. iIntros "#Hκ #H".
    iDestruct "H" as (l') "[Hfb #Hvs]".
    iExists l'. iSplit. by iApply (frac_bor_shorten with "[]"). iIntros "!# *% Htok".
    iApply (step_fupd_mask_mono F _ _ (F∖↑shrN)); [solve_ndisj..|].
    iMod (lft_incl_acc with "Hκ Htok") as (q') "[Htok Hclose]"; first solve_ndisj.
    iMod ("Hvs" with "[%] Htok") as "Hvs'"; first solve_ndisj. iModIntro. iNext.
    iMod "Hvs'" as "[Hshr Htok]". iMod ("Hclose" with "Htok") as "$".
    by iApply (ty.(tyl_shr_mono) with "Hκ").
  Qed.

  Lemma box_tyl_mono' ty1 ty2 :
    typelike_eq ty1 ty2 -∗
    typelike_eq (box_tyl ty1) (box_tyl ty2).
  Proof.
    iDestruct 1 as (Hsz) "#Ho".
    iSplit => //. iIntros "!#" (b tid l). move: b => [wl|κ'|κ'] /=; rewrite ?Hsz.
    (* TODO: these proofs are horrible, find a nicer way to do them *)
    - iSplit; iDestruct 1 as (?) "[? [? ?]]"; iExists _; iFrame; by iApply "Ho".
    - iSplit; iIntros ">H"; iApply (bor_iff with "[] H"); iIntros "!# !#"; iSplit; iDestruct 1 as (?) "[? [? ?]]"; iExists _; iFrame; by iApply "Ho".
    - iSplit; iDestruct 1 as (?) "[H #Hshr]"; iExists _; iFrame "H";
        iIntros "!#" (F q ?) "Hq"; iMod ("Hshr" with "[//] Hq") as "Hshr2";
         iIntros "!# !#"; iMod "Hshr2" as "[? $]"; by iApply "Ho".
  Qed.

  Global Instance box_tyl_mono E L :
    Proper (eqtypelike E L ==> eqtypelike E L) box_tyl.
  Proof.
    move => ty1 ty2  Hty. iIntros (?) "HL". iDestruct (Hty with "HL") as "#Hty".
    iIntros "!# #LFT #HE". iApply box_tyl_mono'. by iApply "Hty".
  Qed.

  Program Definition box (ty : type) : type :=
    {| ct_size := (box_tyl (◁ ty)).(tyl_size);
       ct_own := (box_tyl (◁ ty)).(tyl_own) (Owned false);
       ct_shr κ := (box_tyl (◁ ty)).(tyl_own) (Shr κ);
    |}.
  Next Obligation.
    iIntros (???) "Hl /=". iDestruct "Hl" as (?) "[? ?]". iExists [_].
    rewrite heap_mapsto_vec_singleton. iFrame. iSplit => //.
    iIntros (?) "?". iExists _. rewrite heap_mapsto_vec_singleton. by iFrame.
  Qed.
  Next Obligation.
    move=> ty N κ l tid ?? /=. iIntros "#LFT Hshr Htok".
    iMod (bor_exists with "LFT Hshr") as (l') "Hb"; first solve_ndisj.
    iMod (bor_sep with "LFT Hb") as "[Hb1 Hb2]"; first solve_ndisj.
    iMod (bor_sep with "LFT Hb2") as "[_ Hb2]"; first solve_ndisj.
    iFrame. iExists l'.
    iMod (bor_fracture (λ q, l ↦{q} #l')%I with "LFT Hb1") as "$"; first solve_ndisj.
    iApply delay_sharing_later; done.
  Qed.
  Next Obligation. iIntros (?????). iApply tyl_shr_mono. Qed.

  Global Instance box_wf ty `{!TyWf ty} : TyWf (box ty) :=
    { ty_lfts := ty.(ty_lfts); ty_wf_E := ty.(ty_wf_E) }.

  Lemma box_type_incl ty1 ty2 :
    ▷ type_incl ty1 ty2 -∗ type_incl (box ty1) (box ty2).
  Proof.
    iIntros "(#Hsz & #Hp & #Hs)".
    iSplit => //=. iSplit; iModIntro.
    - iIntros (? l).
      iDestruct 1 as (l') "[Hmt [H† Hmt2]]". iExists _. iFrame.
      iSplitL "H†"; first by iModIntro; iDestruct ("Hsz") as %<-.
      iMod "Hmt2". do 2 iModIntro. by iApply "Hp".
    - iIntros (???) "H". iDestruct "H" as (l') "[Hfb #Hvs]".
      iExists l'. iFrame. iIntros "!#". iIntros (F' q) "% Htok".
      iMod ("Hvs" with "[%] Htok") as "Hvs'" => //. iModIntro. iNext.
      iMod "Hvs'" as "[Hshr $]". iApply ("Hs" with "Hshr").
  Qed.

  Global Instance box_mono E L :
    Proper (subtype E L ==> subtype E L) box.
  Proof.
    intros ty1 ty2 Hincl. iIntros (qL) "HL".
    iDestruct (Hincl with "HL") as "#Hincl".
    iClear "∗". iIntros "!# #HE".
    iApply box_type_incl. iApply "Hincl"; auto.
  Qed.
  Global Instance box_proper E L :
    Proper (eqtype E L ==> eqtype E L) box.
  Proof. intros ??[]; split; by apply box_mono. Qed.

  Global Instance box_contractive : Contractive box.
  Proof. solve_type_proper. Qed.

  Global Instance box_send ty :
    Send ty → Send (box ty).
  Proof.
    move => Hsend. apply send_ct => /=.
    iIntros (tid1 tid2 l). iDestruct 1 as (?) "[?[? Hm]]".
    iExists _. iFrame. iMod "Hm". do 2 iModIntro. by iApply send_place_change_tid.
  Qed.

  Global Instance box_sync ty :
    Sync ty → Sync (box ty).
  Proof.
    iIntros (Hsync κ tid1 tid2 l) "H".
    iDestruct "H" as (l') "[Hm #Hshr]".
    iExists _. iFrame "Hm". iAlways. iIntros (F q) "% Htok".
    iMod ("Hshr" with "[] Htok") as "Hfin"; first done. iModIntro. iNext.
    iMod "Hfin" as "{Hshr} [Hshr $]". by iApply Hsync.
  Qed.

End own.

(* Otherwise class search for FoldTypelike diverges. *)
Hint Opaque box box_tyl : typeclass_instances lrust_typing.

Notation "!box" := (box_tyl) (format "!box") : lrust_type_scope.

(* Section box. *)
(*   Context `{!typeG Σ}. *)

(*   Definition box ty := own_ptr ty.(ty_size) ty. *)

(*   Lemma box_type_incl ty1 ty2 : *)
(*     ▷ type_incl ty1 ty2 -∗ type_incl (box ty1) (box ty2). *)
(*   Proof. *)
(*     iIntros "#Hincl". rewrite /box. iApply own_type_incl; last done. *)
(*     iDestruct "Hincl" as "(? & _ & _)". done. *)
(*   Qed. *)

(*   Global Instance box_mono E L : *)
(*     Proper (subtype E L ==> subtype E L) box. *)
(*   Proof. *)
(*     intros ty1 ty2 Hincl. iIntros (qL) "HL". *)
(*     iDestruct (Hincl with "HL") as "#Hincl". *)
(*     iClear "∗". iIntros "!# #HE". *)
(*     iApply box_type_incl. iApply "Hincl"; auto. *)
(*   Qed. *)
(*   Lemma box_mono' E L ty1 ty2 : *)
(*     subtype E L ty1 ty2 → subtype E L (box ty1) (box ty2). *)
(*   Proof. intros. by apply box_mono. Qed. *)
(*   Global Instance box_proper E L : *)
(*     Proper (eqtype E L ==> eqtype E L) box. *)
(*   Proof. intros ??[]; split; by apply box_mono. Qed. *)
(*   Lemma box_proper' E L ty1 ty2 : *)
(*     eqtype E L ty1 ty2 → eqtype E L (box ty1) (box ty2). *)
(*   Proof. intros. by apply box_proper. Qed. *)

(*   Global Instance box_contractive : Contractive box. *)
(*   Proof. solve_type_proper. Qed. *)

(* End box. *)

(* Section util. *)
(*   Context `{!typeG Σ}. *)

(*   (* TODO: see if these lemmas are still useful *) *)
(*   (* Lemma ownptr_own n ty tid v : *) *)
(*   (*   (own_ptr n ty).(ty_own) tid [v] ⊣⊢ *) *)
(*   (*      ∃ (l : loc) (vl : vec val ty.(ty_size)), *) *)
(*   (*        ⌜v = #l⌝ ∗ ▷ l ↦∗ vl ∗ ▷ ty.(ty_own) tid vl ∗ ▷ freeable_sz n ty.(ty_size) l. *) *)
(*   (* Proof. *) *)
(*   (*   iSplit. *) *)
(*   (*   - iIntros "Hown". destruct v as [[|l|]|]; try done. *) *)
(*   (*     iExists l. iDestruct "Hown" as "[Hown $]". rewrite heap_mapsto_ty_own. *) *)
(*   (*     iDestruct "Hown" as (vl) "[??]". eauto with iFrame. *) *)
(*   (*   - iIntros "Hown". iDestruct "Hown" as (l vl) "(% & ? & ? & ?)". subst v. *) *)
(*   (*     iFrame. iExists _. iFrame. *) *)
(*   (* Qed. *) *)

(*   (* Lemma ownptr_uninit_own n m tid v : *) *)
(*   (*   (own_ptr n (uninit m)).(ty_own) tid [v] ⊣⊢ *) *)
(*   (*        ∃ (l : loc) (vl' : vec val m), ⌜v = #l⌝ ∗ ▷ l ↦∗ vl' ∗ ▷ freeable_sz n m l. *) *)
(*   (* Proof. *) *)
(*   (*   rewrite ownptr_own. apply bi.exist_proper=>l. iSplit. *) *)
(*   (*   (* FIXME: The goals here look rather confusing:  One cannot tell that we are looking at *) *)
(*   (*      a statement in Iris; the top-level → could just as well be a Coq implication. *) *) *)
(*   (*   - iIntros "H". iDestruct "H" as (vl) "(% & Hl & _ & $)". subst v. *) *)
(*   (*     iExists vl. iSplit; done. *) *)
(*   (*   - iIntros "H". iDestruct "H" as (vl) "(% & Hl & $)". subst v. *) *)
(*   (*     iExists vl. rewrite /= vec_to_list_length. *) *)
(*   (*     eauto with iFrame. *) *)
(*   (* Qed. *) *)
(* End util. *)

(* Section typing. *)
(*   Context `{!typeG Σ}. *)

(*   (** Typing *) *)
(*   (* Lemma write_own {E L} p ty ty' n : *) *)
(*   (*   ty.(ty_size) = ty'.(ty_size) → typed_write E L [p ◁ own_ptr n ty'] (!p) ty [p ◁ own_ptr n ty]. *) *)
(*   (* Proof. *) *)
(*   (*   move => Hsz. apply typed_write_deref => //. *) *)
(*   (*   iIntros (tid F qL l ?) "_ _ $ Hown !#". *) *)
(*   (*   iDestruct "Hown" as (l') "[Hmt [HT Hfree]]". *) *)
(*   (*   iExists _, _. iFrame. do 3 iModIntro. *) *)
(*   (*   iDestruct (ty_deref with "HT") as (vl) "[Hmt Hvl]". *) *)
(*   (*   iDestruct (ty_size_eq with "Hvl") as %?. iExists _. iFrame. iIntros "Hl !#". *) *)
(*   (*   iSplit; first by iPureIntro; congruence. *) *)
(*   (*   iIntros "!# Hp !#". iExists _. iFrame. by rewrite Hsz. *) *)
(*   (* Qed. *) *)

(*   (* Lemma read_own_copy E L ty n p `{!Copy ty} : *) *)
(*   (*    typed_read E L [p ◁ own_ptr n ty] !p ty [p ◁ own_ptr n ty]. *) *)
(*   (* Proof. *) *)
(*   (*   apply typed_read_deref => //. *) *)
(*   (*   iIntros (tid F qL l ?) "_ _ $ $ Hown !#". *) *)
(*   (*   iDestruct "Hown" as (l') "[Hmt [HT Hfree]]". *) *)
(*   (*   iExists _, _. iFrame. do 3 iModIntro. *) *)
(*   (*   iDestruct (copy_own with "HT") as (vl) "[Hmt #Hvl]". *) *)
(*   (*   iExists _, _. iFrame "Hvl∗". *) *)
(*   (*   iIntros "Hl !# !# Hl' !#". iExists _. iFrame. *) *)
(*   (*   by iApply (ty_ref with "Hl' Hvl"). *) *)
(*   (* Qed. *) *)

(*   (* Lemma read_own_move E L ty n p: *) *)
(*   (*    typed_read E L [p ◁ own_ptr n ty] !p ty [p ◁ own_ptr n $ uninit ty.(ty_size)]. *) *)
(*   (* Proof. *) *)
(*   (*   apply typed_read_deref => //. *) *)
(*   (*   iIntros (tid F qL l ?) "_ _ $ $ Hown !#". *) *)
(*   (*   iDestruct "Hown" as (l') "[Hmt [HT Hfree]]". *) *)
(*   (*   iExists _, _. iFrame. do 3 iModIntro. *) *)
(*   (*   iDestruct (ty_deref with "HT") as (vl) "[Hmt Hvl]". *) *)
(*   (*   iDestruct (ty_size_eq with "Hvl") as %?. *) *)
(*   (*   iExists _, _. iFrame "Hvl∗". *) *)
(*   (*   iIntros "Hl !# !# Hl' !#". iExists _. iFrame. *) *)
(*   (*   iExists _. by iFrame. *) *)
(*   (* Qed. *) *)

(*   Lemma type_new {E L} (n : Z) n' T : *)
(*     0 ≤ n → *)
(*     n' = Z.to_nat n → *)
(*     typed_val_expr E L T (new [ #n ]%E) (own_ptr n' (uninit n')) T. *)
(*   Proof. *)
(*     iIntros (?? Φ tid ?) "#LFT #HE Htl HL HT HΦ". *)
(*     iApply wp_new; try done. iModIntro. *)
(*     iIntros (l) "(H† & Hlft)". *)
(*     iApply ("HΦ" with "[$] [$] [H† Hlft] [$]"). *)
(*     iSplit => //=. iIntros (l') "Hl'". rewrite heap_mapsto_vec_singleton. *)
(*     iExists _. iFrame. iNext. subst n'. *)
(*     rewrite freeable_sz_full Z2Nat.id //. iFrame. *)
(*     iExists (repeat #☠ (Z.to_nat n)). iFrame. by rewrite /= repeat_length. *)
(*   Qed. *)

(*   (* Lemma type_new_subtype ty E L C T x (n : Z) e : *) *)
(*   (*   Closed (x :b: []) e → *) *)
(*   (*   0 ≤ n → *) *)
(*   (*   let n' := Z.to_nat n in *) *)
(*   (*   subtype E L (uninit n') ty → *) *)
(*   (*   (∀ (v : val), typed_body E L C ((v ◁ own_ptr n' ty) :: T) (subst' x v e)) -∗ *) *)
(*   (*   typed_body E L C T (let: x := new [ #n ] in e). *) *)
(*   (* Proof. *) *)
(*   (*   iIntros (????) "Htyp". iApply type_let; [by apply type_new_instr|solve_typing|]. *) *)
(*   (*   iIntros (v). iApply typed_body_mono; last iApply "Htyp"; try done. *) *)
(*   (*   by apply (tctx_incl_frame_r _ [_] [_]), subtype_tctx_incl, own_mono. *) *)
(*   (* Qed. *) *)

(*   Lemma type_delete {E L} ty (n : Z) (n' : nat) p T T' : *)
(*     Z.of_nat (ty.(ty_size)) = n → n = n' → *)
(*     tctx_extract_tytree E L p (◁ own_ptr n' ty) T T' → *)
(*     typed_val_expr E L T (delete [ #n; !#p])%E (uninit 1) ((p ◁ₗ ◁ uninit 1) :: T'). *)
(*   Proof. *)
(*     unfold tctx_extract_tytree => ? ? ->. *)
(*     iIntros ( Φ tid ?) "#LFT #HE Htl HL HT HΦ". *)
(*     rewrite tctx_interp_cons. iDestruct "HT" as "[Ht HT']". *)
(*     iDestruct "Ht" as (γ) "(Hγ & Ht & Hf)". *)
(*     iDestruct "Ht" as (l) "(Hγ2 & Hown)". *)
(*     iDestruct (frac_loc_agree with "[$Hγ $Hγ2]") as %<-. *)
(*     iDestruct "Hown" as (l') "[Hl' [Hown H†]]". wp_read. *)
(*     iDestruct (ty_deref with "Hown") as (vl) "[Hl Hvl]". *)
(*     iDestruct (ty_size_eq with "Hvl") as %Hvl. *)
(*     iApply (wp_delete with "[$Hl H†]"). congruence. *)
(*     - simplify_eq. rewrite Hvl. by iApply freeable_sz_full. *)
(*     - iIntros "!# _". iApply ("HΦ" with "[$] [$] [//]"). *)
(*       rewrite tctx_interp_cons. iFrame. *)
(*       iExists _. iFrame. iExists _. iFrame. *)
(*       iExists [_]. rewrite heap_mapsto_vec_singleton. by iFrame. *)
(*   Qed. *)

(*   (* Lemma type_letalloc_1 {E L} ty C T T' (x : string) p e : *) *)
(*   (*   Closed [] p → Closed (x :b: []) e → *) *)
(*   (*   tctx_extract_hasty E L p ty T T' → *) *)
(*   (*   ty.(ty_size) = 1%nat → *) *)
(*   (*   (∀ (v : val), typed_body E L C ((v ◁ own_ptr 1 ty)::T') (subst x v e)) -∗ *) *)
(*   (*   typed_body E L C T (letalloc: x <- p in e). *) *)
(*   (* Proof. *) *)
(*   (*   iIntros (??? Hsz) "**". iApply type_new. *) *)
(*   (*   - rewrite /Closed /=. rewrite !andb_True. *) *)
(*   (*     eauto 10 using is_closed_weaken with set_solver. *) *)
(*   (*   - done. *) *)
(*   (*   - solve_typing. *) *)
(*   (*   - iIntros (xv) "/=". rewrite -Hsz. *) *)
(*   (*     assert (subst x xv (x <- p ;; e)%E = (xv <- p ;; subst x xv e)%E) as ->. *) *)
(*   (*     { (* TODO : simpl_subst should be able to do this. *) *) *)
(*   (*       unfold subst=>/=. repeat f_equal. *) *)
(*   (*       - by rewrite bool_decide_true. *) *)
(*   (*       - eapply is_closed_subst. done. set_solver. } *) *)
(*   (*     iApply type_assign; [|solve_typing|by eapply write_own|solve_typing]. *) *)
(*   (*     apply subst_is_closed; last done. apply is_closed_of_val. *) *)
(*   (* Qed. *) *)

(*   (* Lemma type_letalloc_n {E L} ty ty1 ty2 C T T' (x : string) p e : *) *)
(*   (*   Closed [] p → Closed (x :b: []) e → *) *)
(*   (*   tctx_extract_hasty E L p ty1 T T' → *) *)
(*   (*   typed_read E L ty1 ty ty2 → *) *)
(*   (*   (∀ (v : val), *) *)
(*   (*       typed_body E L C ((v ◁ own_ptr (ty.(ty_size)) ty)::(p ◁ ty2)::T') (subst x v e)) -∗ *) *)
(*   (*   typed_body E L C T (letalloc: x <-{ty.(ty_size)} !p in e). *) *)
(*   (* Proof. *) *)
(*   (*   iIntros. iApply type_new. *) *)
(*   (*   - rewrite /Closed /=. rewrite !andb_True. *) *)
(*   (*     eauto 10 using is_closed_of_val, is_closed_weaken with set_solver. *) *)
(*   (*   - lia. *) *)
(*   (*   - done. *) *)
(*   (*   - iIntros (xv) "/=". *) *)
(*   (*     assert (subst x xv (x <-{ty.(ty_size)} !p ;; e)%E = *) *)
(*   (*             (xv <-{ty.(ty_size)} !p ;; subst x xv e)%E) as ->. *) *)
(*   (*     { (* TODO : simpl_subst should be able to do this. *) *) *)
(*   (*       unfold subst=>/=. repeat f_equal. *) *)
(*   (*       - eapply (is_closed_subst []). apply is_closed_of_val. set_solver. *) *)
(*   (*       - by rewrite bool_decide_true. *) *)
(*   (*       - eapply is_closed_subst. done. set_solver. } *) *)
(*   (*     rewrite Nat2Z.id. iApply type_memcpy. *) *)
(*   (*     + apply subst_is_closed; last done. apply is_closed_of_val. *) *)
(*   (*     + solve_typing. *) *)
(*   (*     + (* TODO: Doing "eassumption" here shows that unification takes *forever* to fail. *) *)
(*   (*          I guess that's caused by it trying to unify typed_read and typed_write, *) *)
(*   (*          but considering that the Iris connectives are all sealed, why does *) *)
(*   (*          that take so long? *) *) *)
(*   (*       by eapply (write_own ty (uninit _)). *) *)
(*   (*     + solve_typing. *) *)
(*   (*     + done. *) *)
(*   (*     + done. *) *)
(*   (* Qed. *) *)
(* End typing. *)

(* Hint Resolve own_mono' own_proper' box_mono' box_proper' : lrust_typing. *)
             (* write_own read_own_copy : lrust_typing. *)
(* By setting the priority high, we make sure copying is tried before
   moving. *)
(* Hint Resolve read_own_move | 100 : lrust_typing. *)
