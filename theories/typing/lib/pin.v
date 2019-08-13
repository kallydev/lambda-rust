(* TODO: Make this work with typing.v *)
From lrust.lang Require Export tactics memcpy notation.
From iris.proofmode Require Import tactics.
From lrust.lang.lib Require Import new_delete memcpy.
From lrust.typing Require Export type.
From lrust.typing Require Import own shr_bor function cont util type_context programs.
Set Default Proof Using "Type".

Section pinbox.
  Context `{!typeG Σ}.

  (* Need to be able to go shr (pin_box ty) -> pin_shr ty -> shr ty *)
  Program Definition pin_box (ty : type) : type :=
    {| ct_size := 1;
       ct_own tid ps l := (∃ (l' : loc),
         l ↦ #l' ∗ ▷ (ty.(ty_own_place) tid Pinned l' ∗
                        freeable_sz ty.(ty_size) ty.(ty_size) l'))%I;
       ct_shr κ tid ps l :=
         (∃ l':loc, &frac{κ}(λ q', l ↦{q'} #l') ∗
            □ (∀ F q, ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ q.[κ] ={F,F∖↑shrN}▷=∗
                            ty.(ty_shr) κ tid Pinned l' ∗ q.[κ]))%I |}.
  Next Obligation.
    iIntros (ty tid l). iDestruct 1 as (l') "[Hmt [Hop Free]]".
    rewrite -heap_mapsto_vec_singleton. iExists _. iFrame.
    iSplit=>//. iIntros (l0) "H". iExists _. iFrame.
    by rewrite heap_mapsto_vec_singleton.
  Qed.
  Next Obligation. done. Qed.
  Next Obligation.
    move=>ty N κ l tid ps ?? /=. iIntros "#LFT Hshr Htok".
    iMod (bor_exists with "LFT Hshr") as (l') "Hb"; first solve_ndisj.
    iMod (bor_sep with "LFT Hb") as "[Hb1 Hb2]"; first solve_ndisj.
    rewrite bi.later_sep.
    iMod (bor_sep with "LFT Hb2") as "[Hb2 _]"; first solve_ndisj.
    iFrame. iExists l'.
    iMod (bor_fracture (λ q, l ↦{q} #l')%I with "LFT Hb1") as "$"; first solve_ndisj.
    iApply delay_sharing_later; done.
  Qed.
  Next Obligation.
    intros ty κ κ' tid ps l. iIntros "#Hκ #H".
    iDestruct "H" as (l') "[Hfb #Hvs]".
    iExists l'. iSplit. by iApply (frac_bor_shorten with "[]"). iIntros "!# *% Htok".
    iApply (step_fupd_mask_mono F _ _ (F∖↑shrN)); [solve_ndisj..|].
    iMod (lft_incl_acc with "Hκ Htok") as (q') "[Htok Hclose]"; first solve_ndisj.
    iMod ("Hvs" with "[%] Htok") as "Hvs'"; first solve_ndisj. iModIntro. iNext.
    iMod "Hvs'" as "[Hshr Htok]". iMod ("Hclose" with "Htok") as "$".
    by iApply (ty.(ty_shr_mono) with "Hκ").
  Qed.
  Next Obligation. done. Qed.

  Global Instance pin_box_wf ty `{!TyWf ty} : TyWf (pin_box ty) :=
  { ty_lfts := ty.(ty_lfts); ty_wf_E := ty.(ty_wf_E) }.

  (* impl<P> Unpin for Pin<P> where P : Unpin *)
  (* i.e. where Box is Unpin -- which it is, unconditionally -- not ty *)
  Global Instance pin_box_unpin :
    Unpin (pin_box ty).
  Proof. intros; apply unpin_ct; done. Qed.

  Global Instance pin_box_send `{!Send ty} :
    Send (pin_box ty).
  Proof.
    intros; apply send_ct=>/=; intros.
    iDestruct 1 as (l') "[Hmt Hop]". rewrite send_place_change_tid.
    by iExists _; iFrame.
  Qed.

  Global Instance pin_box_sync `{!Sync ty} :
    Sync (pin_box ty).
  Proof.
    iIntros (κ tid1 tid2 ps l). iDestruct 1 as (l') "[#Hshr1 #Hshr2] /=".
    iExists _. iSplit=>//.
    iIntros "!>" (F q) "#H Htok". iSpecialize ("Hshr2" with "H Htok").
    by rewrite sync_change_tid; iApply "Hshr2".
  Qed.
End pinbox.

Section pinshr.
  Context `{!typeG Σ}.

  Program Definition pin_shr (κ : lft) (ty : type) : type :=
    {| st_own tid vl :=
         match vl return _ with
         | [ #(LitLoc l) ] => ▷ ty.(ty_shr) κ tid Pinned l
         | _ => False
         end%I |}.
  Next Obligation. by iIntros (κ ty tid [|[[]|][]]) "H". Qed.
  Next Obligation. intros κ ty tid [|[[]|][]]; apply _. Qed.

  Global Instance pin_shr_wf κ ty `{!TyWf ty} : TyWf (pin_shr κ ty) :=
  { ty_lfts := [κ]; ty_wf_E := ty.(ty_wf_E) ++ ty_outlives_E ty κ }.

  Global Instance pin_shr_copy :
    Copy (pin_shr α ty).
  Proof. eapply _. Qed.

  Global Instance pin_shr_unpin :
    Unpin (pin_shr α ty).
  Proof. done. Qed.

  Global Instance pin_shr_send `{!Sync ty} :
    Send (pin_shr α ty).
  Proof.
    intros; split; intros.
    by destruct vl as [|[[]|][]]=>//=; rewrite sync_change_tid.
    by iDestruct 1 as ([|[[]|][]]) "[Hmt H]"=>//=;
       iExists _; iFrame; rewrite sync_change_tid.
  Qed.

  Global Instance pin_shr_sync `{!Sync ty} :
    Sync (pin_shr α ty).
  Proof. eapply _. Qed.

End pinshr.

Section typing.
  Context `{!typeG Σ}.

  (** Methods when T is Unpin *)
  Definition pin_box_new : val := funrec: <> ["x"] := return: ["x"].

  Lemma pin_box_new_type ty `{!TyWf ty, !Unpin ty, !TyWf (box ty)} :
    typed_val pin_box_new (fn(∅; box ty) → pin_box ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (_ ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=.
    iDestruct "Hty" as (l) "[#P [Hop Free]]". iExists l.
    iFrame. iSplitR=>//. iDestruct "Hop" as (l') "(Hmt & Hop & Free)".
    iExists _. iFrame. by rewrite unpin_not_pinned.
  Qed.

  Definition pin_box_into_inner : val := funrec: <> ["x"] := return: ["x"].

  Lemma pin_box_into_inner_type ty `{!TyWf ty, !Unpin ty, !TyWf (box ty)} :
    typed_val pin_box_new (fn(∅; pin_box ty) → box ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (_ ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=.
    iDestruct "Hty" as (l) "[#P [Hop Free]]". iExists l.
    iFrame. iSplitR=>//. simpl. iDestruct "Hop" as (l') "(Hmt & Hop & Free)".
    iExists _. iFrame. by rewrite unpin_not_pinned.
  Qed.

  (** Methods where P:Deref *)

  Definition pin_box_new_unchecked : val := funrec: <> ["x"] := return: ["x"].

  Lemma pin_box_new_unchecked_type ty `{!TyWf ty, !TyWf (box ty)} :
    typed_val pin_box_new (fn(∅; box ty) → pin_box ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (_ ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=.
    iDestruct "Hty" as (l) "[#P [Hop Free]]". iExists l.
    iFrame. iSplitR=>//. iDestruct "Hop" as (l') "(Hmt & Hop & Free)".
    iExists _. iFrame. by iApply ty_pin.
  Qed.

  Definition pin_box_as_ref : val :=
    funrec: <> ["x"] :=
      letlocal: "t" : 1%nat in
      letlocal: "r" : 1%nat in
      "r" <- ! "x" ;;
      "t" <- ! "r" ;;
      "r" <-{1%nat} ! ! "t" ;;
      (* endlocal: "x" : 1 ;; endlocal: "t" : 1 ;; *)
      return: ["r"].

  Lemma pin_box_as_ref_type ty `{!TyWf ty} :
    typed_val pin_box_as_ref (fn(∀ α, ∅; &shr{α}(pin_box ty)) → (pin_shr α ty)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_letlocal; [solve_typing..|]; iIntros (t); simpl_subst.
    iApply type_letlocal; [solve_typing..|]; iIntros (r); simpl_subst.
    (* Drop to Iris level *)
    iIntros (N) "#LFT #HE Htl HL HC".
    rewrite 2!tctx_interp_cons tctx_interp_singleton 2!tctx_hasty_loc.
    iIntros "[[Hr Fr][[Ht Ft] Hx]]". iDestruct "Hx" as (l0 Hp) "(Hx & Fx)".
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "([Htok1 Htok2] & HL & Hclose1)"; [solve_typing..|].
    iPoseProof (ty_deref with "Hx") as (vl_x) "[Hl0↦ Hovx]".
    destruct vl_x as [|[[]|][]]=>//=.
    wp_bind (!_)%E. wp_bind (of_val x).
    iApply (wp_wand with "[]"); first by iApply (wp_eval_path _ _ _ Hp).
    iIntros (? ->)=>/=. rewrite heap_mapsto_vec_singleton. wp_read.
    iDestruct "Hr" as (vl_r) "[Hr↦ %]".
    (* FIXME don't have case: from SSreflect so have to use auto-generated hyp names *)
    destruct (list_singleton_reflect vl_r)=>//=; rewrite e.
    rewrite heap_mapsto_vec_singleton; wp_write. wp_read.
    iDestruct "Ht" as (vl_t) "[Ht↦ %]".
    destruct (list_singleton_reflect vl_t)=>//=; rewrite e0.
    rewrite heap_mapsto_vec_singleton; wp_write. wp_read.
    iDestruct "Hovx" as (l') "[Hfrac #Hshr]".
    iMod (frac_bor_acc with "LFT Hfrac Htok1") as (q') "[>Hl↦ Hclose2]"; first done.
    (* auto vec_to_list_length *)
    rewrite -(heap_mapsto_vec_singleton r) -(heap_mapsto_vec_singleton l).
    wp_bind (_ <-{_} ! _)%E.
    iSpecialize ("Hshr" with "[] Htok2"); last iApply (wp_step_fupd with "Hshr")=>//=; first done.
    wp_apply (wp_memcpy with "[$Hr↦ $Hl↦]"); try done.
    iIntros "[Hr↦ Hl↦]". iMod ("Hclose2" with "Hl↦") as "Htok1".
    iIntros "[#Hshr Htok2] !>". iCombine "Htok1 Htok2" as "Htok".
    wp_seq. iMod ("Hclose1" with "Htok HL") as "HL".
    iApply (type_type _ _ _ [(#r) ◁ (pin_shr α ty)] with "[] LFT HE Htl HL HC"); last first.
    { rewrite tctx_interp_singleton tctx_hasty_loc /=. iFrame. iExists _. iFrame. done. }
    iApply type_jump; [solve_typing..].
  Qed.

  Definition pin_shr_get_ref : val := funrec: <> ["x"] := return: ["x"].

  Lemma pin_shr_get_ref_type ty `{!TyWf ty} :
    typed_val pin_shr_get_ref (fn(∀ α, ∅; pin_shr α ty) → (&shr{α} ty)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=.
    iDestruct "Hty" as (l) "[#P [Hop Free]]". iExists l.
    iFrame; iSplitR=>//.
    iDestruct "Hop" as ([|[[]|][]]) "[Hmt H]"=>//=.
    iExists _. iFrame. by iApply ty_shr_unpin.
  Qed.

  End typing.