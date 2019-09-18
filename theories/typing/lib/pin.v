(* TODO: Make this work with typing.v *)
From lrust.lang Require Export tactics memcpy notation.
From iris.proofmode Require Import tactics.
From lrust.lang.lib Require Import new_delete memcpy.
From lrust.typing Require Export type.
From lrust.typing Require Import product own shr_bor uniq_bor function cont util type_context programs.
Set Default Proof Using "Type".

(* FIXME: these are all copy/paste from the original definitions, with
  NotPinned changed to Pinned. How to best remove the duplication? *)
Section pinbox.
  Context `{!typeG Σ}.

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

  Lemma pin_box_type_incl ty1 ty2 :
    ▷ type_incl ty1 ty2 -∗ type_incl (pin_box ty1) (pin_box ty2).
  Proof.
    iIntros "(#Hsz & #Hop & #Hshr)". iSplit; first done. iSplit.
    - iIntros (tid ps l) "!>". iDestruct 1 as (l') "(Hmt & Hop1 & Hf1)".
      iExists _. iFrame. iNext. iSplitL "Hop1";
      by [iApply "Hop" | iDestruct "Hsz" as "<-"].
    - iIntros (κ tid ps l) "!>". iDestruct 1 as (l') "[Hfrac1 #Hshr1]".
      iExists l'. iFrame. iIntros (F q) "% !> Htok".
      iMod ("Hshr1" with "[] Htok") as "H"; first done.
      iIntros "!> !>". iMod ("H") as "[H $]". by iApply ("Hshr" with "H").
  Qed.

  Global Instance pin_box_mono E L :
    Proper (subtype E L ==> subtype E L) pin_box.
  Proof.
    intros ty1 ty2 Hincl. iIntros (qL) "HL".
    iDestruct (Hincl with "HL") as "#Hincl".
    iIntros "!> #HE". iSpecialize ("Hincl" with "HE").
    iApply pin_box_type_incl. iApply "Hincl"; auto.
  Qed.
  Lemma pin_box_mono' E L ty1 ty2 :
    subtype E L ty1 ty2 → subtype E L (pin_box ty1) (pin_box ty2).
  Proof. intros. by apply pin_box_mono. Qed.
  Global Instance pin_box_proper E L :
    Proper (eqtype E L ==> eqtype E L) pin_box.
  Proof. intros ??[]; split; by apply pin_box_mono. Qed.
  Lemma pin_box_proper' E L ty1 ty2 :
    eqtype E L ty1 ty2 → eqtype E L (pin_box ty1) (pin_box ty2).
  Proof. intros. by apply pin_box_proper. Qed.

  Global Instance pin_box_contractive : Contractive pin_box.
  Proof. (* solve_type_proper. Qed. *) Admitted.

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

  Lemma pin_shr_type_incl κ1 κ2 ty1 ty2 :
    κ2 ⊑ κ1 -∗ type_incl ty1 ty2 -∗ type_incl (pin_shr κ1 ty1) (pin_shr κ2 ty2).
  Proof.
    iIntros "#Hκ #[_ [_ Hty]]". iApply type_incl_simple_type. simpl.
    iIntros "!#" (tid [|[[]|][]]) "H"; try done. iApply "Hty".
    iApply (ty1.(ty_shr_mono) with "Hκ"). done.
  Qed.

  Global Instance pin_shr_mono E L :
    Proper (flip (lctx_lft_incl E L) ==> subtype E L ==> subtype E L) pin_shr.
  Proof.
    intros κ1 κ2 Hκ ty1 ty2 Hty.
    iIntros (?) "/= HL". iDestruct (Hκ with "HL") as "#Hincl".
    iDestruct (Hty with "HL") as "#Hty". iIntros "!# #HE".
    iApply pin_shr_type_incl.
    - by iApply "Hincl".
    - by iApply "Hty".
  Qed.
  Global Instance pin_shr_mono_flip E L :
    Proper (lctx_lft_incl E L ==> flip (subtype E L) ==> flip (subtype E L)) pin_shr.
  Proof. intros ??????. by apply pin_shr_mono. Qed.
  Global Instance pin_shr_proper E L :
    Proper (lctx_lft_eq E L ==> eqtype E L ==> eqtype E L) pin_shr.
  Proof. intros ??[] ??[]. by split; apply pin_shr_mono. Qed.

  Global Instance shr_type_contractive κ : Contractive (pin_shr κ).
  Proof. (* solve_type_proper. Qed. *) Admitted.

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

Section pinmut.
  Context `{!typeG Σ}.

  Program Definition pin_mut (κ:lft) (ty:type) : type :=
    {| ct_size := 1;
       ct_own tid ps l := ∃ (l' : loc), l ↦#l' ∗ &{κ} (ty.(ty_own_place) tid Pinned l');
       ct_shr κ' tid ps l :=
         ∃ l':loc, &frac{κ'}(λ q', l ↦{q'} #l') ∗
           □ ∀ F q, ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ q.[κ⊓κ']
               ={F, F∖↑shrN}▷=∗ ty.(ty_shr) (κ⊓κ') tid Pinned l' ∗ q.[κ⊓κ']
    |}%I.
  Next Obligation.
    iIntros (????) "Hl". iDestruct "Hl" as (?) "[? ?]". iExists [_].
    rewrite heap_mapsto_vec_singleton. iFrame.
    iSplit => //. iIntros (?) "?". iExists _. rewrite heap_mapsto_vec_singleton. by iFrame.
  Qed.
  Next Obligation. done. Qed.
  Next Obligation.
    move=> κ ty N κ' l tid ps ??. iIntros "#LFT Hshr Htok".
    iMod (bor_exists with "LFT Hshr") as (l') "Hb"; first solve_ndisj.
    iMod (bor_sep with "LFT Hb") as "[Hb1 Hb2]"; first solve_ndisj.
    iFrame. iExists l'.
    iMod (bor_fracture (λ q, l ↦{q} #l')%I with "LFT Hb1") as "$"; first solve_ndisj.
    iApply delay_sharing_nested; try done. iApply lft_incl_refl.
  Qed.
  Next Obligation.
    intros κ0 ty κ κ' tid ps l. iIntros "#Hκ #H".
    iDestruct "H" as (l') "[Hfb Hvs]". iAssert (κ0⊓κ' ⊑ κ0⊓κ)%I as "#Hκ0".
    { iApply lft_intersect_mono. iApply lft_incl_refl. done. }
    iExists l'. iSplit. by iApply (frac_bor_shorten with "[]").
    iIntros "!# * % Htok". iApply (step_fupd_mask_mono F _ _ (F∖↑shrN)); try solve_ndisj.
    iMod (lft_incl_acc with "Hκ0 Htok") as (q') "[Htok Hclose]"; first solve_ndisj.
    iMod ("Hvs" with "[%] Htok") as "Hvs'"; first solve_ndisj. iModIntro. iNext.
    iMod "Hvs'" as "[#Hshr Htok]". iMod ("Hclose" with "Htok") as "$".
    by iApply (ty_shr_mono with "Hκ0").
  Qed.
  Next Obligation. done. Qed.

  Global Instance pin_mut_wf κ ty `{!TyWf ty} : TyWf (pin_mut κ ty) :=
    { ty_lfts := [κ]; ty_wf_E := ty.(ty_wf_E) ++ ty_outlives_E ty κ }.

  Global Instance pin_mut_mono E L :
    Proper (flip (lctx_lft_incl E L) ==> eqtype E L ==> subtype E L) pin_mut.
  Proof.
    move => κ1 κ2 Hκ ty1 ty2 /eqtype_unfold Hty. iIntros (?) "HL".
    iDestruct (Hty with "HL") as "#Hty". iDestruct (Hκ with "HL") as "#Hκ".
    iIntros "!# #HE". iDestruct ("Hty" with "HE") as "(_ & #Hp & #Hs)"; [done..|clear Hty].
    iSpecialize ("Hκ" with "HE"). iSplit => //. iSplit; iModIntro.
    - iIntros (?? l) "H /=". iDestruct "H" as (l') "[Hmt Hbor]". iExists _. iFrame.
      iApply (bor_shorten with "Hκ"). by iApply bor_iff.
    - iIntros (κ ???) "H". iAssert (κ2 ⊓ κ ⊑ κ1 ⊓ κ)%I as "#Hincl'".
      { iApply lft_intersect_mono. done. iApply lft_incl_refl. }
      iDestruct "H" as (l') "[Hbor #Hupd]". iExists l'. iIntros "{$Hbor}!# %%% Htok".
      iMod (lft_incl_acc with "Hincl' Htok") as (q') "[Htok Hclose]"; first solve_ndisj.
      iMod ("Hupd" with "[%] Htok") as "Hupd'"; try done. iModIntro. iNext.
      iMod "Hupd'" as "[H Htok]". iMod ("Hclose" with "Htok") as "$".
      iApply ty_shr_mono; [done..|]. by iApply "Hs".
  Qed.
  Global Instance pin_mut_mono_flip E L :
    Proper (lctx_lft_incl E L ==> eqtype E L ==> flip (subtype E L)) pin_mut.
  Proof. intros ??????. apply pin_mut_mono. done. by symmetry. Qed.
  Global Instance pin_mut_proper E L :
    Proper (lctx_lft_eq E L ==> eqtype E L ==> eqtype E L) pin_mut.
  Proof. intros ??[]; split; by apply pin_mut_mono. Qed.

  Global Instance pin_mut_contractive κ : Contractive (pin_mut κ).
  Proof. (* solve_type_proper. Qed. *) Admitted.

  Global Instance pin_mut_unpin :
    Unpin (pin_mut α ty).
  Proof. done. Qed.

  Global Instance pin_mut_send κ ty :
    Send ty → Send (pin_mut κ ty).
  Proof.
    move => Hsend. apply send_ct => /=.
    iIntros (tid1 tid2 l). iDestruct 1 as (?) "[??]". iExists _. iFrame.
    iApply bor_iff; last done. iNext. iAlways.
    iApply bi.equiv_iff. by iSplit; iApply send_place_change_tid.
  Qed.

  Global Instance pin_mut_sync κ ty :
    Sync ty → Sync (pin_mut κ ty).
  Proof.
    iIntros (Hsync κ' tid1 tid2 l). iDestruct 1 as (l') "[Hm #Hshr]".
    iExists l'. iFrame "Hm". iAlways. iIntros (F q) "% Htok".
    iMod ("Hshr" with "[] Htok") as "Hfin"; first done. iClear "Hshr".
    iModIntro. iNext. iMod "Hfin" as "[Hshr $]". iApply Hsync. done.
  Qed.

End pinmut.

(*** Generic pins ***)
Class TyWfα `{!typeG Σ} (t : lft → type) := ty_wf_forall :> ∀ α,  TyWf (t α).

Class DerefPin `{!typeG Σ} (ptr : pin_state → lft → type) (target : type) := {
  wf_target :> TyWf target;
  wf_ptr ps :> TyWfα (ptr ps);

  (* pin_deref sometimes needs an extra ▷ (compared to deref), e.g. when pin_ptr = pin_shr *)
  pin_deref : val;
  pin_as_ref_type : typed_val pin_deref (fn(∀ '(α, β), ∅; &shr{α} (ptr Pinned β)) → pin_shr α target);

  (* This is trivial, but required to make sure that the `ptr`
  constructor actually returns related Pinned/NotPinned variants. *)
  unpin_equiv `{!Unpin target} κ tid l :
    ty_own_place (ptr NotPinned κ) tid NotPinned l ≡ ty_own_place (ptr Pinned κ) tid NotPinned l;
  ptr_size_eq κ : ty_size (ptr Pinned κ) = ty_size (ptr NotPinned κ);
}.

Section generic_def.
  Context `{!typeG Σ}.

  Definition box_ptr (target : type) (ps : pin_state) (α : lft) :=
    match ps with
    | NotPinned => box target
    | Pinned => pin_box target
    end.

  (** PinBox **)
  Program Definition pin_box_deref_pin `{!TyWf ty} : DerefPin (box_ptr ty) ty :=
  {| pin_deref :=
        funrec: <> ["x"] :=
          letlocal: "r" : 1%nat in
          "r" <- (! (! "x")) ;;
          endlocal: "x" : 1 ;; return: ["r"];
  |}.
  Next Obligation. intros ????. destruct ps. by apply @pin_box_wf. by apply @box_wf. Defined.
  Next Obligation.
    intros ty tywf.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros ([α β] ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_letlocal; [solve_typing..|]; iIntros (r); simpl_subst.
    (* Drop to Iris level *)
    iIntros (N) "#LFT #HE Htl HL HC".
    rewrite tctx_interp_cons tctx_interp_singleton tctx_hasty_loc.
    iIntros "[[Hr Fr] Hx]". iDestruct "Hx" as (l0 Hp) "(Hx & Fx)".
    iPoseProof (ty_deref with "Hx") as (vl_x) "[Hl0↦ Hovx]".
    iDestruct "Hr" as (vl_r) "[Hr↦ %]".
    destruct vl_r as [|vr0 [|]]=>//=.  destruct vl_x as [|[[]|][]]=>//=.
    rewrite !heap_mapsto_vec_singleton.
    wp_bind (!_)%E. wp_bind (of_val x).
    iApply (wp_wand with "[]"); first by iApply (wp_eval_path _ _ _ Hp).
    iIntros (? ->)=>/=.
    wp_read.
    iDestruct "Hovx" as (l') "[Hfrac #Hshr]".
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "(Htok & HL & Hclose1)"; [solve_typing..|].
    iMod (frac_bor_acc with "LFT Hfrac Htok") as (q') "[>Hl↦ Hclose2]"; first done.
    wp_read.
    iMod ("Hclose2" with "Hl↦") as "Htok".
    wp_bind (_ <- _)%E.
    iSpecialize ("Hshr" with "[] Htok"); last iApply (wp_step_fupd with "Hshr")=>//=; first done.
    wp_write.
    iIntros "[#Hshr Htok] !>". wp_seq.
    iMod ("Hclose1" with "Htok HL") as "HL".
    iApply (type_type _ _ _ [x ◁ uninit.uninit 1 ; (#r) ◁ (pin_shr α ty)]
              with "[] LFT HE Htl HL HC"); last first.
    { rewrite tctx_interp_cons tctx_interp_singleton tctx_hasty_loc tctx_hasty_loc'//=.
      iFrame. rewrite -2!heap_mapsto_vec_singleton. iSplitL "Hl0↦"; by iExists _; iFrame. }
    iApply type_endlocal; [solve_typing..|].
    iApply type_jump; [solve_typing..].
  Qed.
  Next Obligation.
    intros ty tywf tyun κ tid l. iSplit=>//=;
    iDestruct 1 as (l') "(Hmt & Hop & Hf)"; iExists _; iFrame;
    by [iApply ty_pin | rewrite unpin_own_not_pinned].
  Qed.

  Definition shr_ptr (target : type) (ps : pin_state) (α : lft) :=
    match ps with
    | NotPinned => shr_bor α target
    | Pinned => pin_shr α target
    end.

  (** PinShr **)
  Program Definition pin_shr_deref_pin `{!TyWf ty} : DerefPin (shr_ptr ty) ty :=
  {| pin_deref :=
        funrec: <> ["x"] :=
          letlocal: "r" : 1%nat in
          (* Split up to get an extra ▷ from the write *)
          "r" <- ! "x" ;;
          "r" <- ! (! "r") ;;
          endlocal: "x" : 1 ;; return: ["r"];
  |}.
  Next Obligation. done. Qed.
  Next Obligation. intros ????; destruct ps; apply _. Defined.
  Next Obligation.
    intros ty wfty.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros ([α β] ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_letlocal; [solve_typing..|]; iIntros (r); simpl_subst.
    (* Drop to Iris level *)
    iIntros (N) "#LFT #HE Htl HL HC".
    rewrite tctx_interp_cons tctx_interp_singleton tctx_hasty_loc.
    iIntros "[[Hr Fr] Hx]". iDestruct "Hx" as (l0 Hp) "(Hx & Fx)".
    (* Get the first ↦ (x) *)
    iPoseProof (ty_deref with "Hx") as (vl_x) "[Hl0↦ Hovx]".
    iDestruct "Hr" as (vl_r) "[Hr↦ %]".
    destruct vl_r as [|vr0 [|]]=>//=.  destruct vl_x as [|[[]|][]]=>//=.
    rewrite !heap_mapsto_vec_singleton.
    (* Break down argument `x` *)
    wp_bind (!_)%E. wp_bind (of_val x).
    iApply (wp_wand with "[]"); first by iApply (wp_eval_path _ _ _ Hp).
    iIntros (? ->)=>/=.
    (* Deref first *)
    wp_read.
    (* Write to get rid of later *)
    wp_write.
    (* ▷: Get the second ↦ (&shr) *)
    iDestruct "Hovx" as (l') "[Hfrac Hshr]".
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "(Htok & HL & Hclose1)"; [solve_typing..|].
    iMod (frac_bor_acc with "LFT Hfrac Htok") as (q') "[>Hl↦ Hclose2]"; first done.
    destruct l' as [|[[]|][]]=>//=.
    (* ▷: *)
    rewrite heap_mapsto_vec_singleton. wp_read.
    (* Deref second *)
    wp_read.
    (* Token manipulation *)
    iMod ("Hclose2" with "Hl↦") as "Htok".
    (* Write *)
    wp_write.
    (* Close *)
    iDestruct (lctx_lft_incl_incl α β with "HL HE") as "#Hαβ"; [solve_typing..|].
    iMod ("Hclose1" with "Htok HL") as "HL".
    iApply (type_type _ _ _ [x ◁ uninit.uninit 1 ; (#r) ◁ (pin_shr α ty)]
              with "[] LFT HE Htl HL HC"); last first.
    { rewrite tctx_interp_cons tctx_interp_singleton tctx_hasty_loc tctx_hasty_loc'//=.
      iFrame. rewrite -2!heap_mapsto_vec_singleton. iSplitL "Hl0↦"; first by iExists _; iFrame.
      by iExists _; iFrame; iApply (ty_shr_mono with "[] Hshr"). }
    iApply type_endlocal; [solve_typing..|].
    iApply type_jump; [solve_typing..].
  Qed.
  Next Obligation.
    intros ty tywf tyun κ tid l. iSplit=>//=;
    iDestruct 1 as (vl) "[Hmt H]"; iExists _; iFrame; destruct vl as [|[[]|][]]=>//=;
    by [rewrite unpin_shr_change_ps | apply ty_shr_unpin].
  Qed.
  Next Obligation. done. Qed.

  Definition uniq_ptr (target : type) (ps : pin_state) (α : lft) :=
    match ps with
    | NotPinned => uniq_bor α target
    | Pinned => pin_mut α target
    end.

  (** PinMut **)
  Program Definition pin_mut_deref_pin `{!TyWf ty} : DerefPin (uniq_ptr ty) ty :=
  {| pin_deref :=
        funrec: <> ["x"] :=
          letlocal: "r" : 1%nat in
          "r" <- (! (! "x")) ;;
          endlocal: "x" : 1 ;; return: ["r"];
  |}.
  Next Obligation. intros ????. destruct ps. by apply @pin_mut_wf. by apply @uniq_bor_wf. Defined.
  Next Obligation.
    intros ty tywf.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros ([α β] ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_letlocal; [solve_typing..|]; iIntros (r); simpl_subst.
    (* Drop to Iris level *)
    iIntros (N) "#LFT #HE Htl HL HC".
    rewrite tctx_interp_cons tctx_interp_singleton tctx_hasty_loc.
    iIntros "[[Hr Fr] Hx]". iDestruct "Hx" as (l0 Hp) "(Hx & Fx)".
    iPoseProof (ty_deref with "Hx") as (vl_x) "[Hl0↦ Hovx]".
    iDestruct "Hr" as (vl_r) "[Hr↦ %]".
    destruct vl_r as [|vr0 [|]]=>//=.  destruct vl_x as [|[[]|][]]=>//=.
    rewrite !heap_mapsto_vec_singleton.
    wp_bind (!_)%E. wp_bind (of_val x).
    iApply (wp_wand with "[]"); first by iApply (wp_eval_path _ _ _ Hp).
    iIntros (? ->)=>/=.
    wp_read.
    iDestruct "Hovx" as (l') "[Hfrac #Hshr]".
    iMod (lctx_lft_alive_tok α with "HE HL") as (qα) "(Hα & HL & Hcloseα)"; [solve_typing..|].
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "(Hβ & HL & Hcloseβ)"; [solve_typing..|].
    iMod (frac_bor_acc with "LFT Hfrac Hα") as (q') "[>Hl↦ Hclose2]"; first done.
    wp_read.
    iMod ("Hclose2" with "Hl↦") as "Hα".
    iDestruct (lft_intersect_acc with "Hβ Hα") as (qβα) "[Hβα Hcloseβα]".
    wp_bind (_ <- _)%E.
    iSpecialize ("Hshr" with "[] Hβα"); last iApply (wp_step_fupd with "Hshr")=>//=; first done.
    wp_write.
    iIntros "[#Hshr Hβα] !>". wp_seq.
    iDestruct ("Hcloseβα" with "Hβα") as "[Hβ Hα]".
    iMod ("Hcloseβ" with "Hβ HL") as "HL". iMod ("Hcloseα" with "Hα HL") as "HL".
    iApply (type_type _ _ _ [x ◁ uninit.uninit 1 ; (#r) ◁ (pin_shr α ty)]
              with "[] LFT HE Htl HL HC"); last first.
    { rewrite tctx_interp_cons tctx_interp_singleton tctx_hasty_loc tctx_hasty_loc'//=.
      iFrame. rewrite -2!heap_mapsto_vec_singleton. iSplitL "Hl0↦"; first by iExists _; iFrame.
      iExists _. iFrame. iApply (ty_shr_mono with "[] Hshr").
      iApply lft_incl_glb; last by iApply lft_incl_refl.
      rewrite /elctx_interp 2!big_sepL_app /=.
      by iDestruct "HE" as "[[_ [$ _]]  _]". }
    iApply type_endlocal; [solve_typing..|].
    iApply type_jump; [solve_typing..].
  Qed.
  Next Obligation.
    intros ty tywf tyun κ tid l. iSplit=>//=;
    iDestruct 1 as (l') "[Hmt Hop]"; iExists _; iFrame;
    by [iApply ty_pin | rewrite unpin_own_not_pinned].
  Qed.
  Next Obligation. done. Qed.

End generic_def.

Section generic_typing.
  (* ptr is the pointer type constructor *)
  Context `{!typeG Σ} (target : type) (ptr : pin_state → lft → type) `{!DerefPin ptr target}.

  Definition pin_new : val := funrec: <> ["x"] := return: ["x"].
  Definition pin_into_inner : val := funrec: <> ["x"] := return: ["x"].

  Lemma pin_new_type_generic `{!Unpin target} :
    typed_val pin_new (fn(∀ α, ∅; (ptr NotPinned α)) → (ptr Pinned α)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=.
    iDestruct "Hty" as (l) "[#P [Hop Free]]". iExists l.
    by rewrite unpin_equiv ptr_size_eq; iFrame.
  Qed.

  Lemma pin_into_inner_type_generic `{!Unpin target} :
    typed_val pin_into_inner (fn(∀ α, ∅; (ptr Pinned α)) → (ptr NotPinned α)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=.
    iDestruct "Hty" as (l) "[#P [Hop Free]]". iExists l.
    by rewrite unpin_equiv ptr_size_eq; iFrame.
  Qed.

  Lemma pin_as_ref_type_generic :
    typed_val pin_deref (fn(∀ '(α, β), ∅; &shr{α} (ptr Pinned β)) → pin_shr α target).
  Proof. by apply pin_as_ref_type. Qed.

End generic_typing.

(*** "Primitive" pins ***)
Section specific_typing.
  Context `{!typeG Σ}.

  (** PinBox **)
  (* This is box::pin() *)
  Definition pin_box_new_unchecked : val := funrec: <> ["x"] := return: ["x"].

  Lemma pin_box_new_unchecked_type ty `{!TyWf ty, !TyWf (box ty)} :
    typed_val pin_box_new_unchecked (fn(∅; box ty) → pin_box ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (_ ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=.
    iDestruct "Hty" as (l) "[#P [Hop Free]]". iExists l.
    iFrame. iSplitR=>//. iDestruct "Hop" as (l') "(Hmt & Hop & Free)".
    iExists _. iFrame. by iApply ty_pin.
  Qed.


  (** Methods where P:DerefMut *)
  Definition pin_box_as_mut : val :=
    funrec: <> ["x"] :=
      letlocal: "r" : 1%nat in
      "r" <- (! (! "x")) ;;
      endlocal: "x" : 1 ;; return: ["r"].

  Lemma pin_box_as_mut_type ty `{!TyWf ty} :
    typed_val pin_box_as_mut (fn(∀ α, ∅; &uniq{α}(pin_box ty)) → (pin_mut α ty)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_letlocal; [solve_typing..|]; iIntros (r); simpl_subst.
    (* Drop to Iris level *)
    iIntros (N) "#LFT #HE Htl HL HC".
    rewrite tctx_interp_cons tctx_interp_singleton tctx_hasty_loc.
    iIntros "[[Hr Fr] Hx]". iDestruct "Hx" as (l0 Hp) "(Hx & Fx)".
    iDestruct "Hr" as (vl_r) "[Hr↦ %]".
    destruct vl_r as [|vr0 [|]]=>//=.
    rewrite !heap_mapsto_vec_singleton.
    (* Break down argument `x` *)
    wp_bind (!_)%E. wp_bind (of_val x).
    iApply (wp_wand with "[]"); first by iApply (wp_eval_path _ _ _ Hp).
    iIntros (? ->)=>/=.
    iDestruct "Hx" as (l') "[Hl0↦ Huniq]".
    (* Deref first *)
    wp_read.
    (* Get the second ↦ (&uniq) *)
    iMod (bor_exists with "LFT Huniq") as (l1) "Huniq"; first done.
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "(Htok & HL & Hclose1)"; [solve_typing..|].
    iMod (bor_sep with "LFT Huniq") as "[Hl↦ Hown]"; first done.
    iMod (bor_acc with "LFT Hl↦ Htok") as "[Hl↦ Hclose2]"; first done.
    (* Deref second *)
    wp_read.
    (* Token manipulation *)
    iMod ("Hclose2" with "Hl↦") as "[Hl↦ Htok]".
    (* Prepare to use the resource *)
    iMod (bor_later_tok with "LFT Hown Htok") as "Hown"; first done.
    (* Write -- take step *)
    wp_write.
    (* Now get the resource *)
    iMod "Hown" as "[Hown Htok]".
    iMod (bor_sep with "LFT Hown") as "[Hown Hfree]"; first done.
    (* Close *)
    iMod ("Hclose1" with "Htok HL") as "HL".
    iApply (type_type _ _ _ [x ◁ uninit.uninit 1 ; (#r) ◁ (pin_mut α ty)]
              with "[] LFT HE Htl HL HC"); last first.
    { rewrite tctx_interp_cons tctx_interp_singleton tctx_hasty_loc tctx_hasty_loc'//=.
      iFrame. rewrite -(heap_mapsto_vec_singleton l0).
      iSplitL "Hl0↦"; by iExists _; iFrame. }
    iApply type_endlocal; [solve_typing..|].
    iApply type_jump; [solve_typing..].
  Qed.

  Definition pin_box_set ty `{!Drop ty} : val :=
  funrec: <> ["p" ; "v"] :=
    letlocal: "t" : 1%nat in
    "t" <- ! (! "p") ;;
    letcall: "_" := (drop_in_place ty) [! "t"]%E in
    ! "t" <-{ty_size ty} ! "v" ;;
    endlocal: "p" : 1 ;; endlocal: "v" : (ty_size ty) ;;
    endlocal: "t" : 1 ;;
    letlocal: "r" : 0%nat in return: ["r"].

  Lemma pin_box_set_type ty `{!TyWf ty, !Drop ty} :
    typed_val (pin_box_set ty) (fn(∀ α, ∅; &uniq{α}(pin_box ty), ty) → unit).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>p v. simpl_subst.
    iApply type_letlocal; [solve_typing..|]; iIntros (t); simpl_subst.
    (* Drop to Iris level *)
    iIntros (N) "#LFT #HE Htl HL HC".
    rewrite 2!tctx_interp_cons tctx_interp_singleton tctx_hasty_loc.
    iIntros "[[Ht Ft] [Hp Hv]]". iDestruct "Hp" as (l0 Hp) "(Hx & Fx)".
    iDestruct "Ht" as (vl_t) "[Hr↦ %]".
    destruct vl_t as [|vt0 [|]]=>//=.
    rewrite !heap_mapsto_vec_singleton.
    (* Break down argument `p` *)
    wp_bind (!_)%E. wp_bind (of_val p).
    iApply (wp_wand with "[]"); first by iApply (wp_eval_path _ _ _ Hp).
    iIntros (? ->)=>/=.
    iDestruct "Hx" as (l') "[Hl0↦ Huniq]".
    (* Open the borrow to use ▷ *)
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "(Htok & HL & Hclose1)"; [solve_typing..|].
    iMod (bor_acc with "LFT Huniq Htok") as "[Huniq Hclose2]"; first done.
    (* Deref first *)
    wp_read.
    (* Get the second ↦ (&uniq) *)
    iDestruct "Huniq" as (l'0) "[Hl↦ [Hop Hfree]]".
    (* Deref second *)
    wp_read.
    (* Write -- take step *)
    wp_write.
    (* Call drop_in_place *)
    wp_rec. wp_read.
    iApply (drop_spec with "LFT HE Htl Hop").
    iIntros "Htl". iDestruct 1 as (vl_i) "[H↦ Hlen]". iDestruct "Hlen" as %Hlen.
    (* Do the memcpy *)
    wp_rec. wp_read.
    iDestruct "Hv" as (lv Hv) "[Hv Fv]". wp_bind (of_val v).
    iApply (wp_wand with "[]"); first by iApply (wp_eval_path _ _ _ Hv).
    iIntros (? ->)=>/=.
    iPoseProof (ty_deref with "Hv") as (vl) "[Hv↦ Hov]".
    iDestruct (ty_size_eq with "Hov") as %Hlen'.
    (* drop reclaims ownership of memory #l *)
    wp_apply (wp_memcpy with "[$H↦ $Hv↦]"); try by [rewrite Hlen | rewrite Hlen'].
    iIntros "[H↦ Hlv↦]". wp_seq.
    (* we have the new value NotPinned, and we Pin it *)
    iPoseProof (ty_ref with "H↦ Hov") as "Hop".
    iPoseProof (ty_pin with "Hop") as "Hop".
    (* Close *)
    iMod ("Hclose2" with "[Hl↦ Hop Hfree]") as "[Huniq Htok]".
    { iNext. iExists _. iFrame. }
    iMod ("Hclose1" with "Htok HL") as "HL".
    iApply (type_type _ _ _ [p ◁ &uniq{α}(pin_box ty) ; v ◁ uninit.uninit (ty_size ty);
                             (#t) ◁ uninit.uninit 1]
              with "[] LFT HE Htl HL HC"); last first.
    { rewrite !tctx_interp_cons tctx_interp_nil tctx_hasty_loc.
      rewrite tctx_hasty_loc' //= tctx_hasty_loc' //=. iFrame.
      iSplitL "Huniq Hl0↦"; first by iExists _; iFrame.
      iSplitL "Hlv↦"; first by iExists _; iFrame.
      rewrite -heap_mapsto_vec_singleton.
      by iExists _; iFrame. }
    do 3 (iApply type_endlocal; [solve_typing..|]).
    iApply type_letlocal; [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_jump; solve_typing.
  Qed.

  (** PinShr **)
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

  (** PinMut **)
  Definition pin_mut_get_mut : val := funrec: <> ["x"] := return: ["x"].

  Lemma pin_mut_get_mut_type ty `{!TyWf ty, !Unpin ty} :
    typed_val pin_mut_get_mut (fn(∀ α, ∅; pin_mut α ty) → &uniq{α} ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=.
    iDestruct "Hty" as (l) "[#P [Hop Free]]". iExists l.
    iFrame; iSplitR=>//=. iDestruct "Hop" as (l') "[H↦ Hop]".
    by iExists _; iFrame; rewrite unpin_own_not_pinned.
  Qed.

  Definition pin_mut_into_ref : val := funrec: <> ["x"] := return: ["x"].

  Lemma pin_mut_into_ref_type ty `{!TyWf ty} :
    typed_val pin_mut_into_ref (fn(∀ α, ∅; pin_mut α ty) → pin_shr α ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT HE HL Hty". rewrite !tctx_interp_singleton /=.
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "(Htok & HL & Hclose)"; [solve_typing..|].
    iDestruct "Hty" as (l) "[#P [Hop Free]]". iDestruct "Hop" as (l') "[H↦ Hop]".
    iMod (ty_share with "LFT Hop Htok") as "[#Hshr Htok]"; first done.
    iMod ("Hclose" with "Htok HL") as "HL".
    iFrame. iExists l. iFrame. iSplitR=>//=.
    by rewrite -heap_mapsto_vec_singleton; iExists _; iFrame.
  Qed.

End specific_typing.
