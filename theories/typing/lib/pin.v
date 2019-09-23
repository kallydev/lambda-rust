(* TODO: Make this work with typing.v *)
From lrust.lang Require Export tactics memcpy notation.
From iris.proofmode Require Import tactics.
From lrust.lang.lib Require Import new_delete memcpy.
From lrust.typing Require Export type.
From lrust.typing Require Import product own shr_bor uniq_bor function cont util type_context programs.
Set Default Proof Using "Type".

(*** Generic pins ***)
Class TyWfα `{!typeG Σ} (t : lft → type) := ty_wf_forall :> ∀ α,  TyWf (t α).

Class DerefPin `{!typeG Σ} (ptr : pin_state → lft → type) (target : type) := {
  deref_wf_target :> TyWf target;
  deref_wf_ptr ps :> TyWfα (ptr ps);

  (* deref sometimes needs an extra ▷ / Skip, e.g. when ptr = shr *)
  deref : val;
  deref_type ps: typed_val deref (fn(∀ '(α, β), ∅; &shr{α} (ptr ps β)) → shr_bor ps α target);

  (* technically, this also calls new_unchecked, but that's a no-op in Lambda Rust *)
  pin_as_ref : val := deref;
  (* This is trivial, but required to make sure that the `ptr`
  constructor actually returns related Pinned/NotPinned variants. *)
  unpin_equiv `{!Unpin target} κ tid l :
    ty_own_place (ptr NotPinned κ) tid NotPinned l ≡ ty_own_place (ptr Pinned κ) tid NotPinned l;
  ptr_size_eq κ : ty_size (ptr Pinned κ) = ty_size (ptr NotPinned κ);
}.

Class DerefMutPin `{!typeG Σ} (ptr : pin_state → lft → type) (target : type) := {
  deref_mut_wf_target :> TyWf target;
  deref_mut_wf_ptr ps :> TyWfα (ptr ps);

  deref_mut : val;
  deref_mut_type ps: typed_val deref_mut (fn(∀ '(α, β), ∅; &uniq{α} (ptr ps β)) → uniq_bor ps α target);

  pin_as_mut : val := deref_mut;
  pin_set `{!Drop target} : val :=
    (funrec: <> ["p" ; "v"] :=
        letcall: "t" := deref_mut ["p"]%E in
        letcall: "_" := (drop_in_place target) [! "t"]%E in
        (! "t") <-{ty_size target} ! "v" ;;
        endlocal: "v" : (ty_size target) ;; endlocal: "t" : 1 ;;
        letlocal: "r" : 0%nat in return: ["r"])%V;

  (* We are showing this is well-typed/safe, but that does NOT mean it
  is functionally correct. Namely, `deref_mut` might return a
  reference to some other location, not the one contained in "p" *)
  pin_set_type `{!Drop target} :
    typed_val pin_set (fn(∀ '(α, β), ∅; &uniq{α}(ptr Pinned β), target) → unit);
}.

Section generic_def.
  Context `{!typeG Σ}.

  (** PinBox **)
  Definition box_ptr (target : type) (ps : pin_state) (α : lft) := box' ps target.
  Program Definition pin_box_deref_pin `{!TyWf ty} : DerefPin (box_ptr ty) ty :=
  {| deref :=
        funrec: <> ["x"] :=
          letlocal: "r" : 1%nat in
          "r" <- (! (! "x")) ;;
          endlocal: "x" : 1 ;; return: ["r"];
  |}.
  Next Obligation. intros ????. destruct ps; by apply @box_wf. Defined.
  Next Obligation.
    intros ty tywf ps.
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
    iApply (type_type _ _ _ [x ◁ uninit.uninit 1 ; (#r) ◁ (shr_bor ps α ty)]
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

  Program Definition pin_box_deref_mut_pin `{!TyWf ty} : DerefMutPin (box_ptr ty) ty :=
  {| deref_mut :=
        funrec: <> ["x"] :=
          letlocal: "r" : 1%nat in
          "r" <- (! (! "x")) ;;
          endlocal: "x" : 1 ;; return: ["r"];
  |}.
  Next Obligation. intros ????. destruct ps; by apply @box_wf. Defined.
  Next Obligation.
    intros ty tywf ps.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros ([α β] ϝ ret arg). inv_vec arg=>x. simpl_subst.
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
    iApply (type_type _ _ _ [x ◁ uninit.uninit 1 ; (#r) ◁ (uniq_bor ps α ty)]
              with "[] LFT HE Htl HL HC"); last first.
    { rewrite tctx_interp_cons tctx_interp_singleton tctx_hasty_loc tctx_hasty_loc'//=.
      iFrame. rewrite -(heap_mapsto_vec_singleton l0).
      destruct ps; iSplitL "Hl0↦"; by iExists _; iFrame. }
    iApply type_endlocal; [solve_typing..|].
    iApply type_jump; [solve_typing..].
  Qed.
  Next Obligation.
    intros ty tywf drop.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros ([α β] ϝ ret arg). inv_vec arg=>p v. simpl_subst.
    iApply (type_letcall (α, β)); try by
    (* FIXME?: weird Coq.ssr.ssreflect.lock thing going on; h/t Janno for help *)
    (* TODO: Robbert suggested sealing *)
    [ iPoseProof (pin_box_deref_mut_pin_obligation_2 ty tywf Pinned) as "H"; rewrite -lock; iApply "H" | solve_typing].
    iIntros (t). simpl_subst.
    (* Drop to Iris level *)
    iIntros (N') "#LFT #HE Htl HL HC".
    rewrite tctx_interp_cons tctx_interp_singleton.
    iIntros "[Ht Hv]". iDestruct "Ht" as (l Ht) "(Hx & Fx)".
    iDestruct "Hx" as (l') "[Hl↦ Huniq]".
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "(Htok & HL & Hclose1)"; [solve_typing..|].
    iMod (bor_acc with "LFT Huniq Htok") as "[Hop Hclose2]"; first done.
    (* Read *)
    wp_rec. wp_bind (!_)%E. wp_bind (of_val t).
    iApply (wp_wand with "[]"); first by iApply (wp_eval_path _ _ _ Ht).
    iIntros (? ->)=>/=.
    wp_read.
    (* Call drop_in_place *)
    iApply (drop_spec with "LFT HE Htl Hop").
    iIntros "Htl". iDestruct 1 as (vl_i) "[H↦ Hlen]". iDestruct "Hlen" as %Hlen.
    (* Do the memcpy *)
    wp_rec. wp_bind (!_)%E. wp_bind (of_val t).
    iApply (wp_wand with "[]"); first by iApply (wp_eval_path _ _ _ Ht).
    iIntros (? ->)=>/=.
    wp_read.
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
    iMod ("Hclose2" with "[Hop]") as "[Huniq Htok]"; first done.
    iMod ("Hclose1" with "Htok HL") as "HL".
    (* !!! this is functionally correct only if eval_path p = l0 ∧ l0 ↦ l *)
    iApply (type_type _ _ _ [t ◁ &pin_uniq{α} ty ; v ◁ uninit.uninit (ty_size ty)]
              with "[] LFT HE Htl HL HC"); last first.
    { rewrite tctx_interp_cons tctx_interp_singleton.
      rewrite tctx_hasty_loc' //= tctx_hasty_loc' //=. iFrame.
      iSplitL "Hl↦ Huniq"; by iExists _; iFrame. }
    do 2 (iApply type_endlocal; [solve_typing..|]).
    iApply type_letlocal; [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_jump; solve_typing.
  Qed.

  (** PinShr **)
  Definition shr_ptr (target : type) (ps : pin_state) (α : lft) := shr_bor ps α target.
  Program Definition pin_shr_deref_pin `{!TyWf ty} : DerefPin (shr_ptr ty) ty :=
  {| deref :=
        funrec: <> ["x"] :=
          letlocal: "r" : 1%nat in
          Skip ;;
          "r" <- ! (! "x") ;;
          endlocal: "x" : 1 ;; return: ["r"];
  |}.
  Next Obligation. done. Qed.
  Next Obligation. intros ????; destruct ps; apply _. Defined.
  Next Obligation.
    intros ty wfty ps.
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
    do 2 wp_seq.
    (* Break down argument `x` *)
    wp_bind (!_)%E. wp_bind (of_val x).
    iApply (wp_wand with "[]"); first by iApply (wp_eval_path _ _ _ Hp).
    iIntros (? ->)=>/=.
    (* Deref first *)
    wp_read.
    (* ▷: Get the second ↦ (&shr) *)
    iDestruct "Hovx" as (l') "[Hfrac Hshr]".
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "(Htok & HL & Hclose1)"; [solve_typing..|].
    iMod (frac_bor_acc with "LFT Hfrac Htok") as (q') "[>Hl↦ Hclose2]"; first done.
    destruct l' as [|[[]|][]]=>//=.
    (* Deref second *)
    rewrite heap_mapsto_vec_singleton. wp_read.
    (* Token manipulation *)
    iMod ("Hclose2" with "Hl↦") as "Htok".
    (* Write *)
    wp_write.
    (* Close *)
    iDestruct (lctx_lft_incl_incl α β with "HL HE") as "#Hαβ"; [destruct ps; solve_typing..|].
    iMod ("Hclose1" with "Htok HL") as "HL".
    iApply (type_type _ _ _ [x ◁ uninit.uninit 1 ; (#r) ◁ (shr_bor ps α ty)]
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

  (** PinMut **)
  Definition uniq_ptr (target : type) (ps : pin_state) (α : lft) := uniq_bor ps α target.
  Program Definition pin_mut_deref_pin `{!TyWf ty} : DerefPin (uniq_ptr ty) ty :=
  {| deref :=
        funrec: <> ["x"] :=
          letlocal: "r" : 1%nat in
          "r" <- (! (! "x")) ;;
          endlocal: "x" : 1 ;; return: ["r"];
  |}.
  Next Obligation. intros ????. destruct ps; by apply _. Defined.
  Next Obligation.
    intros ty tywf ps.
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
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "(Hβ & HL & Hcloseβ)"; [destruct ps; solve_typing..|].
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
    iApply (type_type _ _ _ [x ◁ uninit.uninit 1 ; (#r) ◁ (shr_bor ps α ty)]
              with "[] LFT HE Htl HL HC"); last first.
    { rewrite tctx_interp_cons tctx_interp_singleton tctx_hasty_loc tctx_hasty_loc'//=.
      iFrame. rewrite -2!heap_mapsto_vec_singleton. iSplitL "Hl0↦"; first by iExists _; iFrame.
      iExists _. iFrame. iApply (ty_shr_mono with "[] Hshr").
      iApply lft_incl_glb; last by iApply lft_incl_refl.
      rewrite /elctx_interp 2!big_sepL_app /=.
      by iDestruct "HE" as "[[_ H] _]"; destruct ps=>/=; iDestruct "H" as "[$ _]". }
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
    typed_val pin_as_ref (fn(∀ '(α, β), ∅; &shr{α} (ptr Pinned β)) → &pin_shr{α} target).
  Proof. by apply deref_type. Qed.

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
    typed_val pin_box_as_mut (fn(∀ α, ∅; &uniq{α}(pin_box ty)) → (&pin_uniq{α} ty)).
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
    iApply (type_type _ _ _ [x ◁ uninit.uninit 1 ; (#r) ◁ (&pin_uniq{α} ty)]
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
    typed_val pin_shr_get_ref (fn(∀ α, ∅; &pin_shr{α} ty) → (&shr{α} ty)).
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
    typed_val pin_mut_get_mut (fn(∀ α, ∅; &pin_uniq{α} ty) → &uniq{α} ty).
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
    typed_val pin_mut_into_ref (fn(∀ α, ∅; &pin_uniq{α} ty) → &pin_shr{α} ty).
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
