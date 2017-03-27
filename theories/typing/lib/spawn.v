From iris.proofmode Require Import tactics.
From iris.base_logic Require Import big_op.
From lrust.lang Require Import spawn.
From lrust.typing Require Export type.
From lrust.typing Require Import typing.
From lrust.typing.lib Require Import closures.
Set Default Proof Using "Type".

Definition spawnN := lrustN .@ "spawn".

Section join_handle.
  Context `{!typeG Σ, !spawnG Σ}.

  Definition join_inv tid (ty : type) (v : val) :=
    (box ty).(ty_own) tid [v].

  Program Definition join_handle (ty : type) :=
    {| ty_size := 1;
       ty_own tid vl :=
         match vl return _ with
         | [ #(LitLoc l) ] =>
           ∃ ty', ▷ type_incl ty' ty ∗ join_handle spawnN l (join_inv tid ty')
         | _ => False
         end%I;
       ty_shr κ tid l := True%I |}.
  Next Obligation. by iIntros (ty tid [|[[]|][]]) "H". Qed.
  Next Obligation. iIntros "* _ _ _ $". auto. Qed.
  Next Obligation. iIntros (?) "**"; auto. Qed.

  Global Instance join_handle_wf ty `{!TyWf ty} : TyWf (join_handle ty) :=
    { ty_lfts := ty.(ty_lfts); ty_wf_E := ty.(ty_wf_E) }.

  Lemma join_handle_subtype ty1 ty2 :
    ▷ type_incl ty1 ty2 -∗ type_incl (join_handle ty1) (join_handle ty2).
  Proof.
    iIntros "#Hincl". iSplit; first done. iSplit; iAlways.
    - iIntros "* Hvl". destruct vl as [|[[|vl|]|] [|]]; try done.
      iDestruct "Hvl" as (ty) "[Hincl' ?]". iExists ty. iFrame.
      iApply (type_incl_trans with "Hincl'"). done.
    - iIntros "* _". auto.
  Qed.

  Global Instance join_handle_mono E L :
    Proper (subtype E L ==> subtype E L) join_handle.
  Proof.
    iIntros (ty1 ty2 Hsub ?) "HL". iDestruct (Hsub with "HL") as "#Hsub".
    iIntros "!# #HE". iApply join_handle_subtype. iApply "Hsub"; done.
  Qed.
  Global Instance join_handle_proper E L :
    Proper (eqtype E L ==> eqtype E L) join_handle.
  Proof. intros ??[]. by split; apply join_handle_mono. Qed.

  Global Instance join_handle_type_contractive : TypeContractive join_handle.
  Proof.
    constructor;
      solve_proper_core ltac:(fun _ => exact: type_dist2_dist || f_type_equiv || f_contractive || f_equiv).
  Qed.
  Global Instance join_handle_ne : NonExpansive join_handle.
  Proof. apply type_contractive_ne, _. Qed.
End join_handle.

Section spawn.
  Context `{!typeG Σ, !spawnG Σ}.

  Definition spawn F `{!TyWf F, !FnOnce [] F} : val :=
    funrec: <> ["env"] :=
      let: "join" := spawn [λ: ["c"],
                            let: "f" := call_once F in
                            letcall: "r" := "f" ["env":expr] in
                            finish ["c"; "r"]] in
      letalloc: "r" <- "join" in
      return: ["r"].

  Lemma spawn_type F `{!TyWf F, !FnOnce [] F} `(!Send F, !Send (Fn_output F)) :
    let E ϝ := F.(ty_outlives_E) static ++ (Fn_output F).(ty_outlives_E) static in
    typed_val (spawn F) (fn(E; F) → join_handle (Fn_output F)).
  Proof. (* FIXME: typed_instruction_ty is not used for printing. *)
    intros. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (_ ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply (type_let _ _ _ _ ([x ◁ _]%TC)
                     (λ j, [j ◁ join_handle (Fn_output F)]%TC)); try solve_typing; [|].
    { (* The core of the proof: showing that spawn is safe. *)
      iIntros (tid) "#LFT #HE $ $". rewrite tctx_interp_singleton. iIntros "Hx".
      iApply (spawn_spec _ (join_inv tid (Fn_output F)) with "[-]");
        first solve_to_val; last first; last simpl_subst.
      { iIntros "!> *". rewrite tctx_interp_singleton tctx_hasty_val.
        iIntros "?". iExists _. iFrame. iApply type_incl_refl. }
      iIntros (c) "Hfin". iMod na_alloc as (tid') "Htl". wp_let.
      iApply (type_type _ [] [] [x ◁ box F]%TC with "[Hfin] LFT HE Htl").
      - iApply type_let; [apply call_once_type|solve_typing|]. iIntros (f). simpl_subst.
        iApply (type_letcall ()); [solve_typing..|]. simpl. iIntros (r). simpl_subst.
        iIntros (tid'') "_ _ _ _ _ [Hr _]". rewrite tctx_hasty_val.
        iApply (finish_spec with "[$Hfin Hr]"); last by auto. by iApply @send_change_tid.
      - by rewrite /llctx_interp.
      - by iApply cctx_interp_nil.
      - rewrite tctx_interp_singleton !tctx_hasty_val. by iApply @send_change_tid. }
    iIntros (v). simpl_subst.
    iApply type_letalloc_1; [solve_typing..|]. iIntros (r). simpl_subst.
    iApply type_jump; solve_typing.
  Qed.

  Definition join : val :=
    funrec: <> ["c"] :=
      let: "c'" := !"c" in
      let: "r" := join ["c'"] in
      delete [ #1; "c"];; return: ["r"].

  Lemma join_type retty `{!TyWf retty} :
    typed_val join (fn(∅; join_handle retty) → retty).
  Proof.
    intros. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (_ ϝ ret arg). inv_vec arg=>c. simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (c'); simpl_subst.
    iApply (type_let _ _ _ _ ([c' ◁ _]%TC)
                             (λ r, [r ◁ box retty]%TC)); try solve_typing; [|].
    { iIntros (tid) "#LFT _ $ $".
      rewrite tctx_interp_singleton tctx_hasty_val. iIntros "Hc'".
      destruct c' as [[|c'|]|]; try done. iDestruct "Hc'" as (ty') "[#Hsub Hc']".
      iApply (join_spec with "Hc'"). iNext. iIntros "* Hret".
      rewrite tctx_interp_singleton tctx_hasty_val.
      iDestruct (box_type_incl with "[$Hsub]") as "(_ & Hincl & _)".
      iApply "Hincl". done. }
    iIntros (r); simpl_subst. iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.
End spawn.
