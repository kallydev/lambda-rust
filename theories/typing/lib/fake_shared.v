From iris.proofmode Require Import tactics.
From lrust.typing Require Import typing.
Set Default Proof Using "Type".

Section fake_shared.
  Context `{typeG Σ}.

  Definition fake_shared_box : val :=
    funrec: <> ["x"] := Skip ;; return: ["x"].

  Lemma fake_shared_box_type ty `{!TyWf ty} :
    typed_val fake_shared_box
      (fn(∀ '(α, β), ∅; &shr{α}(&shr{β} ty)) → &shr{α}(box ty)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros ([α β] ϝ ϝl qϝl ret arg). inv_vec arg=>x. simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk HT".
    rewrite tctx_interp_singleton tctx_hasty_val.
    iDestruct (lctx_lft_incl_incl α β with "HL HE") as "%"; [solve_typing..|].
    iAssert (▷ ty_own (own_ptr 1 (&shr{α}(box ty))) tid [x])%I with "[HT]" as "HT".
    { destruct x as [[|l|]|]=>//=. iDestruct "HT" as "[H $]".
      iNext. iDestruct "H" as ([|[[]|][]]) "[H↦ H]"; try done.
      iExists _. iFrame. iDestruct "H" as (vl) "[#Hf H]".
      iNext. destruct vl as [|[[|l'|]|][]]; try done. iExists l'. iSplit.
      { iApply frac_bor_iff; last done. iIntros "!>!# *".
        rewrite heap_mapsto_vec_singleton. iSplit; auto. }
      iDestruct "H" as "#H". iIntros "!# * % $". iApply step_fupd_intro. set_solver.
      simpl. (*by *)iApply (ty_shr_mono (*_ _ _ _ _ 0*)); last done.
      by iApply lft_incl_syntactic_semantic. }
    do 2 wp_seq.
    iApply (type_type [] _ _ [ x ◁ box (&shr{α}(box ty)) ]
            with "[] LFT [] Hna HL Hk [HT]"); last first.
    { by rewrite tctx_interp_singleton tctx_hasty_val. }
    { by rewrite /elctx_interp. }
    iApply type_jump; simpl; solve_typing.
  Qed.

  Definition fake_shared_uniq : val :=
    funrec: <> ["x"] := Skip ;; return: ["x"].

  Lemma fake_shared_uniq_type ty `{!TyWf ty} :
    typed_val fake_shared_box
      (fn(∀ '(α, β), ∅; &shr{α}(&shr{β} ty)) → &shr{α}(&uniq{β} ty)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros ([α β] ϝ ϝl qϝl ret arg). inv_vec arg=>x. simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk HT".
    rewrite tctx_interp_singleton tctx_hasty_val.
    iDestruct (lctx_lft_incl_incl α β with "HL HE") as "%"; [solve_typing..|].
    (* FIXME: WTF, using &uniq{β} here does not work. *)
    iAssert (▷ ty_own (own_ptr 1 (&shr{α} (uniq_bor β ty))) tid [x])%I with "[HT]" as "HT".
    { destruct x as [[|l|]|]=>//=. iDestruct "HT" as "[H $]".
      iNext. iDestruct "H" as ([|[[]|][]]) "[H↦ H]"; try done.
      iExists _. iFrame. iDestruct "H" as (vl) "[#Hf H]".
      iNext. destruct vl as [|[[|l'|]|][]]; try done. iExists l'. iSplit.
      { iApply frac_bor_iff; last done. iIntros "!>!# *".
        rewrite heap_mapsto_vec_singleton. iSplit; auto. }
      iDestruct "H" as "#H". iIntros "!# * % $". iApply step_fupd_intro. set_solver.
      simpl. iApply (ty_shr_mono (*_ _ _ _ _ 0*)); last done.
      (*apply lft_intersect_incl_syntactic_l.*)
      by iApply lft_intersect_incl_l.
    }
    do 2 wp_seq.
    iApply (type_type [] _ _ [ x ◁ box (&shr{α}(&uniq{β} ty)) ]
            with "[] LFT [] Hna HL Hk [HT]"); last first.
    { by rewrite tctx_interp_singleton tctx_hasty_val. }
    { by rewrite /elctx_interp. }
    iApply type_jump; simpl; solve_typing.
  Qed.

    Definition unbox : val :=
    funrec: <> ["b"] :=
       let: "b'" := !"b" in let: "bx" := !"b'" in
       letalloc: "r" <- "bx" +ₗ #0 in
       delete [ #1; "b"] ;; return: ["r"].

  (* Lemma ubox_type :
    typed_val unbox (fn(∀ α, ∅; &uniq{α}(box(Π[int; int]))) → &uniq{α}int).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ϝl qϝl ret b). inv_vec b=>b. simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (b'); simpl_subst.
    iApply type_deref_uniq_own.
    solve_typing(*.
    (* Typeclasses eauto := debug.
    typeclasses eauto with lrust_typing typeclass_instances core. *)
    enough (lctx_lft_alive
    ((ϝ ⊓ lft_intersect_list ϝl ⊑ₑ α)
     :: ty_outlives_E (&uniq{α} int) (ϝ ⊓ lft_intersect_list ϝl))
    [(ϝ ⊓ lft_intersect_list ϝl, (qϝl, lft_intersect_list ϝl)) ⊑ₗ []] α
).
    eapply @lctx_lft_alive_external.
    apply elem_of_list_here.
    eapply lctx_lft_alive_incl; last first.
    rewrite /lctx_lft_incl /=.
    iIntros (qL) "_ !> E".
    rewrite /elctx_interp /=.
    
    rewrite /=.
    rewrite lft_syntactic
    rewrite /llctx_interp /=.
    iIntros 
    rewrite /=.
    E". HE".
    
    rewrite /=.
    eapply @lctx_lft_alive_local.
    apply @elem_of_list_here.

    rewrite /=.
    eapply @lctx_lft_alive_local.
    apply @elem_of_list_here.
    apply List.Forall_nil.*)
    (*iApply lctx_lft_alive_incl.
    rewrite /lctx_lft_alive /llctx_interp /llctx_elt_interp /elctx_interp /elctx_elt_interp.
    iIntros (F qL Hshr) "E [L _]".
    iDestruct "L" as (κ') "L".
    rewrite /=.
    rewrite left_id.
    iExists (qL * qϝl)%Qp.
   iModIntro.
    iFrame.

    iFrame.
    solve_typing.
    r
    iFrame.
    `solve_typing.
    
    *); [solve_typing..|]. iIntros (bx); simpl_subst.
    iApply type_letalloc_1; [solve_typing..|]. iIntros (r). simpl_subst.
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed. *)

End fake_shared.
