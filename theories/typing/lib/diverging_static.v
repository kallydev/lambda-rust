From iris.proofmode Require Import tactics.
From lrust.typing Require Export type.
From lrust.typing Require Import typing.
Set Default Proof Using "Type".

Section diverging_static.
  Context `{!typeG Σ}.

  (* Show that we can convert any live borrow to 'static with an infinite
     loop. *)
  Definition diverging_static_loop (call_once : val) : val :=
    funrec: <> ["x"; "f"] :=
      let: "call_once" := call_once in
      letcall: "ret" := "call_once" ["f"; "x"]%E in
    withcont: "loop":
      "loop" []
    cont: "loop" [] :=
      "loop" [].


  (* Lemma ext_type_incl κ1 κ2 ty :
    κ2 ⊑ κ1 -∗ type_incl (shr_bor κ1 ty) (shr_bor κ1 ty) -∗ type_incl (shr_bor κ1 ty) (shr_bor κ2 ty).
  Proof.
    iIntros "#Hκ #[_ [_ Hty]]".
    iApply type_incl_simple_type. simpl.
    iIntros "!#" (tid [|[[]|][]]) "H"; try done.

    rewrite /type_incl.
    iSplit; first done.
    iSplit; try by iFrame.
    iFrame "Hty".

    iSplit; last done.
    iSplitR; first done.

    rewrite /=.
    iSplit; first done.
    iIntros (κ tid l).
    iApply type_incl_simple_type. simpl.
    iIntros "!#" (tid [|[[]|][]]) "H"; try done.
    iA
    iApply ety_shr_mono; first iApply "Hκ".
    by iApply "Hty".
  Qed.

  Lemma shr_ext_type_incl κ1 κ2 ty1 (ty2 : ext_type) :
    κ2 ⊑ κ1 -∗ type_incl ty1 ty2 -∗ type_incl (shr_bor κ1 ty1) (shr_bor κ2 ty2).
  Proof.
    iIntros "#Hκ #[_ [_ Hty]]". iApply type_incl_simple_type. simpl.
    iIntros "!#" (tid [|[[]|][]]) "H"; try done.
    iApply ety_shr_mono; first iApply "Hκ".
    by iApply "Hty".
  Qed.

  Definition box ty := own_ptr ty.(ty_size) ty.

  Lemma own_ext_type_incl n m (ty1 : ext_type) ty2 :
    ▷ ⌜n = m⌝ -∗ ▷ type_incl ty1 ty2 -∗ type_incl (own_ptr n ty1) (own_ptr m ty2).
  Proof.
    iIntros "#Heq (#Hsz & #Ho & #Hs)". iSplit; first done. iSplit; iAlways.
    - iIntros (?[|[[| |]|][]]) "H"; try done. simpl.
      iDestruct "H" as "[Hmt H†]". iNext. iDestruct ("Hsz") as %<-.
      iDestruct "Heq" as %->. iFrame. iApply (heap_mapsto_pred_wand with "Hmt").
      iApply "Ho".
    - iIntros (???) "H". iDestruct "H" as (l') "[Hfb #Hvs]".
      iExists l'. iFrame. iIntros "!#". iIntros (F' q) "% Htok".
      iMod ("Hvs" with "[%] Htok") as "Hvs'". done. iModIntro. iNext.
      iMod "Hvs'" as "[Hshr $]". iApply ("Hs" with "Hshr").
  Qed.


  (* Lemma box_type_incl ty1 ty2 :
    ▷ type_incl ty1 ty2 -∗ type_incl (box ty1) (box ty2).
  Proof.
    iIntros "#Hincl". iApply own_type_incl; last done.
    iDestruct "Hincl" as "(? & _ & _)". done.
  Qed. *)*)

  Lemma diverging_static_loop_type T F call_once
        `{!TyWf T, !TyWf F} :
    (* F : FnOnce(&'static T), as witnessed by the impl call_once *)
    typed_val call_once (fn(∅; F, &shr{static} T) → unit) →
    typed_val (diverging_static_loop call_once)
              (fn(∀ α, λ ϝ, T.(ty_outlives_E) static; &shr{α} T, F) → ∅).
  Proof.
    intros Hf E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ϝl qϝl ret arg). inv_vec arg=>x f. simpl_subst.
    iApply type_let; [apply Hf|solve_typing|]. iIntros (call); simpl_subst.
    (* Drop to Iris *)
    iIntros (tid) "#LFT #HE Hna HL Hk (Hcall & Hx & Hf & _)".
    (* We need a ϝ token to show that we can call F despite it being non-'static. *)
    iMod (lctx_lft_alive_tok (ϝ ⊓ lft_intersect_list ϝl) with "HE HL") as (qϝ) "(Hϝ & HL & _)";
      [solve_typing..|].
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "(Hα & _ & _)";
      [solve_typing..|].
    iMod (lft_eternalize with "Hα") as "#Hα".
    iAssert (type_incl (box (&shr{α} T)) (box (&shr{static} T))) as "#[_ [Hincl _]]".
    { 

      iApply box_type_incl. iNext.
      (* iPoseProof (shr_ext_type_incl _ _ _ T with "Hα") as "Hext".
      iPoseProof (type_incl_refl T)%I as "Hτ".
      iSpecialize ("Hext" with "Hτ").
      iApply "Hext".
      iApply shr_ext_type_incl.
      rewrite /=. *)
      iApply shr_type_incl; first done. (* admit. *)(*first done.*)
      iApply type_incl_refl. }
    wp_let. rewrite tctx_hasty_val.
    iApply (type_call_iris _ [ϝ ⊓ lft_intersect_list ϝl] () [_; _] with "LFT HE Hna [Hϝ] Hcall [Hx Hf]").
    - solve_typing.
    - by rewrite /= (right_id static).
    - simpl. iFrame. iSplit; last done. rewrite !tctx_hasty_val.
      iApply "Hincl". done.
    - iClear "Hα Hincl". iIntros (r) "Htl Hϝ1 Hret". wp_rec.
      (* Go back to the type system. *)
      iApply (type_type _ [] _ [] with "[] LFT HE Htl [] Hk [-]"); last first.
      { rewrite /tctx_interp /=. done. }
      { rewrite /llctx_interp /=. done. }
      iApply (type_cont [] [] (λ _, [])).
      + iIntros (?). simpl_subst. iApply type_jump; solve_typing.
      + iIntros "!#" (? args). inv_vec args. simpl_subst. iApply type_jump; solve_typing.
  Qed.
End diverging_static.
