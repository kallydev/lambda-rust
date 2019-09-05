From iris.proofmode Require Import tactics.
(* TODO: make this work with typing and Import pin *)
(* From lrust.typing Require Import typing. *)
From lrust.lang.lib Require Import new_delete memcpy.
From lrust.typing Require Export lib.pin.
From lrust.typing Require Import typing.
Set Default Proof Using "Type".

Section self_ref.
  Context `{!typeG Σ}.

  (* struct SelfReferential { data: i32, self_ref: *const i32, } *)
  Program Definition self_ref : type :=
    {| ct_size := 2%nat;
       ct_own tid ps l := ((ty_own_place int tid ps l) ∗
            match ps with
            | Pinned => (l +ₗ 1) ↦ #0 ∨ (l +ₗ 1) ↦ #l
            | NotPinned => (l +ₗ 1) ↦ #0
            end)%I;
       (* Even a NotPinned shared reference can have (l +ₗ 1) ↦{q} #l,
       because you can move from ty_shr Pinned to ty_shr NotPinned *)
       ct_shr κ tid ps l := (ty_shr int κ tid ps l ∗
                             (&frac{κ} (λ q, (l +ₗ 1) ↦{q} #0) ∨
                             &frac{κ} (λ q, (l +ₗ 1) ↦{q} #l)))%I
    |}.
  Next Obligation.
    iIntros (tid l) "[Hop Hl1↦]".
    iDestruct "Hop" as ([|[[]|][]]) "[Hl↦ T]"=>//=. iClear "T".
    iExists [ #n ; #0 ]. rewrite !heap_mapsto_vec_cons !heap_mapsto_vec_nil.
    iDestruct "Hl↦" as "[Hl↦ _]". iFrame. iSplit=>//=.
    iIntros (l0) "H↦". rewrite heap_mapsto_vec_cons heap_mapsto_vec_singleton.
    iDestruct "H↦" as "[Hl↦ $]". iExists _. rewrite -heap_mapsto_vec_singleton.
    by iFrame.
  Qed.
  Next Obligation.
    iIntros (tid l) "[Hop Hl1↦]".
    iDestruct "Hop" as ([|[[]|][]]) "[Hl↦ T]"=>//=. iClear "T".
    iSplitR "Hl1↦"; last by iLeft.
    by iExists _; iFrame.
  Qed.
  Next Obligation.
    iIntros (E κ l tid ps q ?) "#LFT H Htok".
    iMod (bor_sep with "LFT H") as "[H1 H2]"=>//=.
    iMod (bor_exists with "LFT H1") as "H/="=>//=.
    iDestruct "H" as (vl) "H1".
    iMod (bor_sep with "LFT H1") as "[H1 Hp]"=>//=.
    iMod (bor_persistent with "LFT Hp Htok") as "[Hp Htok]"=>//=.
    { by destruct vl as [|[[]|][]]; apply _. }
    iMod (bor_fracture (λ q : Qp, (l ↦∗{q} vl)%I) with "LFT [H1]") as "H1"=>//=.
    destruct ps.
    - iMod (bor_or with "LFT H2") as "H2"=>//=.
      iFrame. iSplitL "H1 Hp"; first by iExists _; iFrame.
      iDestruct "H2" as "[H | H]";
      iMod (bor_fracture (λ q : Qp, (_ ↦{q} _)%I) with "LFT [H]")=>//=;
        by [iLeft | iRight].
    - iFrame. iSplitR "H2"; first by iExists _; iFrame.
      by iMod (bor_fracture (λ q : Qp, (_ ↦{q} _)%I) with "LFT [H2]")=>//=; iLeft.
  Qed.
  Next Obligation.
    iIntros (?? tid ps l) "#Hord [#H1 #H2]".
    iSplit; first by iApply ty_shr_mono.
    by iDestruct "H2" as "[H2 | H2]"; [iLeft | iRight]; iApply frac_bor_shorten.
  Qed.
  Next Obligation.
    iIntros (???) "[#H1 #H2]".
    by iSplitL; first by iApply ty_shr_unpin.
  Qed.

  Global Instance self_ref_wf : TyWf self_ref :=
  { ty_lfts := []; ty_wf_E := [] }.

End self_ref.

Section typing.
  Context `{!typeG Σ}.

  Definition self_ref_init : val :=
    funrec: <> ["self"] :=
      letcall: "ms" := pin_box_as_mut ["self"]%E in
      (* inline `get_unchecked_mut` *)
      ! "ms" +ₗ #1 <- ! "ms" ;;
      letlocal: "r" : 0%nat in return: ["r"].

  Lemma self_ref_init_type :
    typed_val self_ref_init (fn(∀ α, ∅; &uniq{α}(pin_box self_ref)) → unit).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros (α ϝ ret arg). inv_vec arg=>self. simpl_subst.
    iApply type_letcall; try by [apply pin_box_as_mut_type | solve_typing].
    iIntros (ms). simpl_subst.
    (* Doing unsafe stuff *)
    iIntros (N) "#LFT #HE Htl HL HC". rewrite tctx_interp_singleton.
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "(Htok & HL & Hclose1)"; [solve_typing..|].
    iDestruct 1 as (l) "(#Hp & Hop & Hfree)". iDestruct "Hp" as %Hp.
    iDestruct "Hop" as (l') "[Hl↦ Huniq]".
    iMod (bor_acc with "LFT Huniq Htok") as "[[Hop Hl'] Hclose]"; first done.
    (* It might just be better to copy/paste... *)
    do 2 (try (wp_bind (! _)%E); wp_bind (of_val ms); iApply (wp_wand with "[]");
    [by iApply (wp_eval_path _ _ _ Hp)|..]; iIntros (? ->); try wp_read; try wp_op).
    (* The two cases are exactly the same. *)
    iDestruct "Hl'" as "[Hl'↦ | Hl'↦]"; wp_write;
    (iAssert ((l' +ₗ 1) ↦ #0 ∨ (l' +ₗ 1) ↦ #l')%I with "[Hl'↦]" as "Hsr"; first by iRight);
    (iMod ("Hclose" with "[Hop Hsr]") as "[Huniq Htok]"; first by iFrame);
    iMod ("Hclose1" with "Htok HL") as "HL";
    (iApply (type_type _ _ _ [ms ◁ (pin_mut α self_ref)] with "[] LFT HE Htl HL HC");
    last by rewrite tctx_interp_singleton tctx_hasty_loc' //=; iFrame; iExists _; iFrame);
    (iApply type_letlocal; [solve_typing..|]; iIntros (r); simpl_subst);
    iApply type_jump; solve_typing.
  Qed.

  (* TODO: make this return `option int` *)
  Definition self_ref_read_ref : val :=
    funrec: <> ["self"] :=
      letlocal: "p" : 1%nat in
      letlocal: "r" : 1%nat in
      withcont: "k":
        "p" <- ! ((! "self") +ₗ #1) ;;
        if: ! "p" = #0 then
          "r" <- #0 ;;
          "k" []
        else
          "r" <- ! (! "p") ;;
          "k" []
      cont: "k" [] :=
        return: ["r"].

  Lemma self_ref_read_ref_type :
    typed_val self_ref_read_ref (fn(∀ α, ∅; (&shr{α} self_ref)) → int).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros (α ϝ ret arg). inv_vec arg=>self. simpl_subst.
    iApply type_letlocal; [solve_typing..|]; iIntros (p); simpl_subst.
    iApply type_letlocal; [solve_typing..|]; iIntros (r); simpl_subst.
    iApply (type_cont_norec [] [ϝ ⊑ₗ []] (λ _, [(#r) ◁ int]));
    [iIntros (k)|iIntros (k arg); inv_vec arg]; simpl_subst; last first.
    { iApply type_jump; solve_typing. }
    (* Drop to Iris level *)
    iIntros (N) "#LFT #HE Htl HL HC".
    rewrite 2!tctx_interp_cons tctx_interp_singleton !tctx_hasty_loc.
    iIntros "([Hr Fr] & [Hp Fp] & Hself)". iDestruct "Hself" as (l) "(#Hpath & Hs & Fs)".
    iDestruct "Hs" as ([|[[]|][]]) "[Hl↦ #Hfrac]"=>//=.
    iDestruct "Hpath" as %Hpath. wp_bind (of_val self)%E.
    iApply (wp_wand with "[]"); first by iApply (wp_eval_path _ _ _ Hpath).
    iIntros (? ->)=>/=. rewrite heap_mapsto_vec_singleton.
    wp_read. wp_op. iDestruct "Hp" as  (vl_p) "[Hp↦ #Hlen]".
    iDestruct "Hlen" as %Hlenp. destruct vl_p as [|vp0 [|]]=>//=.
    rewrite heap_mapsto_vec_singleton. iDestruct "Hfrac" as "[Hfrac Hptr]".
    iDestruct "Hr" as  (vl_r) "[Hr↦ #Hlen]". iDestruct "Hlen" as %Hlenr.
    destruct vl_r as [|vr0 [|]]=>//=. rewrite heap_mapsto_vec_singleton.
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "(Htok & HL & Hclose1)"; [solve_typing..|].
    iDestruct "Hptr" as "[Hptr | Hptr]";
    (iMod (frac_bor_acc with "LFT Hptr Htok") as (q') "[>Hl0↦ Hclose2]"; first done);
    wp_read; wp_write; wp_read; wp_op; wp_if;
    [ (* ptr = NULL *) wp_write |
      (* ptr = #l0 *)
      wp_read; iDestruct "Hfrac" as ([|[[]|][]]) "[Hfrac T]"=>//=;
      iMod ("Hclose2" with "Hl0↦") as "Htok";
      (iMod (frac_bor_acc with "LFT Hfrac Htok") as (q0) "[>Hl0↦ Hclose2]"; first done);
      rewrite (heap_mapsto_vec_singleton l0); wp_read; wp_write ];
    (* close *)
    iMod ("Hclose2" with "Hl0↦") as "Htok"; iMod ("Hclose1" with "Htok HL") as "HL";
    (iApply (type_type _ _ _ [(#r) ◁ int] with "[] LFT HE Htl HL HC"); last
      by rewrite -!heap_mapsto_vec_singleton tctx_interp_singleton tctx_hasty_loc /=;
         iFrame; iExists _; iFrame);
    iApply type_jump; solve_typing.
  Qed.

End typing.
