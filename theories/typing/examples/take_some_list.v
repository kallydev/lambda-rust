From lrust.typing Require Import typing lib.list lib.loop lib.gfp.
Set Default Proof Using "Type".

Open Scope Z_scope.
Implicit Type 𝔄: syn_type.

Section take_some_list.
  Context `{!typeG Σ}.

  Definition take_some_list {𝔄} (ty: type 𝔄) : val :=
    fnrec: "take_some_list" ["box"] :=
      let: "ula" := !"box" in
      case: !"ula" of
      [ inf_loop
      ; let: "uca" := "ula" +ₗ #1 in
        let: "b" := NdBool in
        if: "b" then
          "box" <- "uca" +ₗ #0;; return: ["box"]
        else
          let: "ula'" := !("uca" +ₗ #ty.(ty_size)) in
          "box" <- "ula'";; letcall: "box'" := "take_some_list" ["box"] in
          return: ["box'"]].

  Definition take_some_list_tr {𝔄} π
      : predl_trans'_map [listₛ 𝔄 * positiveₛ]%ST (𝔄 * positiveₛ)%ST :=
    λ tr post '-[(al, i)],
      let al' := @read_proph (listₛ 𝔄) i π in
      match al, al' with
      | [], _ | _::_, [] => True
      | a :: al2, a' :: al2' =>
          (al2' = al2 → (∀ i', read_proph i' π = a' → post (a, i'))) ∧
            (∀ i', @read_proph (listₛ 𝔄) i' π = al2' → tr (λ b, a' = a → post b) -[(al2, i')])
      end.

  Global Instance take_some_list_tr_mono {𝔄} π : MonoTrans'Map (@take_some_list_tr 𝔄 π).
  Proof.
    move=> ?? Imp ? [[[|??]?][]]//=.
    destruct read_proph; [done |].
    move=> [? Post]. split; [done|].
    intros.
    by apply Imp, Post.
  Qed.

  Lemma take_some_list_type {𝔄} (ty: type 𝔄) :
    typed_val (take_some_list ty)
      ((fn<α>(∅; &uniq{α} (list_ty ty)) → &uniq{α} ty)
        (λ π, trans'_gfp (take_some_list_tr π))) tt.
  Proof.
    eapply type_fnrec; [apply _|]=>/= α ???[?[]]. simpl_subst. via_tr_impl.
    { iApply type_deref; [solve_extract|solve_typing..|]. intro_subst.
      iApply (type_case_uniq_inner +[_;_] -[_;_]); [solve_extract|solve_typing|].
      rewrite/= right_id. iSplitL; [iApply type_inf_loop|].
      iApply type_letpath; [solve_extract|]. intro_subst.
      iApply type_nd_bool. intro_subst. via_tr_impl.
      { iApply type_if; [solve_extract|..].
        - iApply type_assign; [solve_extract|solve_typing..|]=>/=.
          iApply type_jump; [solve_typing|solve_extract|solve_typing].
        - iApply type_deref_uniq_own; [solve_extract|solve_typing|]. intro_subst.
          iApply type_assign; [solve_extract|solve_typing..|]=>/=. via_tr_impl.
          { iApply (type_letcall α); [solve_typing|solve_extract|solve_typing|].
            intro_subst. iApply type_jump; [solve_typing|solve_extract|solve_typing]. }
          move=>/= ???. exact id. }
      move=>/= ???. exact id. }
    move=>/= π ? [[][[[|??] i][gfp]]] //=.
    apply trans'_gfp_unfold in gfp; [|apply _].
    rewrite {1}/take_some_list_tr in gfp.
    destruct (read_proph i π).
    { intros ? Hπ ? Heq; rewrite Heq in Hπ; inversion Hπ. }

    move: gfp=> [Imp Imp'].
    move=> i'; destruct (read_proph i' π); [ inversion 1 |].
    move=> <- i'' [=Heq]; destruct (read_proph i'' π).
    move=> [|]; simplify_eq.
    - move=> ????. by apply Imp; simplify_eq.
    - move=> ?? [-> ?] ??. by apply Imp'; simplify_eq.
  Qed.
End take_some_list.
