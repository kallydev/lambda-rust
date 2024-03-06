From iris.proofmode Require Import proofmode.
From iris.algebra Require Import list numbers.
From lrust.typing Require Import lft_contexts.
From lrust.typing Require Export type type_context product product_split own uniq_bor shr_bor.
From iris.prelude Require Import options.

Section array.
  Context `{!typeGS Σ}.

  Definition array n ty := product (repeat ty n).

  Global Instance array_wf ty n `{!TyWf ty} : TyWf (array n ty) :=
    { ty_lfts := ty_lfts ty; ty_wf_E := ty_wf_E ty }.

  Lemma array_ty_size n ty :
    (array n ty).(ty_size) = (n * ty.(ty_size))%nat.
  Proof.
    induction n; simpl; auto.
  Qed.

  Global Instance array_type_ne m n: Proper (type_dist2 m ==> type_dist2 m) (array n).
  Proof.
    intros ???.
    apply product_type_ne.
    induction n; simpl; auto.
  Qed.

  Global Instance array_ne n : NonExpansive (array n).
  Proof.
    intros m ???.
    apply product_ne.
    induction n; simpl; auto.
    by f_equiv.
  Qed.

  Global Instance array_mono E L n:
    Proper (subtype E L ==> subtype E L) (array n).
  Proof.
    intros ???.
    apply product_mono.
    induction n; simpl; auto.
  Qed.

  Lemma array_mono' E L n ty1 ty2 :
    subtype E L ty1 ty2 → subtype E L (array n ty1) (array n ty2).
  Proof. apply array_mono. Qed.

  Global Instance array_proper E L n:
    Proper (eqtype E L ==> eqtype E L) (array n).
  Proof.
    intros ???.
    apply product_proper.
    induction n; simpl; auto.
  Qed.

  Lemma array_proper' E L n ty1 ty2 :
    eqtype E L ty1 ty2 → eqtype E L (array n ty1) (array n ty2).
  Proof. apply array_proper. Qed.

  Global Instance array_copy n ty : Copy ty → Copy (array n ty).
  Proof. induction n; apply _. Qed.
  Global Instance array_send n ty : Send ty → Send (array n ty).
  Proof. induction n; apply _. Qed.
  Global Instance array_sync n ty : Sync ty → Sync (array n ty).
  Proof. induction n; apply _. Qed.

  Lemma array0 ty : array 0 ty = unit0.
  Proof. reflexivity. Qed.

End array.

Section typing.
  Context `{!typeGS Σ}.

  Local Instance array_ty_wf n ty : TyWf ty -> ListTyWf (repeat ty n).
  Proof.
    intros; induction n; constructor; auto.
  Qed.

  Lemma ty_outlives_E_elctx_sat_array E L n ty {Wf : TyWf ty} α:
    elctx_sat E L (ty_outlives_E ty α) →
    elctx_sat E L (ty_outlives_E (array n ty) α).
  Proof.
    intro Hsat.
    eapply eq_ind; first done.
    reflexivity.
  Qed.

  (* it is more convenient to operate in nat when computing offsets *)
  Lemma hasty_ptr_offsets_eq_map_seq p ptr n ty i :
    hasty_ptr_offsets p ptr (repeat ty n) (i * ty.(ty_size))%nat
    = map (fun (i : nat) => p +ₗ #(i * ty.(ty_size))%nat ◁ ptr ty) (seq i n).
  Proof.
    revert p ptr ty i.
    induction n; intros; simpl; auto.
    f_equal.
    specialize (IHn p ptr ty (S i)).
    simpl in IHn.
    etransitivity; last exact IHn.
    f_equal.
    lia.
  Qed.

  Lemma tctx_access_own_array_all E L n m ty p :
    tctx_incl E L [p ◁ own_ptr n $ array m ty]
      (map (fun (i : nat) => p +ₗ #(i * ty.(ty_size))%nat ◁ own_ptr n ty) (seq 0 m)).
  Proof.
    rewrite <- hasty_ptr_offsets_eq_map_seq. simpl.
    apply tctx_split_own_prod.
  Qed.

  Lemma tctx_access_uniq_array_all E L m ty p κ :
    tctx_incl E L [p ◁ &uniq{ κ } (array m ty)]
      (map (fun (i : nat) => p +ₗ #(i * ty.(ty_size))%nat ◁ &uniq{ κ } ty) (seq 0 m)).
  Proof.
    rewrite <- hasty_ptr_offsets_eq_map_seq. simpl.
    apply tctx_split_uniq_prod.
  Qed.

  Lemma tctx_access_shr_array_all E L m ty p κ :
    tctx_incl E L [p ◁ &shr{ κ } (array m ty)]
      (map (fun (i : nat) => p +ₗ #(i * ty.(ty_size))%nat ◁ &shr{ κ } ty) (seq 0 m)).
  Proof.
    rewrite <- hasty_ptr_offsets_eq_map_seq. simpl.
    apply tctx_split_shr_prod.
  Qed.

  Lemma tctx_merge_own_array E L (n m : nat) ty :
    not (m = 0%nat) ->
    ∀ p, tctx_incl E L (map (fun (i : nat) => p +ₗ #(i * ty.(ty_size))%nat ◁ own_ptr n ty) (seq 0 m))
           [p ◁ own_ptr n (array m ty)].
  Proof.
    intros Hneq ?.
    rewrite -hasty_ptr_offsets_eq_map_seq.
    apply tctx_merge_own_prod.
    destruct m; auto.
  Qed.

  Lemma tctx_merge_uniq_array E L (m : nat) ty κ :
    not (m = 0%nat) ->
    ∀ p, tctx_incl E L (map (fun (i : nat) => p +ₗ #(i * ty.(ty_size))%nat ◁ &uniq{ κ } ty) (seq 0 m))
           [p ◁ &uniq{ κ } (array m ty)].
  Proof.
    intros Hneq ?.
    rewrite -hasty_ptr_offsets_eq_map_seq.
    apply tctx_merge_uniq_prod.
    destruct m; auto.
  Qed.

  Lemma tctx_merge_shr_array E L (m : nat) ty κ :
    not (m = 0%nat) ->
    ∀ p, tctx_incl E L (map (fun (i : nat) => p +ₗ #(i * ty.(ty_size))%nat ◁ &shr{ κ } ty) (seq 0 m))
           [p ◁ &shr{ κ } (array m ty)].
  Proof.
    intros Hneq ?.
    rewrite -hasty_ptr_offsets_eq_map_seq.
    apply tctx_merge_shr_prod.
    destruct m; auto.
  Qed.

  Lemma tctx_access_own_array E L n m ty i p :
    (i < m)%nat ->
    tctx_incl E L [p ◁ own_ptr n $ array m ty]
      [p +ₗ #(i * ty.(ty_size)) ◁ own_ptr n ty].
  Proof.
    intros. etransitivity.
    - apply tctx_split_own_prod.
    - apply contains_tctx_incl.
      rewrite singleton_submseteq_l.
      apply hasty_ptr_lookup.
      trivial.
  Qed.

  Lemma tctx_access_uniq_array E L m ty i p κ :
    (i < m)%nat ->
    tctx_incl E L [p ◁ &uniq{ κ } (array m ty)]
      [p +ₗ #(i * ty.(ty_size)) ◁ &uniq{ κ } ty].
  Proof.
    intros. etransitivity.
    - apply tctx_split_uniq_prod.
    - apply contains_tctx_incl.
      rewrite singleton_submseteq_l.
      apply hasty_ptr_lookup.
      trivial.
  Qed.

  Lemma tctx_access_shr_array E L m ty i p κ :
    (i < m)%nat ->
    tctx_incl E L [p ◁ &shr{ κ } (array m ty)]
      [p +ₗ #(i * ty.(ty_size)) ◁ &shr{ κ } ty].
  Proof.
    intros. etransitivity.
    - apply tctx_split_shr_prod.
    - apply contains_tctx_incl.
      rewrite singleton_submseteq_l.
      apply hasty_ptr_lookup.
      trivial.
  Qed.

End typing.

Global Arguments array : simpl never.
Global Hint Opaque array : lrust_typing lrust_typing_merge.
Global Hint Resolve array_mono' array_proper' ty_outlives_E_elctx_sat_array
  : lrust_typing.
