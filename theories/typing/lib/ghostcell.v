(* Require Import Psatz.
Require Import Ring. *)
Require Import Field.
Require Import Field_theory.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth csum frac functions agree gmap cmra coPset.
From iris.bi Require Import fractional.
From iris.base_logic.lib Require Import auth cancelable_invariants na_invariants own.
From lrust.lifetime Require Import (*lifetime *)na_borrow.
From lrust.typing Require Import typing lib.panic.
From lrust.lang Require Import proofmode notation.
From stdpp Require Import gmap (*list option*) (*relations*) (*pretty*) pmap set.
Set Default Proof Using "Type".

(* Desired proof rule: ∀ f, v(f) → ∃ t . (_,, t) # f

  cmra structure:
  
    (map, reserved)

     "lft"                  (tokens for reservation, representation = disj union)
    (pos ->fin ag(gname)) × copset

    coq "invariant": dom(map) ## reserved (~reserved is infinite)

    the set of lifetimes/tokens already taken can be found from map domain.

    invariant is part of the validity predicate...

      v(a ⋅ b) → v(a) ∧ v(b).
      (a₁ ∪ b₁) # (a₂ ∪ b₂) ⇒ a₁ # a₂ ∧ b₁ # b₂

      if we used a sigma, we'd have to go the other way, which would not work.

    approach:
      (1) update reserved to allocate inf. many tokens that you own
           ~~> ∃ t. [(-, t)]
   
      (1.5) get fresh k ∈ t

      (2) trade *one* (not infinitely many) token *of our choice* to allocate.

      to do this, update Iris dependency to get a stronger "strong allocation"
      that lets us not only choose a finite set *not* to be in, but also an infinite set
      *to* be in (this has already been done for the own predicate).

      Now, True ≡ own ε always works, in fact
           True ≡> own γ ε
      is guaranteed by the logic. *)
Class Infinite A := {
  infinite_fresh :> Fresh A (list A);
  infinite_is_fresh (xs : list A) : fresh xs ∉ xs;
  infinite_fresh_Permutation :> Proper (@Permutation A ==> (=)) fresh;
}.

Arguments infinite_fresh : simpl never.


Class DisjUnion A := disj_union: A → A → A.
Hint Mode DisjUnion ! : typeclass_instances.
Instance: Params (@disj_union) 2 := {}.
Infix "⊎" := disj_union (at level 50, left associativity) : stdpp_scope.
Notation "(⊎)" := disj_union (only parsing) : stdpp_scope.
Notation "( x ⊎)" := (disj_union x) (only parsing) : stdpp_scope.
Notation "(⊎ x )" := (λ y, disj_union y x) (only parsing) : stdpp_scope.

Fixpoint list_to_set `{Singleton A C, Empty C, Union C} (l : list A) : C :=
  match l with [] => ∅ | x :: l => {[ x ]} ∪ list_to_set l end.
Fixpoint list_to_set_disj `{Singleton A C, Empty C, DisjUnion C} (l : list A) : C :=
  match l with [] => ∅ | x :: l => {[ x ]} ⊎ list_to_set_disj l end.


Definition pred_finite {A} (P : A → Prop) := ∃ xs : list A, ∀ x, P x → x ∈ xs.


Definition pred_infinite {A} (P : A → Prop) := ∀ xs : list A, ∃ x, P x ∧ x ∉ xs.
Definition set_infinite `{ElemOf A C} (X : C) := pred_infinite (∈ X).

Section pred_finite_infinite.
  Lemma pred_finite_impl {A} (P Q : A → Prop) :
    pred_finite P → (∀ x, Q x → P x) → pred_finite Q.
  Proof. unfold pred_finite. set_solver. Qed.

  Lemma pred_infinite_impl {A} (P Q : A → Prop) :
    pred_infinite P → (∀ x, P x → Q x) → pred_infinite Q.
  Proof. unfold pred_infinite. set_solver. Qed.

  Lemma pred_not_infinite_finite {A} (P : A → Prop) :
    pred_infinite P → pred_finite P → False.
  Proof. intros Hinf [xs ?]. destruct (Hinf xs). set_solver. Qed.

  Lemma pred_infinite_True `{Infinite A} : pred_infinite (λ _: A, True).
  Proof.
    intros xs. exists (fresh xs). split; [done|]. apply infinite_is_fresh.
  Qed.
End pred_finite_infinite.


Section set_finite_infinite.
  Context (*`{SemiSet}*) `{SimpleCollection A C}.
  Implicit Types X Y : C.

  Lemma set_not_infinite_finite X : set_infinite X → set_finite X → False.
  Proof. apply pred_not_infinite_finite. Qed.


  Global Instance set_infinite_subseteq :
    Proper ((⊆) ==> impl) (@set_infinite A C _).
  Proof. intros X Y HX ?. eapply pred_infinite_impl; set_solver. Qed.
  Global Instance set_infinite_proper : Proper ((≡) ==> iff) (@set_infinite A C _).
  Proof. intros X Y HX; apply forall_proper. by setoid_rewrite HX. Qed.

  Lemma union_infinite_l X Y : set_infinite X → set_infinite (X ∪ Y).
  Proof using A C H H0 H1 H2 H3. intros Hinf xs. destruct (Hinf xs). set_solver. Qed.
  Lemma union_infinite_r X Y : set_infinite Y → set_infinite (X ∪ Y).
  Proof using A C H H0 H1 H2 H3. intros Hinf xs. destruct (Hinf xs). set_solver. Qed.
End set_finite_infinite.

Section more_finite.
  Context `{Collection A C}.
  Implicit Types X Y : C.

  Lemma difference_infinite X Y :
    set_infinite X → set_finite Y → set_infinite (X ∖ Y).
  Proof using A C H H0 H1 H2 H3 H4 H5. intros Hinf [xs ?] xs'. destruct (Hinf (xs ++ xs')). set_solver. Qed.
End more_finite.


Section search_infinite.
  Context {B} (f : nat → B) `{!Inj (=) (=) f, !EqDecision B}.

  Let R (xs : list B) (n1 n2 : nat) :=
    n2 < n1 ∧ (f (n1 - 1)) ∈ xs.
  Lemma search_infinite_step xs n : f n ∈ xs → R xs (1 + n) n.
  Proof. split; [lia|]. replace (1 + n - 1)%nat with n by lia; eauto. Qed.

  Definition search_infinite_go (xs : list B) (n : nat)
      (go : ∀ n', R xs n' n → B) : B :=
    let x := f n in
    match decide (x ∈ xs) with
    | left Hx => go (S n) (search_infinite_step xs n Hx)
    | right _ => x
    end.

End search_infinite.

Section max_infinite.
  Context {A} (f : A → A → A) (a : A) (lt : relation A).
  Context (HR : ∀ x, ¬lt x x).
  Context (HR1 : ∀ x y, lt x (f x y)).
  Context (HR2 : ∀ x x' y, lt x x' → lt x (f y x')).
  Context (Hf : ∀ x x' y, f x (f x' y) = f x' (f x y)).

  Program Definition max_infinite: Infinite A := {|
    infinite_fresh := foldr f a
  |}.
  Next Obligation.
    cut (∀ xs x, x ∈ xs → lt x (foldr f a xs)).
    { intros help xs []%help%HR. }
    induction 1; simpl; auto.
  Qed.
  Next Obligation. by apply (foldr_permutation_proper _ _ _). Qed.
End max_infinite.

Program Instance N_infinite : Infinite N :=
  max_infinite (N.max ∘ N.succ) 0%N N.lt _ _ _ _.
Solve Obligations with (intros; simpl; lia).


Program Instance positive_infinite : Infinite positive :=
  max_infinite (Pos.max ∘ Pos.succ) 1%positive Pos.lt _ _ _ _.
Solve Obligations with (intros; simpl; lia).

Program Instance Z_infinite: Infinite Z :=
  max_infinite (Z.max ∘ Z.succ) 0%Z Z.lt _ _ _ _.
Solve Obligations with (intros; simpl; lia).

Section option_and_list_to_set.
  Context `{SimpleCollection A C}.
  Implicit Types l : list A.

  Lemma elem_of_list_to_set (x : A) l : x ∈ list_to_set (C:=C) l ↔ x ∈ l.
  Proof using A C H H0 H1 H2 H3.
    split.
    - induction l; simpl; [by rewrite elem_of_empty|].
      rewrite elem_of_union elem_of_singleton; intros [->|?]; constructor; auto.
    - induction 1; simpl; rewrite elem_of_union elem_of_singleton; auto.
  Qed.
  Lemma not_elem_of_list_to_set (x : A) l : x ∉ list_to_set (C:=C) l ↔ x ∉ l.
  Proof using A C H H0 H1 H2 H3. by rewrite elem_of_list_to_set. Qed.

  Lemma list_to_set_nil : list_to_set [] =@{C} ∅.
  Proof. done. Qed.
  Lemma list_to_set_cons x l : list_to_set (x :: l) =@{C} {[ x ]} ∪ list_to_set l.
  Proof. done. Qed.
  Lemma list_to_set_app l1 l2 : list_to_set (l1 ++ l2) ≡@{C} list_to_set l1 ∪ list_to_set l2.
  Proof using A C H H0 H1 H2 H3. set_solver. Qed.
  Global Instance list_to_set_perm : Proper ((≡ₚ) ==> (≡)) (list_to_set (C:=C)).
  Proof using A C H H0 H1 H2 H3. induction 1; set_solver. Qed.

  Context `{!LeibnizEquiv C}.
  Lemma list_to_set_app_L l1 l2 : list_to_set (l1 ++ l2) =@{C} list_to_set l1 ∪ list_to_set l2.
  Proof using A C H H0 H1 H2 H3 LeibnizEquiv0. set_solver. Qed.
  Global Instance list_to_set_perm_L : Proper ((≡ₚ) ==> (=)) (list_to_set (C:=C)).
  Proof using A C H H0 H1 H2 H3 LeibnizEquiv0. induction 1; set_solver. Qed.
End option_and_list_to_set.

  Lemma coPset_top_infinite : set_infinite (⊤ : coPset).
  Proof.
    intros xs.
    pose proof (infinite_is_fresh xs).
    pose proof (coPset_top_subseteq {[fresh xs]}).
    naive_solver.
  Qed.

  Lemma coPset_infinite_spec X : set_infinite X ↔ ~coPset_finite (`X).
  Proof.
  destruct X as [t Ht].
    split.
    - intros.
      rewrite -coPset_finite_spec.
      intros ?.
      by apply set_not_infinite_finite in H.
    - induction t as [b|b l IHl r IHr]; simpl.
      + intros.
        apply negb_prop_classical in H.
        simpl; destruct b; last done.
        intros l.
        pose proof (is_fresh (list_to_set l : Pset)).
        exists (fresh (list_to_set l : Pset)).
        by setoid_rewrite elem_of_list_to_set in H0.
      + intros ?. apply negb_prop_intro in H. rewrite negb_andb in H.
        apply orb_True in H.
        destruct (H) as [Hll%negb_prop_elim|Hll%negb_prop_elim].
        * simpl in *.
          simpl in Ht.
          specialize (IHl (coPNode_wf_l _ _ _ Ht) Hll).
          simpl in IHl.
          intros ll.
          specialize (IHl (omap (maybe (~0)%positive) ll)).
          destruct IHl as [i IHl].
          exists (i~0)%positive; split.
          rewrite /elem_of /coPset_elem_of/ coPset_elem_of_raw.
          cbn.
          fold coPset_elem_of_raw.
          destruct IHl as [??].
          by rewrite /elem_of /coPset_elem_of /= in H0.
          setoid_rewrite elem_of_list_omap in IHl.
          destruct IHl; eauto.
        * simpl in *.
          simpl in Ht.
          specialize (IHr (coPNode_wf_r _ _ _ Ht) Hll).
          simpl in IHl.
          intros ll.
          specialize (IHr (omap (maybe (~1)%positive) ll)).
          destruct IHr as [i IHr].
          exists (i~1)%positive; split.
          rewrite /elem_of /coPset_elem_of/ coPset_elem_of_raw.
          cbn.
          fold coPset_elem_of_raw.
          destruct IHr as [??].
          by rewrite /elem_of /coPset_elem_of /= in H0.
          setoid_rewrite elem_of_list_omap in IHr.
          destruct IHr; eauto.
    Qed.

  Lemma coPset_split_infinite (X : coPset) :
    set_infinite X →
    ∃ X1 X2, X = X1 ∪ X2 ∧ X1 ∩ X2 = ∅ ∧ set_infinite X1 ∧ set_infinite X2.
  Proof.
    setoid_rewrite coPset_infinite_spec.
    setoid_rewrite <- coPset_finite_spec.
    eapply coPset_split.
  Qed.

Definition singletonN := nroot.@"singleton".

Definition gsingleton := prod (gmap positive (agree gname)) coPset_disj.

Section gsingleton.
  Instance gsingleton_unit : Unit gsingleton := (ε, ε) : (Unit gsingleton).
  Instance gsingleton_valid : Valid gsingleton :=
    λ p, ✓(p.1) ∧ match p.2 with
         | CoPset c =>  (coPset.of_gset (dom _ p.1)) ## c ∧ set_infinite (⊤ ∖ c)
         | CoPsetBot => False
         end.

  Instance gsingleton_validN : ValidN gsingleton := λ n x, True.
  Instance gsingleton_pcore : PCore gsingleton := _ : (PCore gsingleton).
  Instance gsingleton_op : Op gsingleton := _ : (Op gsingleton).

  Ltac gsingleton_solve :=
    repeat (simpl || case_decide);
    first [apply (f_equal CoPset)|done|exfalso]; set_solver by eauto.

  Lemma singleton_lookup_included (x y : gmap positive (agree gname)) : (∃ z, map_equiv y (x ⋅ z)) ↔ ∀ i, x !! i ≼ y !! i.
  Proof.
    revert x y.
    intros m1 m2.
    split; [by intros [m Hm] i; exists (m !! i); rewrite -lookup_op Hm|].
    revert m2. induction m1 as [|i x m Hi IH] using map_ind=> m2 Hm.
    { exists m2. rewrite /empty. rewrite /map_equiv. intros.
      f_equiv.
      by rewrite left_id. }
    destruct (IH (stdpp.base.delete i m2)) as [m2' Hm2'].
    { intros j. move: (Hm j); destruct (decide (i = j)) as [->|].
      - intros _. rewrite Hi. apply: ucmra_unit_least.
      - rewrite lookup_insert_ne // lookup_delete_ne //. }
    destruct (Hm i) as [my Hi']; simplify_map_eq.
    exists (partial_alter (λ _, my) i m2')=>j; destruct (decide (i = j)) as [->|].
    - by rewrite Hi' lookup_op lookup_insert lookup_partial_alter.
    - move: (Hm2' j). by rewrite !lookup_op lookup_delete_ne //
        lookup_insert_ne // lookup_partial_alter_ne.
  Qed.


  Definition gsingleton_ofe_mixin := @discrete_ofe_mixin gsingleton (@prod_equiv _ (map_equiv) _ (eq)) _.

  Canonical Structure gsingletonC : ofeT := OfeT gsingleton gsingleton_ofe_mixin.

  Lemma gsingleton_ra_mixin : @RAMixin  gsingleton (@prod_equiv _ (map_equiv) _ (eq)) _ _ _ .
  Proof.
    apply ra_total_mixin; try by eauto; try apply _.
    - solve_proper.
    - intros [x1 [x2|]] [y1 [y2|]] [Hxy1 Hxy2] [Hxv' Hxv]; try gsingleton_solve.
      simpl in Hxy1.
      split; first by rewrite -Hxy1.
      inversion Hxy2; subst.
      destruct Hxv as [Hxv Hxf].
      unfold disjoint, collection_disjoint in *.
      split; last done.
      clear Hxf.
      intros x.
      rewrite coPset.elem_of_of_gset.
      specialize (Hxv x).
      rewrite /= in Hxy1.
      setoid_rewrite coPset.elem_of_of_gset in Hxv.
      rewrite /equiv /map_equiv /= in Hxy1.
      specialize (Hxy1 x).
      simpl in *.
      intros H H0.
      setoid_rewrite elem_of_dom in Hxv.
      destruct (x1 !! x).
      + rewrite /is_Some /= in Hxv.
        rewrite /equiv /= in Hxy1.
        apply equiv_Some_inv_l' in Hxy1.
        destruct Hxy1 as [x' [Hxy1 Hxy']].
        assert (∃ x, Some a = Some x) by eauto.
        by specialize (Hxv H1 H0).
      + symmetry in Hxy1.
        apply equiv_None in Hxy1.
        assert (to_gmap x (dom (gset _) y1) = const x <$> y1) by apply to_gmap_dom.
        pose proof (lookup_to_gmap_None y1 (gset_dom y1) x).
        apply H2 in H; first done.
        by rewrite to_gmap_dom lookup_fmap fmap_None.
    - intros [??].
      split.
      by apply (cmra_pcore_l).
      by apply (@ra_pcore_l coPset_disj _ (_ : PCore coPset_disj) _ (_ : Valid coPset_disj) coPset_disj_ra_mixin).
    - intros [??].
      split; last done.
      intros ?; by rewrite !lookup_omap !bind_with_Some.
    - intros [??][??]?.
      rewrite /included /=.
      destruct H as [[??][??]].
      simpl in *.
      assert (∃ z, map_equiv g0 (g ⋅ z)) by eauto.
      assert (c ≼ c0) by (unfold included; eauto).
      assert (∀ i, g !! i ≼ g0 !! i) by (by apply singleton_lookup_included).
      apply lookup_included in H3.
      pose proof (cmra_pcore_mono g g0 (core g) H3 eq_refl) as [x'' [? [x''' ?]]].
      pose proof (cmra_pcore_mono c c0 (core c) H2 eq_refl) as [y'' [? [y''' ?]]].
      exists (x''', y''').
      split.
      + simpl in *.
        intros i.
        rewrite /pcore /cmra_pcore /= /gmap_pcore /agree_pcore /=.
        rewrite lookup_op.
        rewrite !lookup_omap !bind_with_Some.
        unfold core, pcore, cmra_pcore in *.
        simpl in *.
        unfold gmap_pcore, agree_pcore in *.
        specialize (H5 i).
        rewrite lookup_op !lookup_omap !bind_with_Some in H5.
        rewrite -H5.
        inversion H4; subst.
        by rewrite !lookup_omap !bind_with_Some.
      + by inversion H6; subst.
    - rewrite /valid /gsingleton_valid.
      intros [x1 y1] [x2 y2] [Hx Hv].
      simpl in Hx.
      split; first by apply (cmra_valid_op_l _ _ Hx).
      clear Hx; revert Hv.
      destruct y1 as [y1|], y2 as [y2|]; try done.
      rewrite /op /gsingleton_op /cmra_op /prodR /prod_op.
      rewrite {2 4}/op /cmra_op /gmapR /coPset_disjR /coPset_disj_op.
      change ((x1, CoPset y1).2) with (CoPset y1).
      change ((x1, CoPset y1).1) with (x1).
      change ((x2, CoPset y2).2) with (CoPset y2).
      change ((x2, CoPset y2).1) with (x2).
      cbn iota beta zeta.
      destruct (decide (y1 ## y2)); last done. 
      change ((x1 ⋅ x2, CoPset (y1 ∪ y2)).2) with (CoPset (y1 ∪ y2)).
      change ((x1 ⋅ x2, CoPset (y1 ∪ y2)).1) with (x1 ⋅ x2).
      cbn iota beta zeta.
      intros [H Hf].
      split.
      + clear Hf.
        apply (disjoint_union_l (coPset.of_gset (dom (gset positive) x2))).
        apply (disjoint_union_r _ y2).
        rewrite (comm _ (coPset.of_gset _)).
        rewrite (comm _ y2).
        intros i.
        rewrite elem_of_union.
        rewrite !coPset.elem_of_of_gset.
        rewrite -elem_of_union.
        rewrite -dom_op.
        rewrite -coPset.elem_of_of_gset.
        by revert i.
      + setoid_rewrite difference_union_distr_r in Hf.
        eapply set_infinite_subseteq; last done.
        set_solver.
  Qed.

  Canonical Structure gsingletonR : cmraT := (CmraT' gsingleton gsingleton_ofe_mixin (discrete_cmra_mixin _ gsingleton_ra_mixin) gsingleton).

  Global Instance gsingleton_cmra_discrete : CmraDiscrete gsingletonR.
  Proof.
    by split; first by apply _.
  Qed.

  Lemma gsingleton_ucmra_mixin : UcmraMixin gsingleton.
  Proof. split; try apply _.
         - rewrite /valid /gsingleton_valid.
           change (ε.2) with (CoPset ∅).
           change (ε.1 : gmap positive (agree gname)) with (ε : gmap positive (agree gname)).
           cbn iota.
           split; first done.
           split.
           + intros i.
             rewrite coPset.elem_of_of_gset.
             by rewrite dom_empty.
           + setoid_rewrite difference_empty.
             apply coPset_top_infinite.
         - rewrite /pcore /cmra_pcore /= /gsingleton_pcore /cmra_pcore /= /prod_pcore /=.
           rewrite /pcore /cmra_pcore /= /agree_pcore.
           apply Some_proper.
           split; last done.
           intros i.
           by rewrite !lookup_omap !bind_with_Some.
  Qed.

  Canonical Structure gsingletonUR : ucmraT := UcmraT gsingleton gsingleton_ucmra_mixin.

  Global Instance gsingleton_core_id x : CoreId ((x, ε) : gsingleton).
  Proof. constructor.
         rewrite /pcore /cmra_pcore /= /agree_pcore /=.
         split; last done.
         intros i.
         rewrite /=.
         by rewrite !lookup_omap bind_with_Some.
  Qed.

  Definition singleton_name : gname := 42%positive.

  Class singletonG Σ := SingletonG {
    singleton_inG :> inG Σ gsingletonR;
  }.

  Definition singletonΣ : gFunctors :=
    #[GFunctor gsingletonR].

  Instance subG_singleton Σ K `{Countable K} :
    subG (singletonΣ) Σ → singletonG Σ.
  Proof. solve_inG. Qed.
  (*
      (1) Update reserved to allocate inf. many tokens that you own
           ~~> ∃ T. [(-, T)]
*)
  Definition singleton_own `{singletonG Σ, Countable A} a γ := own singleton_name (({[ encode a := to_agree γ ]}, ε) : gsingleton).

  Global Instance singleton_own_persistent `{singletonG Σ, Countable A} a γ : Persistent (singleton_own a γ) := _.

  Lemma gsingleton_init' `{singletonG Σ} (x : gsingletonR):
    x ~~>: λ y, ∃ T : coPset, y = (x.1, CoPset T) ∧ (set_infinite (⊤ ∖ T)).
  Proof.
    intros n mz Hv.
    destruct x as [g0 c0].
    destruct mz as [[??]|]; rewrite /= in Hv.
    - pose proof (cmra_valid_op_l _ _ Hv).
      pose proof (cmra_valid_op_r _ _ Hv).
      exists (g0, c0).
      split; last done.
      destruct H0 as [H0' H0].
      destruct H1 as [H1' H1].
      destruct c0 as [?|]; last done.
      destruct c as [?|]; last done.
      exists c0.
      destruct H0; eauto.
    - exists (g0, c0).
      destruct Hv as [Hv' Hv].
      split; last done.
      destruct c0 as [?|]; last done.
      destruct Hv; eauto.
  Qed.

  Lemma gsingleton_init'' `{singletonG Σ} (x : gsingletonR):
    x ~~>: λ y, ∃ T : coPset, y = (x.1, CoPset T) ∧ (set_infinite T).
  Proof.
    intros n mz Hv.
    destruct x as [g0 c0].
    destruct mz as [[??]|]; rewrite /= in Hv.
    - pose proof (cmra_valid_op_l _ _ Hv).
      pose proof (cmra_valid_op_r _ _ Hv).
      destruct H0 as [H0' H0].
      destruct H1 as [H1' H1].
      destruct Hv as [Hv' Hv].
      destruct c0 as [?|]; last done.
      destruct c as [?|]; last done.
      rewrite /validN /cmra_validN /= /discrete_validN /= {1}/op /cmra_op /gsingletonR /cmra_op /gsingleton_op /cmra_op /prodR /prod_op in Hv.
      change ((_, _)) with ((g0 ⋅ g, CoPset c0 ⋅ CoPset c)) in Hv.
      rewrite /valid /gsingleton_valid in Hv.
      change ((_, _).2) with (CoPset c0 ⋅ CoPset c) in Hv.
      rewrite {1}/op /cmra_op /coPset_disjR /coPset_disj_op in Hv.
      (* Let's ignore the g parts for now.
         Idea: we need to update our reservation state (c0 ⋅ c) to a new state such that:
         - the complement of the new state is still infinite.
         - the new state is the disjoint union of a new state c0' (which must be valid,
           i.e. its complement is infinite) and c (which must also be valid, i.e. its complement
           is infinite).
         - Moreover, c0' must be infinite.

         To satisfy all these requirements, we should pick c0' from the
         complement of the *full* original state (c0 ⋅ c), and union c0' with c to get the new
         full state.  Since this complement was infinite, we can split it into two infinite parts.
         One of these halves is c0', and the other will continue to be reserved; this satisfies
         requirements 1 and 3.  Requirement 2 is satisfied because c0' is disjoint from c.

         (Note that the "union of c and the complement of (c0 ⋅ c)" is just the complement of
         c0.  So really, we just split the complement of c).

         (Ah... actually it's important that it's also the complement of g0 ⋅ g, since we don't have
          g0 ⋅ g ## c).
      *)
      destruct H1.
      assert (∀ {X Y Z : coPset}, set_finite X → set_infinite (Y ∖ Z) → set_infinite (Y ∖ (X ∪ Z))).
      { clear.
        intros.
        rewrite (comm _ X Z).
        rewrite -difference_difference.
        by apply difference_infinite. }
      pose proof (coPset_split_infinite (⊤ ∖ (coPset.of_gset (dom (gset positive) (g0 ⋅ g)) ∪ c)) (H3 _ _ _ (of_gset_finite _) H2)) as [c0'1 [c0'2 (Hinf1 & Hinf2 & Hinf3 & Hinf4)]].
      exists ((g0, CoPset ((*c0 ⋅ *)c0'1)) : gsingleton).
      rewrite /validN /cmra_validN /= /discrete_validN /=.
      split; first by exists ((*c0 ⋅ *)c0'1).
      simpl.
      simpl in H0', H1'.
      split; first done.
      change (_.2) with (CoPset c0'1 ⋅ CoPset c).
      rewrite {1}/op /cmra_op /coPset_disjR /coPset_disj_op. 
      destruct (decide (c0'1 ## c)); last by (clear -n0 Hinf1; set_solver).
      split.
      + change ((_, _).1) with (g0 ⋅ g).
        destruct (decide (c0 ## c)); last done.
        apply disjoint_union_r.
        split; last by eapply disjoint_union_r; apply (proj1 Hv).
        clear -Hinf1; set_solver.
      + eapply (set_infinite_subseteq); last by apply Hinf4.
        clear -Hinf1 Hinf2; set_solver.
    - assert (∀ {X Y Z : coPset}, set_finite X → set_infinite (Y ∖ Z) → set_infinite (Y ∖ (X ∪ Z))) as H3.
      { clear.
        intros.
        rewrite (comm _ X Z).
        rewrite -difference_difference.
        by apply difference_infinite. }
      pose proof (coPset_split_infinite (⊤ ∖ (coPset.of_gset (dom (gset positive) g0))) (difference_infinite _ _ coPset_top_infinite (of_gset_finite _))) as [c0'1 [c0'2 (Hinf1 & Hinf2 & Hinf3 & Hinf4)]].
      exists ((g0, CoPset c0'1) : gsingleton).
      rewrite /validN /cmra_validN /= /discrete_validN /=.
      rewrite /validN /cmra_validN /= /discrete_validN /= in Hv.
      split; first by exists c0'1.
      destruct Hv as [Hv' Hv].
      split; first done.
      split; first by clear -Hinf1; set_solver.
      eapply (set_infinite_subseteq); last by apply Hinf4.
      clear -Hinf1 Hinf2; set_solver.
  Qed.

  Definition gsingleton_init `{singletonG Σ} :
    ε ~~>: λ (y : gsingleton), ∃ T, y = (ε, CoPset T) ∧ (set_infinite (T)) := gsingleton_init'' ε.


  Lemma own_gsingleton_unit `(singletonG Σ) :
    (|==> ∃ T, ⌜(set_infinite (T))⌝ ∧ own singleton_name ((ε, CoPset T) : gsingleton))%I.
  Proof.
    iMod (own_unit gsingletonUR singleton_name) as "Hown".
    iMod (own_updateP _ _ _ gsingleton_init with "Hown") as (y [T [? Hown]]) "Hown"; subst.
    by auto.
  Qed.


  Lemma gsingleton_insert_update `{singletonG Σ} (i : gname) j g0 c0 :
    i ∈ c0 →
    ((g0, CoPset c0) : gsingleton) ~~>: λ (y : gsingleton),
    ∃ T, y = (<[i:=to_agree j]> g0, CoPset T) ∧ (set_infinite (⊤ ∖ T)).
  Proof.
    intros Hm.
    rewrite /cmra_updateP /=.
    rewrite /validN /cmra_validN /= /discrete_validN /=.
    rewrite /opM.
    intros _ mz Hv.
    destruct mz as [[??]|]; rewrite /= in Hv.
    - pose proof (cmra_valid_op_l _ _ Hv).
      pose proof (cmra_valid_op_r _ _ Hv).
      destruct H0 as [H0' H0].
      destruct H1 as [H1' H1].
      rewrite {1}/op /cmra_op /gsingletonR /cmra_op /gsingleton_op /cmra_op /prodR /prod_op in Hv.
      change ((_, _)) with ((g0 ⋅ g, CoPset c0 ⋅ c)) in Hv.
      destruct Hv as [Hv' Hv].
      rewrite {2}/op /cmra_op /coPset_disjR /coPset_disj_op in Hv.
      destruct c as [?|]; last done.
      destruct (decide (c0 ## c)); last done.
      exists ((<[i:=to_agree j]> g0, CoPset (c0 ∖ {[i]}))).
      assert (set_infinite (⊤ ∖ (c0 ∖ {[i]}))).
      { intros xs.
        pose proof ((proj2 H0) (i::xs)) as [x H2].
        exists x.
        set_solver. }
      split; first eauto.
      rewrite /op /cmra_op /= /gsingleton_op /cmra_op /= /prod_op.
      change ((_, _)) with (<[i:=to_agree j]> g0 ⋅ g, CoPset (c0 ∖ {[i]}) ⋅ CoPset c).
      rewrite {2}/op /coPset_op /coPset_disjR /cmra_op /coPset_disj_op.
      destruct (decide (c0 ∖ {[i]} ## c)); last by set_solver.
      assert (set_infinite (⊤ ∖ (c0 ∖ {[i]} ∪ c))).
      {
        intros xs.
        pose proof ((proj2 Hv) (i::xs)) as [x ?].
        exists x.
        set_solver.
      }
      split.
      simpl.
      simpl in Hv'.
      change ((_.2) : coPset) with ((CoPset (c0 ∪ c))) in Hv.
      cbn beta iota in Hv.
      change ((_.1) : coPset) with (g0 ⋅ g) in Hv.
      rewrite insert_singleton_op; first (rewrite -assoc -insert_singleton_op; first by apply insert_valid=>//).
      eapply (not_elem_of_dom (D := gset positive)).
      intros ?.
      apply coPset.elem_of_of_gset in H4.
      destruct Hv as [Hv Hv''].
      specialize (Hv i).
      apply Hv.
      done.
      set_solver.
      eapply (not_elem_of_dom (D := gset positive)).
      intros ?.
      apply coPset.elem_of_of_gset in H4.
      destruct Hv as [Hv Hv''].
      specialize (Hv i).
      apply Hv.
      set_solver.
      set_solver.
      split; last done.
      change ((_, _).1) with ((<[i:=to_agree j]> g0 ⋅ g)).
      pose proof (intersection_mono_r (C := coPset)).
      pose proof (subseteq_disjoint_union_L (C := coPset)).
      assert (c0 ∖ {[i]} ⊆ (c0 : coPset)) by (clear; set_solver).
      assert ((c0 ∪ c) ∖ {[i]} ≡ (c0 ∖ {[i]} ∪ c)) by set_solver.
      rewrite -H7.
      assert (coPset.of_gset (dom (gset positive) (<[i:=to_agree j]> g0 ⋅ g)) ≡ coPset.of_gset (dom (gset positive) (g0 ⋅ g)) ∪ {[i]}).
      { intros x.
        rewrite elem_of_union !coPset.elem_of_of_gset.
        rewrite -elem_of_to_gset; last by apply singleton_finite.
        rewrite -elem_of_union.
        revert x.
        setoid_rewrite <- elem_of_equiv.
        assert (to_gset {[i]} ≡ {[i]}).
        {
          intros x.
          rewrite elem_of_singleton.
          rewrite elem_of_to_gset; last by apply singleton_finite.
          by rewrite elem_of_singleton.
        }
        rewrite H8.
        rewrite !dom_op.
        rewrite dom_insert_L.
        clear.
        set_solver. }
      rewrite H8.
      pose proof (proj1 Hv).
      change ((_, _).1) with (g0 ⋅ g) in H9.
      clear -H9 Hm d0.
      set_solver.
    - exists ((<[i:=to_agree j]> g0, CoPset (c0 ∖ {[i]}))).
      destruct Hv as [Hv' Hv].
      assert (set_infinite (⊤ ∖ (c0 ∖ {[i]}))).
      { intros xs.
        pose proof ((proj2 Hv) (i::xs)) as [x H2].
        exists x.
        set_solver. }
      split; first eauto.
      rewrite /op /cmra_op /= /gsingleton_op /cmra_op /= /prod_op.
      assert (set_infinite (⊤ ∖ (c0 ∖ {[i]}))).
      {
        intros xs.
        pose proof ((proj2 Hv) (i::xs)) as [x ?].
        exists x.
        set_solver.
      }
      split; first by apply insert_valid.
      split; last done.
      change ((_, _).1) with ((<[i:=to_agree j]> g0)).
      pose proof (intersection_mono_r (C := coPset)).
      pose proof (subseteq_disjoint_union_L (C := coPset)).
      assert (c0 ∖ {[i]} ⊆ (c0 : coPset)) by (clear; set_solver).
      assert (coPset.of_gset (dom (gset positive) (<[i:=to_agree j]> g0)) ≡ coPset.of_gset (dom (gset positive) (g0)) ∪ {[i]}).
      { intros x.
        rewrite elem_of_union !coPset.elem_of_of_gset.
        rewrite -elem_of_to_gset; last by apply singleton_finite.
        rewrite -elem_of_union.
        revert x.
        setoid_rewrite <- elem_of_equiv.
        assert (to_gset {[i]} ≡ {[i]}).
        {
          intros x.
          rewrite elem_of_singleton.
          rewrite elem_of_to_gset; last by apply singleton_finite.
          by rewrite elem_of_singleton.
        }
        rewrite H5.
        rewrite dom_insert_L.
        clear.
        set_solver. }
      rewrite H5.
      pose proof (proj1 Hv).
      change ((_, _).1) with (g0) in H6.
      clear -H6 Hm.
      set_solver.
  Qed.
End gsingleton.

(* Idea: Singletons reserve some infinite set of names for themselves, while leaving a still
         infinite set for everyone else.
   The set of names reserved for each singleton is identifiable.
   Additionally, everyone agrees on these things:
   - The names reserved for each singleton are disjoint and can be identified using some
     specific token.
   - Exactly which name in the set of singleton names is chosen is irrelevant; however, when
     one is allocated, everyone should agree on which it was (or the map should quotient over
     sets rather than specific names, so everyone can choose a different name).
   - The predicate should be monotone (no step-indexing I guess).
    *)
Axiom lft_create_strong :
  ∀ {Σ : gFunctors} {H : invG Σ} {lftG : lftG Σ} (P : gname → Prop) (E : coPset),
  pred_infinite P →
  ↑lftN ⊆ E →
  lft_ctx ={E}=∗ ∃ κ : lft, ⌜P (encode κ)⌝ ∧ (1).[κ] ∗ □ ((1).[κ] ={↑lftN,∅}▷=∗ [†κ]).

Lemma decode_pred_infinite `{Countable A}
  {P : A → Prop} :
  pred_infinite (P ) →
  pred_infinite ((λ x, default False (P <$> decode x))).
Proof.
  intros Hpred a.
  pose proof (Hpred (omap decode a)) as [x [??]].
  exists (encode x).
  setoid_rewrite elem_of_list_omap in H1.
  split.
  + by rewrite decode_encode.
  + intros ?.
    pose proof (decode_encode x).
    apply H1.
    by exists (encode x).
Qed.

Print Instances FMap.

Lemma encode_pred_infinite `{Countable A}
  {P : positive → Prop} :
  pred_infinite (P) →
  pred_infinite ((λ x, ∃ y, P y ∧ x = encode y)).
Proof.
  intros Hpred a.
  pose proof (Hpred (omap decode a)) as [x [??]].
  exists (encode x).
  setoid_rewrite elem_of_list_omap in H1.
  split.
  + by eauto.
  + intros ?.
    pose proof (decode_encode x).
    apply H1.
    by exists (encode x).
Qed.

Lemma lft_alloc_name :
  ∀ {Σ : gFunctors} {H : invG Σ} {lftG : lftG Σ} {singletonG : singletonG Σ} (γ : gname) (E : coPset),
  ↑lftN ⊆ E →
  lft_ctx ={E}=∗
  ∃ κ : lft, singleton_own κ γ ∗
             (1).[κ] ∗ □ ((1).[κ] ={↑lftN,∅}▷=∗ [†κ]).
Proof.
  iIntros (?????? HE) "#LFT".
  iMod (own_gsingleton_unit) as (T) "[% Hown]".
  iMod (lft_create_strong with "LFT")as (κ) "[% H]"=>//.
  iMod (own_updateP _ singleton_name with "Hown") as ([m T']) "[% Hown]".
  by eapply (gsingleton_insert_update (encode κ) γ).
  simpl in H2.
  destruct H2 as [T'' Heq].
  inversion Heq.
  inversion H2; subst.
  iExists κ.
  rewrite -{1}(right_id (A := gsingletonUR) _ _ (_, CoPset T'')) pair_op cmra_comm_L
          -pair_op own_op.
  by iDestruct "Hown" as "[$ _]".
Qed.

  Lemma cinv_alloc_strong' `{cinvG Σ,invG Σ, singletonG Σ} (G : gset gname) E N (α : lft) :
    (|={E}=> ∀ P, ▷ P ={E}=∗ (∃ P', □ ▷ (P ↔ P') ∗ inv N (P' ∨ ∃ γ, singleton_own α γ ∗ cinv_own γ 1)))%I.
  Proof.
    rewrite /cinv_own. iIntros "!>" (P) "HP".
    iMod (inv_alloc N _ (P ∨ ∃ γ, singleton_own α γ ∗ own γ 1%Qp)%I with "[HP]"); first by eauto.
    iIntros "!>". rewrite /cinv. iExists P. rewrite /cinv_own.
    iSplit; last done. iIntros "!# !>"; iSplit; auto.
  Qed.

Section lft_incl'.
  Context `{lftG Σ, invG Σ}.

  Definition lft_incl' E L κ κ' := ∀ qL, llctx_interp L qL -∗ □ (elctx_interp E -∗ κ ⊑ κ').

  Definition lft_eq' E L κ κ' : Prop :=
    lft_incl' E L κ κ' ∧ lft_incl' E L κ' κ.

  Lemma lft_incl'_incl E L κ κ' : lft_incl' E L κ κ' → lft_incl' E L κ κ'.
  Proof. done. Qed.

  Lemma lft_incl'_relf E L κ : lft_incl' E L κ κ.
  Proof. iIntros (qL) "_ !# _".
         iApply lft_incl_refl. Qed.

  Global Instance lft_incl'_preorder : PreOrder (lft_incl' E L).
  Proof.
    clear.
    split; first by intros ?; apply lft_incl'_relf.
    iIntros (??? H1 H2 ?) "HL".
    iDestruct (H1 with "HL") as "#H1".
    iDestruct (H2 with "HL") as "#H2".
    iClear "∗". iIntros "!# #HE".
    iDestruct ("H1" with "HE") as "#?". iDestruct ("H2" with "HE") as "#?".
    by iApply lft_incl_trans.
  Qed.

  Global Instance lft_incl'_proper E L :
    Proper (lft_eq' E L ==> lft_eq' E L ==> iff) (lft_incl' E L).
  Proof. intros ??[] ??[]. split; intros; by etrans; [|etrans]. Qed.

  Global Instance lft_eq'_equivalence : Equivalence (lft_eq' E L).
  Proof.
    clear.
    split.
    - by split.
    - intros ?? Heq; split; apply Heq.
    - intros ??? H1 H2. split; etrans; (apply H1 || apply H2).
  Qed.

  Lemma lft_incl'_static E L κ : lft_incl' E L κ static.
  Proof. iIntros (qL) "_ !# _". iApply lft_incl_static. Qed.

  Lemma lft_incl'_local E L κ q0 κ0 κ' κs :
    (κ,(q0,κ0)) ⊑ₗ κs  ∈ L → κ' ∈ κs → lft_incl' E L κ κ'.
  Proof.
    iIntros (? Hκ'κs qL) "H".
    iDestruct (big_sepL_elem_of with "H") as "H"; first done.
    iDestruct "H" as (κ'') "[EQ _]". iDestruct "EQ" as %EQ.
    simpl in EQ; subst. iIntros "!# #HE".
    do 2 (iApply lft_incl_trans; first iApply lft_intersect_incl_l).
    by iApply lft_intersect_list_elem_of_incl.
  Qed.

  Lemma lft_incl'_local' E L κ q0 κ0 κ' κ'' κs :
    (κ,(q0,κ0)) ⊑ₗ κs ∈ L → κ' ∈ κs → lft_incl' E L κ' κ'' → lft_incl' E L κ κ''.
  Proof. intros. etrans; last done. by eapply lft_incl'_local. Qed.

  Lemma lft_incl'_external κ κ' E L : κ ⊑ₑ κ' ∈ E → lft_incl' E L κ κ'.
  Proof.
    iIntros (??) "_ !# #HE".
    rewrite /elctx_interp /elctx_elt_interp big_sepL_elem_of //. simpl.
    iDestruct "HE" as "%".
    by iApply lft_incl_syntactic_semantic.
  Qed.

  Lemma lft_incl'_external' E L κ κ' κ'' :
    κ ⊑ₑ κ' ∈ E → lft_incl' E L κ' κ'' → lft_incl' E L κ κ''.
  Proof. intros. etrans; last done. by eapply lft_incl'_external. Qed.

  Lemma lft_incl'_intersect E L κ κ' κ'' :
    lft_incl' E L κ κ' → lft_incl' E L κ κ'' →
    lft_incl' E L (κ ⊓ κ) (κ' ⊓ κ'').
  Proof.
    iIntros (Hκ' Hκ'' ?) "HL".
    iDestruct (Hκ' with "HL") as "#Hκ'".
    iDestruct (Hκ'' with "HL") as "#Hκ''".
    iIntros "!# #HE".
    iDestruct ("Hκ'" with "HE") as "#?".
    iDestruct ("Hκ''" with "HE") as "#?".
      by iApply lft_intersect_mono.
  Qed.

  Lemma lft_incl'_intersect_l E L κ κ' κ'' :
    lft_incl' E L κ κ' →
    lft_incl' E L (κ ⊓ κ'') κ'.
  Proof.
    iIntros (Hκ' ?) "HL".
    iDestruct (Hκ' with "HL") as "#Hκ'".
    iIntros "!# #HE". iDestruct ("Hκ'" with "HE") as "#?".
    iApply lft_incl_trans.
      by iApply lft_intersect_incl_l. done.
  Qed.

  Lemma lft_incl'_intersect_r E L κ κ' κ'' :
    lft_incl' E L κ κ' →
    lft_incl' E L (κ'' ⊓ κ) κ'.
  Proof.
    iIntros (Hκ' ?) "HL".
    iDestruct (Hκ' with "HL") as "#Hκ'".
    iIntros "!# #HE". iDestruct ("Hκ'" with "HE") as "#?".
    iApply lft_incl_trans.
      by iApply lft_intersect_incl_r. done.
  Qed.

  Lemma lft_alive'_incl E L κ κ':
    lctx_lft_alive E L κ → lft_incl' E L κ κ' → lctx_lft_alive E L κ'.
  Proof.
    iIntros (Hal Hinc F qL ?) "#HE HL".
    iAssert (κ ⊑ κ')%I with "[#]" as "#Hincl". rewrite Hinc.
    iDestruct ("HL" with "HE") as "#?".
    done.
    iMod (Hal with "HE HL") as (q') "[Htok Hclose]". done.
    iMod (lft_incl_acc with "Hincl Htok") as (q'') "[Htok Hclose']". done.
    iExists q''. iIntros "{$Htok}!>Htok". iApply ("Hclose" with "[> -]").
    by iApply "Hclose'".
  Qed.

Hint Resolve
     lft_incl'_relf lft_incl'_static lft_incl'_local'
     lft_incl'_external' lft_incl'_intersect
     lft_incl'_intersect_l lft_incl'_intersect_r
  : lrust_typing.
End lft_incl'.

Definition ghostcellN := lrustN .@ "ghostcell".
Definition ghostsetN := lrustN .@ "ghostset".

(* States:
   Not borrowed, borrowed.

   Shared states for all borrowed entities:
     Not borrowed,
     ((lifetime at which borrowed, borrow r/w), borrow fraction).

   "Is borrowed" should agree.
*)

Definition ghostcell'_stR :=
  (optionUR (csumR (exclR unitC) ((prodR (agreeR lftC) fracR)))).
Class ghostcell'G Σ := Ghostcell'G {
  ghostcell'_inG :> inG Σ (authR (ghostcell'_stR));
  (* ghostbor'_inG :> inG Σ (authR ((*optionUR unitR)*)optionUR (csumR (exclR unitC)
                                                                    (agreeR lftC)))); *)
}.
Definition ghostcell'Σ : gFunctors :=
  #[GFunctor (authR (ghostcell'_stR))].
Instance subG_ghostcell'Σ {Σ} : subG ghostcell'Σ Σ → ghostcell'G Σ.
Proof. solve_inG. Qed.

Definition ghostcell'_st := (option (option ((lft * frac))))%type.

Definition ghostcell'_st_to_R (st : ghostcell'_st) : ghostcell'_stR :=
  (option_bind _ _ (λ s, Some (match s with
                               | None => Cinl (Excl ())
                               | Some p => Cinr ((to_agree p.1, p.2))
                               end))) st.

Coercion ghostcell'_st_to_R : ghostcell'_st >-> ucmra_car.

Section ghostcell'.
  Context `{typeG Σ, cinvG Σ, ghostcell'G Σ, singletonG Σ}.

Definition ghostset'_idx (γ : gname) (α : lft) :=
    (∃ α', (□ (1.[α'] ={↑lftN,∅}▷=∗ [†α'])) ∗ (α ⊑ α' ∗ α' ⊑ α) ∗ inv (ghostcellN .@ γ) ((1).[α']))%I.

  Lemma ghostset'_idx_neq E α (γ1 γ2 : gname) :
    ↑ghostcellN ∪ ↑lftN ⊆ E →
    γ1 ≠ γ2 →
    ghostset'_idx γ1 α -∗
    ghostset'_idx γ2 α -∗
    □ |={E,E ∖ ↑ghostcellN}▷=> (*▷ ◇*) False%I.
  Proof.
    iIntros (HE Hγ) "Hγ1 Hγ2".
    iDestruct "Hγ1" as (α1) "[#Hdead1 [#[Hα1 Hα'1] #Hγ1]]".
    iDestruct "Hγ2" as (α2) "[_ [#[Hα2 Hα'2] #Hγ2]]".
    iAlways.
    iMod (inv_open with "Hγ1") as "[> Htok1 Hclose1]". solve_ndisj.
    iMod (inv_open with "Hγ2") as "[> Htok2 Hclose2]". solve_ndisj.
    iDestruct ("Hdead1" with "Htok1") as "H†1".
    iMod (lft_incl_acc with "[Hα'2] Htok2" ) as (q') "[Hq Hclose]". solve_ndisj.
    { iApply lft_incl_trans. iApply "Hα'2". iApply "Hα1". }
    iAssert (|={↑lftN,∅}▷=> False)%I with "[Hq H†1]" as "Hcontra".
    { iMod "H†1".
      iIntros "!> !>".
      iMod "H†1".
      by iDestruct (lft_tok_dead with "Hq H†1") as "$". }
    rewrite step_fupd_plain.
    iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose'". solve_ndisj.
    iMod ("Hcontra") as "#Hcontra".
    iMod "Hclose'" as "_".
    iMod (fupd_intro_mask' _ (E ∖ ↑ghostcellN)) as "Hclose'". solve_ndisj.
    iIntros "!> !>".
    iMod "Hclose'".
    by iDestruct "Hcontra" as "> ?".
  Qed.

  Program Definition ghostset' (α : lft) :=
    tc_opaque
    {| ty_size := 0;
       ty_own tid vl :=
         (⌜vl = []⌝ ∗
          ∃ γ, ghostset'_idx γ α ∗
           (|={↑lftN}=> own γ (● (ghostcell'_st_to_R None))))%I;
       ty_shr κ tid l :=
         (∃ γ, ▷ ghostset'_idx γ α ∗
           ∃ κ',
             κ ⊑ κ' ∗
             &at{κ', ghostsetN}(
               |={↑lftN}=> own γ (● (ghostcell'_st_to_R (Some (Some (κ', 1%Qp))))) ∗
                  (∃ q' q'', ⌜(q' + q'')%Qp = 1%Qp⌝%Qp ∗
                             own γ (◯ (ghostcell'_st_to_R (Some (Some (κ', q'))))) ∗ 
                             ([†κ'] ={↑lftN}=∗
                              own γ (◯ (ghostcell'_st_to_R (Some (Some (κ', q'')))))))))%I; |}.
  Next Obligation. by iIntros (??[|]) "[% ?]". Qed.
  Next Obligation.
    iIntros (α E κ l tid q ?) "#LFT Hvl [Htok Htok']".
    iMod (bor_exists with "LFT Hvl") as (vl) "Hvl"; first done.
    iMod (bor_sep with "LFT Hvl") as "[Hvl Hset]"; first done.
    iMod (bor_sep with "LFT Hset") as "[Hp Hset]"; first done.
    iMod (bor_exists with "LFT Hset") as (γ) "Hset"; first done.
    iMod (bor_sep with "LFT Hset") as "[Hdead Hset]"; first done.
    iMod (bor_persistent with "LFT Hdead Htok") as "[#Hdead Htok]"; first solve_ndisj.
    iDestruct "Htok" as "[Htok Hq]".
    iMod (bor_acc_strong with "LFT Hset Htok") as (κ') "(#Hκ & Hset & Hclose)"; first done.
    iAssert (▷ |={↑lftN}=>
             own γ (● (ghostcell'_st_to_R (Some (Some ((*κ, *)κ', 1%Qp)))) ⋅
                      ◯ (ghostcell'_st_to_R (Some (Some ((*κ, *)κ', 1%Qp))))))%I
      with "[Hset]" as "Hauth".
    { iApply (fupd_mask_mono (↑lftN)); first done.
      iModIntro.
      iMod "Hset".
      iApply (own_update with "Hset").
      by apply auth_update_alloc, alloc_option_local_update. }
    iFrame "Htok'".
    iFrame "Hq".
    iAssert ((▷ |={↑lftN}=>
              own γ (● (ghostcell'_st_to_R (Some (Some (κ', 1%Qp))))) ∗
              (∃ q' q'' : Qp, ⌜(q' + q'')%Qp = 1%Qp⌝%Qp ∗
                (own γ (◯ (ghostcell'_st_to_R (Some (Some (κ', q'%Qp)))))) ∗
                ([†κ'] ={↑lftN}=∗ own γ (◯ (ghostcell'_st_to_R (Some (Some (κ', q'')))))))))%I 
                 with "[Hauth]" as "H"; last first.
    { iMod ("Hclose" with "[] H") as "[Hbor $]".
      { iIntros "!> H #Hκ'†".
        iModIntro.
        iIntros "!>".
        iMod "H" as "[Hauth H]".
        iDestruct "H" as (q' q'') "(% & Hown & H†)".
        rename H4 into Hq.
        iMod ("H†" with "Hκ'†") as "Hown'".
        iApply (own_update_3 with "Hauth Hown Hown'").
        rewrite -assoc -auth_frag_op -Some_op Cinr_op pair_op frac_op' agree_idemp Hq.
        apply auth_update_dealloc, delete_option_local_update.
        apply _. }
      iExists γ.
      iFrame "Hdead".
      iExists κ'.
      iSplitR; first by iApply "Hκ".
      by iApply bor_share; first solve_ndisj. }
    iIntros "!>".
    iMod "Hauth" as "[$ Hown]".
    rewrite -Qp_half_half -{1}frac_op' /= -{1}(agree_idemp (to_agree κ')) -pair_op -Cinr_op.
    iExists (1/2)%Qp, (1/2)%Qp.
    iDestruct "Hown" as "[$ $]".
    by auto.
  Qed.
  Next Obligation.
    iIntros (?????) "#Hκ H".
    iDestruct "H" as (γ) "[#? H]".
    iDestruct "H" as (κ'') "[? ?]".
    iExists _. iFrame "#".
    iExists κ''.
    by iSplit; first iApply lft_incl_trans.
  Qed.
 
  Global Instance ghostset'_wf α : TyWf (ghostset' α) :=
    { ty_lfts := (*ty.(ty_lfts)*)[(*α*)]; ty_wf_E := [] }.

  Global Instance ghostset'_ne : NonExpansive ghostset' := _.

  Global Instance ghostset'_send α:
    Send (ghostset' α).
  Proof. done. Qed.

  Global Instance ghostset'_sync α :
    Sync (ghostset' α).
  Proof. done. Qed.

  Global Instance ghostset'_mono E L : Proper (lft_eq' E L ==> subtype E L) (ghostset').
  Proof.
    (* TODO : this proof is essentially [solve_proper], but within the logic.
              It would easily gain from some automation. *)
    iIntros (α1 α2 [EQ1 EQ2] qL) "HL".
    iDestruct (EQ1 with "HL") as "#EQ1'".
    iDestruct (EQ2 with "HL") as "#EQ2'".
    iIntros "!# #HE".
    iSpecialize ("EQ1'" with "HE").
    iSpecialize ("EQ2'" with "HE").
    iSplit; [|iSplit; iIntros "!# * H"]; simpl.
    - iPureIntro; congruence.
    - solve_proper_prepare.
      iDestruct "H" as "[$ H]".
      iDestruct "H" as (γ) "H".
      iExists γ; iDestruct "H" as "[H $]".
      iDestruct "H" as (α) "H".
      iExists α; iDestruct "H" as "[$[#[??]$]]".
      iSplit; by iApply lft_incl_trans.
    - iDestruct "H" as (γ) "H".
      iExists γ; iDestruct "H" as "[H  $]".
      iDestruct "H" as (α') "H".
      iExists α'; iDestruct "H" as "[$[#[??]$]]".
      iIntros "!>"; iSplit; by iApply lft_incl_trans. 
  Qed.

  Global Instance ghostset'_mono' E L : Proper (lft_eq' E L ==> eqtype E L) (ghostset').
  Proof.
    intros.
    split; by apply ghostset'_mono.
  Qed.

  Definition ghostcell'_inv tid (l : loc) (β : lft) (α : lft) (ty : type) : iProp Σ :=
    (∃ st',
       match st' with
       | None => &{β}(l ↦∗: ty.(ty_own) tid)
       | Some rw =>
          ∃ γ, ghostset'_idx γ α ∗
            match rw with
            | true => 
                ∃ κ', &{κ'} (own γ (◯ (ghostcell'_st_to_R (Some None)))) ∗
                      ([†κ'] ={↑lftN}=∗ &{β} (l ↦∗: ty_own ty tid))
            | false =>
                ∃ κ' q', &{κ'} (own γ (◯ (ghostcell'_st_to_R (Some (Some ((κ', q'))))))) ∗
                         ([†(β ⊓ κ')] ={↑lftN}=∗ &{β}(l ↦∗: ty.(ty_own) tid)) ∗
                         ty.(ty_shr) (β ⊓ κ') tid l
            end
          end)%I.

  Global Instance ghostcell'_inv_type_ne n tid l β α :
    Proper (type_dist2 n ==> dist n) (ghostcell'_inv tid l β α).
  Proof.
    solve_proper_core
      ltac:(fun _ => exact: type_dist2_S || f_type_equiv || f_contractive || f_equiv).
  Qed.

  Global Instance ghostcell'_inv_ne tid l β α : NonExpansive (ghostcell'_inv tid l β α).
  Proof.
    intros n ???. eapply ghostcell'_inv_type_ne, type_dist_dist2. done.
  Qed.

  Lemma ghostcell'_inv_proper E L κ1 κ2 ty1 ty2 qL :
    lft_eq' E L κ1 κ2 →
    eqtype E L ty1 ty2 →
    llctx_interp L qL -∗ ∀ tid l β, □ (elctx_interp E -∗
    ghostcell'_inv tid l β κ1 ty1 -∗ ghostcell'_inv tid l β κ2 ty2).
  Proof.
    (* TODO : this proof is essentially [solve_proper], but within the logic. *)
    (*             It would easily gain from some automation. *)
    rewrite eqtype_unfold. iIntros ([Hlft1 Hlft2] Hty) "HL".
    iDestruct (Hty with "HL") as "#Hty".
    iDestruct (Hlft1 with "HL") as "#Hlft1".
    iDestruct (Hlft2 with "HL") as "#Hlft2".
    iIntros "* !# #HE H".
    iDestruct ("Hty" with "HE") as "(% & #Hown & #Hshr)".
    iDestruct ("Hlft1" with "HE") as "?".
    iDestruct ("Hlft2" with "HE") as "?".
    iAssert (□ (&{β}(l ↦∗: ty_own ty1 tid) -∗
                &{β}(l ↦∗: ty_own ty2 tid)))%I as "#Hb".
    { iIntros "!# H". iApply bor_iff; last done.
      iNext; iAlways; iSplit; iIntros "H"; iDestruct "H" as (vl) "[Hf H]"; iExists vl;
      iFrame; by iApply "Hown". }
    iDestruct "H" as (rw) "H"; iExists rw; destruct rw as [rw|]; iFrame "∗";
      last by iApply "Hb"; last first.
    iDestruct "H" as (γc) "(#Hsing&H)".
    iExists γc.
    iSplitR.
    { iDestruct "Hsing" as (α') "Hsing".
      iExists α'; iDestruct "Hsing" as "[$[[??]$]]".
      iSplit; by iApply lft_incl_trans. }
    destruct rw.
    { iDestruct "H" as (κ') "H'".
      iExists κ'; iDestruct "H'" as "($ & H')".
      iIntros "Hκ'". iMod ("H'" with "Hκ'"). by iApply "Hb". }
    iDestruct "H" as (κ' q') "(Hag&Hh&H)"; iExists κ', q'; iFrame "Hag".
    iSplitL "Hh"; last by iApply "Hshr".
    iIntros "Hν". iMod ("Hh" with "Hν") as "Hh".
    by iApply "Hb".
  Qed.

  (* Idea:
     Ghostcell is basically a refcell/rwlock.  Main difference being that current r/w state is
     not directly tied to any physical state (for ty_shr); in other words, you can't really do
     anything with just a Cell.  The ghostset is responsible for tracking the r/w state of any
     ghostcells that are currently open.  A share of a ghostset always tracks the exact fraction
     that it is sharing.  It may not actually be necessary for the ghostset to track these things
     explicitly, since a read borrow is the same as a regular borrow.

     Key point: you don't really need to prove you can go from a borrow back to the original
     resource under normal circumstances.  For atomic borrows you just need to show that the
     thing inside the atomic borrow holds initially (which can just be the original borrow you
     got plus some ownership of ghost state, if you want).  To *update* an atomic borrow, you
     just have to show you can go back to the original resource *or* the token is dead.
     To update an original borrow (and not change the mask) you need to show that the token is
     alive initially, and that the resource to which you want to update it can move back to P
     with the empty mask and no access to the token you povided.  bor_acc_atomic and friends do
     other stuff.
     You just have to show you can do it when the lifetime
     is dead and when  

    (when the lifetime is dead it can
     be removed from the track set).
  *)
  Program Definition ghostcell' (α : lft) (ty : type) :=
    tc_opaque
    {| ty_size := ty.(ty_size);
       ty_own tid vl :=
         ty.(ty_own) tid vl;
       ty_shr κ tid l :=
         (∃ β, κ ⊑ β ∗ &at{β, ghostcellN}(ghostcell'_inv tid l β α ty))%I |}.
  Next Obligation.
    iIntros (????) "H". by rewrite ty_size_eq.
  Qed.
  Next Obligation.
    iIntros (α ty E κ l tid q ?) "#LFT Hvl [Htok Htok']".
    iAssert ((q / 2).[κ] ∗ ▷ ghostcell'_inv tid l κ α ty)%I with "[> -Htok]"
      as "[$ HQ]"; last first.
    { iFrame "Htok".
      iExists κ.
      iSplitR. by iApply lft_incl_refl.
      iMod (bor_create _ κ with "LFT HQ") as "[HQ HQ']"; first done.
      iApply bor_share; first solve_ndisj.
      iFrame "∗". }
    iFrame. iMod (own_alloc (● None)) as (γ) "Hst". done. iExists None. by iFrame.
  Qed.
  Next Obligation.
    iIntros (??????) "#Hκ H". iDestruct "H" as (β) "H".
    iExists β; iDestruct "H" as "[? $]".
    by iApply lft_incl_trans.
  Qed.

  Global Instance ghostcell'_wf α `{!TyWf ty} : TyWf (ghostcell' α ty) :=
    { ty_lfts := ty.(ty_lfts); ty_wf_E := ty.(ty_wf_E) }.

  Global Instance ghostcell'_type_ne α : TypeNonExpansive (ghostcell' α).
  Proof.
    constructor;
      solve_proper_core ltac:(
        fun _ => exact: type_dist2_S || (eapply ghostcell'_inv_type_ne; try reflexivity) ||
                        (eapply ghostcell'_inv_proj_type_ne; try reflexivity) ||
                                              f_type_equiv || f_contractive || f_equiv).
  Qed.

  Global Instance ghostcell'_ne α : NonExpansive (ghostcell' α).
  Proof.
    constructor; solve_proper_core ltac:(
                   fun _ => (eapply ty_size_ne; try reflexivity) || f_equiv).
  Qed.

  Global Instance ghostcell'_mono E L : Proper (lft_eq' E L ==> eqtype E L ==> subtype E L)
                                               (ghostcell').
  Proof.
    (* TODO : this proof is essentially [solve_proper], but within the logic.
              It would easily gain from some automation. *)
    iIntros (κ κ' [EQ1 EQ1'] ty1 ty2 EQ2 qL) "HL". generalize EQ2. rewrite eqtype_unfold=>EQ'2.
    iDestruct (EQ1 with "HL") as "#EQ1".
    iDestruct (EQ1' with "HL") as "#EQ1'".
    iDestruct (EQ'2 with "HL") as "#EQ'".
    iDestruct (ghostcell'_inv_proper _ _ κ κ' with "HL") as "#Hty1ty2"; [done|done|].
    iDestruct (ghostcell'_inv_proper _ _ κ' κ with "HL") as "#Hty2ty1"; [done|by symmetry|].
    iIntros "!# #HE". iDestruct ("EQ'" with "HE") as "(% & #Hown & #Hshr)".
    iSplit; [|iSplit; iIntros "!# * H"]; simpl.
    - iPureIntro; congruence.
    - by iApply "Hown".
    - iDestruct "H" as (a) "H".
      iExists a; iDestruct "H" as "[$ H]".
      iApply at_bor_iff; last done.
      iNext; iAlways; iSplit; iIntros "H"; by [iApply "Hty1ty2"|iApply "Hty2ty1"].
  Qed.

  Lemma ghostcell'_mono' E L κ1 κ2 ty1 ty2 :
    lft_eq' E L κ1 κ2 → eqtype E L ty1 ty2 → subtype E L (ghostcell' κ1 ty1) (ghostcell' κ2 ty2).
  Proof. intros. by eapply ghostcell'_mono. Qed.

  Global Instance ghostcell'_proper E L : Proper (lft_eq' E L ==> eqtype E L ==> eqtype E L)
                                                 (ghostcell').
  Proof. by split; apply ghostcell'_mono. Qed.
  Lemma ghostcell'_proper' E L κ1 κ2 ty1 ty2 :
    lft_eq' E L κ1 κ2 → eqtype E L ty1 ty2 → eqtype E L (ghostcell' κ1 ty1) (ghostcell' κ2 ty2).
  Proof. intros. by apply ghostcell'_proper. Qed.

  Hint Resolve ghostcell'_mono' ghostcell'_proper' : lrust_typing.

  Global Instance ghostcell'_send α ty :
    Send ty → Send (ghostcell' α ty).
  Proof. by unfold ghostcell', Send. Qed.

  Global Instance ghostcell'_sync α ty :
    Send ty → Sync ty → Sync (ghostcell' α ty).
  Proof.
    intros Hsend Hsync ????.
    solve_proper_prepare.
    do 3 f_equiv.
    unfold ghostcell'_inv.
    rewrite at_bor_proper; first done.
    do 7 f_equiv; last first.
    { by (iSplit; iIntros; by iApply Hsend). }
    do 6 f_equiv; last first.
    { by (iSplit; iIntros; by iApply Hsync). }
    do 6 f_equiv; last first.
    { by (iSplit; iIntros; by iApply Hsend). }
    do 9 f_equiv.
    iSplit; iIntros; by iApply Hsend.
  Qed.

  Definition ghostset'_new (call_once : val) (R_F : type) : val :=
    funrec: <> [(*"n";*)"f"] :=
      let: "call_once" := call_once in
      let: "n" := new (#0::nil) in
      letcall: "r" := "call_once" ["f";"n"]%E in
      letalloc: "r'" <-{ R_F.(ty_size)} !"r" in
      delete [ #R_F.(ty_size); "r"];;
      return: ["r'"].

  Lemma ghostset'_new_type F R_F call_once `{!TyWf F, !TyWf R_F} :
    typed_val call_once (fn(∀ α, ∅; F, ghostset' α) → R_F) →
    typed_val (ghostset'_new call_once R_F) (fn(∅; F) → R_F).
  Proof.
    iIntros (Hf E L). iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros (_ ϝ ϝl qϝl ret args). inv_vec args=>env. simpl_subst.
    iApply type_let; [apply Hf|solve_typing|]. iIntros (f); simpl_subst.
    iApply type_new_subtype; [solve_typing..|].
    iIntros (n).
    simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hc (Hn & Hf & Henv & _)".
    iMod (lctx_lft_alive_tok (ϝ ⊓ lft_intersect_list ϝl) with "HE HL")
      as (qϝf) "(Hϝf & HL & Hclosef)"; [solve_typing..|].
    iMod (own_alloc (● (None : ghostcell'_stR))) as (γ) "Hown"; first done.
    iMod (lft_create with "LFT") as (α) "[Htok Hα]"; first done.
    iMod (inv_alloc (ghostcellN .@ γ) with "Htok") as "Hinv".
    iAssert (ghostset'_idx γ α)%I with "[Hα Hinv]" as "#Hidx".
    { iExists α.
      iFrame "Hα Hinv".
      by iSplit; iApply lft_incl_refl. }
    wp_let.
    rewrite !tctx_hasty_val.
    iApply (type_call_iris _ [ϝ ⊓ lft_intersect_list ϝl] α [_;_]  _ _ _ _
              with "LFT HE Hna [Hϝf] Hf [Hn Henv Hown]"); try solve_typing.
    + by rewrite /= (right_id static).
    + rewrite /= (right_id emp%I) !tctx_hasty_val ownptr_uninit_own.
      iFrame "Henv".
      rewrite ownptr_own.
      iDestruct "Hn" as (l vl) "(% & Hl & Hfree)".
      iExists l, vl.
      iSplit; first done.
      simpl_subst.
      iFrame.
      iSplit; first by refine (match vl with Vector.nil => _ end).
      iExists γ.
      by iFrame "Hidx Hown".
    + iIntros (r) "Hna Hf Hown".
      simpl_subst.
      rewrite (right_id static).
      iMod ("Hclosef" with "Hf HL") as "HL".
      wp_let.
      iApply (type_type _ _ _ [ r ◁ box R_F ] with "[] LFT HE Hna HL Hc"); try solve_typing;
        last by rewrite !tctx_interp_singleton tctx_hasty_val.
      iApply type_letalloc_n; [solve_typing..|].
      iIntros (r').
      simpl_subst.
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.
  Qed.

  Definition ghostcell'_new : val :=
    funrec: <> ["n"] :=
      return: ["n"].

  Lemma ghostcell'_new_type `{!TyWf ty} :
    typed_val ghostcell'_new (fn(∀ '(α), ∅; ty) → (ghostcell' α ty))%T.
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros (α ϝ ϝl qϝl ret args). inv_vec args=>n. simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk Hn".
    rewrite tctx_interp_singleton tctx_hasty_val.
    iAssert (ty_own (box (ghostcell' α ty)) tid [n])%I with "[Hn]" as "Hn".
    { rewrite !ownptr_own.
      iDestruct "Hn" as (l vl) "(% & Hl & Hown & Hfree)".
      by iExists l, vl; simpl; iFrame "Hl Hown Hfree". }
    rewrite -tctx_hasty_val -tctx_interp_singleton.
    iApply (type_type with "[] LFT HE Hna HL Hk Hn").
    iApply type_jump; solve_typing.
  Qed.

  Definition ghostcell'_get : val :=
    funrec: <> ["s";"c"] :=
      Endlft ;;
      Skip ;;
      return: ["c"].

  Lemma ghostcell'_share E qβ β κ' tid lc γ κ α ty :
    ↑lftN ⊆ E →
    (lft_ctx -∗
    β ⊑ κ -∗
    β ⊑ κ' -∗
    (qβ).[β] -∗
    ghostset'_idx γ α -∗
    (∃ q' q'' : Qp,
      ⌜(q' + q'')%Qp = 1%Qp⌝ ∗
      own γ (◯ (ghostcell'_st_to_R (Some (Some (κ', q'))))) ∗
      ([†κ'] ={↑lftN}=∗ own γ (◯ (ghostcell'_st_to_R (Some (Some (κ', q''))))))) -∗
    &{κ} (lc ↦∗: ty_own ty tid) ={E}=∗
    (∃ q' q'' : Qp,
                     ⌜(q' + q'')%Qp = 1%Qp⌝
                     ∗ own γ (◯ (ghostcell'_st_to_R (Some (Some (κ', q')))))
                     ∗ ([†κ']
                        ={↑lftN}=∗
                        own γ (◯ (ghostcell'_st_to_R (Some (Some (κ', q''))))))) ∗
    ▷ ghostcell'_inv tid lc κ α ty ∗
    ty_shr ty β tid lc ∗
    (qβ).[β]
    )%I.
  Proof.
    iIntros (HE) "#LFT #Hκ #Hβκ' Hβ3 Hsing Hset Hst'".
    iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first solve_ndisj.
    iDestruct "Hset" as (q' q'') "[% [Hown Hdead]]".
    rename H3 into Hq.
    rewrite /= -{1}(agree_idemp (to_agree κ')) -(Qp_div_2 q') -pair_op -Cinr_op.
    iDestruct "Hown" as "[Hown Hown']".
    iMod (bor_create _ κ' with "LFT Hown") as "[Hown Hdead']"; first done.
    iAssert ([†κ'] ={↑lftN}=∗
             own γ (◯ (ghostcell'_st_to_R (Some (Some (κ', q'' + (q' / 2)))%Qp))))%I
      with "[Hdead Hdead']" as "Hdead".
    { iIntros "#Hκ'".
      rewrite /= -frac_op' -{3}(agree_idemp (to_agree κ')) -pair_op
              -Cinr_op Some_op auth_frag_op own_op.
      iMod ("Hdead" with "Hκ'") as "$".
      by iMod ("Hdead'" with "Hκ'") as "> $". }
    iDestruct "Hβ3" as "[Hβ3_1 Hβ3_2]".
    iMod (lft_incl_acc with "Hκ Hβ3_1") as (q''2) "[Hq'' Hcloseq'']"; first solve_ndisj.
    iMod (lft_incl_acc with "Hβκ' Hβ3_2") as (q''2_2) "[Hq''_2 Hcloseq''_2]";
      first solve_ndisj.
    iMod (rebor _ _ (κ ⊓ κ') (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']")
      as "[Hvl Hh]"; [done|iApply lft_intersect_incl_l|done|].
    iDestruct (lft_intersect_acc with "Hq'' Hq''_2") as (q''3) "[Hq'' Hcloseq''2]".
    iMod (ty_share with "LFT Hvl Hq''") as "[#Hshr Hq'']"; first solve_ndisj.
    iDestruct ("Hcloseq''2" with "Hq''") as "[Hq'' Hq''_2]".
    iMod ("Hcloseq''" with "Hq''") as "$".
    iMod ("Hcloseq''_2" with "Hq''_2") as "$".
    iDestruct (ty_shr_mono with "[] Hshr") as "$"; first by iApply lft_incl_glb.
    iMod "Hclose" as "_".
    iSplitL "Hown' Hdead".
    - iExists (q'/2)%Qp, (q'' + q' / 2)%Qp.
      iSplitR;
        first by rewrite Qp_plus_assoc (Qp_plus_comm _ q'') -Qp_plus_assoc
                         Qp_div_2 Qp_plus_comm Hq.
      by iFrame.
    - iExists (Some false), γ; iFrame "Hsing".
      iExists κ', (q' / 2)%Qp; by iFrame.
  Qed.

  Lemma ghostcell'_get_type `{!TyWf ty} :
    typed_val ghostcell'_get
              (fn(∀ '(α, β), ∅; &shr{β} (ghostset' α), &shr{β} (ghostcell' α ty)) → &shr{β} ty)%T.
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros ([α β] ϝ ϝl qϝl ret args). inv_vec args=>s c. simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL HC (Hs & Hc & _)".
    rewrite !tctx_hasty_val.
    iMod (lctx_lft_alive_tok β with "HE HL")
      as (qβ) "([Hβ1 [Hβ2 Hβ3]] & HL & Hclose)"; [solve_typing..|].
    iAssert (▷ |={⊤,⊤∖↑ghostsetN∖↑ghostcellN}▷=>
             ▷ (ty_own (box (&shr{β} ty)) tid [c] ∗ (qβ).[β]))%I
      with "[Hβ1 Hβ2 Hβ3 Hs Hc]"as "Hc".
    { iClear "HE".
      rewrite (ownptr_own (_ (_ (ghostcell' _ _))))
              (ownptr_own (_ (&shr{β} ty)))%T.
      rewrite ownptr_own.
      iDestruct "Hs" as (l' vl') "(_ & _ & Hats & _)".
      iDestruct "Hc" as (l vl) "(% & Hl & Hatc & Hfree)".
      subst.
      inv_vec vl'=>ls'.
      iAssert _ with "Hats" as "#Hats'".
      iDestruct (shr_is_ptr with "Hats'") as (ls) "> %".
      inversion H3; subst; iClear (H3) "Hats'".
      inv_vec vl=>lc'.
      iAssert _ with "Hatc" as "#Hatc'".
      iDestruct (shr_is_ptr with "Hatc'") as (lc) "> %".
      inversion H3; simpl_subst; iClear (H3) "Hatc'".
      iDestruct "Hats" as (γ) "[Hsing Hats]".
      iDestruct "Hats" as (κ') "[#Hβκ' Hats]".
      iDestruct (at_bor_shorten with "Hβκ' Hats") as "Hats'".
      iDestruct "Hatc" as (κ) "[#Hκ Hatc]".
      iDestruct (at_bor_shorten with "Hκ Hatc") as "Hatc'".
      iIntros "!>".
      iMod (at_bor_acc_tok with "LFT Hats' Hβ2") as "[Hset Hcloses]"; [solve_ndisj..|].
      iMod (at_bor_acc_tok with "LFT Hatc' Hβ1") as "[Hcell Hclosec]"; [solve_ndisj..|].
      iDestruct "Hcell" as (st') "Hst'".
      destruct st' as [rw|].
      { iDestruct "Hst'" as (γ') "(Hsing' & Hst')".
        destruct (decide (γ = γ')) as [Hγ|Hγ]; last first.
        { iDestruct "Hsing'" as "#Hsing'".
          iMod ("Hclosec" with "[Hst' Hsing']") as "$".
          { iExists (Some rw). 
            iExists γ'.
            by iFrame. }
          iMod ("Hcloses" with "Hset") as "$".
          iFrame "Hβ3".
          iApply (step_fupd_mask_mono ⊤ ⊤ _ ⊤); [done..|]. 
          iExists l, (Vector.cons #lc Vector.nil).
          iIntros "!> !>".
          iPoseProof (ghostset'_idx_neq ⊤ α γ γ' with "Hsing Hsing'") as "#Hγ"; try done.
          rewrite step_fupd_plain.
          iMod "Hγ".
          iApply fupd_except_0.
          iIntros "!> !> !>".
          iSplit; first done.
          iFrame "Hl Hfree".
          iDestruct "Hγ" as "> []". }
        subst γ'.
        iClear "Hsing'".
        iIntros "!> !>".
        iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first solve_ndisj.
        iMod "Hset" as "[Hauth Hset]".
        destruct rw as[|].
        { iDestruct "Hst'" as (κ'0) "(Hbor & Hdead)".
          iMod (bor_acc_atomic with "LFT Hbor") as "[[> Hst' Hcloseb]|[H† Hcloseb]]"; first done.
          - iDestruct (own_valid_2 with "Hauth Hst'") as "%".
            rename H3 into Hvalid.
            exfalso.
            apply auth_valid_discrete_2 in Hvalid.
            destruct Hvalid as [Hvalid _].
            apply Some_included_exclusive in Hvalid; [inversion Hvalid|apply _|done].
          - iMod "Hcloseb" as "_".
            iMod ("Hdead" with "H†") as "Hst'".
            iMod "Hclose" as "_".
            iMod (ghostcell'_share with "LFT Hκ Hβκ' Hβ3 Hsing Hset Hst'")
              as "(Hset & Hinv' & Hshr & Hβ3)"; first solve_ndisj.
            iMod ("Hclosec" with "Hinv'") as "$".
            iMod ("Hcloses" with "[$Hauth $Hset //]") as "$".
            iFrame "Hβ3".
            iModIntro.
            iExists l, (Vector.cons #lc Vector.nil).
            by iFrame "Hshr Hl Hfree". }
        iDestruct "Hst'" as (κ'0 q'st) "(Hκ'0bor & Hνκ & #Hshrκ)".
        iMod (bor_acc_atomic with "LFT Hκ'0bor")
          as "[[>Hownκ'0 Hcloseκ'0]|[Hκ'0† > _]]"; first done; last first.
        { rewrite -lft_dead_or.
          iMod ("Hνκ" with "[$Hκ'0†]") as "Hst'".
          iClear "Hshrκ".
          iMod "Hclose" as "_".
          iMod (ghostcell'_share with "LFT Hκ Hβκ' Hβ3 Hsing Hset Hst'")
            as "(Hset & Hinv' & Hshr & Hβ3)"; first solve_ndisj.
          iMod ("Hclosec" with "Hinv'") as "$".
          iFrame "Hβ3".
          iMod ("Hcloses" with "[$Hauth $Hset //]") as "$".
          iModIntro.
          iExists l, (Vector.cons #lc Vector.nil).
          by iFrame "Hshr Hl Hfree". }
        iDestruct (own_valid_2 with "Hauth Hownκ'0") as "%".
        rename H3 into Hvalidκ'0.
        assert (Hκ'κ'0 : κ' = κ'0).
        { apply auth_valid_discrete_2 in Hvalidκ'0.
          destruct Hvalidκ'0 as [Hvalidκ'0 _].
          apply Some_included in Hvalidκ'0.
          destruct Hvalidκ'0 as [Hvalidκ'0|Hvalidκ'0].
          { apply Cinr_inj, pair_equiv_inj in Hvalidκ'0.
            destruct Hvalidκ'0 as [Hvalidκ'0 _].
            by apply to_agree_inj in Hvalidκ'0. }
          apply csum_included in Hvalidκ'0.
          destruct Hvalidκ'0 as [|[|[b [b' [Hb[Hb' Hvalidκ'0]]]]]]; [done|set_solver|].
          inversion Hb; subst b; clear Hb.
          inversion Hb'; subst b'; clear Hb'.
          apply prod_included in Hvalidκ'0.
          destruct Hvalidκ'0 as [Hvalidκ'0 Hvalidq'st].
          apply to_agree_included in Hvalidκ'0.
          by inversion Hvalidκ'0; subst κ'0; clear Hvalidκ'0. }
        subst κ'0.
        iMod ("Hcloseκ'0" with "Hownκ'0") as "Hκ'0bor".
        iDestruct (ty_shr_mono with "[] Hshrκ") as "Hshrβ"; first by iApply lft_incl_glb.
        iMod "Hclose" as "_".
        iMod ("Hclosec" with "[Hνκ Hκ'0bor Hsing]") as "$".
        { iNext.
          iExists (Some false).
          iExists γ.
          iFrame "Hsing".
          iExists κ', q'st.
          by iFrame "Hνκ Hκ'0bor Hshrκ". }
        iMod ("Hcloses" with "[$Hauth $Hset //]") as "$".
        iFrame "Hβ3".
        iExists l, (Vector.cons #lc Vector.nil).
        by iFrame "Hshrβ Hl Hfree". }
      iIntros "!> !>".
      iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first solve_ndisj.
      iMod "Hset" as "[Hauth Hset]".
      iMod "Hclose" as "_".
      iMod (ghostcell'_share with "LFT Hκ Hβκ' Hβ3 Hsing Hset Hst'")
        as "(Hset & Hinv' & Hshr & Hβ3)"; first solve_ndisj.
      iMod ("Hclosec" with "Hinv'") as "$".
      iMod ("Hcloses" with "[$Hauth $Hset //]") as "$".
      iFrame "Hβ3".
      iModIntro.
      iExists l, (Vector.cons #lc Vector.nil).
      by iFrame "Hshr Hl Hfree". }
    wp_let.
    iApply lifting.wp_pure_step_fupd; first done.
    iMod "Hc".
    iIntros "!> !>".
    iMod "Hc".
    iDestruct "Hc" as "[Hshr > Hβ]".
    iMod ("Hclose" with "Hβ HL") as "HL".
    iIntros "!>".
    do 2 wp_let.
    iApply (type_type _ _ _ [c ◁  box (&shr{β} ty)]
              with "[] LFT HE Hna HL HC [Hshr]"); last first.
    { by rewrite tctx_interp_singleton tctx_hasty_val. }
    iApply type_jump; solve_typing.
  Qed.

  (* Don't reevaluate *)
   Definition ghostcell'_get_mut : val :=
    funrec: <> ["s";"c"] :=
      Endlft ;;
      Skip ;;
      return: ["c"].

  Lemma ghostcell'_get_mut_type `{!TyWf ty} :
    typed_val ghostcell'_get
              (fn(∀ '(α, β), ∅; &uniq{β} (ghostset' α), &shr{β} (ghostcell' α ty)) →
               &uniq{β} ty)%T.
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros ([α β] ϝ ϝl qϝl ret args). inv_vec args=>s c. simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL HC (Hs & Hc & _)".
    rewrite !tctx_hasty_val.
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "([Hβ1 [Hβ2 Hβ3]] & HL & Hclose)";
      [solve_typing..|].
    iAssert (▷ |={⊤,⊤∖↑ghostcellN}▷=> ▷ (ty_own (box (&uniq{β} ty)) tid [c] ∗ (qβ).[β]))%I
      with "[Hβ1 Hβ2 Hβ3 Hs Hc]"as "Hc".
    { iClear "HE".
      rewrite (ownptr_own (_ (_ (ghostcell' _ _))))
              (ownptr_own (_ (&uniq{β} ty)))%T.
      rewrite ownptr_own.
      iDestruct "Hs" as (l' vl') "(_ & _ & Hats & _)".
      iDestruct "Hc" as (l vl) "(% & Hl & Hatc & Hfree)".
      subst.
      inv_vec vl'=>ls'.
      destruct ls' as [[|ls|]|]; try by iDestruct "Hats" as "> []".
      inv_vec vl=>lc'.
      iAssert _ with "Hatc" as "#Hatc'".
      iDestruct (shr_is_ptr with "Hatc'") as (lc) "> %".
      inversion H3; simpl_subst; iClear (H3) "Hatc'".
      iDestruct "Hatc" as (κ) "[#Hκ Hatc]".
      iDestruct (at_bor_shorten with "Hκ Hatc") as "Hatc'".
      iIntros "!>".
      iMod (bor_acc_strong with "LFT Hats Hβ2") as (κ'1) "[Hκ'κ'1 [Hats Hcloses]]"; first done.
      iDestruct "Hats" as (vl) "(> Hls & > % & Hats)".
      subst vl.
      iDestruct "Hats" as (γ) "[#Hsing Hauth]".
      iMod (at_bor_acc_tok with "LFT Hatc' Hβ1") as "[Hcell Hclosec]"; [solve_ndisj..|].
      iDestruct "Hcell" as (st') "Hst'".
      iAssert ((|={⊤ ∖ ↑ghostcellN}▷=>
                (own γ ((● (ghostcell'_st_to_R (Some None))) ⋅
                        (◯ (ghostcell'_st_to_R (Some None)))) ∗
                 (&{κ} (lc ↦∗: ty_own ty tid)))) ∨
               (_ ∗ ▷ ghostcell'_inv tid lc κ α ty ∗ |={⊤}▷=> ▷ ▷ False))%I
        with "[Hst' Hauth]" as "Hown".
      { destruct st' as [rw|].
        { iDestruct "Hst'" as (γ') "(Hsing' & Hst')".
          destruct (decide (γ = γ')) as [Hγ|Hγ]; last first.
          { iDestruct "Hsing'" as "#Hsing'".
            iRight.
            iSplitL "Hauth"; first by iExact "Hauth".
            iSplitL "Hst'".
            { iExists (Some rw), γ'.
              by iFrame. }
            iIntros "!> !>".
            iPoseProof (ghostset'_idx_neq ⊤ α γ γ' with "Hsing Hsing'") as "#Hγ"; try done.
            rewrite step_fupd_plain.
            iMod "Hγ".
            iApply fupd_except_0.
            iIntros "!> !> !>".
            by iDestruct "Hγ" as "> []". }
          subst γ'.
          iClear "Hsing'".
          iLeft.
          iIntros "!> !>".
          iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first solve_ndisj.
          iMod "Hauth".
          destruct rw as [|].
          { iDestruct "Hst'" as (κ'0) "(Hbor & Hdead)".
            iMod (bor_acc_atomic with "LFT Hbor") as "[[> Hst' Hcloseb]|[H† Hcloseb]]";
              first done.
            { iDestruct (own_valid_2 with "Hauth Hst'") as "%".
              rename H3 into Hvalid.
              exfalso.
              apply auth_valid_discrete_2 in Hvalid.
              destruct Hvalid as [Hvalid _].
              destruct Hvalid as [[|] Hvalid]; inversion Hvalid. }
            iMod "Hcloseb" as "_".
            iMod ("Hdead" with "H†") as "Hst'".
            iMod (own_update with "Hauth") as "$".
            { by apply auth_update_alloc, alloc_option_local_update. }
            by iFrame. }
          iDestruct "Hst'" as (κ' qst) "(Hst' & Hνκ & #Hshrκ)".
          iDestruct "Hst'" as "Hκ'0bor".
          iClear "Hshrκ".
          iMod (bor_acc_atomic with "LFT Hκ'0bor") as "[[> H Hcloseb]|[H Hcloseb]]"; first done.
          { iDestruct (own_valid_2 with "Hauth H") as "%".
            rename H3 into Hvalid.
            apply auth_valid_discrete_2 in Hvalid.
            destruct Hvalid as [Hvalid _].
            destruct Hvalid as [[|] Hvalid]; inversion Hvalid. }
          iMod "Hcloseb" as "_".
          rewrite -lft_dead_or.
          iMod ("Hνκ" with "[$H]") as "$".
          iMod "Hclose".
          iApply (own_update with "Hauth").
          by apply auth_update_alloc, alloc_option_local_update. }
        iLeft.
        iIntros "!> !>".
        iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first solve_ndisj.
        iMod "Hauth".
        iMod "Hclose" as "_".
        iFrame "Hst'".
        iApply (own_update with "Hauth").
        by apply auth_update_alloc, alloc_option_local_update. }
      iDestruct "Hown" as "[Hown|(Hset & Hst' & Hown)]"; last first.
      { iMod ("Hclosec" with "Hst'") as "$".
        iMod ("Hcloses" with "[Hls] Hset") as "[Hats $]".
        { iIntros "!> H _ !>".
          iExists _.
          iFrame "Hls".
          iSplit; first done.
          iExists γ.
          by iFrame "H". }
        iFrame "Hβ3".
        iApply (step_fupd_mask_mono ⊤ ⊤ _ ⊤); try done. 
        iExists l, (Vector.cons #lc Vector.nil).
        iMod "Hown".
        iAssert (⌜#l = #l⌝)%I as "$"; first done.
        iFrame "Hl Hfree".
        iModIntro.
        iIntros "!>".
        iMod "Hown".
        iIntros "!> !>".
        iMod "Hown" as "[]". }
      iMod "Hown".
      iIntros "!> !>".
      iMod "Hown" as "[[Hauth Hset] Hown]".
      iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first  solve_ndisj.
      iMod (bor_create (↑lftN) (β) with "LFT Hset") as "[Hset Hcloseb]"; first solve_ndisj.
      iMod (rebor with "LFT Hκ Hown") as "[Hbor Hcloseβ]"; first solve_ndisj.
      iMod "Hclose" as "_".
      iDestruct "Hκ'κ'1" as "#Hκ'κ'1".
      iMod ("Hclosec" with "[Hset Hcloseβ]") as "$".
      { iExists (Some true), γ.
        iFrame "Hsing". iExists β; by iFrame. }
      iMod ("Hcloses" $! (|={↑lftN}=> True)%I with "[Hls Hcloseb Hauth] []") as "[Hats $]".
      { iIntros "!> H Hdead !>".
        iExists _; iFrame "Hls".
        iSplit; first done.
        iExists γ; iFrame "Hsing".
        iModIntro.
        iMod (lft_incl_dead with "Hκ'κ'1 Hdead") as "Hβ"; first done.
        iMod ("Hcloseb" with "Hβ") as "> Hown".
        iApply (own_update_2 with "Hauth Hown").
        apply auth_update_dealloc, delete_option_local_update.
        apply _. }
      { done. }
      iFrame "Hβ3".
      iExists l, (Vector.cons #lc Vector.nil).
      iAssert (⌜#l = #l⌝)%I as "$"; first done.
      by iFrame "Hl Hfree Hbor". }
    wp_let.
    iApply lifting.wp_pure_step_fupd; first done.
    iMod "Hc".
    iIntros "!> !>".
    iMod "Hc".
    iDestruct "Hc" as "[Hshr > Hβ]".
    iMod ("Hclose" with "Hβ HL") as "HL".
    iIntros "!>".
    do 2 wp_let.
    iApply (type_type _ _ _ [c ◁  box (&uniq{β} ty)]
              with "[] LFT HE Hna HL HC [Hshr]"); last first.
    { by rewrite tctx_interp_singleton tctx_hasty_val. }
    iApply type_jump; solve_typing.
  Qed.

  Definition ghostcell'_as_mut : val :=
    funrec: <> ["c"] :=
      return: ["c"].

  Lemma ghostcell'_as_mut_type `{!TyWf ty} :
    typed_val ghostcell'_as_mut (fn(∀ '(α, β), ∅; &uniq{β} (ghostcell' α ty)) → &uniq{β} ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros ([α β] ϝ ϝl qϝl ret args). inv_vec args=>c. simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk Hc".
    rewrite tctx_interp_singleton tctx_hasty_val.
    iAssert (ty_own (box (&uniq{β} ty)) tid [c])%I with "[Hc]" as "Hc".
    { rewrite !ownptr_own.
      iDestruct "Hc" as (l vl) "(% & Hl & Hown & Hfree)".
      iExists l, vl; rewrite /ty_own /=. by iFrame "Hl Hown Hfree". }
    rewrite -tctx_hasty_val -tctx_interp_singleton.
    iApply (type_type with "[] LFT HE Hna HL Hk Hc").
    iApply type_jump; solve_typing.
  Qed.

(*End ghostcell'.*)

Lemma type_equivalize_lft_test' `{typeG Σ} (E : elctx) L C T1 T2 T T' κ1 κ2 e qκs:
  (κ1 ⊑₀ κ2 → (∀ tid, lft_incl κ2 κ1 -∗ tctx_interp tid T1 -∗ tctx_interp tid T2)%I) →
   tctx_extract_ctx ((κ1 ⊑ₑ κ2) :: E) L T1 T T' →
   typed_body ((κ1 ⊑ₑ κ2)::E) L C (T2 ++ T') e -∗
   typed_body E (((κ1, (qκs, static)) ⊑ₗ [κ2]) :: L) C T e.
Proof.
  iIntros (HP He) "Hbody".
  iIntros (tid) "#LFT HE1 Htl [Hκ HL] HC HT".
  rewrite {1}/llctx_elt_interp /=.
  rewrite right_id Qp_mult_1_l.
  iDestruct "Hκ" as (κ) "(% & Hκ & _)".
  rewrite -assoc right_id in H4; subst κ1.
  iAssert (elctx_interp ((κ2 ⊓ κ ⊑ₑ κ2) :: E))%I with "[HE1]" as "#HE".
  { 
    rewrite /elctx_interp /elctx_elt_interp big_sepL_cons.
    iSplit; last done.
    iPureIntro.
    by apply lft_intersect_incl_syntactic_l. }
  iClear "HE1".
  iMod (He with "LFT HE HL HT") as "[HL HT]".
  rewrite tctx_interp_app.
  iDestruct "HT" as "[HT1 HT2]".
  iMod (lft_eternalize with "Hκ") as "#Hκ".
  iPoseProof (HP (lft_intersect_incl_syntactic_l _ _) with "[Hκ] HT1") as "HT1".
  { iApply lft_incl_glb; first by iApply lft_incl_refl.
    iApply lft_incl_trans; last done.
    by iApply lft_incl_static. }
  iApply ("Hbody" with "LFT HE Htl HL HC [HT1 HT2]").
  iFrame.
Qed.

Lemma own_tctx_incl `{typeG Σ} κ1 κ2 ty1 ty2 :
  (lft_incl κ2 κ1 -∗ type_incl ty1 ty2) →
  lft_incl κ2 κ1 -∗ type_incl (&shr{κ1} ty1) (&shr{κ2} ty2).
Proof.
  clear.
  iIntros (Ht) "#Hincl".
  iApply shr_type_incl; first done.
  by iApply Ht.
Qed.

Lemma shr_tctx_incl `{typeG Σ} κ1 κ2 ty1 ty2 :
  (lft_incl κ2 κ1 -∗ type_incl ty1 ty2) →
  (lft_incl κ2 κ1 -∗ type_incl (&shr{κ1} ty1) (&shr{κ2} ty2)).
Proof.
  clear.
  iIntros (Ht) "#Hincl".
  iApply shr_type_incl; first done.
  by iApply Ht.
Qed.

Lemma uniq_tctx_incl `{typeG Σ} κ1 κ2 ty1 ty2 :
  (type_equiv ty1 ty2) →
  (lft_incl κ2 κ1 -∗ type_incl (&uniq{κ1} ty1) (&uniq{κ2} ty2)).
Proof.
  clear.
  iIntros ([Heq Ho Hs]) "#Hincl".
  iSplit; first done; clear Heq.
  iSplit; iAlways.
  - iIntros (? [|[[]|][]]) "H"; try done.
    iApply (bor_shorten with "Hincl"). iApply bor_iff; last done.
    iNext. iAlways. iSplit; iIntros "H"; iDestruct "H" as (vl) "[??]";
    iExists vl; iFrame; by iApply Ho.
  - iIntros (κ ??) "H".
    iAssert (κ2 ⊓ κ ⊑ κ1 ⊓ κ)%I as "#Hincl'".
      { iApply lft_intersect_mono; first done. iApply lft_incl_refl. }
      iDestruct "H" as (l') "[Hbor #Hupd]". iExists l'. iIntros "{$Hbor}!# %%% Htok".
      iMod (lft_incl_acc with "Hincl' Htok") as (q') "[Htok Hclose]"; first solve_ndisj.
      iMod ("Hupd" with "[%] Htok") as "Hupd'"; try done. iModIntro. iNext.
      iMod "Hupd'" as "[H Htok]". iMod ("Hclose" with "Htok") as "$".
      iApply ty_shr_mono; last by iApply Hs.
      iApply lft_intersect_mono; by [iApply lft_incl_refl|].
  Qed.

Lemma type_equivalize_lft_incl' `{typeG Σ} p ty1 ty2 κ1 κ2 :
    (lft_incl κ2 κ1 -∗ type_incl ty1 ty2) →
    (∀ tid, lft_incl κ2 κ1 -∗ tctx_interp tid [p ◁ ty1] -∗ tctx_interp tid [p ◁ ty2])%I : Prop.
Proof.
  clear.
  iIntros (Ht tid) "#Hincl".
  iIntros "Hty1".
  rewrite !tctx_interp_singleton.
  rewrite /tctx_elt_interp /=.
  iDestruct "Hty1" as (v) "[? Hty1]".
  iExists v; iFrame.
  iPoseProof (Ht with "Hincl") as "(_ & #Ht & _)".
  by iApply "Ht".
Qed.

  Lemma type_newlft' `{typeG Σ} {E L C T} κs e :
    Closed [] e →
    (∀ κ, typed_body E (((κ, (1%Qp, static)) ⊑ₗ κs) :: L) C T e) -∗
    typed_body E L C T (Newlft ;; e).
  Proof.
    clear.
    iIntros (Hc) "He". iIntros (tid) "#LFT #HE Htl HL HC HT".
    iMod (lft_create with "LFT") as (Λ) "[Htk #Hinh]"; first done.
    set (κ' := lft_intersect_list κs). wp_seq.
    iApply ("He" $! ((κ' ⊓ Λ)(*,(1%Qp,static)*)) with "LFT HE Htl [HL Htk] HC HT").
    rewrite /llctx_interp /=. iFrame "HL".
    iExists Λ. iSplit; first by rewrite /= right_id. iFrame.
    rewrite /= -lft_tok_static.
    by iSplitL.
  Qed.

Hint Resolve uniq_tctx_incl shr_tctx_incl type_equivalize_lft_incl'  : lrust_typing.

From lrust.typing Require Import typing lib.option.
From lrust.typing Require Import shr_bor.

Section non_lexical.
  Context `{typeG Σ} (HashMap K V : type)
          `{!TyWf hashmap, !TyWf K, !TyWf V, !Copy K}
          (defaultv get_mut insert: val).

  Hypothesis defaultv_type :
    typed_val defaultv (fn(∅) → V).

  Hypothesis get_mut_type :
    typed_val get_mut (fn(∀ '(α, β), ∅; &uniq{α} hashmap, &shr{β} K) →
                       option (&uniq{α} V)).

  Hypothesis insert_type :
    typed_val insert (fn(∀ α, ∅; &uniq{α} hashmap, K, V) → option V).
  Definition get_default : val :=
    funrec: <> ["map"; "key"] :=
      let: "get_mut" := get_mut in
      let: "map'" := !"map" in

      Newlft;;

      Newlft;;
      letalloc: "map0" <- "map'" in
      letalloc: "key0" <- "key" in
      letcall: "o" := "get_mut" ["map0"; "key0"]%E in
      Endlft;;
    withcont: "k":
      case: !"o" of
      [ (* None *)
        Endlft;;

        let: "insert" := insert in
        Newlft;;
        letalloc: "map0" <- "map'" in
        letalloc: "key0" <-{K.(ty_size)} !"key" in
        let: "defaultv" := defaultv in
        letcall: "default0" := "defaultv" [] in
        letcall: "old" := "insert" ["map0"; "key0"; "default0"]%E in
        Endlft;;
        delete [ #(option V).(ty_size); "old"];; (* We should drop here. *)

        Newlft;;
        letalloc: "map0" <- "map'" in
        letalloc: "key0" <- "key" in
        letcall: "r'" := "get_mut" ["map0"; "key0"]%E in
        Endlft;;
        let: "unwrap" := option_unwrap (&uniq{static}V) in
        letcall: "r" := "unwrap" ["r'"]%E in
        "k" ["r"];

        (* Some *)
        letalloc: "r" <-{1} !("o" +ₗ #1) in
        "k" ["r"]
      ]
    cont: "k" ["r"] :=
      delete [ #(option (&uniq{static}V)).(ty_size); "o"];;
      delete [ #1; "map"];; delete [ #K.(ty_size); "key"];; (* We should drop key here *)
      return: ["r"].

    Lemma get_default_type :
      typed_val get_default (fn(∀ m, ∅; &uniq{m} hashmap, K) → &uniq{m} V).
    Proof using Copy0 H3 K TyWf0 TyWf1 TyWf2 V defaultv defaultv_type get_mut get_mut_type hashmap insert_type.
      clear H H0 H1 H2.
      intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
        iIntros (m ϝ ϝl qϝl ret p). inv_vec p=>map key. simpl_subst.
      iApply type_let; [iApply get_mut_type|solve_typing|].
        iIntros (get_mut'). simpl_subst.
      iApply type_deref; [solve_typing..|]. iIntros (map'). simpl_subst.
      iApply (type_newlft' [m]). (*iIntros ([κ [? ?]]).*) iIntros (κ). (*iIntros (κ_); set (κ := (lft_intersect_list [m]) ⊓ κ_).*)
      iApply (type_newlft' [ϝ ⊓ lft_intersect_list ϝl]). iIntros (α). (*iIntros (*([α [? ?]])*)(α_); set (α := (lft_intersect_list [ϝ ⊓ lft_intersect_list ϝl] ⊓ α_)).*)
      iApply (type_letalloc_1 (&uniq{κ}_)); [solve_typing..|]. iIntros (map0). simpl_subst.
      iApply (type_letalloc_1 (&shr{α}K)); [solve_typing..|]. iIntros (key0). simpl_subst.
      iApply (type_letcall (κ, α)); [solve_typing..|]. iIntros (o). simpl_subst.
      iApply type_endlft.
      iApply (type_cont [_] [(ϝ ⊓ lft_intersect_list ϝl, (qϝl, lft_intersect_list ϝl)) ⊑ₗ []]
            (λ r, [o ◁ box (Π[uninit 1;uninit 1]); map ◁ box (uninit 1);
                   key ◁ box K; r!!!0 ◁ box (&uniq{m} V)])).
      { iIntros (k). simpl_subst.
        iApply type_case_own;
          [solve_typing| constructor; [|constructor; [|constructor]]; left].
        - iApply type_endlft.
          iApply type_let; [iApply insert_type|solve_typing|].
          iIntros (insert'). simpl_subst.
          iApply (type_newlft' [ϝ ⊓ lft_intersect_list ϝl]). (*iIntros ([β [? ?]]).*)
          iIntros (β).
          clear map0 key0.
          iApply (type_letalloc_1 (&uniq{β}_)); [solve_typing..|].
            iIntros (map0). simpl_subst.
          iApply (type_letalloc_n _(box K)); [solve_typing..|]. iIntros (key0). simpl_subst.
          iApply type_let; [iApply defaultv_type|solve_typing|].
            iIntros (defaultv'). simpl_subst.
          iApply (type_letcall ()); [solve_typing..|]. iIntros (default0). simpl_subst.
          iApply (type_letcall β); [solve_typing..|]. iIntros (old). simpl_subst.
          iApply type_endlft.
          iApply type_delete; [solve_typing..|].
          iApply (type_newlft' [ϝ ⊓ lft_intersect_list ϝl]).
          iIntros (γ).
          clear map0 key0.
          iApply (type_letalloc_1 (&uniq{m}_)); [solve_typing..|].
            iIntros (map0). simpl_subst.
          iApply (type_letalloc_1 (&shr{γ}K)); [solve_typing..|].
            iIntros (key0). simpl_subst.
          iApply (type_letcall (m, γ)); [solve_typing..|]. iIntros (r'). simpl_subst.
          iApply type_endlft.
          iApply type_let; [iApply (option_unwrap_type (&uniq{m}V))|solve_typing|].
            iIntros (unwrap'). simpl_subst.
          iApply (type_letcall ()); [solve_typing..|]. iIntros (r). simpl_subst.
          iApply type_jump; solve_typing.
        - iApply (type_equivalize_lft_test' _ _ _
                  [_ ◁ own_ptr _ (&uniq{κ}V)]%T [_ ◁ own_ptr _ (&uniq{m}V)]%T); [|solve_typing|].
          { setoid_rewrite <- type_equivalize_lft_incl'; first done.
            rewrite uniq_tctx_incl; last done.
            iIntros "Hty"; by iApply own_type_incl. }
          iApply (type_letalloc_n (&uniq{m}V) (own_ptr _ (&uniq{m}V))); [solve_typing..|].
          iIntros (r). simpl_subst.
          iApply type_jump; solve_typing. }
      iIntros "!# *". inv_vec args=>r. simpl_subst.
      iApply type_delete; [solve_typing..|].
      iApply type_delete; [solve_typing..|].
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.
    Qed.

End non_lexical.
            
End  ghostcell'.
