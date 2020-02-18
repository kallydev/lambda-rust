From stdpp Require Import gmap pmap sets.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth frac agree gmap coPset.
From iris.bi Require Import fractional.
From iris.base_logic.lib Require Import cancelable_invariants.
Set Default Proof Using "Type".

Lemma coPset_top_infinite : set_infinite (⊤ : coPset).
Proof.
  intros xs.
  pose proof (infinite_is_fresh xs).
  pose proof (coPset_top_subseteq {[fresh xs]}).
  naive_solver.
Qed.

Lemma coPset_infinite_spec X : set_infinite X ↔ ¬ coPset_finite (`X).
Proof.
  destruct X as [t Ht]. split.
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
         | CoPset c =>  (gset_to_coPset (dom _ p.1)) ## c ∧ set_infinite (⊤ ∖ c)
         | CoPsetBot => False
         end.

  Instance gsingleton_validN : ValidN gsingleton := λ n x, True.
  Instance gsingleton_pcore : PCore gsingleton := _ : (PCore gsingleton).
  Instance gsingleton_op : Op gsingleton := _ : (Op gsingleton).

  Ltac gsingleton_solve :=
    repeat (simpl || case_decide);
    first [apply (f_equal CoPset)|done|exfalso]; set_solver by eauto.

  Lemma singleton_lookup_included (x y : gmap positive (agree gname)) :
    (∃ z, map_equiv y (x ⋅ z)) ↔ ∀ i, x !! i ≼ y !! i.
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

  Lemma gsingleton_ra_mixin :
    @RAMixin gsingleton (@prod_equiv _ (map_equiv) _ (eq)) _ _ _ .
  Proof.
    apply ra_total_mixin; try by eauto; try apply _.
    - solve_proper.
    - intros [x1 [x2|]] [y1 [y2|]] [Hxy1 Hxy2] [Hxv' Hxv]; try done.
      simpl in Hxy1.
      split; first by rewrite -Hxy1.
      inversion Hxy2; subst.
      destruct Hxv as [Hxv Hxf].
      unfold disjoint, set_disjoint in *.
      split; last done.
      clear Hxf.
      intros x.
      rewrite elem_of_gset_to_coPset.
      specialize (Hxv x).
      rewrite /= in Hxy1.
      setoid_rewrite elem_of_gset_to_coPset in Hxv.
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
        assert (gset_to_gmap x (dom (gset _) y1) = const x <$> y1) by apply gset_to_gmap_dom.
        pose proof (lookup_gset_to_gmap_None y1 (gset_dom y1) x).
        apply H2 in H; first done.
        by rewrite gset_to_gmap_dom lookup_fmap fmap_None.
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
        apply (disjoint_union_l (gset_to_coPset (dom (gset positive) x2))).
        apply (disjoint_union_r _ y2).
        rewrite (comm _ (gset_to_coPset _)).
        rewrite (comm _ y2).
        intros i.
        rewrite elem_of_union.
        rewrite !elem_of_gset_to_coPset.
        rewrite -elem_of_union.
        rewrite -dom_op.
        rewrite -elem_of_gset_to_coPset.
        by revert i.
      + setoid_rewrite difference_union_distr_r in Hf.
        eapply set_infinite_subseteq; last done.
        set_solver.
  Qed.

  Canonical Structure gsingletonR : cmraT
    := (CmraT' gsingleton gsingleton_ofe_mixin
               (discrete_cmra_mixin _ gsingleton_ra_mixin) gsingleton).

  Global Instance gsingleton_cmra_discrete : CmraDiscrete gsingletonR.
  Proof. by split; first by apply _. Qed.

  Lemma gsingleton_ucmra_mixin : UcmraMixin gsingleton.
  Proof.
    split; try apply _.
    - rewrite /valid /gsingleton_valid.
      change (ε.2) with (CoPset ∅).
      change (ε.1 : gmap positive (agree gname)) with (ε : gmap positive (agree gname)).
      cbn iota.
      split; first done.
      split.
      + intros i.
       rewrite elem_of_gset_to_coPset.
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
  Proof.
    constructor.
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
  Definition singleton_own `{singletonG Σ, Countable A} (a: A) γ
    := own singleton_name (({[ encode a := to_agree γ ]}, ε) : gsingleton).

  Global Instance singleton_own_persistent `{singletonG Σ, Countable A} (a: A) γ :
    Persistent (singleton_own a γ) := _.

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
      pose proof (coPset_split_infinite (⊤ ∖ (gset_to_coPset (dom (gset positive) (g0 ⋅ g)) ∪ c)) (H3 _ _ _ (gset_to_coPset_finite _) H2)) as [c0'1 [c0'2 (Hinf1 & Hinf2 & Hinf3 & Hinf4)]].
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
      pose proof (coPset_split_infinite (⊤ ∖ (gset_to_coPset (dom (gset positive) g0))) (difference_infinite _ _ coPset_top_infinite (gset_to_coPset_finite _))) as [c0'1 [c0'2 (Hinf1 & Hinf2 & Hinf3 & Hinf4)]].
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
      apply elem_of_gset_to_coPset in H4.
      destruct Hv as [Hv Hv''].
      specialize (Hv i).
      apply Hv.
      done.
      set_solver.
      eapply (not_elem_of_dom (D := gset positive)).
      intros ?.
      apply elem_of_gset_to_coPset in H4.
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
      assert (gset_to_coPset (dom (gset positive) (<[i:=to_agree j]> g0 ⋅ g)) ≡ gset_to_coPset (dom (gset positive) (g0 ⋅ g)) ∪ {[i]}).
      { intros x.
        rewrite elem_of_union !elem_of_gset_to_coPset.
        rewrite -elem_of_coPset_to_gset; last by apply singleton_finite.
        rewrite -elem_of_union.
        revert x.
        setoid_rewrite <- elem_of_equiv.
        assert (coPset_to_gset {[i]} ≡ {[i]}).
        {
          intros x.
          rewrite elem_of_singleton.
          rewrite elem_of_coPset_to_gset; last by apply singleton_finite.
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
      assert (gset_to_coPset (dom (gset positive) (<[i:=to_agree j]> g0)) ≡ gset_to_coPset (dom (gset positive) (g0)) ∪ {[i]}).
      { intros x.
        rewrite elem_of_union !elem_of_gset_to_coPset.
        rewrite -elem_of_coPset_to_gset; last by apply singleton_finite.
        rewrite -elem_of_union.
        revert x.
        setoid_rewrite <- elem_of_equiv.
        assert (coPset_to_gset {[i]} ≡ {[i]}).
        {
          intros x.
          rewrite elem_of_singleton.
          rewrite elem_of_coPset_to_gset; last by apply singleton_finite.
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
