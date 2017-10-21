From Coq Require Export Utf8.
From mathcomp Require Export ssreflect.
From stdpp Require Export list numbers set gmap finite mapset fin_collections fin_map_dom.
From Coq.QArith Require Import Qcanon.
Global Generalizable All Variables.
Global Set Automatic Coercions Import.
Global Set Asymmetric Patterns.
Global Set Bullet Behavior "Strict Subproofs".

Global Open Scope general_if_scope.

Set Default Proof Using "Type".

(** Dense Order *)

Class DenseOrder {A} (R : relation A) : Prop := {
  dense_order_partial :> PartialOrder R;
  dense_order_middle x y : R x y →  ∃ z, R x z ∧ R z y;
}.

Definition Qp_mid (x y: Qp) : Qp := (x+y)/2.

Lemma Qpmid_le_l (x y: Qp) (Le: x ≤ y) :
  x ≤ Qp_mid x y.
Proof.
  apply (Qcmult_le_mono_pos_r _ _ 2); first done.
  rewrite (Qcmult_comm (_/_)%Qp) Qcmult_div_r; last done.
  rewrite Qcmult_plus_distr_r Qcmult_1_r. by apply Qcplus_le_mono_l.
Qed.

Lemma Qpmid_le_r (x y: Qp) (Le: x ≤ y) :
  Qp_mid x y ≤ y.
Proof.
  apply (Qcmult_le_mono_pos_r _ _ 2); first done.
  rewrite (Qcmult_comm (_/_)%Qp) Qcmult_div_r; last done.
  rewrite Qcmult_plus_distr_r Qcmult_1_r. by apply Qcplus_le_mono_r.
Qed.

(** Wellformedness *)

Class Wellformed A := wf : A →  Prop.

Class WellformedResolver {A} `{Wellformed A} a := wf_resolve: wf a.

Hint Extern 0 (wf _) => apply wf_resolve : typeclass_instances.
Hint Extern 0 (WellformedResolver _) => eassumption : typeclass_instances.

Class WellformedPreserving
  `{Wellformed A} `{Wellformed B} (R : A → B → Prop) := {
  wf_pre_proper a b : R a b → WellformedResolver a → WellformedResolver b;
}.

Ltac solve_wf H := apply (wf_pre_proper _ _ H wf_resolve).
Ltac solve_wf' H := apply (wf_pre_proper _ _ H).

Instance wf_pre_resolve
  `{Wellformed A} `{Wellformed B} {R: A → B → Prop}
  {_ : WellformedPreserving R}
  {a b} {HR: R a b} {_: WellformedResolver a} : WellformedResolver b.
Proof. solve_wf HR. Qed.

Record dyn := Dyn { dyn_type : Type; dyn_elem : dyn_type }.
Arguments Dyn [_] _.
Notation "'[wf' x .. y ]"
  := (cons (Dyn x) (.. (cons (Dyn y) nil) ..)) (x,y at level 9).

Tactic Notation "solve_wfs" := apply : wf_resolve.
Tactic Notation "solve_wfs" constr(l) :=
  let rec f l :=
      match l with
      | nil => apply: wf_resolve
      | cons (@Dyn (?T) (?H)) ?l =>
        match T with
        | ?R ?a ?b =>
          let temp := fresh in
          assert (temp : WellformedResolver b) by (solve_wf' H; f l);
          apply: wf_resolve
        | (?m !! ?k = Some ?b) =>
          let temp := fresh in
          assert (temp : WellformedResolver (m !! k))
            by (let temp2 := fresh in
                assert (temp2 : WellformedResolver m) by (f l);
                apply: wf_resolve);
          rewrite H in temp; apply: wf_resolve
        | unit =>
          match goal with
          | [ H1 : ?R ?a ?b |- wf ?c ] =>
            let temp := fresh in assert (temp : WellformedResolver b) by
            (f (cons (Dyn H1) l)); apply: wf_resolve
          | [ H1 : ?R ?a ?b |- WellformedResolver ?b ] =>
            (f (cons (Dyn H1) l))
          end
        end
      end in
  f l.


Instance option_wf `{Wellformed A} : Wellformed (option A) :=
  from_option wf True.

Lemma Some_inv_wf `{Wellformed A} (a : A) {_: WellformedResolver (Some a)}
  : WellformedResolver a.
Proof. done. Qed.



(** Extension and Join typeclasses, from iGPS development **)

Class Extension A := extension : relation A.
Instance: Params (@extension) 2.
Infix "⊑" := extension (at level 70) : C_scope.
Notation "(⊑)" := extension (only parsing) : C_scope.
Notation "( X ⊑ )" := (extension X) (only parsing) : C_scope.
Notation "( ⊑ X )" := (λ Y, Y ⊑ X) (only parsing) : C_scope.
Infix "⊑*" := (Forall2 (⊑)) (at level 70) : C_scope.
Notation "(⊑*)" := (Forall2 (⊑)) (only parsing) : C_scope.
Infix "⊑**" := (Forall2 (⊑*)) (at level 70) : C_scope.
Infix "⊑1*" := (Forall2 (λ p q, p.1 ⊑ q.1)) (at level 70) : C_scope.
Infix "⊑2*" := (Forall2 (λ p q, p.2 ⊑ q.2)) (at level 70) : C_scope.
Infix "⊑1**" := (Forall2 (λ p q, p.1 ⊑* q.1)) (at level 70) : C_scope.
Infix "⊑2**" := (Forall2 (λ p q, p.2 ⊑* q.2)) (at level 70) : C_scope.
Instance Extension_Rewrite `{Extension T} : @RewriteRelation T (⊑).

Class StrictExtension A := strict_extension : relation A.
Instance: Params (@strict_extension) 2.
Infix "⊏" := strict_extension (at level 70) : C_scope.
Notation "(⊏)" := strict_extension (only parsing) : C_scope.
Notation "( X ⊏ )" := (strict_extension X) (only parsing) : C_scope.
Notation "( ⊏ X )" := (λ Y, Y ⊏ X) (only parsing) : C_scope.
Infix "⊏*" := (Forall2 (⊏)) (at level 70) : C_scope.
Notation "(⊏*)" := (Forall2 (⊏)) (only parsing) : C_scope.
Infix "⊏**" := (Forall2 (⊏*)) (at level 70) : C_scope.
Infix "⊏1*" := (Forall2 (λ p q, p.1 ⊏ q.1)) (at level 70) : C_scope.
Infix "⊏2*" := (Forall2 (λ p q, p.2 ⊏ q.2)) (at level 70) : C_scope.
Infix "⊏1**" := (Forall2 (λ p q, p.1 ⊏* q.1)) (at level 70) : C_scope.
Infix "⊏2**" := (Forall2 (λ p q, p.2 ⊏* q.2)) (at level 70) : C_scope.
Instance StrictExtension_Rewrite `{StrictExtension T} : @RewriteRelation T (⊏).

Class TightExtensions A `{Extension A} `{StrictExtension A} : Prop := {
  tight_extension x y : x ⊑ y ↔ x = y ∨ x ⊏ y
}.

Instance TE_SubRel `{@TightExtensions A E SE} : subrelation SE E.
Proof. repeat intro. apply/tight_extension. abstract naive_solver. Qed.

Class CompatibleExtensions A `{Extension A} `{StrictExtension A} : Prop := {
  compat_ext_l {x y z} : x ⊏ y → y ⊑ z → x ⊏ z;
  compat_ext_r {x y z} : x ⊑ y → y ⊏ z → x ⊏ z;
}.


(** Join Typeclasses **)

Class Join A := join : A → A → A.
Instance: Params (@join) 2.
Infix "⊔" := join (at level 50, left associativity) : C_scope.
Notation "(⊔)" := join (only parsing) : C_scope.
Notation "( x ⊔)" := (join x) (only parsing) : C_scope.
Notation "(⊔ x )" := (λ y, join y x) (only parsing) : C_scope.
Infix "⊔*" := (zip_with (⊔)) (at level 50, left associativity) : C_scope.
Notation "(⊔*)" := (zip_with (⊔)) (only parsing) : C_scope.
Infix "⊔**" := (zip_with (zip_with (⊔)))
  (at level 50, left associativity) : C_scope.
Infix "⊔*⊔**" := (zip_with (prod_zip (⊔) (⊔*)))
  (at level 50, left associativity) : C_scope.

Class JoinSemiLattice A `{Extension A, Join A} : Prop := {
  join_semi_lattice_pre :>> PreOrder (⊑);
  join_ext_l X Y : X ⊑ X ⊔ Y;
  join_ext_r X Y : Y ⊑ X ⊔ Y;
  join_least X Y Z : X ⊑ Z → Y ⊑ Z → X ⊔ Y ⊑ Z
}.

Global Instance JoinSemiLattice_Transitive `{JoinSemiLattice A} 
  : Transitive (⊑) := _.
Global Instance JoinSemiLattice_Reflexive `{JoinSemiLattice A}
  : Reflexive (⊑) := _.

Create HintDb jsl.
Ltac solve_jsl :=
  now match goal with
  | |- _ ⊑ _ => auto with jsl
  | |- _ = _ ⊔ _ => auto with jsl
  | |- _ ⊔ _ = _ => auto with jsl
  end.
Hint Extern 0 (?x ⊑ ?x) => reflexivity : jsl.
Hint Extern 0 (?x ⊑ ?x ⊔ _) => apply join_ext_l : jsl.
Hint Extern 0 (?x ⊑ _ ⊔ ?x) => apply join_ext_r : jsl.
Hint Extern 2 (_ ⊔ _ ⊑ _) => apply join_least : jsl.
Hint Resolve join_ext_l : jsl.
Hint Resolve join_ext_r : jsl.
Hint Resolve join_least : jsl.

Lemma join_idempotent
  `{JSL : @JoinSemiLattice A E J} `{AS : AntiSymm A R E} (x : A)
  : R x (x ⊔ x).
Proof.
  eapply anti_symm; eauto.
  - by eapply join_ext_l.
  - by eapply join_least.
Qed.

Hint Extern 1 (?x = ?x ⊔ ?x) => apply join_idempotent : jsl.
Hint Extern 2 (_ = _ ⊔ _) => apply (anti_symm (⊑)) : jsl.
Hint Extern 2 (_ ⊔ _ = _) => symmetry; apply (anti_symm (⊑)) : jsl.

Instance JSL_Comm `{E : Extension A} `{J : Join A} `{@PartialOrder A (⊑)}
  `{@JoinSemiLattice A E J} : @Comm A _ (=) (⊔).
Proof. move => ? ?. solve_jsl. Qed.

Instance JSL_Assoc `{E : Extension A} `{J : Join A} `{@PartialOrder A (⊑)}
  `{@JoinSemiLattice A E J} : @Assoc A (=) (⊔).
Proof.
  move => ? ? ?.
  apply: anti_symm; repeat apply: join_least;
    eauto using PreOrder_Transitive with jsl.
Qed.

Hint Extern 0 (?x ⊑ ?x ⊔ _ ⊔ _) => rewrite <- (assoc (⊔)) : jsl.
Hint Extern 0 (?x ⊔ ?y ⊔ ?z = ?x ⊔ (?y ⊔ ?z)) => rewrite <- (assoc (⊔)) : jsl.
Hint Extern 0 (?x ⊔ (?y ⊔ ?z) = ?x ⊔ ?y ⊔ ?z) => rewrite <- (assoc (⊔)) : jsl.

Instance JSL_join_Proper `{JoinSemiLattice A} 
  : Proper ((⊑) ==> (⊑) ==> (⊑)) (⊔).
Proof. intros ? ? ? ? ? ?. apply join_least; etrans; eauto with jsl. Qed.

Lemma join_ext_mono_r `{JoinSemiLattice A}
  (m1 m2 m3 : A) (Ex: m1 ⊑ m2) :
  m1 ⊔ m3 ⊑ m2 ⊔ m3.
Proof.
  apply join_least.
  - etrans; last apply join_ext_l. done.
  - apply join_ext_r.
Qed.

Lemma join_ext_mono_l `{JoinSemiLattice A}
  (m1 m2 m3 : A) (Ex: m1 ⊑ m2) :
  m3 ⊔ m1 ⊑ m3 ⊔ m2.
Proof.
  apply join_least.
  - apply join_ext_l. 
  - etrans; last apply join_ext_r. done.
Qed.

Lemma join_ext_eq_r `{JoinSemiLattice A} `{AntiSymm A (=) (⊑)}
  x y (Ext: x ⊑ y) :
  x ⊔ y = y.
Proof.
  apply : anti_symm; first by apply join_least.
  apply join_ext_r.
Qed.

Lemma join_ext_eq_l `{JoinSemiLattice A} `{AntiSymm A (=) (⊑)}
  x y (Ext: x ⊑ y) :
  y ⊔ x = y.
Proof.
  apply : anti_symm; first by apply join_least.
  apply join_ext_l.
Qed.

(** Extension and Join instances for product **)

Instance prod_Extension `{Extension A} `{Extension B} : Extension (A * B)
  := λ p1 p2, p1.1 ⊑ p2.1 ∧ p1.2 ⊑ p2.2.

Instance prod_PreOrder
  `{Extension A} `{Extension B} `{PreOrder A (⊑)} `{PreOrder B (⊑)}
  : @PreOrder (A * B) (⊑).
Proof.
  econstructor.
  - move => ?; cbv; split; by apply PreOrder_Reflexive.
  - move => ? ? ? [H11 H12] [H21 H22]; split.
    + by apply (PreOrder_Transitive _ _ _ H11 H21).
    + by apply (PreOrder_Transitive _ _ _ H12 H22).
Qed.

Instance prod_PartialOrder `{Extension A} `{Extension B} `{PartialOrder A (⊑)}
  `{PartialOrder B (⊑)} : @PartialOrder (A * B) (⊑).
Proof.
  econstructor.
  - by apply prod_PreOrder.
  - move => [? ?] [? ?] [? ?] [? ?]. f_equal; by apply: anti_symm.
Qed.

Instance prod_Join `{Join A} `{Join B} : Join (A * B) :=
  λ p1 p2, (p1.1 ⊔ p2.1, p1.2 ⊔ p2.2).

Instance prod_JSL `{JoinSemiLattice A} `{JoinSemiLattice B}
  : JoinSemiLattice (A * B).
Proof.
  econstructor.
  - exact: prod_PreOrder.
  - move => ? ?; split => /=; solve_jsl.
  - move => ? ?; split => /=; solve_jsl.
  - move => ? ? ? [? ?] [? ?]. split => /=; solve_jsl.
Qed.
Instance prod_extension_eq_dec
         `{Extension A} `{∀ a a' : A, Decision (a ⊑ a')}
         `{Extension B} `{∀ a a' : B, Decision (a ⊑ a')} :
         ∀ ab ab' : (A * B), Decision (ab ⊑ ab').
Proof.
  move => ab ab'.
  case: (decide (fst ab ⊑ fst ab'));
  case: (decide (snd ab ⊑ snd ab'));
    [left => //|right|right|right]; move => []; abstract naive_solver.
Qed.

Instance prod_equiv_ext_subrel `{Extension A, Extension B} `{Equiv A, Equiv B}
  {HSA: @subrelation A (≡) (⊑)} {HSB: @subrelation B (≡) (⊑)} : @subrelation (A * B) (≡) (⊑).
Proof.
  move => [??] [??] [??].
  split; by [apply HSA|apply HSB].
Qed.

Instance prod_equiv_AntiSymm `{Extension A, Extension B} `{Equiv A, Equiv B} `{AntiSymm A (≡) (⊑), AntiSymm B (≡) (⊑)}
  : AntiSymm (≡) ((⊑) : relation (A * B)).
Proof.
  intros [??] [??] [Hl Hr] [Hl' Hr'].
  simpl in *.
  constructor; by apply (anti_symm (⊑)).
Qed.  

(** Extension and Join instances for option **)

Instance option_Extension `{Extension T} : Extension (option T) :=
  λ o1 o2, match o1 with
           | None => True
           | Some t1 => match o2 with
                        | None => False
                        | Some t2 => t1 ⊑ t2
                        end
           end.


Instance option_Join `{Join T} : Join (option T) :=
  λ o1 o2, match o1 with
           | None => o2
           | Some t1 => match o2 with
                        | None => o1
                        | Some t2 => Some $ t1 ⊔ t2
                        end
           end.



Instance join_right_None `{Join T} : RightId eq None join.
Proof. by move => [?|]. Qed.

Instance join_left_None `{Join T} : LeftId eq None join.
Proof. by move => [?|]. Qed.

Instance option_PreOrder `{Extension T} `{PreOrder T (⊑)} : @PreOrder (option T) (⊑).
Proof.
  econstructor.
  - move => ?; cbv; repeat case_match; last auto.
    exact: PreOrder_Reflexive.
  - move => ? ? ?; cbv; repeat case_match => //.
    exact: PreOrder_Transitive.
Qed.

Instance option_PartialOrder `{Extension T} `{PartialOrder T (⊑)} 
  : @PartialOrder (option T) (⊑).
Proof.
  econstructor.
  - by eauto with typeclass_instances.
  - move => [?|] [?|] //; cbv => ? ?. f_equal. exact: anti_symm.
Qed.

Instance option_Reflexive `{Extension T} `{Reflexive T (⊑)}
  : @Reflexive (option T) (⊑).
Proof. move => ?. cbv. by case_match. Qed.

Instance option_AntiSymm `{Extension T} `{AntiSymm T (=) (⊑)}
  : AntiSymm (=) ((⊑) : relation (option T)).
Proof.
  move => ? ?; cbv; repeat case_match => //; move => H1 H2. apply/f_equal.
  by apply (@anti_symm _ _ _ H0).
Qed.

Instance option_Comm `{Join T} `{@Comm T _ (=) join} : @Comm (option T) _ (=) (join).
Proof.
  move => ? ?; cbv; repeat case_match => //. f_equal. by apply comm.
Qed.

Instance option_Total `{Extension T} `{Total T (⊑)}: (@Total (option T) (⊑)).
Proof.
  move => [?|] [?|]; eauto with jsl.
  - by right.
  - by left.
Qed.


Instance option_JSL `{JoinSemiLattice T} : JoinSemiLattice (option T).
Proof.
  econstructor.
  - exact: option_PreOrder.
  - move => ? ?. cbv; repeat case_match => //; simplify_option_eq.
    + by apply join_ext_l.
    + by apply PreOrder_Reflexive.
  - move => ? ?. cbv; repeat case_match => //; simplify_option_eq.
    + by apply join_ext_r.
    + by apply PreOrder_Reflexive.
  - move => ? ? ?; cbv; repeat case_match => //; simplify_option_eq.
    by apply join_least.
Qed.

Instance option_extension_eq_dec
         `{Extension A} `{∀ a a' : A, Decision (a ⊑ a')} :
         ∀ oa oa' : (option A), Decision (oa ⊑ oa').
Proof.
  move => [oa|] [oa'|].
  - case: (decide (oa ⊑ oa')); abstract naive_solver.
  - right => [[]].
  - left => //.
  - left => //.
Qed.

Instance option_StrictExtension `{StrictExtension T} : StrictExtension (option T) :=
  λ o1 o2, match o1 with
           | None => match o2 with
                     | None => False
                     | Some t2 => True
                     end
           | Some t1 => match o2 with
                        | None => False
                        | Some t2 => t1 ⊏ t2
                        end
           end.

Instance option_TightExtensions `{TightExtensions T} : TightExtensions (option T).
Proof.
  constructor; intros ? ?; split; cbv;
    repeat case_match; simplify_option_eq => //; try auto.
  - move/tight_extension => [->|]; by auto.
  - move => [[?]|?].
    + apply/tight_extension; by auto.
    + apply/tight_extension; by auto.
  - by intuition.
Qed.

Instance option_CompatibleExtensions `{CompatibleExtensions T}
  : CompatibleExtensions (option T).
Proof.
  econstructor; intros ? ? ?; cbv; repeat case_match;
    simplify_option_eq => //.
  - exact: compat_ext_l.
  - exact: compat_ext_r.
Qed.

Instance option_strict_subrel
  `{StrictExtension T} `{Extension T} 
  `{subrelation _ ((⊏) : relation T) ((⊑) : relation T)} 
  : subrelation ((⊏) : relation (option T)) ((⊑) : relation (option T)).
Proof. move => [?|] [?|] //=. cbn. eauto with typeclass_instances. Qed.

Instance option_StrictOrder `{StrictExtension T} `{StrictOrder T (⊏)}
  : @StrictOrder (option T) (⊏).
Proof.
  econstructor.
  - move => ?. cbv; repeat case_match; last auto.
    by apply: StrictOrder_Irreflexive.
  - move => ? ? ?. cbv; repeat case_match => //.
    by apply: StrictOrder_Transitive.
Qed.


Instance option_equiv_reflexive `{Equiv A} `{Reflexive A equiv} :
  @Reflexive (option A) equiv.
Proof. intros [|]; by constructor. Qed.

Instance option_equiv_ext_subrel `{Extension A} `{Equiv A}
  {HS: @subrelation A (≡) (⊑)} : @subrelation (option A) (≡) (⊑).
Proof.
  move => [?|] [?|].
  - inversion 1. subst. cbv. by apply HS.
  - cbv. inversion 1.
  - done.
  - done.
Qed.

Instance option_equiv_AntiSymm `{Extension A} `{Equiv A} `{@AntiSymm A (≡) (⊑)}
  : AntiSymm (≡) ((⊑) : relation (option A)).
Proof.
  move => ??; cbv; do 2 case_match => //; move => ??; constructor.
  by apply (anti_symm (⊑)).
Qed.

(** Extension and Join instances for unit **)

Instance unit_Extension : Extension unit :=
  λ _ _, True.

Instance unit_Join : Join unit :=
  λ _ _, ().

Instance join_right_unit : RightId eq () join.
Proof. by move => []. Qed.

Instance join_left_unit : LeftId eq () join.
Proof. by move => []. Qed.

Instance unit_PreOrder : @PreOrder unit (⊑) := _.

Instance unit_AntiSymm : AntiSymm (=) ((⊑) : relation unit).
Proof. move => [] [] //. Qed.

Instance unit_PartialOrder : @PartialOrder unit (⊑).
Proof.
  econstructor.
  - done.
  - apply _.
Qed.

Instance unit_Reflexive : @Reflexive unit (⊑) := _.

Instance unit_Comm : @Comm unit _ (=) (join) := _.

Instance unit_Total : @Total (unit) (⊑).
Proof. move => [] []; eauto with jsl. Qed.

Instance unit_JSL : JoinSemiLattice unit.
Proof. constructor=>//. Qed.

Instance unit_extension_eq_dec : ∀ oa oa' : unit, Decision (oa ⊑ oa') := _.

Instance unit_StrictExtension : StrictExtension unit :=
  λ _ _, False.

Instance unit_TightExtensions : TightExtensions unit.
Proof.
  constructor; intros [] []; cbv;
    repeat case_match; auto.
Qed.

Instance unit_CompatibleExtensions : CompatibleExtensions unit.
Proof. done. Qed.

Instance unit_strict_subrel
  : subrelation ((⊏) : relation unit) ((⊑) : relation unit).
Proof. done. Qed.

Instance unit_StrictOrder : @StrictOrder (unit) (⊏).
Proof. constructor; intros [] []=>//. Qed.

Instance unit_equiv_reflexive : @Reflexive unit equiv := _.

Instance unit_equiv_ext_subrel : @subrelation (unit) (≡) (⊑) := _.

Instance unit_equiv_AntiSymm : AntiSymm (≡) ((⊑) : relation unit).
Proof. done. Qed.

(** Extension and Join instances for gmap **)

Instance gmap_Join `{Countable K} `{Join A} : Join (gmap K A) :=
  union_with (λ a1 a2, Some $ a1 ⊔ a2).


Lemma lookup_join `{Countable K} `{Join A} (f1 f2 : gmap K A) k
  : (f1 ⊔ f2) !! k = f1 !! k ⊔ f2 !! k.
Proof.
  rewrite lookup_union_with.
  by do 2!case: (_ !! k).
Qed.

Instance gmap_Assoc `{Countable K} `{Join A} `{@Assoc A (=) join}
  : @Assoc (gmap K A) (=) join.
Proof.
  move => ? ? ?. apply: map_eq => k.
  rewrite !lookup_union_with.
  repeat case: (_ !! k) => //=.
  move => ? ? ?. f_equal. by apply assoc.
Qed.

Instance gmap_Extension `{Countable K} `{Extension A} : Extension (gmap K A)
  := λ f1 f2, ∀ k, f1 !! k ⊑ f2 !! k.

Instance gmap_PreOrder `{Countable K} `{Extension A} `{PreOrder A (⊑)} 
  : @PreOrder (gmap K A) (⊑).
Proof.
  econstructor.
  - move => ? ?; reflexivity.
  - move => ? ? ? ? ? ?. by etransitivity; eauto.
Qed.

Instance gmap_PartialOrder `{Countable K} `{Extension A} `{PartialOrder A (⊑)} 
  : @PartialOrder (gmap K A) (⊑).
Proof.
  econstructor.
  - by eauto with typeclass_instances.
  - move => ? ? ? ?. apply: map_eq => k. by apply: anti_symm.
Qed.

Instance gmap_JSL `{Countable K} `{JoinSemiLattice A} : JoinSemiLattice (gmap K A).
Proof.
  econstructor.
  - exact: gmap_PreOrder.
  - move => ? ? ?. rewrite lookup_join. by apply join_ext_l.
  - move => ? ? ?. rewrite lookup_join. by apply join_ext_r.
  - move => ? ? ? ? ? ?. rewrite lookup_join. by apply join_least.
Qed.

Instance gmap_extension_eq_dec
         `{Countable K}
         `{Extension A} `{∀ a a' : A, Decision (a ⊑ a')} :
         ∀ f f' : (gmap K A), Decision (f ⊑ f').
Proof.
  move => f f'.
  destruct (decide (set_Forall (λ k, f !! k ⊑ f' !! k) (dom (gset K) f))) as [Y|N].
  - left => k.
    case: (decide (k ∈ dom (gset K) f)).
    + by move/Y.
    + move/not_elem_of_dom => -> //.
  - right.
    apply not_set_Forall_Exists in N;
    last eauto with typeclass_instances.
    case : N => x [/elem_of_dom [a ?]] NExt ?.
    by apply NExt.
Qed.


Instance gmap_equiv_ext_subrel `{Countable K} `{Extension A} `{Equiv A}
  `{@subrelation A (≡) (⊑)} : @subrelation (gmap K A) (≡) (⊑).
Proof. move => ?? Eq k. specialize (Eq k). by apply is_subrelation. Qed.

Instance gmap_equiv_ext_antisymm `{Countable K} `{Extension A} `{Equiv A}
  `{@AntiSymm A equiv (⊑)}
  : AntiSymm (@equiv (gmap K A) _) (@extension (gmap K A) _).
Proof. move => ?? E1 E2 ?. apply (anti_symm (⊑)); [apply E1|apply E2]. Qed.

Instance gmap_ext_dom_proper `{Countable K} `{Extension A}:
  Proper ((@extension (gmap K A) _) ==> (⊆)) (dom (gset K)).
Proof.
  move => m1 m2 Ext k /elem_of_dom [a Eqa].
  specialize (Ext k). rewrite Eqa in Ext.
  destruct (m2 !! k) as [|] eqn:Eq2; last done.
  apply elem_of_dom. by eexists.
Qed.

Lemma gmap_join_dom_union `{Countable K} `{Join A} (m1 m2 : gmap K A):
  dom (gset K) (m1 ⊔ m2) ≡ dom (gset K) m1 ∪ dom (gset K) m2.
Proof.
  move => k. rewrite elem_of_union. rewrite /join /gmap_Join.
  rewrite 3!elem_of_dom lookup_union_with /=.
  case (m1 !! k) => [v1|]; case (m2 !! k) => [v2|] /=; naive_solver.
Qed.

Instance gmap_left_id `{Countable K} `{Join A} `{!Equiv A} `{Reflexive A (≡)} : LeftId equiv ∅ (gmap_Join (K := K) (A := A)).
  intros ??.
  rewrite /gmap_Join /join.
  rewrite LeftId_instance_1.
  reflexivity.
Qed.
(** Extension and Join instances for gset **)

Instance gset_Join `{Countable A} (*`{Join A}*) : Join (gset A) := union.

Instance gset_Assoc `{Countable A} (*`{Join A} `{@Assoc A (=) join}*)
  : @Assoc (gset A) (=) join.
Proof.
  apply _.
Qed.

Instance gset_Extension `{Countable A} (*`{Extension A}*) : Extension (gset A)
  := subseteq.
  (* := λ f1 f2, f1 ⊑ f2. *)

Instance gset_PreOrder `{Countable A} (*`{Extension A} `{PreOrder A (⊑)} *)
  : @PreOrder (gset A) (⊑).
Proof.
  apply _.
Qed.

Instance gset_PartialOrder `{Countable A} (*`{Extension A} `{PartialOrder A (⊑)} *)
  : @PartialOrder (gset A) (⊑).
Proof.
  apply _.
Qed.

Instance gset_JSL `{Countable A} (*`{JoinSemiLattice A}*) : JoinSemiLattice (gset A).
Proof.
  econstructor.
  - apply _.
  - move => ? ? ?. apply elem_of_union_l.
  - move => ? ? ?. apply elem_of_union_r.
  - move => ? ? ? ? ? ?. by apply union_least.
Qed.

Instance gset_extension_eq_dec
         `{Countable A}
         (*`{Extension A} `{∀ a a' : A, Decision (a ⊑ a')}*) :
         ∀ f f' : (gset A), Decision (f ⊑ f').
Proof.
  apply _.
Qed.


Instance gset_equiv_ext_subrel `{Countable A} (*`{Extension A} `{Equiv A}
  `{@subrelation A (≡) (⊑)}*) : @subrelation (gset A) (≡) (⊑).
Proof. move => ?? Eq k. specialize (Eq k). apply Eq. Qed.

Instance gset_equiv_ext_antisymm `{Countable A} (*`{Extension A} `{Equiv A}
  `{@AntiSymm A equiv (⊑)}*)
  : AntiSymm (@equiv (gset A) _) (@extension (gset A) _).
Proof. apply _. Qed.

(* Instance gset_ext_dom_proper `{Countable A} `{Extension A}:
  Proper ((@extension (gset A) _) ==> (⊆)) (dom (gset K)).
Proof.
  move => m1 m2 Ext k /elem_of_dom [a Eqa].
  specialize (Ext k). rewrite Eqa in Ext.
  destruct (m2 !! k) as [|] eqn:Eq2; last done.
  apply elem_of_dom. by eexists.
Qed. *)

Lemma gset_join_union `{Countable A} (m1 m2 : gset A):
  (m1 ⊔ m2) ≡ m1 ∪ m2.
Proof.
  naive_solver.
Qed.

Instance gset_left_id `{Countable A} `{!Equiv A} `{Reflexive A (≡)} : LeftId equiv ∅ (gset_Join (A := A)).
  intros ??.
  rewrite /gset_Join /join.
  split; intros.
  - setoid_rewrite (@left_id ∅) in H1; first done. apply _.
  - setoid_rewrite (@left_id ∅); first done. apply _.
Qed.

(** Extension and Join instances for Qp **)

Instance Qp_Extension : Extension Qp := (≤)%Qc.
Instance Qp_StrictExtension : StrictExtension Qp := (<)%Qc.

Instance Qp_Reflexive : Reflexive (⊑)%Qp.
Proof. exact: Qcle_refl. Qed.

Instance Qp_AntiSymm : AntiSymm (=) (⊑)%Qp.
Proof. move => ????. by apply Qp_eq, Qcle_antisym. Qed.

Instance Qp_Transitive : Transitive (⊑)%Qp.
Proof. exact : Qcle_trans. Qed.

Instance Qp_PartialOrder : PartialOrder (⊑)%Qp.
Proof. split; first split; eauto with typeclass_instances. Qed.

Instance Qp_CompatibleExtensions : CompatibleExtensions Qp.
Proof.
  constructor.
  - exact : Qclt_le_trans.
  - exact : Qcle_lt_trans.
Qed.

Instance Qp_strict_subrel : @subrelation Qp (⊏) (⊑).
Proof. move => ? ?. exact: Qclt_le_weak. Qed.

Instance Qp_TightExtensions : TightExtensions Qp.
Proof.
  constructor => ? ?. split.
  - move => /Qcle_lt_or_eq [?|?]; [by right|left; by apply Qp_eq].
  - move => [-> //|?]. by apply Qclt_le_weak.
Qed.

Instance Qp_Join : Join Qp :=
  λ (p q : Qp), if (decide (p ⊑ q)) then q else p.

Lemma Qp_Join_case (t1 t2 : Qp): t1 ⊔ t2 = t1 ∨ t1 ⊔ t2 = t2.
Proof. rewrite /join /Qp_Join. case (decide (t1 ⊑ t2)); simpl; tauto. Qed.

Instance Qp_StrictOrder : StrictOrder (⊏)%Qp.
Proof.
  split; last exact : Qclt_trans.
  move => x ?. destruct (Qclt_not_eq x x); auto.
Qed.

Instance Qp_Total : Total (⊑)%Qp.
Proof.
  move => x y. case: (decide (x ≤ y)%Qp); first tauto.
  move => /Qcnot_le_lt/Qclt_le_weak. tauto.
Qed.

Instance Qp_JSL : JoinSemiLattice Qp.
Proof.
  econstructor.
  - by eauto with typeclass_instances.
  - move => x y. rewrite /join /Qp_Join /=. by case (decide (x ⊑ y)).
  - move => x y. rewrite /join /Qp_Join /=.
    case (decide (x ⊑ y)) => [//|Lt] /=.
    apply Qcnot_le_lt in Lt. by apply Qclt_le_weak.
  - move => x y ?. rewrite /join /Qp_Join.
    by case (decide (x ⊑ y)).
Qed.

Instance Qp_equiv : Equiv Qp := (=).

Instance Qp_leibniz : LeibnizEquiv Qp.
Proof. move => ?? //. Qed.

Instance Qp_equiv_ext_subrel : subrelation Qp_equiv Qp_Extension.
Proof.
  rewrite /subrelation.
  rewrite /Qp_equiv /Qp_Extension.
  intros.
  by subst.
Qed.

(* Section gmap_filter.

  Context `{Countable K} {A : Type}.

  Global Instance gmap_key_filter  : Filter K (gmap K A) :=
    λ P _, map_fold (λ k v b, if decide (P k) then <[k := v]>b else b) ∅.

  Lemma gmap_key_filter_lookup_Some P `{∀ x, Decision (P x)}
    (m: gmap K A) k v:
    filter P m !! k = Some v ↔ m !! k = Some v ∧ P k.
  Proof.
    unfold filter, collection_filter, gmap_key_filter.
    revert m k v.
    apply (map_fold_ind (λ m1 m2, ∀ k v, m1 !! k = Some v ↔ m2 !! k = Some v ∧ P k)
                        (λ k v b, if decide (P k) then <[k := v]>b else b)).
    - naive_solver.
    - move => k v m m' Hm Eq k' v'.
      case_match; case (decide (k' = k)) => [->|?].
      + rewrite 2!lookup_insert. naive_solver.
      + do 2 (rewrite lookup_insert_ne; last auto). done.
      + rewrite Eq Hm. split; [naive_solver|by destruct 1].
      + by rewrite lookup_insert_ne.
  Qed.

  Lemma gmap_key_filter_lookup_None P `{∀ x, Decision (P x)}
    (m: gmap K A) k :
    filter P m !! k = None ↔ m !! k = None ∨ ¬ P k.
  Proof.
    unfold filter, collection_filter, gmap_key_filter.
    revert m k.
    apply (map_fold_ind (λ m1 m2, ∀ k, m1 !! k = None ↔ m2 !! k = None ∨ ¬ P k)
                        (λ k v b, if decide (P k) then <[k := v]>b else b)).
    - naive_solver.
    - move => k v m m' Hm Eq k'.
      case_match; case (decide (k' = k)) => [->|?].
      + rewrite 2!lookup_insert. naive_solver.
      + do 2 (rewrite lookup_insert_ne; last auto). done.
      + rewrite Eq Hm. naive_solver.
      + by rewrite lookup_insert_ne.
  Qed.


  Lemma gmap_key_filter_empty `{Equiv A} P `{∀ x : K, Decision (P x)} :
    filter P (∅  : gmap K A) ≡ ∅.
  Proof. move => l. rewrite lookup_empty. constructor. Qed.

  Lemma gmap_key_filter_dom P `{∀ x, Decision (P x)} (m : gmap K A):
    dom (gset K) (filter P m) ⊆ dom (gset K) m.
  Proof.
    move => k /elem_of_dom [v /gmap_key_filter_lookup_Some [Hv _]].
    apply elem_of_dom. by eexists.
  Qed.

  Lemma gmap_key_filter_lookup_equiv
    `{Equiv A} `{Reflexive A equiv} P `{∀ x, Decision (P x)}
    (m1 m2: gmap K A):
    (∀ k v, P k -> m1 !! k = Some v <-> m2 !! k = Some v)
    → filter P m1 ≡ filter P m2.
  Proof.
    move => HP k.
    destruct (filter P m1 !! k) as [v1|] eqn:Hv1;
      [apply gmap_key_filter_lookup_Some in Hv1 as [Hv1 HP1];
        specialize (HP k v1 HP1)|];
      destruct (filter P m2 !! k) as [v2|] eqn: Hv2; last auto.
    - apply gmap_key_filter_lookup_Some in Hv2 as [Hv2 _].
      rewrite Hv1 Hv2 in HP. naive_solver.
    - apply gmap_key_filter_lookup_None in Hv2 as [Hv2|Hv2]; [naive_solver|done].
    - apply gmap_key_filter_lookup_Some in Hv2 as [Hv2 HP2].
      apply gmap_key_filter_lookup_None in Hv1 as [Hv1|Hv1]; last done.
      specialize (HP k v2 HP2). rewrite Hv1 in HP. naive_solver.
  Qed.

  Lemma gmap_key_filter_lookup_insert
    `{Equiv A} `{@Reflexive A equiv} P `{∀ x, Decision (P x)}
    (m: gmap K A) (k : K) (v : A):
    P k → <[k := v]> (filter P m) ≡ filter P (<[k := v]> m).
  Proof.
    move => HP k'.
    case (decide (k' = k)) => [->|?];
      [rewrite lookup_insert|rewrite lookup_insert_ne; last auto].
    - destruct (filter P (<[k:=v]> m) !! k) eqn: Hk.
      + apply gmap_key_filter_lookup_Some in Hk.
        rewrite lookup_insert in Hk. by move : Hk => [->].
      + apply gmap_key_filter_lookup_None in Hk.
        rewrite lookup_insert in Hk. by move : Hk => [->|].
    - destruct (filter P (<[k:=v]> m) !! k') eqn: Hk.
      + apply gmap_key_filter_lookup_Some in Hk.
        rewrite lookup_insert_ne in Hk; last by auto.
        move : Hk. rewrite -gmap_key_filter_lookup_Some. by move => ->.
      + apply gmap_key_filter_lookup_None in Hk.
        rewrite lookup_insert_ne in Hk; last by auto.
        move : Hk. rewrite -gmap_key_filter_lookup_None. by move => ->.
  Qed.

  Global Instance gmap_filter  : Filter (K * A) (gmap K A) :=
    λ P _, map_fold (λ k v b, if decide (P (k,v)) then <[k := v]>b else b) ∅.

  Lemma gmap_filter_lookup_Some P `{∀ x, Decision (P x)}
    (m: gmap K A) k v:
    filter P m !! k = Some v ↔ m !! k = Some v ∧ P (k,v).
  Proof.
    unfold filter, collection_filter, gmap_filter.
    revert m k v.
    apply (map_fold_ind (λ m1 m2, ∀ k v, m1 !! k = Some v ↔ m2 !! k = Some v ∧ P (k,v))
                        (λ k v b, if decide (P (k,v)) then <[k := v]>b else b)).
    - naive_solver.
    - move => k v m m' Hm Eq k' v'.
      case_match; case (decide (k' = k)) => [->|?].
      + rewrite 2!lookup_insert. naive_solver.
      + do 2 (rewrite lookup_insert_ne; last auto). done.
      + rewrite Eq Hm. split; [naive_solver|].
        rewrite lookup_insert. by move => [[<-] ?].
      + by rewrite lookup_insert_ne.
  Qed.

  Lemma gmap_filter_lookup_None P `{∀ x, Decision (P x)}
    (m: gmap K A) k :
    filter P m !! k = None ↔ m !! k = None ∨ ∀ v, m !! k = Some v → ¬ P (k,v).
  Proof.
    unfold filter, collection_filter, gmap_filter.
    revert m k.
    apply (map_fold_ind (λ m1 m2, ∀ k, m1 !! k = None
                                  ↔ (m2 !! k = None ∨ ∀ v, m2 !! k = Some v → ¬ P (k,v)))
                        (λ k v b, if decide (P (k,v)) then <[k := v]>b else b)).
    - naive_solver.
    - move => k v m m' Hm Eq k'.
      case_match; case (decide (k' = k)) => [->|?].
      + rewrite 2!lookup_insert. naive_solver.
      + do 2 (rewrite lookup_insert_ne; last auto). done.
      + rewrite Eq Hm lookup_insert. naive_solver.
      + by rewrite lookup_insert_ne.
  Qed.

  Lemma gmap_filter_dom P `{∀ x : K * A, Decision (P x)} (m : gmap K A):
    dom (gset K) (filter P m) ⊆ dom (gset K) m.
  Proof.
    move => k /elem_of_dom [v /gmap_filter_lookup_Some [Hv _]].
    apply elem_of_dom. by eexists.
  Qed.

  Lemma gmap_filter_lookup_equiv
    `{Equiv A} `{Reflexive A equiv} P `{∀ x : K * A, Decision (P x)}
    (m1 m2: gmap K A):
    (∀ k v, P (k,v) → m1 !! k = Some v ↔ m2 !! k = Some v)
    → filter P m1 ≡ filter P m2.
  Proof.
    move => HP k.
    destruct (filter P m1 !! k) as [v1|] eqn:Hv1;
      [apply gmap_filter_lookup_Some in Hv1 as [Hv1 HP1];
        specialize (HP k v1 HP1)|];
      destruct (filter P m2 !! k) as [v2|] eqn: Hv2; last auto.
    - apply gmap_filter_lookup_Some in Hv2 as [Hv2 _].
      rewrite Hv1 Hv2 in HP. naive_solver.
    - apply gmap_filter_lookup_None in Hv2 as [Hv2|Hv2];
        [naive_solver|by apply HP, Hv2 in Hv1].
    - apply gmap_filter_lookup_Some in Hv2 as [Hv2 HP2].
      specialize (HP k v2 HP2).
      apply gmap_filter_lookup_None in Hv1 as [Hv1|Hv1].
      + rewrite Hv1 in HP. naive_solver.
      + by apply HP, Hv1 in Hv2.
  Qed.

  Lemma gmap_filter_lookup_insert
    `{Equiv A} `{@Reflexive A equiv} P `{∀ x, Decision (P x)}
    (m: gmap K A) (k : K) (v : A):
    P (k,v) → <[k := v]> (filter P m) ≡ filter P (<[k := v]> m).
  Proof.
    move => HP k'.
    case (decide (k' = k)) => [->|?];
      [rewrite lookup_insert|rewrite lookup_insert_ne; last auto].
    - destruct (filter P (<[k:=v]> m) !! k) eqn: Hk.
      + apply gmap_filter_lookup_Some in Hk.
        rewrite lookup_insert in Hk. by move : Hk => [->].
      + apply gmap_filter_lookup_None in Hk.
        rewrite lookup_insert in Hk. move : Hk => [-> //|].
        move => /(_ v _ HP). naive_solver.
    - destruct (filter P (<[k:=v]> m) !! k') eqn: Hk; move : Hk;
        [rewrite gmap_filter_lookup_Some|rewrite gmap_filter_lookup_None];
        (rewrite lookup_insert_ne ; last by auto);
        [rewrite -gmap_filter_lookup_Some|rewrite -gmap_filter_lookup_None];
        by move => ->.
  Qed.

End gmap_filter. *)

(* Instance gmap_key_filter `{Countable K} {A} : Filter K (gmap K A) :=
  λ P _, filter (λ kv, P (kv.1)).
  λ (P: K → Prop) _ _, collection_filter (H0 := mapset_elements) (λ (kv : K * A), P (kv.1)) _ _. *)

Instance gmap_key_filter `{Countable K} {A} : Filter K (gmap K A) :=
  λ P _, map_fold (λ k v b, if decide (P k) then <[k := v]>b else b) ∅.


Infix "∋" := (flip elem_of) (at level 70) : C_scope.
Notation "(∋)" := (flip elem_of) (only parsing) : C_scope.
Notation "( X ∋)" := ((flip elem_of) X) (only parsing) : C_scope.
Notation "(∋ x )" := (λ X, X ∋ x) (only parsing) : C_scope.
Notation "X ∌ x" := (¬X ∋ x) (at level 80) : C_scope.
Notation "(∌)" := (λ X x, X ∌ x) (only parsing) : C_scope.
Notation "( X ∌)" := (λ x, X ∌ x) (only parsing) : C_scope.
Notation "(∌ x )" := (λ X, X ∌ x) (only parsing) : C_scope.

(* Misc lemmas *)

Lemma lookup_map_of_list_fmap {A B} `{FinMap K M}
  (f : K * A → K * B) (l: list (K * A)) i :
  (∀ x, ((f x).1) = x.1) →
  map_of_list (f <$> l) !! i = (λ x, (f (i, x)).2) <$> ((map_of_list l) !! i).
Proof.
  intros Hf.
  induction l as [|[i_ x_] l_ IH].
  - by rewrite !lookup_empty.
  - rewrite /= Hf.
    destruct (i_, x_) eqn:Heqa; inversion Heqa; subst; clear Heqa.
    destruct (decide (i = k)); subst.
    + rewrite !lookup_insert=>//.
    + rewrite !lookup_insert_ne=>//.
Qed.

Instance left_id_equiv_eq `{A, !LeftId (=) z R, Equiv A} `{!Reflexive (≡)} : LeftId (≡) z R.
Proof.
  intros ?.
  by setoid_rewrite (@left_id _).
Qed.

Instance JSL_subrel_Proper `{JoinSemiLattice A, Equiv A, Equivalence A (≡), @subrelation A (≡) (⊑)} : (∀ x: A, Proper ((≡) ==> impl) (@extension A _ x)).
Proof.
  intros ?????.
  by setoid_rewrite H5 in H6.
Qed.

Lemma NoDup_imap_fmap {A B C} (f: B → C) (g: nat → A → B) (l: list A) :
  (∀ i j x y, f (g i x) = f (g j y) → x = y) →
  NoDup l → NoDup (f <$> (imap g l)).
  intros Hinj Hl.
  apply NoDup_alt. 
  intros *.
  rewrite !list_lookup_fmap !list_lookup_imap.
  intros Hi Hj.
  destruct (l !! i) as [a|] eqn:Hf, (l !! j) as [b|] eqn:Hg=>//.
  inversion Hi as [Hi']; inversion Hj as [Hj']; subst.
  apply Hinj in Hj'; subst.
  by eapply NoDup_lookup.
Qed.

Lemma NoDup_imap {A B} (f: nat → A → B) (l: list A) :
  Inj (=) (=) (curry f) → NoDup l → NoDup (imap f l).
Proof.
  intros Hinj Hl.
  setoid_rewrite <- list_fmap_id.
  apply NoDup_imap_fmap; last done.
  cbv.
  intros * Heq.
  replace (f i x) with ((curry f) (i, x)) in Heq; last done.
  replace (f j y) with ((curry f) (j, y)) in Heq; last done.
  apply Hinj in Heq.
  by intuition congruence.
Qed.

Lemma NoDup_imap_map_of_list {A B} `{FinMap K M, Equiv B}
  (f: nat → A → K * B) (l: list A) (i: nat) (x: A) :
  (∀ i j x y, (f i x).1 = (f j y).1 → x = y) →
  NoDup l →
  (∃ j, f j <$> l !! j = f i <$> Some x) ↔ (map_of_list (imap f l) : M B) !! ((f i x).1) = Some ((f i x).2).
Proof.
  intros Hinj Hdup.
  apply (NoDup_imap_fmap fst f) in Hdup; last done.
  setoid_rewrite <- list_lookup_imap.
  setoid_rewrite <- elem_of_list_lookup.
  destruct (f i x).
  by apply elem_of_map_of_list.
Qed.

Lemma NoDup_imap_map_of_list' {A B} `{FinMap K M, Equiv B}
  (f: nat → A → K * B) (l: list A) (k: K) (y: B) :
  (∀ i j x y, (f i x).1 = (f j y).1 → x = y) →
  NoDup l →
  (∃ i x, l !! i = Some x ∧ (k, y) = f i x) ↔ (map_of_list (imap f l) : M B) !! k = Some y.
Proof.
  intros Hinj Hdup.
  apply (NoDup_imap_fmap fst f) in Hdup; last done.
  rewrite <- (elem_of_map_of_list (imap f l)); last done.
  rewrite elem_of_list_lookup.
  setoid_rewrite list_lookup_imap.
  by setoid_rewrite fmap_Some.
Qed.

(* Lemma NoDup_imap_map_of_list_equiv {A B} `{FinMap K M, EK: LeibnizEquiv K, EA: Equiv A, EB: Equiv B, Equivalence B EB}
  (f: nat → A → K * B) (l: list A) (i: nat) (x: A) :
  (∀ i j x y, (f i x).1 = (f j y).1 → x = y) →
  NoDup l →
  (map_of_list (imap f l) : M B) !! ((f i x).1) ≡ Some ((f i x).2) → (∃ j, @option_equiv _ (@prod_relation K B eq EB) (f j <$> l !! j) (f i <$> Some x)).
Proof.
  intros Hinj Hdup.
  pose (@prod_relation_equiv K (=) B EB _ _).
  (* destruct (f i x) as [k b] eqn:Heqf. *)
  simpl.
  (* rewrite Heqf. *)
  intros Hmap.
  (* replace b with ((f i x).2) in Hmap; last by rewrite Heqf.
  replace k with ((f i x).1) in Hmap; last by rewrite Heqf. *)
  apply (NoDup_imap_map_of_list) in Hmap=>//.
  assert (foo_equiv : Equiv (K * B)) by apply _.
  assert (bar_equivalence: LeibnizEquiv K) by apply _.
  destruct Hmap as [j Hmap].
  exists j.
  rewrite Hmap.
  (* rewrite -Heqf. *)
  setoid_rewrite fmap_Some_equiv.
  eauto.
Qed. *)
(*  exists x.
  split; last done.
  done.
  assert (f i <$> l !! i = f i <$> Some x → l !! i = Some x).
  {  intros ?. simpl in H9.
     apply fmap_Some in H9.
     destruct H9 as [x0 [Hl Hr]].
     destruct (f i x0) eqn:Heqf2.
     rewrite Heqf in Hr.
     inversion Hr.
     subst.
     assert (x = x0). { apply (Hinj i i _ _). intuition congruence. }
     by subst. }
  apply H9. clear H9.
  clear i0.
  clear bar_equivalence.
  clear foo_equiv.
  apply (NoDup_imap_map_of_list) in Hmap=>//.
  apply (NoDup_imap_fmap fst f) in Hdup; last done.
  
     
     
  rewrite fmap_Some.
  eapply elem_of_list_fmap.
  exists x.
  split; last first.

  
  setoid_rewrite 
  setoid_rewrite <- list_lookup_imap.
  setoid_rewrite list_lookup_imap.
  exists i.
  rewrite /equiv /option_equiv /equiv /prod_equiv /prod_relation.
  cbv.
  rewrite (leibniz_equiv (x0.1)).
  rewrite fmap_Some_equiv.
  Build_Equivalence (K * B) foo_equiv) as foo_equivalence.
  assert (foo_equivalence : @Build_Equivalence (K * B) foo_equiv).
  { apply prod_equiv.
    apply prod_equiv.
    apply prod_relation_equiv.
    apply prod_relation_equiv; apply _.
    apply _. }
          Defined.

  rewrite elem_of_map_of_list in Hmap.
  setoid_rewrite <- elem_of_list_lookup.
  rewrite elem_of_map_of_list; last done.
  by move ->.
Qed.*)

Lemma gmap_singleton_ext `{Countable K} `{JoinSemiLattice A}
  (m: gmap K A) i x :
  ({[ i := x ]}) ⊑ m ↔ (∃ y, m !! i = Some y ∧ x ⊑ y).
Proof.
  split.
  - intros Hsub.
    specialize (Hsub i).
    rewrite lookup_singleton in Hsub.
    destruct (m !! i); last done.
    by eexists.
  - intros Hsub.
    destruct Hsub as [y [Hsub Hext]].
    assert (JoinSemiLattice (gmap K A)) by apply _.
    intros j.
    destruct (decide (i = j)); subst; last by rewrite lookup_singleton_ne.
    rewrite lookup_singleton.
    by rewrite Hsub.
Qed.

Lemma gmap_singleton_ext_equiv `{Countable K} `{JoinSemiLattice A}
      `{Equiv A, Equivalence A (≡), @subrelation A (≡) (⊑)}
  (m: gmap K A) i x :
  ({[ i := x ]}) ⊑ m ↔ (∃ y, m !! i ≡ Some y ∧ x ⊑ y).
Proof.
  split.
  - intros Hsub.
    specialize (Hsub i).
    rewrite lookup_singleton in Hsub.
    destruct (m !! i); last done.
    by eexists.
  - intros Hsub.
    destruct Hsub as [y [Hsub Hext]].
    assert (JoinSemiLattice (gmap K A)) by apply _.
    intros j.
    destruct (decide (i = j)); subst; last by rewrite lookup_singleton_ne.
    rewrite lookup_singleton.
    by rewrite Hsub.
Qed.