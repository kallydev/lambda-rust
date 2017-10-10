From iris.base_logic.lib Require Export iprop.

Class SqSubsetEq A := sqsubseteq: relation A.
Instance: Params (@sqsubseteq) 2.
Infix "⊑" := sqsubseteq (at level 70) : C_scope.
Notation "(⊑)" := sqsubseteq (only parsing) : C_scope.
Notation "( x ⊑)" := (sqsubseteq x) (only parsing) : C_scope.
Notation "(⊑ y )" := (λ x, sqsubseteq x y) (only parsing) : C_scope.

Class Meet A := meet: A → A → A.
Instance: Params (@meet) 2.
Infix "⊓" := meet (at level 40) : C_scope.

Class Join A := join: A → A → A.
Instance: Params (@join) 2.
Infix "⊔" := join (at level 50) : C_scope.
Notation "(⊔)" := join (only parsing) : C_scope.

(* This is assuming we use leibniz equality on views. Is that realistic? *)
Record viewT : Type := {
  view_ty :> Type;
  view_equiv : Equiv view_ty;
  view_le : SqSubsetEq view_ty;
  view_join : Join view_ty;
  view_unit : Unit view_ty;

  view_le_proper : Proper ((≡) ==> (≡) ==> iff) (⊑);
  view_join_proper : Proper ((≡) ==> (≡) ==> (≡)) (⊔);
  view_equiv_equivalence : Equivalence (≡);
  view_pre_order : PreOrder (⊑);
  view_le_antisym : AntiSymm (≡) (⊑);
  view_unit_le X : ε ⊑ X;
  view_join_le_l X Y : X ⊑ X ⊔ Y;
  view_join_le_r X Y : Y ⊑ X ⊔ Y;
  view_join_lub X Y Z : X ⊑ Z → Y ⊑ Z → X ⊔ Y ⊑ Z
}.
Arguments view_unit_le {_} _.
Arguments view_join_le_l {_} _ _.
Arguments view_join_le_r {_} _ _.
Arguments view_join_lub {_} _ _ _.
Existing Instances view_equiv view_le view_join view_unit view_le_proper
                   view_le_antisym view_join_proper view_equiv_equivalence
                   view_pre_order.
Implicit Types View : viewT.

Section View.
Context {View}.

Global Instance view_inhabited : Inhabited View.
Proof. exact (populate ε). Qed.
Global Instance view_join_assoc : @Assoc View (≡) (⊔).
Proof.
  intros ???; apply (anti_symm _); (repeat apply view_join_lub);
    (apply view_join_le_l || apply view_join_le_r ||
     etrans; (apply view_join_le_l + apply view_join_le_r)).
Qed.
Global Instance view_join_comm : @Comm View View (≡) (⊔).
Proof.
  intros ??; apply (anti_symm _); (repeat apply view_join_lub);
    (apply view_join_le_l || apply view_join_le_r).
Qed.
Global Instance view_join_empty_rightid : @RightId View (≡) ε (⊔).
Proof.
  intros ?; apply (anti_symm _), view_join_le_l.
  apply view_join_lub, view_unit_le=>//.
Qed.
Global Instance view_join_empty_lightid : @LeftId View (≡) ε (⊔).
Proof. intros ?. by rewrite (comm (⊔)) right_id. Qed.
Global Instance view_join_mono :
  Proper ((⊑) ==> (⊑) ==> (⊑)) (@join View _).
Proof.
  intros ??????. apply view_join_lub; (etrans; [done|]).
  apply view_join_le_l. apply view_join_le_r.
Qed.
Global Instance view_join_mono_flip :
  Proper (flip (⊑) ==> flip (⊑) ==> flip (⊑)) (@join View _).
Proof. solve_proper. Qed.
Lemma view_le_join_l (x y : View) : y ⊑ x → x ⊔ y ≡ x.
Proof.
  intros. eapply (anti_symm (⊑)). by apply view_join_lub.
  by apply view_join_le_l.
Qed.
Lemma view_le_join_r (x y : View) : x ⊑ y → x ⊔ y ≡ y.
Proof. intros. rewrite (comm (⊔)). by apply view_le_join_l. Qed.
Lemma view_join_idem (x : View) : x ⊔ x ≡ x.
Proof. by apply view_le_join_l. Qed.

Global Instance view_rewrite_relation : RewriteRelation (@sqsubseteq View _).
End View.

Notation Monotone := (Proper ((⊑) ==> (⊢))).

Definition vPropC View (Σ : gFunctors) :=
  @sigC (View -c> iProp Σ) Monotone.

Definition vProp View (Σ : gFunctors) : Type :=
  vPropC View Σ.
Definition vProp_proj {View Σ} : vProp View Σ → View → iProp Σ :=
  proj1_sig.
Coercion vProp_proj : vProp >-> Funclass.

Lemma vProp_equivI {View Σ} (P Q : vProp View Σ) :
  equiv (A:=iProp Σ) (P ≡ Q)%I (∀ V, P V ≡ Q V)%I.
Proof. by rewrite uPred.sig_equivI uPred.ofe_funC_equivI. Qed.

Instance vProp_mono {View Σ} (P : vProp View Σ) : Monotone P := proj2_sig P.
Instance vProp_mono' {View Σ} (P : vProp View Σ) :
  Proper (flip (⊑) ==> flip (⊢)) P.
Proof. solve_proper. Qed.
Instance vProp_proj_proper {View Σ} :
  Proper ((≡) ==> (≡) ==> (≡)) (@vProp_proj View Σ).
Proof.
  move=>?? EQ ?? ?. setoid_rewrite (EQ _).
  by apply (anti_symm _); apply vProp_mono; setoid_subst.
Qed.
(* This instance uses (=) for the equivalence over views. It is
   important not to use (≡) here, because otherwise this instance gets
   picked before vProp_proj_proper in typeclass search, which is not
   desired. *)
Instance vProp_proj_ne {View Σ} n :
  Proper ((dist n) ==> (=) ==> (dist n)) (@vProp_proj View Σ).
Proof. move=>?? EQ ?? ->. by setoid_rewrite (EQ _). Qed.

Definition obj {View Σ} (P : vProp View Σ) : iProp Σ := (∃ V, P V)%I.
Instance obj_ne {View Σ} : NonExpansive (@obj View Σ).
Proof. solve_proper. Qed.
Instance obj_proper {View Σ} : Proper ((≡) ==> (≡)) (@obj View Σ).
Proof. solve_proper. Qed.

Program Definition vProp_newer {View Σ} (V : View) : vProp View Σ :=
  λ V', ⌜V ⊑ V'⌝%I.
Next Obligation. solve_proper. Qed.

Program Definition vProp_const {View Σ} (P : iProp Σ) : vProp View Σ := λ _, P.
Instance vProp_const_ne {View Σ} : NonExpansive (@vProp_const View Σ).
Proof. solve_proper. Qed.
Instance vProp_const_proper {View Σ} : Proper ((≡) ==> (≡)) (@vProp_const View Σ).
Proof. apply ne_proper, _. Qed.

Instance vProp_inhabited View Σ : Inhabited (vProp View Σ).
Proof. exact (populate (vProp_const True%I)). Qed.

Program Definition vProp_sep {View Σ} (P Q : vProp View Σ) : vProp View Σ :=
  λ V, (P V ∗ Q V)%I.
Next Obligation. solve_proper. Qed.
Lemma vProp_sep_unfold {View Σ} P Q V : @vProp_sep View Σ P Q V ≡ (P V ∗ Q V)%I.
Proof. done. Qed.
Instance vProp_sep_ne {View Σ} : NonExpansive2 (@vProp_sep View Σ).
Proof. solve_proper. Qed.
Instance vProp_sep_proper {View Σ} : Proper ((≡) ==> (≡) ==> (≡)) (@vProp_sep View Σ).
Proof. apply ne_proper_2, _. Qed.
Instance vProp_sep_assoc {View Σ} : Assoc (≡) (@vProp_sep View Σ).
Proof. intros ????. by rewrite /= assoc. Qed.
Instance vProp_sep_comm {View Σ} : Comm (≡) (@vProp_sep View Σ).
Proof. intros ???. by rewrite /= comm. Qed.

Program Definition vProp_or {View Σ} (P Q : vProp View Σ) : vProp View Σ :=
  λ V, (P V ∨ Q V)%I.
Next Obligation. solve_proper. Qed.
Instance vProp_or_ne {View Σ} : NonExpansive2 (@vProp_or View Σ).
Proof. solve_proper. Qed.
Instance vProp_or_proper {View Σ} : Proper ((≡) ==> (≡) ==> (≡)) (@vProp_or View Σ).
Proof. apply ne_proper_2, _. Qed.
Instance vProp_or_assoc {View Σ} : Assoc (≡) (@vProp_or View Σ).
Proof. intros ????. by rewrite /= assoc. Qed.
Instance vProp_or_comm {View Σ} : Comm (≡) (@vProp_or View Σ).
Proof. intros ???. by rewrite /= comm. Qed.

Program Definition vProp_and {View Σ} (P Q : vProp View Σ) : vProp View Σ :=
  λ V, (P V ∧ Q V)%I.
Next Obligation. solve_proper. Qed.
Instance vProp_and_ne {View Σ} : NonExpansive2 (@vProp_and View Σ).
Proof. solve_proper. Qed.
Instance vProp_and_proper {View Σ} : Proper ((≡) ==> (≡) ==> (≡)) (@vProp_and View Σ).
Proof. apply ne_proper_2, _. Qed.
Instance vProp_and_assoc {View Σ} : Assoc (≡) (@vProp_and View Σ).
Proof. intros ????. by rewrite /= assoc. Qed.
Instance vProp_and_comm {View Σ} : Comm (≡) (@vProp_and View Σ).
Proof. intros ???. by rewrite /= comm. Qed.

Program Definition vProp_exist {View Σ} {A} (Φ : A → vProp View Σ) : vProp View Σ :=
  λ V, (∃ x, Φ x V)%I.
Next Obligation. solve_proper. Qed.
Instance vProp_exists_ne {View Σ A} n :
  Proper (pointwise_relation A (dist n) ==> (dist n)) (@vProp_exist View Σ A).
Proof. solve_proper. Qed.
Instance vProp_exists_proper {View Σ} :
  Proper (pointwise_relation A (≡) ==> (≡)) (@vProp_exist View Σ A).
Proof. solve_proper. Qed.

Program Definition vProp_later {View Σ} (P : vProp View Σ) : vProp View Σ :=
  λ V, (▷ P V)%I.
Next Obligation. solve_proper. Qed.
Instance vProp_later_ne {View Σ} : NonExpansive (@vProp_later View Σ).
Proof. solve_proper. Qed.
Instance vProp_later_proper {View Σ} : Proper ((≡) ==> (≡)) (@vProp_later View Σ).
Proof. solve_proper. Qed.

Program Definition vProp_restrict {View Σ} (P : vProp View Σ) (V : View) : vProp View Σ :=
  λ V', P (V ⊔ V').
Next Obligation. solve_proper. Qed.
Instance vProp_restrict_ne {View Σ} n :
  Proper ((dist n) ==> (=) ==> (dist n)) (@vProp_restrict View Σ).
Proof. solve_proper. Qed.
Instance vProp_restrict_proper {View Σ} :
  Proper ((≡) ==> (=) ==> (≡)) (@vProp_restrict View Σ).
Proof. solve_proper. Qed.
