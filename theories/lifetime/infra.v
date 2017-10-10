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

(* This is assuming we use leibniz equality on views. Is that realistic? *)
Class SemiLattice (A : Type) `{SqSubsetEq A, Join A, Unit A} : Prop := {
  semilattice_order :> PartialOrder (⊑);
  semilattice_unit X : ε ⊑ X;
  semilattice_join_le_l X Y : X ⊑ X ⊔ Y;
  semilattice_join_le_r X Y : Y ⊑ X ⊔ Y;
  semilattice_join_lub X Y Z : X ⊑ Z → Y ⊑ Z → X ⊔ Y ⊑ Z
}.
Instance semilattice_inhabited `{SemiLattice A} : Inhabited A.
Proof. exact (populate ε). Qed.
Instance semilattice_join_assoc `{SemiLattice A} : Assoc (=) join.
Proof.
  intros ???; apply (anti_symm _); (repeat apply semilattice_join_lub);
    (apply semilattice_join_le_l || apply semilattice_join_le_r ||
     etrans; (apply semilattice_join_le_l + apply semilattice_join_le_r)).
Qed.
Instance semilattice_join_comm `{SemiLattice A} : Comm (=) join.
Proof.
  intros ??; apply (anti_symm _); (repeat apply semilattice_join_lub);
    (apply semilattice_join_le_l || apply semilattice_join_le_r).
Qed.
Instance semilattice_join_empty_rightid `{SemiLattice A} : RightId (=) ε join.
Proof.
  intros ?; apply (anti_symm _), semilattice_join_le_l.
  apply semilattice_join_lub, semilattice_unit=>//.
Qed.
Instance semilattice_join_empty_lightid `{SemiLattice A} : LeftId (=) ε join.
Proof. intros ?. by rewrite (comm join) right_id. Qed.
Instance semilattice_join_proper `{SemiLattice A} :
  Proper ((⊑) ==> (⊑) ==> (⊑)) join.
Proof.
  intros ??????. apply semilattice_join_lub; (etrans; [done|]).
  apply semilattice_join_le_l. apply semilattice_join_le_r.
Qed.
Instance semilattice_join_proper_flip `{SemiLattice A} :
  Proper (flip (⊑) ==> flip (⊑) ==> flip (⊑)) join.
Proof. solve_proper. Qed.
Lemma semilattice_le_join_l `{SemiLattice A} x y : y ⊑ x → x ⊔ y = x.
Proof.
  intros. eapply (anti_symm (⊑)). by apply semilattice_join_lub.
  by apply semilattice_join_le_l.
Qed.
Lemma semilattice_le_join_r `{SemiLattice A} x y : x ⊑ y → x ⊔ y = y.
Proof. intros. rewrite (comm join). by apply semilattice_le_join_l. Qed.
Lemma semilattice_join_idem `{SemiLattice A} x : x ⊔ x = x.
Proof. by apply semilattice_le_join_l. Qed.

Record viewT : Type := {
  view_ty :> Type;
  view_order : SqSubsetEq view_ty;
  view_join : Join view_ty;
  view_empty : Unit view_ty;
  view_semilattice : SemiLattice view_ty
}.
Existing Instances view_order view_join view_empty view_semilattice.
Implicit Types View : viewT.

Instance view_rewrite_relation View : RewriteRelation (@sqsubseteq View _).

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
  Proper ((≡) ==> (=) ==> (≡)) (@vProp_proj View Σ).
Proof. move=>?? EQ ?? ->. apply EQ. Qed.
Instance vProp_proj_ne {View Σ} n :
  Proper ((dist n) ==> (=) ==> (dist n)) (@vProp_proj View Σ).
Proof. move=>?? EQ ?? ->. apply EQ. Qed.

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
