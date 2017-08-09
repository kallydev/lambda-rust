From lrust.lifetime Require Export lifetime_sig.
Set Default Proof Using "Type".

Section view.
Context (View : viewT).

Canonical Structure ViewC := leibnizC View.

Instance view_valid : Valid View := λ _, True.
Instance view_pcore : PCore View := Some.
Instance view_op : Op View := join.

Lemma view_included (x y : View) : x ≼ y ↔ x ⊑ y.
Proof.
  split.
  - move=>[z ->]. apply semilattice_join_le_l.
  - move=>?. exists y. apply (anti_symm (⊑)), semilattice_join_lub=>//.
    apply semilattice_join_le_r.
Qed.

Definition view_ra_mixin : RAMixin View.
Proof.
  split; try apply _; try done.
  - intros ????[=->]. eauto.
  - intros ??[=->]. apply (anti_symm (⊑)), semilattice_join_le_r.
      by apply semilattice_join_lub.
  - intros ????[=->]. eauto.
Qed.

Canonical Structure ViewR := discreteR View view_ra_mixin.

Global Instance view_cmra_discrete : CMRADiscrete ViewR.
Proof. apply discrete_cmra_discrete. Qed.

Global Instance view_cmra_total : CMRATotal ViewR.
Proof. intros ?. eauto. Qed.
End view.

Lemma view_op_unfold {View : viewT} (x y : View) : (x ⋅ y) = (x ⊔ y).
Proof. done. Qed.

Lemma view_op_idem {View : viewT} (x : View) : (x ⋅ x) = x.
Proof.
  apply (anti_symm (⊑)).
  by apply semilattice_join_lub. by apply semilattice_join_le_r.
Qed.
