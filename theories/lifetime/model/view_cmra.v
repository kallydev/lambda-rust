From lrust.lifetime Require Export lifetime_sig.
Set Default Proof Using "Type".

Section view.
Context (View : viewT).

Instance view_valid : Valid View := λ _, True.
Instance view_validN : ValidN View := λ _ _, True.
Instance view_pcore : PCore View := Some.
Instance view_op : Op View := join.

Lemma view_included (x y : View) : x ≼ y ↔ (x ⊑ y)%Qc.
Proof.
  split.
  - move=>[z ->]. apply join_le_l.
  - move=>?. exists y. apply (anti_symm (⊑)), join_lub=>//. apply join_le_r.
Qed.

(* FIXME : we would like to define this as an RA, but, even thoug it
   has to be discrete, the ofe on View need not be defined using
   discrete_dist, which is required for using RAMixin, *)
Definition view_cmra_mixin : CMRAMixin View.
Proof.
  split; try apply _; try done.
  - intros ????. by rewrite -!timeless_iff=>->.
  - intros ?????[=->]. eauto.
  - intros ??[=->]. apply (anti_symm (⊑)), join_le_r. by apply join_lub.
  - intros ????[=->]. eauto.
  - intros ???? _. rewrite -!timeless_iff. eauto.
Qed.

Canonical Structure viewR := (CMRAT View view_cmra_mixin).

Global Instance view_cmra_discrete : CMRADiscrete viewR.
Proof. split; [apply view_discrete|done]. Qed.

Global Instance view_cmra_total : CMRATotal viewR.
Proof. intros ?. eauto. Qed.
End view.

Lemma view_op_unfold (View : viewT) (x y : View) : (x ⋅ y) = (x ⊔ y).
Proof. done. Qed.
