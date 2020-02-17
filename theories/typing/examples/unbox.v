(* Require Import Psatz.
Require Import Ring. *)
Require Import Field.
Require Import Field_theory.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth csum frac functions agree gmap cmra coPset.
From iris.bi Require Import fractional.
From iris.base_logic.lib Require Import auth cancelable_invariants na_invariants own.
From lrust.lifetime Require Import (*lifetime *) na_borrow.
From lrust.typing Require Import typing lib.panic.
From lrust.lang Require Import proofmode notation.
From stdpp Require Import gmap (*list option*) (*relations*) (*pretty*) pmap sets.
Set Default Proof Using "Type".

Add Field Qp_field : Qcanon.Qcft.

Section unbox.
  Context `{typeG Σ}.

  Definition unbox : val :=
    funrec: <> ["b"] :=
       let: "b'" := !"b" in let: "bx" := !"b'" in
       letalloc: "r" <- "bx" +ₗ #0 in
       delete [ #1; "b"] ;; return: ["r"].

  Lemma ubox_type :
    typed_val unbox (fn(∀ α, ∅; &uniq{α}(box(Π[int; int]))) → &uniq{α}int).
Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ϝl qϝl ret b). inv_vec b=>b. simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (b'); simpl_subst.
    iApply type_deref_uniq_own; [solve_typing..|]. iIntros (bx); simpl_subst.
    iApply type_letalloc_1; [solve_typing..|]. iIntros (r). simpl_subst.
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.
End unbox.

(* Desired proof rule: ∀ f, V(f) → ∃ T . (_,, T) # f

  cmra structure:
  
    (map, reserved)

     "lft"                  (tokens for reservation, representation = disj union)
    (pos ->fin Ag(gname)) × coPset

    Coq "invariant": dom(map) ## reserved (~reserved is infinite)

    The set of lifetimes/tokens already taken can be found from map domain.

    Invariant is part of the validity predicate...

      V(a ⋅ b) → V(a) ∧ V(b).
      (a₁ ∪ b₁) # (a₂ ∪ b₂) ⇒ a₁ # a₂ ∧ b₁ # b₂

      If we used a sigma, we'd have to go the other way, which would not work.

    Approach:
      (1) Update reserved to allocate inf. many tokens that you own
           ~~> ∃ T. [(-, T)]
   
      (1.5) Get fresh k ∈ T

      (2) Trade *one* (not infinitely many) token *of our choice* to allocate.

      To do this, update Iris dependency to get a stronger "strong allocation"
      that lets us not only choose a finite set *not* to be in, but also an infinite set
      *to* be in (this has already been done for the own predicate).

      Now, True ≡ own ε always works, in fact
           True ≡> own γ ε
      is guaranteed by the logic. *)

(*Notation "x ∉@{ B } X" := (¬x ∈@{B} X) (at level 80, only parsing) : stdpp_scope.
Notation "(∉@{ B } )" := (λ x X, x ∉@{B} X) (only parsing) : stdpp_scope.*)

Class Infinite A := {
  infinite_fresh :> Fresh A (list A);
  infinite_is_fresh (xs : list A) : fresh xs ∉ xs;
  infinite_fresh_Permutation :> Proper (@Permutation A ==> (=)) fresh;
}.

Arguments infinite_fresh : simpl never.


(*Class SemiSet A C `{ElemOf A C,
    Empty C, Singleton A C, Union C} : Prop := {
  not_elem_of_empty (x : A) : x ∉@{C} ∅;
  elem_of_singleton (x y : A) : x ∈@{C} {[ y ]} ↔ x = y;
  elem_of_union (X Y : C) (x : A) : x ∈ X ∪ Y ↔ x ∈ X ∨ x ∈ Y
}.*)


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
  Context (*`{SemiSet}*) `{SemiSet A C}.
  Implicit Types X Y : C.

  Lemma set_not_infinite_finite X : set_infinite X → set_finite X → False.
  Proof. apply pred_not_infinite_finite. Qed.

  (*Global Instance set_finite_subseteq :
    Proper (flip (⊆) ==> impl) (@set_finite A C _).
  Proof. intros X Y HX ?. eapply pred_finite_impl; set_solver. Qed.
  Global Instance set_finite_proper : Proper ((≡) ==> iff) (@set_finite A C _).
  Proof. intros X Y HX; apply exist_proper. by setoid_rewrite HX. Qed.

  Lemma empty_finite : set_finite (∅ : C).
  Proof. by ∃ []; intros ?; rewrite elem_of_empty. Qed.
  Lemma singleton_finite (x : A) : set_finite ({[ x ]} : C).
  Proof. ∃ [x]; intros y ->%elem_of_singleton; left. Qed.
  Lemma union_finite X Y : set_finite X → set_finite Y → set_finite (X ∪ Y).
  Proof.
    intros [lX ?] [lY ?]; ∃ (lX ++ lY); intros x.
    rewrite elem_of_union, elem_of_app; naive_solver.
  Qed.
  Lemma union_finite_inv_l X Y : set_finite (X ∪ Y) → set_finite X.
  Proof. intros [l ?]; ∃ l; set_solver. Qed.
  Lemma union_finite_inv_r X Y : set_finite (X ∪ Y) → set_finite Y.
  Proof. intros [l ?]; ∃ l; set_solver. Qed.*)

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
  Context `{(*Set_*)Set_ A C}.
  Implicit Types X Y : C.

  (*Lemma intersection_finite_l X Y : set_finite X → set_finite (X ∩ Y).
  Proof. intros [l ?]; ∃ l; intros x [??]%elem_of_intersection; auto. Qed.
  Lemma intersection_finite_r X Y : set_finite Y → set_finite (X ∩ Y).
  Proof. intros [l ?]; ∃ l; intros x [??]%elem_of_intersection; auto. Qed.
  Lemma difference_finite X Y : set_finite X → set_finite (X ∖ Y).
  Proof. intros [l ?]; ∃ l; intros x [??]%elem_of_difference; auto. Qed.
  Lemma difference_finite_inv X Y `{∀ x, Decision (x ∈ Y)} :
    set_finite Y → set_finite (X ∖ Y) → set_finite X.
  Proof.
    intros [l ?] [k ?]; ∃ (l ++ k).
    intros x ?; destruct (decide (x ∈ Y)); rewrite elem_of_app; set_solver.
  Qed.*)

  Lemma difference_infinite X Y :
    set_infinite X → set_finite Y → set_infinite (X ∖ Y).
  Proof using A C H H0 H1 H2 H3 H4 H5. intros Hinf [xs ?] xs'. destruct (Hinf (xs ++ xs')). set_solver. Qed.
End more_finite.

(* Program Definition inj_infinite `{Infinite A} {B}
    (f : A → B) (g : B → option A) (Hgf : ∀ x, g (f x) = Some x) :
  Infinite B := {| infinite_fresh := f ∘ fresh ∘ omap g |}.
Next Obligation.
  intros A ? B f g Hfg xs Hxs. (* simpl in ×. *)
  apply (infinite_is_fresh (omap g xs)), elem_of_list_omap; eauto.
Qed.
Next Obligation.
  intros.
  Admitted.
  (* intros ???.
  unfold fresh; cbn.
  induction H0; cbn in *; try set_solver.
  
  done.
  done.
  simpl.
  destruct H.
  simpl.
  f_equiv.
  f_equiv.
  f_equiv.
1  pose proof (infinite_is_fresh (omap g x)).
  pose proof (infinite_is_fresh (omap g y)).
  rewrite {1}H0 in H1.
  rewrite /fresh /infinite_fresh.
  destruct H.
  simpl.
  solve_proper.
  pose proof (is_fresh x).
  
  
  simpl in *.
  simpl in *.
  simpl in *.
  unfold fresh.
  simpl.
  f_equiv.
  f_equiv.
  f_equiv.
  apply leibniz_equiv.
  f_equal.
  rewrite /infinite_fresh.
  destruct H; simpl.
  rewrite /infinite_fresh0.
  destruct infinite_fresh0.
  simpl.

  apply leibniz_equiv_iff in H0.
  apply equiv in H0.
  rewrite H0.
  solve_proper.
Qed.*) *)

Section search_infinite.
  Context {B} (f : nat → B) `{!Inj (=) (=) f, !EqDecision B}.

  Let R (xs : list B) (n1 n2 : nat) :=
    n2 < n1 ∧ (f (n1 - 1)) ∈ xs.
  Lemma search_infinite_step xs n : f n ∈ xs → R xs (1 + n) n.
  Proof. split; [lia|]. replace (1 + n - 1)%nat with n by lia; eauto. Qed.
  (* Lemma search_infinite_R_wf xs : wf (R xs).
  Proof.
    revert xs. assert (help : ∀ xs n n',
      Acc (R (filter (≠ f n') xs)) n → n' < n → Acc (R xs) n).
    { induction 1 as [n _ IH]. constructor; intros n2 [??]. apply IH; [|lia].
      split; [done|]. apply elem_of_list_filter; naive_solver lia. }
    intros xs. induction (well_founded_ltof _ length xs) as [xs _ IH].
    intros n1; constructor; intros n2 [Hn Hs].
    apply help with (n2 - 1)%nat; [|lia]. apply IH.
    (*eapply filter_length_lt; eauto.*)
  Admitted. *)

  Definition search_infinite_go (xs : list B) (n : nat)
      (go : ∀ n', R xs n' n → B) : B :=
    let x := f n in
    match decide (x ∈ xs) with
    | left Hx => go (S n) (search_infinite_step xs n Hx)
    | right _ => x
    end.

  (* Program Definition search_infinite : Infinite B := {|
    infinite_fresh xs :=
      Fix_F _ (search_infinite_go xs) (wf_guard 32 (search_infinite_R_wf xs) 0%nat)
  |}.
  Next Obligation.
    intros xs. unfold fresh.
    generalize 0 (wf_guard 32 (search_infinite_R_wf xs) 0%nat). revert xs.
    fix FIX 3; intros xs n [?]; simpl; unfold search_infinite_go at 1; simpl.
    destruct (decide _); auto.
  Admitted.
  Next Obligation.
    intros xs1 xs2 Hxs. unfold fresh.
    generalize (wf_guard 32 (search_infinite_R_wf xs1) 0%nat).
    generalize (wf_guard 32 (search_infinite_R_wf xs2) 0%nat). generalize 0%nat.
    fix FIX 2. intros n [acc1] [acc2]; simpl; unfold search_infinite_go.
    destruct (decide ( _ ∈ xs1)) as [H1|H1], (decide (_ ∈ xs2)) as [H2|H2]; auto.
    - destruct H2. by rewrite <-Hxs.
    - destruct H1. by rewrite Hxs.
  Qed. *)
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

(* Program Instance nat_infinite : Infinite nat :=
  max_infinite (Nat.max ∘ S%nat) 0%nat (<)%nat _ _ _ _.
Solve Obligations with (intros; simpl; lia).
Next Obligation. Admitted.
Next Obligation. Admitted.
Next Obligation. Admitted. *)

Program Instance N_infinite : Infinite N :=
  max_infinite (N.max ∘ N.succ) 0%N N.lt _ _ _ _.
Solve Obligations with (intros; simpl; lia).


Program Instance positive_infinite : Infinite positive :=
  max_infinite (Pos.max ∘ Pos.succ) 1%positive Pos.lt _ _ _ _.
Solve Obligations with (intros; simpl; lia).

Program Instance Z_infinite: Infinite Z :=
  max_infinite (Z.max ∘ Z.succ) 0%Z Z.lt _ _ _ _.
Solve Obligations with (intros; simpl; lia).

(* Instance option_infinite `{Infinite A} : Infinite (option A) :=
  inj_infinite Some id (λ _, eq_refl).

Instance sum_infinite_l `{Infinite A} {B} : Infinite (A + B) :=
  inj_infinite inl (maybe inl) (λ _, eq_refl).
Instance sum_infinite_r {A} `{Infinite B} : Infinite (A + B) :=
  inj_infinite inr (maybe inr) (λ _, eq_refl).

Instance prod_infinite_l `{Infinite A, Inhabited B} : Infinite (A * B) :=
  inj_infinite (,inhabitant) (Some ∘ fst) (λ _, eq_refl).
Instance prod_infinite_r `{Inhabited A, Infinite B} : Infinite (A * B) :=
  inj_infinite (inhabitant,) (Some ∘ snd) (λ _, eq_refl).

Program Instance list_infinite `{Inhabited A} : Infinite (list A) := {|
  infinite_fresh xxs := replicate (fresh (length <$> xxs)) inhabitant
|}.
Next Obligation.
  intros A ? xs ?. destruct (infinite_is_fresh (length <$> xs)).
  apply elem_of_list_fmap. eexists; split; [|done].
  unfold fresh. by rewrite replicate_length.
Qed.
Next Obligation. unfold fresh. by intros A ? xs1 xs2 ->. Qed. *)

(* Program Instance string_infinite : Infinite string :=
  search_infinite pretty. *)
Section option_and_list_to_set.
  Context `{(*SemiSet*)SemiSet A C}.
  Implicit Types l : list A.

  (* Lemma elem_of_option_to_set (x : A) mx: x ∈ option_to_set (C:=C) mx ↔ mx = Some x.
  Proof. destruct mx; set_solver. Qed.
  Lemma not_elem_of_option_to_set (x : A) mx: x ∉ option_to_set (C:=C) mx ↔ mx ≠ Some x.
  Proof. by rewrite elem_of_option_to_set. Qed. *)

  Lemma elem_of_list_to_set (x : A) l : x ∈ list_to_set (C:=C) l ↔ x ∈ l.
  Proof using A C H H0 H1 H2 H3.
    split.
    - induction l; simpl; [by rewrite elem_of_empty|].
      rewrite elem_of_union elem_of_singleton; intros [->|?]; constructor; auto.
    - induction 1; simpl; rewrite elem_of_union elem_of_singleton; auto.
  Qed.
  Lemma not_elem_of_list_to_set (x : A) l : x ∉ list_to_set (C:=C) l ↔ x ∉ l.
  Proof using A C H H0 H1 H2 H3. by rewrite elem_of_list_to_set. Qed.

  (* Global Instance set_unfold_option_to_set (mx : option A) x :
    SetUnfoldElemOf x (option_to_set (C:=C) mx) (mx = Some x).
  Proof. constructor; apply elem_of_option_to_set. Qed.*)
  (* Global Instance set_unfold_list_to_set (l : list A) x (P : list A → Prop) :
    SetUnfoldElemOf x l P → SetUnfoldElemOf x (list_to_set (C:=C) l) P.
  Proof. constructor. by rewrite elem_of_list_to_set, (set_unfold (x ∈ l) P). Qed. *)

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

(* Axiom own_alloc_strong' : ∀ `{Hin: inG Σ A} a (P : gname → Prop),
  pred_infinite P →
  ✓ a → (|==> ∃ γ, ⌜P γ⌝ ∧ own γ a)%I. *)


  Lemma coPset_top_infinite : set_infinite (⊤ : coPset).
  Proof.
    intros xs.
    pose proof (infinite_is_fresh xs).
    pose proof (coPset_top_subseteq {[fresh xs]}).
    naive_solver.
  Qed.

  (* Lemma disjoint_difference_l `{Set_ A C} (X Y Z : C) : Y ⊆ Z → X ∖ Z ## Y.
  Proof.
    set_solver.
  Qed. *)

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
          exists (i~0)%positive; split.  (*last by intuition congruence.*)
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
          exists (i~1)%positive; split.  (*last by intuition congruence.*)
          rewrite /elem_of /coPset_elem_of/ coPset_elem_of_raw.
          cbn.
          fold coPset_elem_of_raw.
          destruct IHr as [??].
          by rewrite /elem_of /coPset_elem_of /= in H0.
          setoid_rewrite elem_of_list_omap in IHr.
          destruct IHr; eauto.
    Qed.

  (* Lemma coPset_l_infinite X : set_infinite (coPset_l X) → set_infinite X.
  Proof.
    rewrite !coPset_infinite_spec.
    destruct X as [t Ht]; simpl; clear Ht.
    induction t as [[]|]; simpl; rewrite ?coPset_finite_node ?andb_True; tauto.
  Qed.
  Lemma coPset_r_infinite X : set_infinite (coPset_r X) → set_infinite X.
  Proof.
    rewrite !coPset_infinite_spec; destruct X as [t Ht]; simpl; clear Ht.
    induction t as [[]|]; simpl; rewrite ?coPset_finite_node ?andb_True; tauto.
  Qed. *)

  (* Lemma coPset_lr_infinite X : set_infinite X → set_infinite (coPset_l X) ∨ set_infinite (coPset_r X).
  Proof.
    rewrite !coPset_infinite_spec; destruct X as [t Ht]; simpl; clear Ht.
    induction t as [[]|]; simpl; rewrite ?coPset_finite_node ?andb_True; tauto.
  Qed.*)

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
  Instance gsingleton_pcore : PCore gsingleton := _ : (PCore gsingleton). (*@prod_pcore (gmapR _ _) _. (*PCore gsingleton).*)*)
  Instance gsingleton_op : Op gsingleton := _ : (Op gsingleton).

  (* Global Instance gsingleton_pers *)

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


  (* Definition gsingleton_included a1 a2 b1 b2 := prod_included ((a1, a2) : gsingleton) ((b1, b2) : gsingleton).
    prod_included (a1, a2) (b1, b2).
  Proof.
    split.
    - move=> [[Z|]]; simpl; try case_decide; set_solver.
    - intros (Z&->&?)%subseteq_disjoint_union_L.
      exists (CoPset Z). coPset_disj_solve.
  Qed. *)

  (*   Lemma coPset_disj_valid_inv_l X Y :
    ✓ (CoPset X ⋅ Y) → ∃ Y', Y = CoPset Y' ∧ X ## Y'.
  Proof. destruct Y; repeat (simpl || case_decide); by eauto. Qed.
  Lemma coPset_disj_union X Y : X ## Y → CoPset X ⋅ CoPset Y = CoPset (X ∪ Y).
  Proof. intros. by rewrite /= decide_True. Qed.
  Lemma coPset_disj_valid_op X Y : ✓ (CoPset X ⋅ CoPset Y) ↔ X ## Y.
  Proof. simpl. case_decide; by split. Qed. *)

  (* Definition mnat_op_max x y : x ⋅ y = x `max` y := eq_refl.
  Lemma mnat_included (x y : mnat) : x ≼ y ↔ x ≤ y.
  Proof.
    split.
    - intros [z ->]; unfold op, mnat_op; lia.
    - exists y. by symmetry; apply Nat.max_r.
  Qed. *)
  Lemma gsingleton_ra_mixin : @RAMixin  gsingleton (@prod_equiv _ (map_equiv) _ (eq)) _ _ _ .
  Proof.
    apply ra_total_mixin; try by eauto; try apply _.
    - solve_proper.
    - intros [x1 [x2|]] [y1 [y2|]] [Hxy1 Hxy2] [Hxv' Hxv]; try gsingleton_solve.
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
      (* rewrite /core /= /pcore /= /cmra_pcore /= /agree_pcore /=. *)
      assert (∃ z, map_equiv g0 (g ⋅ z)) by eauto.
      assert (c ≼ c0) by (unfold included; eauto).
      (* assert (∃ z, c0 ≡ (c ⋅ z)) by eauto.
      apply (cmra_pcore_mono in H1. *)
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
        (* by apply (intersection_finite_l _ (⊤ ∖ y2)) in Hy1. *)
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
             rewrite elem_of_gset_to_coPset.
             by rewrite dom_empty.
           + setoid_rewrite difference_empty.
             apply coPset_top_infinite.
             (* setoid_rewrite <- (coPset_top_subseteq (↑singletonN)).
             apply (nclose_infinite singletonN). *)
         - rewrite /pcore /cmra_pcore /= /gsingleton_pcore /cmra_pcore /= /prod_pcore /=.
           rewrite /pcore /cmra_pcore /= /agree_pcore.
           apply Some_proper.
           split; last done.
           intros i.
           by rewrite !lookup_omap !bind_with_Some.
  Qed.

  Canonical Structure gsingletonUR : ucmraT := UcmraT gsingleton gsingleton_ucmra_mixin.

  (* Definition gsingletonUR' : ucmraT :=
    discrete_funUR (λ i : { g : gsingleton & set_infinite g }, gsingletonR (projT1 i)). *)


  Global Instance gsingleton_core_id x : CoreId ((x, ε) : gsingleton).
  Proof. constructor.
         rewrite /pcore /cmra_pcore /= /agree_pcore /=.
         split; last done.
         intros i.
         rewrite /=.
         by rewrite !lookup_omap bind_with_Some.
  Qed.

  (* Canonical Structure gsingletonC : ofeT :=
    prodO (gmapO positive (agreeO positiveO)) coPset_disjO. *)

  (* Canonical Structure mnatR : cmraT := discreteR mnat mnat_ra_mixin. *)

  (* Definition 

  (prod (gmap positive (agree gname)) coPset_disj).
  Proof.
    apply (iso_ofe_mixin type_unpack).
    - split; [by destruct 1|by intros [[??] ?]; constructor].
    - split; [by destruct 1|by intros [[??] ?]; constructor].
  Qed.
  Canonical Structure typeC : ofeT := OfeT type type_ofe_mixin. *)

  Definition singleton_name : gname := 42%positive.

  Class singletonG Σ := SingletonG {
    singleton_inG :> inG Σ gsingletonR;
    (* singleton_name : gname; *)
  }.

  (* Class singletonPreG Σ := SingletonPreG {
    singleton_preG_inG :> inG Σ gsingletonR;
  (*lft_preG_box :> boxG Σ;
  alft_preG_inG :> inG Σ (authR alftUR);
  ilft_preG_inG :> inG Σ (authR ilftUR);
  lft_preG_bor_inG :> inG Σ (authR borUR);
  lft_preG_cnt_inG :> inG Σ (authR natUR);
  lft_preG_inh_inG :> inG Σ (authR inhUR);*)
  }. *)

  Definition singletonΣ : gFunctors :=
    #[GFunctor gsingletonR].

  (* Instance subG_singletonΣ {Σ} : subG singletonΣ Σ → singletonPreG Σ.
  Proof. solve_inG. Qed. *)

  Instance subG_singleton Σ K `{Countable K} :
    subG (singletonΣ) Σ → singletonG Σ.
  Proof. solve_inG. Qed.
  (*w
      (1) Update reserved to allocate inf. many tokens that you own
           ~~> ∃ T. [(-, T)]
*)
  Definition singleton_own `{singletonG Σ, Countable A} a γ := own singleton_name (({[ encode a := to_agree γ ]}, ε) : gsingleton).

  Global Instance singleton_own_persistent `{singletonG Σ, Countable A} a γ : Persistent (singleton_own a γ) := _.

  Lemma gsingleton_init' `{singletonG Σ} (*`{inG Σ A}(*E*)*) (x : gsingletonR):
    x ~~>: λ y, ∃ T : coPset, y = (x.1, (*x.2 ⋅ *)CoPset T) ∧ (set_infinite (⊤ ∖ T)).
  Proof.
    (* alloc_updateP_strong':
  ∀ (K : Type) (EqDecision0 : EqDecision K) (H : Countable K) (A : cmraT) 
    (H0 : Fresh K (gset K)),
    FreshSpec K (gset K)
    → ∀ (m : gmap K A) (x : A) (I : gset K),
        ✓ x → m ~~>: (λ m' : gmap K A, ∃ i : K, (i ∉ I) ∧ m' = <[i:=x]> m ∧ m !! i = None)
*)
    (* rewrite /cmra_updateP /=.
    rewrite /validN /cmra_validN /= /discrete_validN /=.
    rewrite /opM. *)
    intros n mz Hv.
    destruct x as [g0 c0].
    destruct mz as [[??]|]; rewrite /= in Hv.
    - (* change (x.1 ⋅ (g, c).1, x.2 ⋅ (g, c).2).2 with (x.2 ⋅ c) in Hv. *)
      (* change (g0, c0).2 with c0 in Hv. *)
      (* rewrite {1}/op {1}/cmra_op {1}/coPset_disjR {1}/coPset_disj_op in Hv. *)
      pose proof (cmra_valid_op_l _ _ Hv).
      pose proof (cmra_valid_op_r _ _ Hv).
      exists (g0, c0).
      split; last done.
      destruct H0 as [H0' H0].
      destruct H1 as [H1' H1].
      destruct c0 as [?|]; last done.
      destruct c as [?|]; last done.
      exists c0.
      destruct H0; eauto.
      (* rewrite {1}/op /cmra_op /gsingletonR /cmra_op /gsingleton_op /cmra_op /prodR /prod_op in Hv.
      change ((_, _)) with ((g0 ⋅ g, CoPset c0 ⋅ CoPset c)) in Hv.
      rewrite {2}/op /cmra_op /coPset_disjR /coPset_disj_op in Hv.
      destruct (decide (c0 ## c)); last done.
      destruct H0; eauto. *)
      (* exists c0.
      simpl in *.
      by destruct H0. *)
      (* eauto.
      done.
      eauto.
      destruct (coPset_split _ (proj2 Hv)) as [x [y [Hfeq [Hvxy [Hfx Hfy]]]]].
      apply leibniz_equiv_iff, disjoint_intersection in Hvxy.
      simpl.
      exists ((g0, CoPset (x ∖ (gset_to_coPset (dom _ (g0)))))).
      = x ∪ y).
      assert ((⊤ ∖ (c0 ∪ c) : coPset) = (⊤ ∖ (c0 ∪ c)) ∖ x ∪ (⊤ ∖ (c0 ∪ c)) ∖ y).
      { rewrite Hfeq.
        apply leibniz_equiv.
        rewrite difference_union_distr_l (difference_disjoint y x); last done.
        rewrite difference_union_distr_l (difference_disjoint x y); last done.
        rewrite !difference_diag left_id right_id.
        set_solver. }
      apply leibniz_equiv_iff in Hfeq.
      setoid_rewrite difference_union_distr_r in Hfeq.
      setoid_rewrite -Hfeq.
      pose proof (intersection_finite_r).
      rewrite intersection_finite_
      assert 
      setoid_rewrite <- difference_union_distr_l in Hfeq.
      assert ((⊤ ∖ (c0 ∪ c) : coPset) = (⊤ ∖ (c0 ∪ c)) ∖ x ∪ (⊤ ∖ (c0 ∪ c)) ∖ y).
      { rewrite Hfeq.
        apply leibniz_equiv.
        rewrite difference_union_distr_l (difference_disjoint y x); last done.
        rewrite difference_union_distr_l (difference_disjoint x y); last done.
        rewrite !difference_diag left_id right_id.
        set_solver. }
      assert (((c0 ∪ c) : coPset) = x ∖ (⊤(* ∖ (((c0 ∪ c)))*) ∖ (c0 ∪ c)) ∪ (y ∖ (⊤ ∖ (c0 ∪ c)))).
      {
        apply leibniz_equiv.
        apply (union_cancel_r _ _ ∅). (*(⊤ ∖ (c0 ∪ c))).*)
        set_solver.
        set_solver.
        rewrite !right_id.
        rewrite -difference_union_distr_l.
        rewrite -Hfeq.
        rewrite difference_difference.
        
        apply disjoint_intersection.
        rewrite -difference_union_distr_l.
        pose proof (coPset_top_subseteq (x ∪ y)).
        rewrite -Hfeq.
        rewrite difference_difference.
        rewrite difference_union_distr_r_L.
        
        rewrite -difference_union_distr_l.
        setoid_rewrite H1.

        set_solver.
        solve_ndisj.

        apply 
        (* rewrite Hfeq. *)
        apply leibniz_equiv.
        rewrite difference_union_distr_l (difference_disjoint x y); last done.
        rewrite difference_union_distr_r (difference_disjoint y x); last done.
        rewrite !difference_diag. left_id right_id.
        set_solver. }
       
        set_solver.
      (⊤ ∖ (x ∪ y ∩ ) ∩ (c0 ∪ c) ∖ y).
      {
        apply leibniz_equiv.
        rewrite Hfeq.
        apply (union_cancel_r _ _ (⊤ ∖ (c0 ∪ c))).
        set_solver.
        rewrite Hfeq.
        set_solver.
        
        solve_ndisj.
        apply leibniz_equiv_iff in Hfeq.
        setoid_rewrite difference_union_distr_r in Hfeq.
        apply (union_cancel_l_L (.
        setoid_rewrite difference_union_distr_r in Hfeq.
        setoid_rewrite <- difference_union_distr_r in Hfeq.
        setoid_rewrite disjoint_intersection in d.
        
        rewrite d in Hfeq.
        rewrite difference_empty in Hfeq.
        (*setoid_rewrite <- difference_difference_L in Hfeq.*)
        rewrite coPset_union.
        rewrite coPset_disj_union in Hfeq.
        
        rewrite Hfeq.
        rewrite -difference_union_distr_l_L.
        rewrite -difference_union_distr_r_L.
        rewrite -difference_intersect_distr_r.
        rewrite -difference_union_distr_r.
        rewrite -difference_union_distr_r_L.

        rewrite difference_union_distr_r.

        rewrite -difference_union_distr_r_L.
        rewrite -coPset_disj_union; last done.
        
        apply disjoint_intersection_L.
        rewrite -difference_union_distr_r_L.
        rewrite -Hfeq.
        rewrite difference_union_distr_r.
        f_equiv.
        apply difference_
        set_solver.
      simpl in *.
      rewrite Hfeq in Hv.

      apply prod_valid in Hv.
      rewrite /valid /gsingleton_valid in Hv.
      cbn iota in Hv.
      rewrite /gsingleton_op /cmra_op /prodR /prod_op in Hv.

      rewrite prod_valid.
      assert 
      destruct (coPset_split _ Hf) as [x [y [Hfeq [Hvxy [Hfx Hfy]]]]].

      rewrite -prod_op in Hv.
      rewrite /valid /gsingleton_valid {1}/op /cmra_op /gsingletonR /cmra_op in Hv.
      rewrite /gsingleton_op /cmra_op /prodR /prod_op in Hv.
      change ((_, _).2) with (CoPset c0 ⋅ CoPset c) in Hv.
      rewrite {1}/op /cmra_op /coPset_disjR /coPset_disj_op in Hv.
      destruct (decide (c0 ## c)); last done.
      destruct Hv as [Hv Hf].
      destruct (coPset_split _ Hf) as [x [y [Hfeq [Hvxy [Hfx Hfy]]]]].
      apply leibniz_equiv_iff, disjoint_intersection in Hvxy.
      
      split; eauto.

      (* + rewrite /=. admit.
      + intuition simpl. eauto. introseauto.
      first by exists (g0, CoPset c0); eauto.
      simpl in *.
      rewrite /valid /gsingleton_valid in Hv.
      rewrite {1}/op /cmra_op in Hv.
      rewrite /gsingletonR /cmra_op in Hv.
      rewrite /gsingleton_op /cmra_op /prodR /prod_op in Hv.
      rewrite /op /cmra_op /= in Hv.
      by destruct (decide (c0 ## c)). *) *)
    - exists (g0, c0).
      destruct Hv as [Hv' Hv].
      split; last done.
      destruct c0 as [?|]; last done.
      destruct Hv; eauto.
  Qed.

  Lemma gsingleton_init'' `{singletonG Σ} (*`{inG Σ A}(*E*)*) (x : gsingletonR):
    x ~~>: λ y, ∃ T : coPset, y = (x.1, (*x.2 ⋅ *)CoPset T) ∧ (set_infinite T).
  Proof.
    (* alloc_updateP_strong':
  ∀ (K : Type) (EqDecision0 : EqDecision K) (H : Countable K) (A : cmraT) 
    (H0 : Fresh K (gset K)),
    FreshSpec K (gset K)
    → ∀ (m : gmap K A) (x : A) (I : gset K),
        ✓ x → m ~~>: (λ m' : gmap K A, ∃ i : K, (i ∉ I) ∧ m' = <[i:=x]> m ∧ m !! i = None)
*)
    (* rewrite /cmra_updateP /=.
    rewrite /validN /cmra_validN /= /discrete_validN /=.
    rewrite /opM. *)
    intros n mz Hv.
    destruct x as [g0 c0].
    destruct mz as [[??]|]; rewrite /= in Hv.
    - (* change (x.1 ⋅ (g, c).1, x.2 ⋅ (g, c).2).2 with (x.2 ⋅ c) in Hv. *)
      (* change (g0, c0).2 with c0 in Hv. *)
      (* rewrite {1}/op {1}/cmra_op {1}/coPset_disjR {1}/coPset_disj_op in Hv. *)
      pose proof (cmra_valid_op_l _ _ Hv).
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
      (*simpl.*)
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
      (* exists ((g0, CoPset (c0 ⋅ c0'1)) : gsingleton).
      simpl.
      rewrite /validN /cmra_validN /= /discrete_validN /=.*)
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
      (* rewrite /op /cmra_op (*/= *)/gsingletonR /gsingleton_op /prodR /coPset_disjR /cmra_op /prod_op. *)
      rewrite {1}/op /cmra_op /coPset_disjR /coPset_disj_op. 
      destruct (decide (c0'1 ## c)); last by (clear -n0 Hinf1; set_solver).
      split.
      + change ((_, _).1) with (g0 ⋅ g).
        destruct (decide (c0 ## c)); last done.
        apply disjoint_union_r.
        split; last by eapply disjoint_union_r; apply (proj1 Hv).
        (*apply (disjoint_union_r _ c0'2).
        destruct H0.
        (* clear -d0 Hinf1 H1 H0. *)
        (* change (_, _).1 with g0 in H0.
        change (_, _).1 with g in H1. *)
        (*rewrite (comm _ c0'2).*)*)
        clear -Hinf1; set_solver.
        (*rewrite -Hinf1.
        clear.
        rewrite !dom_op.
        set_solver.
        pose proof (@disjoint_sym positive coPset coPset_elem_of coPset_empty _ _ set_semi_set).
        apply H.
        eapply disjoint_difference_l.
        pose proof (@union_subseteq_l positive coPset (coPset_elem_of) (coPset_empty) (coPset_singleton) (coPset_union)).
        apply union_subseteq_l.
        apply H0.

        change (fun _ _ => c) with c.
        rewrite (@disjoint_sym) 
        setoid_rewrite comm.
        pose proof (@union_subseteq_l positive coPset (coPset_elem_of) (coPset_empty) (coPset_singleton) (coPset_union)).
        apply (union_subseteq_l (C := coPset) (H3 := set_semi_set (Set_ := coPset_set))).
        set_solver.
        done.
        rewrite disjoint_intersection.
        (* rewrite coPset_op_union.
        set_solver.
        rewrite -Hinf1.
        rewrite (coPset_op_union _ c) in Hinf1.
        rewrite -Hinf1.
        
        
        set_solver. *)
        admit.*)
      + (* assert (((⊤ ∖ c0'1) ∩ (c0'1 ∪ c0'2)) ≡ (⊤ ∖ c0'1) ∩ c0'2) by set_solver.
        assert ((⊤ ∖ c0'1) ∩ c0'2 ≡ c0'2) by set_solver. *)
        eapply (set_infinite_subseteq); last by apply Hinf4.
        clear -Hinf1 Hinf2; set_solver.
        (* set_solver.
        pose proof ((H3 _ _ _ (gset_to_coPset_finite (dom (gset positive) (g0 ⋅ g))) Hinf4)).
        last by apply H6.
        rewrite Hinf1.
        assert (c0'2 ## c) by (clear -Hinf1; set_solver).

        { set_solver. eauto.
          
        rewrite -H5.
        rewrite difference_union_distr_r.
        rewrite -H5.
        rewrite difference_union_distr_r.

        apply difference_mono_l.
        rewrite difference_union_distr_r.
        rewrite difference_union_distr_r.
        apply intersection_mono_r.
        apply difference_mono_l.

        rewrite Hinf1.
        clear -

        rewrite difference_union_distr_r.
        rewrite -H5.
        eapply (set_infinite_subseteq); last by apply H6.
        rewrite !difference_union_distr_r.
        apply intersection_mono_r.
        apply difference_mono_l.
        
        rewr
        rewrite -H5.
        rewrite -H4.
        assert (⊤ ≡ c0'1 ∪ (⊤  ∖ c0'1)(
        

        set_solver.
        rewrite H4. H5.
      
      rewrite disjoint_intersection.
      
      rewrite -difference_union_distr_r.
      eapply union_infinite_l.

      rewrite 
      (*[|apply union_infinite_r].*)
      (*assert ((gset_to_coPset (dom _ g0)) ⋅ (gset_to_coPset (dom _ g)) ## (c0 ⋅ c0'1) ⋅ c).
      { *)
      rewrite cmra_op.

      rewrite coPset_infinite_spec -coPset_finite_spec.
      intros ?.
      apply union_finite in H3.
      Oinsetoid_rewrite <- union_finite.
      
      eauto.
      split.
      
      
      admit.
      eapply cmra_valid_included.
      simpl.
      assert ((gset_to_coPset (dom _ g0)) ⋅ (gset_to_coPset (dom _ g)) ## c0 ⋅ c0'1).
      { 

        simpl in H0.
        rewrite coPset_op_union
        rewrite coPset_
        intros i.
        rewrite elem_of_union !elem_of_gset_to_coPset.
        intros.
        
        rewrite -elem_of_to_gset. last by apply singleton_finite.
        rewrite -elem_of_union.

$      ## g, CoPset c)).
      split; last done.
      exists (c0 ⋅ c0'1).
      cbn.
      
      split; eauto.
      (* rewrite {1}/op /cmra_op /gsingletonR /cmra_op /gsingleton_op /cmra_op /prodR /prod_op in Hv.
      change ((_, _)) with ((g0 ⋅ g, CoPset c0 ⋅ CoPset c)) in Hv.
      rewrite {2}/op /cmra_op /coPset_disjR /coPset_disj_op in Hv.
      destruct (decide (c0 ## c)); last done.
      destruct H0; eauto. *)
      (* exists c0.
      simpl in *.
      by destruct H0. *)
      (* eauto.
      done.
      eauto.
      destruct (coPset_split _ (proj2 Hv)) as [x [y [Hfeq [Hvxy [Hfx Hfy]]]]].
      apply leibniz_equiv_iff, disjoint_intersection in Hvxy.
      simpl.
      exists ((g0, CoPset (x ∖ (gset_to_coPset (dom _ (g0)))))).
      = x ∪ y).
      assert ((⊤ ∖ (c0 ∪ c) : coPset) = (⊤ ∖ (c0 ∪ c)) ∖ x ∪ (⊤ ∖ (c0 ∪ c)) ∖ y).
      { rewrite Hfeq.
        apply leibniz_equiv.
        rewrite difference_union_distr_l (difference_disjoint y x); last done.
        rewrite difference_union_distr_l (difference_disjoint x y); last done.
        rewrite !difference_diag left_id right_id.
        set_solver. }
      apply leibniz_equiv_iff in Hfeq.
      setoid_rewrite difference_union_distr_r in Hfeq.
      setoid_rewrite -Hfeq.
      pose proof (intersection_finite_r).
      rewrite intersection_finite_
      assert 
      setoid_rewrite <- difference_union_distr_l in Hfeq.
      assert ((⊤ ∖ (c0 ∪ c) : coPset) = (⊤ ∖ (c0 ∪ c)) ∖ x ∪ (⊤ ∖ (c0 ∪ c)) ∖ y).
      { rewrite Hfeq.
        apply leibniz_equiv.
        rewrite difference_union_distr_l (difference_disjoint y x); last done.
        rewrite difference_union_distr_l (difference_disjoint x y); last done.
        rewrite !difference_diag left_id right_id.
        set_solver. }
      assert (((c0 ∪ c) : coPset) = x ∖ (⊤(* ∖ (((c0 ∪ c)))*) ∖ (c0 ∪ c)) ∪ (y ∖ (⊤ ∖ (c0 ∪ c)))).
      {
        apply leibniz_equiv.
        apply (union_cancel_r _ _ ∅). (*(⊤ ∖ (c0 ∪ c))).*)
        set_solver.
        set_solver.
        rewrite !right_id.
        rewrite -difference_union_distr_l.
        rewrite -Hfeq.
        rewrite difference_difference.
        
        apply disjoint_intersection.
        rewrite -difference_union_distr_l.
        pose proof (coPset_top_subseteq (x ∪ y)).
        rewrite -Hfeq.
        rewrite difference_difference.
        rewrite difference_union_distr_r_L.
        
        rewrite -difference_union_distr_l.
        setoid_rewrite H1.

        set_solver.
        solve_ndisj.

        apply 
        (* rewrite Hfeq. *)
        apply leibniz_equiv.
        rewrite difference_union_distr_l (difference_disjoint x y); last done.
        rewrite difference_union_distr_r (difference_disjoint y x); last done.
        rewrite !difference_diag. left_id right_id.
        set_solver. }
       
        set_solver.
      (⊤ ∖ (x ∪ y ∩ ) ∩ (c0 ∪ c) ∖ y).
      {
        apply leibniz_equiv.
        rewrite Hfeq.
        apply (union_cancel_r _ _ (⊤ ∖ (c0 ∪ c))).
        set_solver.
        rewrite Hfeq.
        set_solver.
        
        solve_ndisj.
        apply leibniz_equiv_iff in Hfeq.
        setoid_rewrite difference_union_distr_r in Hfeq.
        apply (union_cancel_l_L (.
        setoid_rewrite difference_union_distr_r in Hfeq.
        setoid_rewrite <- difference_union_distr_r in Hfeq.
        setoid_rewrite disjoint_intersection in d.
        
        rewrite d in Hfeq.
        rewrite difference_empty in Hfeq.
        (*setoid_rewrite <- difference_difference_L in Hfeq.*)
        rewrite coPset_union.
        rewrite coPset_disj_union in Hfeq.
        
        rewrite Hfeq.
        rewrite -difference_union_distr_l_L.
        rewrite -difference_union_distr_r_L.
        rewrite -difference_intersect_distr_r.
        rewrite -difference_union_distr_r.
        rewrite -difference_union_distr_r_L.

        rewrite difference_union_distr_r.

        rewrite -difference_union_distr_r_L.
        rewrite -coPset_disj_union; last done.
        
        apply disjoint_intersection_L.
        rewrite -difference_union_distr_r_L.
        rewrite -Hfeq.
        rewrite difference_union_distr_r.
        f_equiv.
        apply difference_
        set_solver.
      simpl in *.
      rewrite Hfeq in Hv.

      apply prod_valid in Hv.
      rewrite /valid /gsingleton_valid in Hv.
      cbn iota in Hv.
      rewrite /gsingleton_op /cmra_op /prodR /prod_op in Hv.

      rewrite prod_valid.
      assert 
      destruct (coPset_split _ Hf) as [x [y [Hfeq [Hvxy [Hfx Hfy]]]]].

      rewrite -prod_op in Hv.
      rewrite /valid /gsingleton_valid {1}/op /cmra_op /gsingletonR /cmra_op in Hv.
      rewrite /gsingleton_op /cmra_op /prodR /prod_op in Hv.
      change ((_, _).2) with (CoPset c0 ⋅ CoPset c) in Hv.
      rewrite {1}/op /cmra_op /coPset_disjR /coPset_disj_op in Hv.
      destruct (decide (c0 ## c)); last done.
      destruct Hv as [Hv Hf].
      destruct (coPset_split _ Hf) as [x [y [Hfeq [Hvxy [Hfx Hfy]]]]].
      apply leibniz_equiv_iff, disjoint_intersection in Hvxy.
      
      split; eauto.

      (* + rewrite /=. admit.
      + intuition simpl. eauto. introseauto.
      first by exists (g0, CoPset c0); eauto.
      simpl in *.
      rewrite /valid /gsingleton_valid in Hv.
      rewrite {1}/op /cmra_op in Hv.
      rewrite /gsingletonR /cmra_op in Hv.
      rewrite /gsingleton_op /cmra_op /prodR /prod_op in Hv.
      rewrite /op /cmra_op /= in Hv.
      by destruct (decide (c0 ## c)). *) *)*)
    - assert (∀ {X Y Z : coPset}, set_finite X → set_infinite (Y ∖ Z) → set_infinite (Y ∖ (X ∪ Z))) as H3.
      { clear.
        intros.
        rewrite (comm _ X Z).
        rewrite -difference_difference.
        by apply difference_infinite. }
      pose proof (coPset_split_infinite (⊤ ∖ (gset_to_coPset (dom (gset positive) g0))) (difference_infinite _ _ coPset_top_infinite (gset_to_coPset_finite _))) as [c0'1 [c0'2 (Hinf1 & Hinf2 & Hinf3 & Hinf4)]].
      exists ((g0, CoPset ((*c0 ⋅ *)c0'1)) : gsingleton).
      (* exists (g0, c0). *)
      rewrite /validN /cmra_validN /= /discrete_validN /=.
      rewrite /validN /cmra_validN /= /discrete_validN /= in Hv.
      split; first by exists ((*c0 ⋅ *)c0'1).
      destruct Hv as [Hv' Hv].
      split; first done.
      split; first by clear -Hinf1; set_solver.
      eapply (set_infinite_subseteq); last by apply Hinf4.
      clear -Hinf1 Hinf2; set_solver.
  Qed.

  Definition gsingleton_init `{singletonG Σ} (*`{inG Σ A}(*E*)*) :
    ε ~~>: λ (y : gsingleton), ∃ T, y = (ε, CoPset T) ∧ (set_infinite (T)) := gsingleton_init'' ε.


  Lemma own_gsingleton_unit `(singletonG Σ) (*`{inG Σ A}(*E*)*) :
    (|==> ∃ T, ⌜(set_infinite (T))⌝ ∧ own singleton_name ((ε, CoPset T) : gsingleton))%I.
  Proof.
    iMod (own_unit gsingletonUR singleton_name) as "Hown".
    iMod (own_updateP _ _ _ gsingleton_init with "Hown") as (y [T [? Hown]]) "Hown"; subst.
    by auto.
  Qed.


  Lemma gsingleton_insert_update `{singletonG Σ} (*`{inG Σ A}(*E*)*) (i : gname) j g0 c0 :
    (*x.1 !! i = None*)i ∈ c0 →
    ((g0, CoPset c0) : gsingleton) ~~>: λ (y : gsingleton),
    ∃ T, y = (<[i:=to_agree j]> g0, CoPset T) ∧ (set_infinite (⊤ ∖ T)).
  Proof.
    intros Hm.
    (*destruct x as [g0 c0].*)
    rewrite /cmra_updateP /=.
    rewrite /validN /cmra_validN /= /discrete_validN /=.
    rewrite /opM.
    intros _ mz Hv.
    destruct mz as [[??]|]; rewrite /= in Hv.
    - (* change (x.1 ⋅ (g, c).1, x.2 ⋅ (g, c).2).2 with (x.2 ⋅ c) in Hv. *)
      (* change (g0, c0).2 with c0 in Hv. *)
      (* rewrite {1}/op {1}/cmra_op {1}/coPset_disjR {1}/coPset_disj_op in Hv. *)
      pose proof (cmra_valid_op_l _ _ Hv).
      pose proof (cmra_valid_op_r _ _ Hv).
      destruct H0 as [H0' H0].
      destruct H1 as [H1' H1].
      rewrite {1}/op /cmra_op /gsingletonR /cmra_op /gsingleton_op /cmra_op /prodR /prod_op in Hv.
      change ((_, _)) with ((g0 ⋅ g, CoPset c0 ⋅ c)) in Hv.
      destruct Hv as [Hv' Hv].
      rewrite {2}/op /cmra_op /coPset_disjR /coPset_disj_op in Hv.
      (* destruct c0 as [?|]; last done. *)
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
    - (* rewrite {1}/op /cmra_op /gsingletonR /cmra_op /gsingleton_op /cmra_op /prodR /prod_op in Hv. *)
      (* change ((_, _)) with ((g0 ⋅ g, CoPset c0 ⋅ c)) in Hv. *)
      (*rewrite {2}/op /cmra_op /coPset_disjR /coPset_disj_op in Hv. *)
      (* destruct c0 as [?|]; last done. *)
      (* destruct c as [?|]; last done. *)
      (* destruct (decide (c0 ## c)); last done. *)
      exists ((<[i:=to_agree j]> g0, CoPset (c0 ∖ {[i]}))).
      destruct Hv as [Hv' Hv].
      assert (set_infinite (⊤ ∖ (c0 ∖ {[i]}))).
      { intros xs.
        pose proof ((proj2 Hv) (i::xs)) as [x H2].
        exists x.
        set_solver. }
      split; first eauto.
      rewrite /op /cmra_op /= /gsingleton_op /cmra_op /= /prod_op.
      (* change ((_, _)) with (<[i:=j]> g0, CoPset (c0 ∖ {[i]})). *)
      (* rewrite {2}/op /coPset_op /coPset_disjR /cmra_op /coPset_disj_op.
      destruct (decide (c0 ∖ {[i]} ## c)); last by set_solver. *)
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
      (* assert ((c0) ∖ {[i]} ≡ (c0 ∖ {[i]})) by set_solver.
      rewrite -H5. *)
      assert (gset_to_coPset (dom (gset positive) (<[i:=to_agree j]> g0)) ≡ gset_to_coPset (dom (gset positive) (g0)) ∪ {[i]}).
      { intros x.
        rewrite elem_of_union !elem_of_gset_to_coPset.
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
        (* rewrite !dom_op. *)
        rewrite dom_insert_L.
        clear.
        set_solver. }
      rewrite H5.
      pose proof (proj1 Hv).
      change ((_, _).1) with (g0) in H6.
      clear -H6 Hm.
      set_solver.
      (*simpl in H9.
      rewrite disjoint_intersection.
      set_solver.
        done.
        rewrite elem_of_union.
        rewrite !elem_of_dom.
        rewrite gset.gset_op_union.
        rewrite !lookup_op.
        rewrite -insert_union_l.
          apply singleton_finite.
          eauto.
          !elem_of_singleton.
          rewrite /singleton /coPset_singleton /coPset_singleton_raw /=.
          cbv.
          rewrite /
          simpl.
          Set Printing All.
          apply leibniz_equiv_iff.
          cbv.
          reflexivity.
          cbv.
          intros x.
          reflexivity.
          destruct 
          rewrite /to_gset /=.
          simpl.
        simpl.

        rewrite 
        rewrite -(elem_of_union (dom (gset positive) (g0 ⋅ g)) {[i]} x).
        revert x.
        eapply elem_of_equiv.
        rewrite -elem_of.
        elem_of_coPset.
        change (∀ x, _) with ().
        split.
        admit.
        
        rewrite -elem_of_union.
        setoid_rewrite (elem_of_gset_to_coPset (dom (gset positive) (g0 ⋅ g))).
        set_solver.
      rewrite -dom_empty.
      apply (disjoint_union_l (C := coPset)
                                   (gset_to_coPset (dom (gset positive) (<[i:=j]> g0 ⋅ g)))).

      apply (disjoint_union_r (C := coPset)
                                   (gset_to_coPset (dom (gset positive) (<[i:=j]> g0 ⋅ g)))).

      set_solver.
      { set_solver.
        rewrite difference_union_distr_l. intros x.
        assert ({[i]} ## c) by set_solver.
        set_solver. }
      
      rewrite -elem_of_gset_to_coPset.
        
        rewrite singleton_union_difference.
      apply (disjoint_union_r (C := coPset)
                                   (gset_to_coPset (dom (gset positive) (<[i:=j]> g0 ⋅ g)))).
      apply disjoint_intersection.
      apply H5 in H6.
      specialize (H5 _ _ H6).
      setoid_rewrite <- H6.
      rewrite -H5.
      rewrite H6.
      
      specialize (H5 (c0 \ {i})).
      apply subseteq_disjoint_union.
      pose proof (singleton_union_difference (C := coPset)).

O      
c
      pose proof (disjoint_union_r (C := coPset)
                                   (gset_to_coPset (dom (gset positive) (<[i:=j]> g0 ⋅ g)))
                                   (c0 ∖ {[i]})
                                   (c)
                                   ).
      apply H4.
      split.
      apply disjoint_intersection.
      pose proof (disjoint_union_l (C := coPset)).
      apply difference_disjoint.
      intros x.
      rewrite elem_of_gset_to_coPset.
      intros.
      set_solver.

      apply difference
      pose proof (disjoint_union_l (C := coPsets).


      intros x.
      rewrite elem_of_gset_to_coPset.
      
      rewrite -H5.
      


      intros x.
      rewrite elem_of_gset_to_coPset.
      rewrite elem_of_dom.
      rewrite dom_insert.
      rewrite lookup_op.

      Ore
      
      intros x.
      rewrite elem_of_gset_to_coPset. 
      revert x.
      change (∀ x : positive, _) with ((dom (gset positive) (<[i:=j]> g0 ⋅ g)) ## c0 ∖ {[i]} ∪ c).

      destruct H0, H1, Hv.
      intros.
      specialize (H6 x).
      specialize (H0 x).
      specialize (H1 x).
      specialize (d x).
      specialize (d0 x).
      setoid_rewrite elem_of_gset_to_coPset in H8.
      setoid_rewrite elem_of_gset_to_coPset in H0.
      setoid_rewrite elem_of_gset_to_coPset in H1.
      setoid_rewrite elem_of_gset_to_coPset in H6.
      
      set_solver.
      intros Hx.
      
      


      

      simpl.
        eapply set_infinite_subseteq; last done.
        

        intros xs.
        apply (union_infinite_l _ _ H2). set_solver.
      simpl.
      

      rewrite -H3.
      rewrite -disjoint_union_r.
      assert (
      destruct (decide ((c0 ∪ {[i]}) ## c)).
      rewrite /valid /gsingleton_valid. /valid_op.
      simpl.
      first eauto.
      eauto.
      + exists (c0 ∪ {[i]} : coPset); eauto.
        split; first done.

        eauto.
        intros xs.
        pose proof ((proj2 H0) (i::xs)) as [x H2].
        exists x.
        set_solver.
      + simpl.
        c0 eauto.
        exists (c0 \ {[i]}); last done.
      split; first eauto.
      split; last done.
      destruct H0; eauto.

      exists (g0, c0).
      split; last done.
      exists c0.
      destruct H0; eauto.
      (* rewrite {1}/op /cmra_op /gsingletonR /cmra_op /gsingleton_op /cmra_op /prodR /prod_op in Hv.
      change ((_, _)) with ((g0 ⋅ g, CoPset c0 ⋅ CoPset c)) in Hv.
      rewrite {2}/op /cmra_op /coPset_disjR /coPset_disj_op in Hv.
      destruct (decide (c0 ## c)); last done.
      destruct H0; eauto. *)
      (* exists c0.
      simpl in *.
      by destruct H0. *)
      (* eauto.
      done.
      eauto.
      destruct (coPset_split _ (proj2 Hv)) as [x [y [Hfeq [Hvxy [Hfx Hfy]]]]].
      apply leibniz_equiv_iff, disjoint_intersection in Hvxy.
      simpl.
      exists ((g0, CoPset (x ∖ (gset_to_coPset (dom _ (g0)))))).
      = x ∪ y).
      assert ((⊤ ∖ (c0 ∪ c) : coPset) = (⊤ ∖ (c0 ∪ c)) ∖ x ∪ (⊤ ∖ (c0 ∪ c)) ∖ y).
      { rewrite Hfeq.
        apply leibniz_equiv.
        rewrite difference_union_distr_l (difference_disjoint y x); last done.
        rewrite difference_union_distr_l (difference_disjoint x y); last done.
        rewrite !difference_diag left_id right_id.
        set_solver. }
      apply leibniz_equiv_iff in Hfeq.
      setoid_rewrite difference_union_distr_r in Hfeq.
      setoid_rewrite -Hfeq.
      pose proof (intersection_finite_r).
      rewrite intersection_finite_
      assert 
      setoid_rewrite <- difference_union_distr_l in Hfeq.
      assert ((⊤ ∖ (c0 ∪ c) : coPset) = (⊤ ∖ (c0 ∪ c)) ∖ x ∪ (⊤ ∖ (c0 ∪ c)) ∖ y).
      { rewrite Hfeq.
        apply leibniz_equiv.
        rewrite difference_union_distr_l (difference_disjoint y x); last done.
        rewrite difference_union_distr_l (difference_disjoint x y); last done.
        rewrite !difference_diag left_id right_id.
        set_solver. }
      assert (((c0 ∪ c) : coPset) = x ∖ (⊤(* ∖ (((c0 ∪ c)))*) ∖ (c0 ∪ c)) ∪ (y ∖ (⊤ ∖ (c0 ∪ c)))).
      {
        apply leibniz_equiv.
        apply (union_cancel_r _ _ ∅). (*(⊤ ∖ (c0 ∪ c))).*)
        set_solver.
        set_solver.
        rewrite !right_id.
        rewrite -difference_union_distr_l.
        rewrite -Hfeq.
        rewrite difference_difference.
        
        apply disjoint_intersection.
        rewrite -difference_union_distr_l.
        pose proof (coPset_top_subseteq (x ∪ y)).
        rewrite -Hfeq.
        rewrite difference_difference.
        rewrite difference_union_distr_r_L.
        
        rewrite -difference_union_distr_l.
        setoid_rewrite H1.

        set_solver.
        solve_ndisj.

        apply 
        (* rewrite Hfeq. *)
        apply leibniz_equiv.
        rewrite difference_union_distr_l (difference_disjoint x y); last done.
        rewrite difference_union_distr_r (difference_disjoint y x); last done.
        rewrite !difference_diag. left_id right_id.
        set_solver. }
       
        set_solver.
      (⊤ ∖ (x ∪ y ∩ ) ∩ (c0 ∪ c) ∖ y).
      {
        apply leibniz_equiv.
        rewrite Hfeq.
        apply (union_cancel_r _ _ (⊤ ∖ (c0 ∪ c))).
        set_solver.
        rewrite Hfeq.
        set_solver.
        
        solve_ndisj.
        apply leibniz_equiv_iff in Hfeq.
        setoid_rewrite difference_union_distr_r in Hfeq.
        apply (union_cancel_l_L (.
        setoid_rewrite difference_union_distr_r in Hfeq.
        setoid_rewrite <- difference_union_distr_r in Hfeq.
        setoid_rewrite disjoint_intersection in d.
        
        rewrite d in Hfeq.
        rewrite difference_empty in Hfeq.
        (*setoid_rewrite <- difference_difference_L in Hfeq.*)
        rewrite coPset_union.
        rewrite coPset_disj_union in Hfeq.
        
        rewrite Hfeq.
        rewrite -difference_union_distr_l_L.
        rewrite -difference_union_distr_r_L.
        rewrite -difference_intersect_distr_r.
        rewrite -difference_union_distr_r.
        rewrite -difference_union_distr_r_L.

        rewrite difference_union_distr_r.

        rewrite -difference_union_distr_r_L.
        rewrite -coPset_disj_union; last done.
        
        apply disjoint_intersection_L.
        rewrite -difference_union_distr_r_L.
        rewrite -Hfeq.
        rewrite difference_union_distr_r.
        f_equiv.
        apply difference_
        set_solver.
      simpl in *.
      rewrite Hfeq in Hv.

      apply prod_valid in Hv.
      rewrite /valid /gsingleton_valid in Hv.
      cbn iota in Hv.
      rewrite /gsingleton_op /cmra_op /prodR /prod_op in Hv.

      rewrite prod_valid.
      assert 
      destruct (coPset_split _ Hf) as [x [y [Hfeq [Hvxy [Hfx Hfy]]]]].

      rewrite -prod_op in Hv.
      rewrite /valid /gsingleton_valid {1}/op /cmra_op /gsingletonR /cmra_op in Hv.
      rewrite /gsingleton_op /cmra_op /prodR /prod_op in Hv.
      change ((_, _).2) with (CoPset c0 ⋅ CoPset c) in Hv.
      rewrite {1}/op /cmra_op /coPset_disjR /coPset_disj_op in Hv.
      destruct (decide (c0 ## c)); last done.
      destruct Hv as [Hv Hf].
      destruct (coPset_split _ Hf) as [x [y [Hfeq [Hvxy [Hfx Hfy]]]]].
      apply leibniz_equiv_iff, disjoint_intersection in Hvxy.
      
      split; eauto.

      (* + rewrite /=. admit.
      + intuition simpl. eauto. introseauto.
      first by exists (g0, CoPset c0); eauto.
      simpl in *.
      rewrite /valid /gsingleton_valid in Hv.
      rewrite {1}/op /cmra_op in Hv.
      rewrite /gsingletonR /cmra_op in Hv.
      rewrite /gsingleton_op /cmra_op /prodR /prod_op in Hv.
      rewrite /op /cmra_op /= in Hv.
      by destruct (decide (c0 ## c)). *) *)
    - exists (g0, c0).
      split; last done.
      destruct c0 as [?|]; last done.
      destruct Hv; eauto.

    iMod (own_unit gsingletonUR singleton_name) as "Hown".
    iMod (own_updateP _ _ _ singleton_init with "Hown") as (y [T [? Hown]]) "Hown"; subst.
    by auto.*)
  Qed.

    (*iMod (own_update with "hown").

    (singleton_init).
    iMod (own_alloc_strong').
own_alloc_strong' : ∀ `{Hin: inG Σ A} a (P : gname → Prop),
      
  pred_infinite P →
  ✓ a → (|==> ∃ γ, ⌜P γ⌝ ∧ own γ a)%I.

  
      split; last done.
      simpl.
      eauto.
      
    rewrite /valid /gsingleton_valid in Hv.
    change (g,c).2 with c in Hv.
    destruct c as [|?]; last done.
    change (g,_).1 with g in Hv.
    destruct c.
    induction x.
    - 
    cbn iota in Hv.
    cbn iota in Hv.
    rewrite /iota.
    destruct x.2.
    rewrite /= in Hv.

    destruct 
    rewrite /valid /gsingleton_valid. 
    rewrite {1}/op /prod_op.

    intros _.
    intros mz Hv.
    intros mz.
    destruct mz as [[??]|]; rewrite /= in Hv.

    destruct mz as [?|].
    rewrite /=.
    
    intros _ [?|] Hv.
    
    iIntros.
    iMod (own_unit gsingletonUR singleton_name) as "Hown".

    iMod 
    iIntros.

    ∃ (y : _) (T : coPset_disj), x ~~> ((y, T) : gsingletonR).
  Proof.
    iMod (own_unit gsingletonUR singleton_name) as "Hown".

    destruct x.
    iExists.
    (|==> ∃ T : coPset_disj, own singleton_name ((ε, T) : gsingleton))%I.
  Proof.
    iIntros.
    iMod (own_unit gsingletonUR singleton_name) as "Hown".
    by iExists ε.
  Qed.

  Lemma singleton_update `(singletonG Σ) (*`{inG Σ A}(*E*)*) A:
    A 
    (|==> ∃ T : coPset_disj, own singleton_name ((ε, T) : gsingleton))%I.
  Proof.
    iIntros.
    iMod (own_unit gsingletonUR singleton_name) as "Hown".
    by iExists ε.
  Qed.
    pose proof (alloc_unit_singleton_update).
    assert (∃ T, a ).
    iMod (own_update _ _).
    iMod (own_update _ _ (({ singleton_name := α, CoPset (*(↑singletonN)*)⊤) : gsingleton) with (*"Hown"*)"Hown").

    iExists ε.
    done.
  Qed.
    iMod (own_update _ _ ((ε, CoPset (*(↑singletonN)*)⊤) : gsingleton) with (*"Hown"*)"Hown").
    { rewrite /cmra_update /=.
      rewrite /validN /cmra_validN /= /discrete_validN /=.
      intros _ [?|] Hv.
      admit.
      rewrite /=.
      rewrite /= in Hv.
      rewrite /=.
      rewrite /=.
      rewrite /valid /gsingleton_valid.
      change (((ε, CoPset ⊤).2)) with (CoPset ⊤).
      change (((ε, CoPset ⊤).1)) with (ε : gmap positive (agree gname)). 
      cbn iota.
      

      ⋅ (g, c).1, (ε, CoPset (↑singletonN)).2 ⋅ (g, c).2).2) with (CoPset (↑singletonN) ⋅ c : coPset_disjR).

      intros _ [?|].
      
      done. }

      

    iMod (own_update with "[]").


  Lemma singleton_init `(singletonG Σ) (*`{inG Σ A}(*E*)*):
    (*∃ (HsingletonG : singletonG Σ)*)(|==> ∃ T : coPset_disj, own singleton_name ((ε, T) : gsingletonR))%I.
  Proof.
    iIntros.
    (* iMod (own_unit gsingletonUR singleton_name) as "Hown". *)
    iMod (own_update _ _ ((ε, CoPset (↑singletonN)) : gsingleton) with (*"Hown"*)"[]").
    rewrite /cmra_update /=.
    rewrite /validN /cmra_validN /= /discrete_validN /=.
    iIntros (_ mz Hv).
    destruct mz as [[??]|]; rewrite /= in Hv.
    setoid_rewrite left_id in Hv; last by apply _.
    rewrite /opM.
    rewrite /valid /gsingleton_valid. 
    rewrite {1}/op /prod_op.
    rewrite /gsingletonR /cmra_op.
    rewrite /gsingleton_op /cmra_op /prodR /prod_op.
    change (((ε, CoPset (↑singletonN)).1 ⋅ (g, c).1, (ε, CoPset (↑singletonN)).2 ⋅ (g, c).2).2) with (CoPset (↑singletonN) ⋅ c : coPset_disjR).
    rewrite {1}/op /cmra_op /coPset_disjR /coPset_disj_op.
    destruct c as [c|]; last done.
    destruct (decide (↑singletonN ## c)); last simpl.
    admit.
    apply n.
    destruct Hv .
    cbn beta iota.
    rewrite 
    simpl in Hv.
    rewrite /= in Hv.
e   cbn beta iota.
    cbn iota.
    destruct c.
    /cmra_op.
    /cmra_op /gsingletonR /gsingleton_op.
    rewrite /prodR.
    rewrite /gmapR.
    rewrite /prod_ofe_mixin.
    rewrite /cmra_op.
    rewrite /gmapR.
    rewrite /coPset_disjR.
    rewrite /cmra_op.
    change (((ε, ↑singletonN) ⋅? mz).2) with ().
    cbv
    cbn iota.
    apply disjoint_empty_r.
    iIntros ?.
    rewrite /=.
    rewrite /= in Hv.
    rewrite validN.
    destruct Hv.
    rewrite /=.
    apply prod_update.


  (* Lemma singleton_init `(HsingletonPreG : @singletonPreG Σ) (*`{inG Σ A}(*E*)*):
    (*∃ (HsingletonG : singletonG Σ)*)singletonG Σ.
  Proof.
    
    apply own_unit.
    iMod own_alloc_empty.
    iMod (own_alloc ε) as (γ') "Ha"; first done.

    iMod (HsingletonG
        iMod (H0 a G) as (γ) "[% H]".
P*)
    

  Lemma singleton_init `(HsingletonPreG : @singletonPreG Σ) (*`{inG Σ A}(*E*)*):
    ∃ (HsingletonG : singletonG Σ) T, |==> own singleton_name (ε, T).
  Proof.
    iIntros.
           |==> own γ ε
           ~~> ∃ T. [(-, T)]

    ∀ E : coPset, ↑
    ∀ (*(A : cmraT) *)(P : K → A → iProp Σ),
    (∀ (a : A) (G : gset K), (|==> ∃ γ : K, ⌜γ ∉ G⌝ ∧ P γ a)%I) →
    (∀ (a : A) (G : gset K), ⌜valid a⌝ → (∀ (Hs : @singletonG Σ K Heq Hcount), |==> ∃ (Hs' : @singletonG Σ K Heq Hcount) (γ : gname) (γ' : K), ⌜γ' ∉ G⌝ ∧ ⌜γ ∉ dom (@singleton_inG _ _ _ _ Hs)⌝ ∧ @own Σ (singleton_stR Σ K) _ singleton_name (({[ γ' := to_agree (*(∃ γ', own γ' a : iProp Σ(*P γ a*)) ]} : gmapR K (agreeR (iProp Σ))*)γ ]}) : @singleton_stR Σ K Heq Hcount)(* ∧ own singleton_name a)%I*)))%I.
  Proof.
    iIntros.
    iMod (H0 a G) as (γ) "[% H]".
    iMod (own_alloc a) as (γ') "Ha"; first done.
    iMod (own_alloc ({[ γ := (*to_agree (∃ γ', own γ' a)%I*)to_agree γ']} : singleton_stR Σ K)) as (γa) "Hb".
    apply singleton_valid.
    rewrite /valid /cmra_valid /= /agree_valid /agreeR /to_agree /= /validN /agree_validN.
    done.
    iModIntro.
    (*iIntros (Hs).*)
    set (HsingletonG := SingletonG _ _ _ _ _ γa (*γi _*)). iExists HsingletonG.
    iExists γ'.
    iExists γ.
    rewrite own_update.
    iMod own_update.
    iSplitR; first done.
    done.
  Qed.


  Class singleton
Class singletonG Σ K `{Countable K} := SingletonG {
  singleton_inG :> inG Σ (gsingleton Σ K);
  (*singleton_setG :> inG Σ (prodR (gset.gset_disjUR K) (gset.gset_disjUR ));*)
  singleton_name : gname;
}.

Class singletonPreG Σ K `{Countable K} := SingletonPreG {
  singleton_preG_inG :> inG Σ (singleton_stR Σ K);
  (*lft_preG_box :> boxG Σ;
  alft_preG_inG :> inG Σ (authR alftUR);
  ilft_preG_inG :> inG Σ (authR ilftUR);
  lft_preG_bor_inG :> inG Σ (authR borUR);
  lft_preG_cnt_inG :> inG Σ (authR natUR);
  lft_preG_inh_inG :> inG Σ (authR inhUR);*)
}.*)

End gsingleton.

(* prodR coPset.coPset_disjR (gset.gset_disjR positive)) *)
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
(*Set Printing All.*)
(* own_def, iRes_singleton, iResUR) *)
(*
  We can already allocate from an infinite set of names.  But the point is to let us choose a
  name "at run time" and still end up agreeing on the correct gname.
*)
(*Definition singleton_stR (Σ : gFunctors) K `{Countable K} :=
  (*(prodR
     agreeR (discrete_funUR (λ i : gid Σ), )
     (discrete_funUR (λ i : gid Σ, gmapUR gname ((Σ i) (agreeR positiveR))))
     (agreeR positiveR)
     (*(gmapUR (coPset (agreeR positiveR)))*)).*)
  (*prodR (gmapR coPset.agreeR *)
  (*(prodR coPset.coPset_disjR (gset.gset_disjR positive))*)
  (*gmapUR positive (agreeR (laterO (iPreProp Σ)))*)
  (*agreeR (iPreProp Σ)*)
  gmapR K ((*agreeR (iPreProp Σ)*)agreeR (positiveR(*iProp Σ*)))
  (*agreeR (coPset.coPset_disjUR positiveR)*).

Class singletonG Σ K `{Countable K} := SingletonG {
  singleton_inG :> inG Σ (singleton_stR Σ K);
  (*singleton_setG :> inG Σ (prodR (gset.gset_disjUR K) (gset.gset_disjUR ));*)
  singleton_name : gname;
}.

Class singletonPreG Σ K `{Countable K} := SingletonPreG {
  singleton_preG_inG :> inG Σ (singleton_stR Σ K);
  (*lft_preG_box :> boxG Σ;
  alft_preG_inG :> inG Σ (authR alftUR);
  ilft_preG_inG :> inG Σ (authR ilftUR);
  lft_preG_bor_inG :> inG Σ (authR borUR);
  lft_preG_cnt_inG :> inG Σ (authR natUR);
  lft_preG_inh_inG :> inG Σ (authR inhUR);*)
}.

Definition singletonΣ Σ K `{Countable K} : gFunctors :=
  #[GFunctor (singleton_stR Σ K)].
Instance subG_ghostcellΣ {Σ K} `{Countable K} : subG (singletonΣ Σ K) Σ → singletonPreG Σ K.
Proof. solve_inG. Qed.
Instance subG_singletonPreG Σ K `{Countable K} :
  subG (singletonΣ Σ K) Σ → singletonPreG Σ K.
Proof. solve_inG. Qed.

Lemma singleton_init `(Heq : EqDecision K) `(Hcount : @Countable K Heq) `(HsingletonPreG : @singletonPreG Σ K Heq Hcount) `{inG Σ A}(*E*):
  ∀ (*(A : cmraT) *)(P : K → A → iProp Σ),
  (∀ (a : A) (G : gset K), (|==> ∃ γ : K, ⌜γ ∉ G⌝ ∧ P γ a)%I) →
  (∀ (a : A) (G : gset K), ⌜valid a⌝ → (∀ (Hs : @singletonG Σ K Heq Hcount), |==> ∃ (Hs' : @singletonG Σ K Heq Hcount) (γ : gname) (γ' : K), ⌜γ' ∉ G⌝ ∧ ⌜γ ∉ dom (@singleton_inG _ _ _ _ Hs)⌝ ∧ @own Σ (singleton_stR Σ K) _ singleton_name (({[ γ' := to_agree (*(∃ γ', own γ' a : iProp Σ(*P γ a*)) ]} : gmapR K (agreeR (iProp Σ))*)γ ]}) : @singleton_stR Σ K Heq Hcount)(* ∧ own singleton_name a)%I*)))%I.
Proof.
  iIntros.
  iMod (H0 a G) as (γ) "[% H]".
  iMod (own_alloc a) as (γ') "Ha"; first done.
  iMod (own_alloc ({[ γ := (*to_agree (∃ γ', own γ' a)%I*)to_agree γ']} : singleton_stR Σ K)) as (γa) "Hb".
  apply singleton_valid.
  rewrite /valid /cmra_valid /= /agree_valid /agreeR /to_agree /= /validN /agree_validN.
  done.
  iModIntro.
  (*iIntros (Hs).*)
  set (HsingletonG := SingletonG _ _ _ _ _ γa (*γi _*)). iExists HsingletonG.
  iExists γ'.
  iExists γ.
  rewrite own_update.
  iMod own_update.
  iSplitR; first done.
  done.
Qed.

  iExists .
  split.
  split.
  intros ?.
  iExists 
  rewrite -to_agree_uninjI.

  
  rewrite /=.
  intros n.
  gmap_valid.
  apply gmap_singleton_valid.

  iMod (own_alloc (to_agree {[ γ := a ]})) as (γa) "Ha".
  iMod (own_alloc (to_agree (ε : coPset.coPset_disjUR positiveR))) as (γa) "Ha".


  Print Module coPset.
  :w
     
 (∀ A, P A)
  (γ ∈ G) →
  (own γ a) -∗
  ∃ (_ : singletonG Σ) (γ' : gname), (own singleton_name (to_agree γ') ∗ own γ' a)%I.

Lemma singleton_init `{!singletonPreG Σ, inG Σ A} (*E*) (G : gset gname) (γ : gname) (a : A) :
  ∀ (K : Type) (A : cmraT) `(HC : Countable K) (a : A),
  (∀ (G : gset A), |==> ∃ γ : A, ⌜γ ∉ G⌝ ∧ P γ a)
  (∀ A, P A)
  (γ ∈ G) →
  (own γ a) -∗
  ∃ (_ : singletonG Σ) (γ' : gname), (own singleton_name (to_agree γ') ∗ own γ' a)%I.
  (*(*↑lftN ⊆ E → *)((*|={E}=> *)(*|==> *)∃ (_ : singletonG Σ) (γ : coPset.coPset_disjUR), own singleton_name (to_agree (γ : coPset.coPset_disjUR positiveR)))%I*)

    (*(*↑lftN ⊆ E → *)((*|={E}=> *)(*|==> *)∃ (_ : singletonG Σ) (γ : coPset.coPset_disjUR), own singleton_name (to_agree (γ : coPset.coPset_disjUR positiveR)))%I.*)
  Proof.
    iIntros.
    iApply bupd_plainly.
    iMod (own_alloc_strong (to_agree (*(γ : coPset.coPset_disjUR positiveR)*)γ) G) as (γa) "Ha".
    rewrite /=.

    iSplit.
    rewrite own_sep.
    iMod ().
    agreeRF
    iMod (own_alloc (to_agree (ε : coPset.coPset_disjUR positiveR))) as (γa) "Ha".
    done.
    (*iMod (own_alloc (to_agree γ)) as (γa) "Ha"; first done.*)
    set (HsingletonG := SingletonG _ _ γa (*γi _*)). iExists HsingletonG.
    (* iExists 1%positive. *)
    iModIntro.
    iPoseProof (to_agree_uninjI) as "Hp".
    iAssert ((∃ γ, ⌜γ ∉ G⌝ ∧ own γ a) ≡ C).
    iApply (plainly_intro (∃ γ : coPset.coPset_disjUR, to_agree γ ≡ ε)).
    
    rewrite plainly_alt_absorbing.

    rewrite to_agree_uninj.
    rewrite plainly_alt_absorbing.
    iPoseProof (to_agree_uninjI) as "Hp".
    iApply bi.internal_eq_iff.
    /iff
     
    iApply equiv_agreeI.
    iApply l/.
    Set Printing All.
    rewrite /equiv.
    f_equiv.
    split.
    iSplitL.
    iApply /


    intros.


Lemma singleton_init : `{singletonPreG Σ}
 *)
(* Axiom own_alloc_strong' : ∀ `{Hin: inG Σ A} a (P : gname → Prop),
  pred_infinite P →
  ✓ a → (|==> ∃ γ, ⌜P γ⌝ ∧ own γ a)%I. *)

Axiom lft_create_strong :
  ∀ {Σ : gFunctors} {H : invG Σ} {lftG : lftG Σ} (P : gname → Prop) (E : coPset),
  pred_infinite P →
  ↑lftN ⊆ E →
  lft_ctx ={E}=∗ ∃ κ : lft, ⌜P (encode κ)⌝ ∧ (1).[κ] ∗ □ ((1).[κ] ={↑lftN,∅}▷=∗ [†κ]).

Lemma decode_pred_infinite `{Countable A} (*(P : ∀ (A' : Type), (A' → Prop))*)
  {P : A → Prop} (*(Q : positive → Prop)*) :
  (*(∀ x, P (*A*) x → (Q (*positive *)(encode x)) →*)
  (* Inj (λ (A : Type) (B : Type), ∀ x, P A x = P B (decode x)) eq (P) → *)
  pred_infinite (P (*A*)) →
  pred_infinite ((*Q (*positive*)*)(λ x, default False (P <$> decode x))).
Proof.
  intros (*Hmap *)Hpred a.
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

(* Lemma choose_pred_infinite (P : A → Prop) :
  set_infinite P →
  (∀ x : lft, Decision (P x))
  set_infinite 
  (Countable : set_infinite P *)

(* Axiom Instance lft_infinite : Infinite lft. *)

(* Idea: if we can find a way to generate an infinite set of lifetimes on demand, we can
   form a bijection between positives and lifetimes.  Using this ordering, we then map
   the "first" positive in the ordering to 1, the "second" to 2, etc.  This approach will
   
   Then we simply take the "first n"
   posit
   positive satisfying 
Lemma lft_infinite_iProp `{lftPreG Σ, invG Σ} `{∀ x : positive, Decision (P x)} :
  pred_infinite P →
  { encode' & pred_infinite (λ (κ : lft), ∃ P', P (encode' κ) ↔ P' κ) }.
intros.
  (* pred_infinite (λ (P' : lft → Prop), (∃ x, P x} → ( ∃ κ', κ & P' κ )). *)
Proof.
  assert (set_finite P).
  intros.
  assert ().
  iStartProof.
  intros Hpred.
  simpl in Hpred.
  
  iIntros.
    (*(decode : (λ { κ & P' κ}, { κ & P κ }))*)
               
                pred_infinite (λ κ : lft, ∃ P' κ)
  ∃ encode' decode', (∀ x, decode' (encode
  (*(*iProp Σ :*) (|={↑lftN}=> ⌜(pred_infinite (λ κ : lft, (*∃ x, Some κ = decode x ∧  P x*)P (encode κ)))⌝ : iProp Σ)%I.*)
Proof.
  iIntros (HP).
  iStartProof.
  iMod (lft_init) as (HlftG) "#LFT". done.
  iIntros (a).
  (* pose proof (HP (map encode a)) as [x [HPx Helemx]]. *)
  (* pose proof (HP (map encode a)) as [x [HPx Helemx]].  *)
  pose proof (HP (map encode a)) as [x [HPx Helemx]].

  (* The trick is to construct a function that maps the provided encoding from lft to positive
     to one that actually hits the positive numbers that satisfy the predicate.

  *)

  destruct (decide (Forall (not ∘ P) (map encode a))).
  - iInduction (a) as [|] "IH".
    + simpl in f.
      pose proof (HP []) as [x [HPx Helemx]].
      exists (encode x).

      destrucet (xdiesctisd e (Px (.encodede static))).
      * iExists static.
        iPureIntro; set_solver.

      * i
      decide (P static).
      decide (P static).
      iExists static.
      iPureIntro.
      simpl in *.
      last set_solver.
    + iMod (lft_create _ _ with "LFT") as (κ) "[Hκ ?]".

      i
        by apply Exists_nil in e.
    + simpl in e.
      * apply Exists_inv in e.
        destruct e.
        { iExists a.
          iSplitL; last (try iPureIntro; set_solver).
        exists (encode x.
      destruct e.
      
      simpl in e.
      set_solver.
      done.
    induction e.
    + iPureIntro.
      iExists 
    rewrite /decide in H
    simpl in Hg. as [Hex|Hex].
  - destruct (decode (A := lft) x) as [y|].
    admit.

    destruct (decide (P (decode x))).
  - 
    apply Exists_inv in Hex.
    destruct Hex.
    + iExists (decode x).
    simpl in e.
  pose proof (set_infinite_subseteq (C := list lft) a).

  iInduction (a) as [|a al] "IH".
  - pose proof (HP []) as [x [HPx Helemx]]. 
    destruct (decode (A := lft) x) eqn:Hlft.
    + iExists l.
      iSplitL; last (iPureIntro; set_solver).
      by iExists x.
    + iMod (lft_create _ _ with "LFT") as (κ) "[Hκ ?]".
      iExists κ.
      destruct (decode κ).
      iExists (encode x).
      iSplitL; last (iPureIntro; set_solver).
  - 
    iExists x.
    iSplit; last done.
    split.
    simpl. 
    destruct (encode x) eqn:Henc.
    iExists (decode x).
    iMod (lft_create_strong _ _ pred_infinite_True with "LFT"). done.

  pose proof (set_infinite_subseteq (C := list lft) a).
  (* assert (P (encode x) ∧ x ∉ a ). *)
  iInduction (a) as [|a al] "IH".
  - 
    iMod (lft_create_strong _ _ pred_infinite_True with "LFT"). done.

  pose proof (HP (map encode a)) as [x [HPx Helemx]].
  destruct (decode (A := lft) x) eqn:Hx.
  admit.
  
  
  iExists (encode x).
  specialize ()
  iIntros (a b).
  iInduction a as [|hd tl] "IH".
  - iExists static. iPureIntro; set_solver.

  - 
  induction a.
  - iExists static. iPureIntro; set_solver.
  - iMod (lft_alloc_strong).
    iPureIntro. split; first done. set_solver. eauto. done.  auto. try done. right. 
  
  first solve_ndisj.
  iStartProof.
  iIntros.


Program Instance lft_infinite : Infinite lft.
Next Obligation.
  intros ?.
  iIntros.
  iMod lft_init.
  apply 
Next Obligation.
  max_infinite (Pos.max ∘ Pos.succ) 1%positive Pos.lt _ _ _ _.
Solve Obligations with (intros; simpl; lia). *)

Lemma encode_pred_infinite `{Countable A} (*(P : ∀ (A' : Type), (A' → Prop))*)
  {P : positive → Prop} (*(Q : positive → Prop)*) :
  (*(∀ x, P (*A*) x → (Q (*positive *)(encode x)) →*)
  (* Inj (λ (A : Type) (B : Type), ∀ x, P A x = P B (decode x)) eq (P) → *)
  pred_infinite (P (*A*)) →
  pred_infinite ((*Q (*positive*)*)(λ x, ∃ y, P y ∧ x = encode y)).
Proof.
  intros (*Hmap *)Hpred a.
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

(* Lemma encode_pred_infinite `{Countable A}  (*`{ElemOf positive C1} `{ElemOf A C2}*)(*(P : ∀ (A' : Type), (A' → Prop))*) (P : A → Prop) :
  (* (X : C1) *)
  (*(∀ x, P (*A*) x → (Q (*positive *)(encode x)) →*)
  (* Inj (λ (A : Type) (B : Type), ∀ x, P A x = P B (decode x)) eq (P) → *)
  pred_infinite P →
  (*set_infinite X →*)
  (*∀ (Hpred : set_infinite X(*A*)),*)
  pred_infinite (λ _: A, True) →
  pred_infinite (A := A) (λ x, (∃ y : positive, P x ∧ x = encode y) ∘ encode)
  (* pred_infinite (λ _: A, True) → *)
  (* pred_infinite (((λ x, default False (const (x ∈ X) <$> (decode x))) ∘ (encode))) *)
  (*pred_infinite (P ∘ encode)*)
  (*set_infinite (encode <$> X)*)
  (* pred_infinite (P ∘ encode) *)
(*((*Q (*positive*)*)(λ x : A, match x with None => True | Some y => P (encode y) (*(encode*) end))*).
Proof.
  intros Hinf a.
  pose proof (Hinf a) as [y [??]].
  by exists y.
  pose proof (Hinf (map decode (map encode a))).
  
  - simpl in *.
  pose proof (Hpred (map encode a)) as [x [??]].
  pose proof 
  exists (decode x).
  intros (*Hmap *)Hpred a.
  destruct (Hpred a) as [x [??]].
  exists x.
  simpl.
  rewrite decode_encode.
  simpl.
 split; last done.

  
  simpl.
  pose proof (Hpred (map encode a)) as [x [??]].
  destruct (decode x) as [c|] eqn:Heqx.
  - admit.
  - assert (Surj eq decode).
    { intros b.
      destruct b; last eauto.
      exists (encode a0).
      by rewrite (decode_encode). }
    pose proof (surj_cancel decode) as [g Hcancel].
    
    exists (g a).
    pose proof (@surj_cancel _ _ _ _ _ decode).
    
    setoid_rewrite decode_encode.
    simpl.
    exists (decode x).
    simpl.
$      admit.
      exists x.
      destruct (decode b) eqn:Heqb.
      admit.
      exists x.
      rewrite Heqx.
      
      
      admit.
      
      exists x.
  pose proof (Hpred (map encode a)) as [x [??]].
  setoid_rewrite decode_encode.
  simpl.
  

  pose proof (inj (Inj := encode_inj) _ (decode x) (Some c)).

  speciali
  induction a.
  - setoid_rewrite decode_encode.
    simpl in *.
    specialize (Hpred []) as [x [HP_x Helem_x]].
    destruct (Hpred (map encode a)) as [x [HP_x Helem_x]].
  simpl in *.
  in
  destruct (decode x)as [c|] eqn:Heqx.
  exists c.
  admit.
  exists c.
  exists x.
  setoid_rewrite decode_encode.
  simpl in *.

  
  simpl.
  
  simpl in *.
  setoid_rewrite decode_encode.
  simpl.
  exists c.
  pose proof (inj (Inj := encode_inj) _ (decode x) (Some c)).
  change (encode c ∈ X) with (default False (((λ x, x ∈ X) ∘ encode <$> (Some c)))).
  rewrite -H2; last by f_equal.
  rewrite option_fmap_compose.
  rewrite /fmap.

  simpl.
  
  simpl.
  
  (Inj := encode_inj (A := C1))).
  rewrite (inj (Inj := encode_inj (decode x) (Some c)) _ _ _).
  split; :w
            a
  setoid_rewrite elem_of_list_omap in H1.

  split; 
  
  simpl in *.
  rewrite -Helem_x.
  rewrite 

  exists c.

  simpl in *.
  
  simpl in *.
  exist

  .
  exists x.
  destr
  pose proof (Hpred (map encode a)) as [x [??]].
  exists (decode x).
  split.
  + destruct (decode (A := A) (encode (A := A) (x : positive))) eqn:He.
    * destruct (decode x); last done.
      simpl in *.
      rewrite decode_encode in He.
      exists a0. split; first done.  rewrite -decode_encode in He.
      rewrite /decode /encode /= in He.
      destruct H; simpl.
      rewrite decode_encode in He.
      simpl in *.
      erewrite countable.encode_inj; first done.
      rewrite /countable.encode /=.
      asert (encode (Some a0)) = Some x.
      rewrite countable.decode_encode.
  :w
     rewite /decode in He.
      rewrite encode_
      
      pose proof (encode_inj (decode (encode x)) (decode (encode a0))).
      rewrite decode_encode in H2.
      pose proof (decode_encode x).
      Set Printing All.
      rewrite (decode_encode (A := _) x) in H2.
 Set Printing All.
      rewrite H3 in H2.
      pose proof (decode_encode 
      rewrite decode_encode in H2.
      simpl in H2.
      rewrite (decode_encode (A := A) (option positive)) in H2.
      Set Printing All.
      pose 
      injection.
      He.
      apply decode_inj in He.
  + exists (encode a).
  setoid_rewrite elem_of_list_omap in H1.
  split.
  + by rewrite decode_encode.
  + intros ?.
    pose proof (decode_encode x).
    apply H1.
    by exists (encode x).

  assert (pred_infinite (λ x : option A, default False (P ∘ encode <$> x))).
  { intros xs.
    pose proof (Hpred (map encode xs)) as [x [??]].
    exists (decode x).
    rewrite option_fmap_compose.
    rewrite {2}/fmap /option_fmap /option_map /=.
    destruct (decode x) eqn:Heq.
    simpl.
    rewrite -Heq.
    split.
    admit.
    pose proof (elem_of_list_fmap_2 (encode) xs).
    setoid_rewrite (elem_of_list_fmap encode) in H1.
    intros ?.
    apply H1.
    exists (decode x).
    split; last done.
    rewrite 
    rewrite decode_encode.
    
    auto.
    split;
    split.

    simpl.
    simpl.
    rewrite decode_encode.
    pose proof (Hpred (map encode a)).
    
      as [y [??]].


  pose proof (Hpred (map encode a)) as [x [??]].
  setoid_rewrite elem_of_list_omap in H1.


    intros xs.
    done.
    pose proof (Hpred xs) as [y [??]].
    by exists y. }
    done.
    split; last done.
    simpl.
  pose proof (elem_of_list_fmap_1 encode a).
  destruct (decode x) eqn:Hdecode.
  admit.
  contradiction H1.
  pose proof (decode_encode x).
  pose proof (@pred_infinite_impl).
  
  (decode (encode x) = Some x).

  pose proof (elem_of_list_fmap_1). in H1.

  destruct (decode x) eqn:Hdecode.
  exists a0.
  pose proof (encode_inj (decode x) (Some a0)).
  split. simpl.
  admit.
  intros Hv.
  apply H1.
  pose proof (Inj_instance_6 (encode) (encode_inj)).
  specialize (H3 a).
  rewrite elem_of_list_fmap_1 in H1.
  apply elem_of_list in H1.

  rewrite encode_inj.
  pose proof (decode_encode a0).
  rewrite -Hdecode in H2.
`  rewrite decode
  
  rewrite decode_encode in H2.
  apply f_equal in H2.
  inversion H2; subst.
  
  
  rewrite decode_encode.
  admit.
  
  
  setoid_rewrite elem_of_list_omap in H1.
  split.
  + by rewrite decode_encode.
  + intros ?.
    pose proof (decode_encode x).
    apply H1.
    by exists (encode x).
Qed.

(*  specialize (Hpred (mjoin (M := ) a decode)). mapM (M := option) decode a)).
  (map encode a)).
  exists (map encode a).
  

Lemma encode_infinite `{Countable A} (P : ∀ (A' : Type), (A' → Prop) → Prop) (Q : P A) :
                       P B.
                       A' → B (: Proper (eq ==> P) encode.*)*)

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
  iExists κ(*, (CoPset T'')*).
  rewrite -{1}(right_id (A := gsingletonUR) _ _ (_, CoPset T'')) pair_op cmra_comm_L
          -pair_op own_op.
  by iDestruct "Hown" as "[$ _]".
  (* eauto.
  done.apply H1.

  pose proof (lft_create_strong).
  pose proof (own_alloc_strong).
  pose proof (lft_infinite).
  pose proof (pred_infinite_True (A := lft)).
  pose proof (pred_infinite 
  pose proof (set_infinite_subseteq H1).

  pose proof (decode_pred_infinite H0).
  pose proof (decode_pred_infinite H0).
  pose proof (encode_pred_infinite H0).
  (* pose proof (pred_infinite_impl _ (*(λ x : positive, default False ((λ x0 : positive, x0 ∈ ⊤ ∖ T) <$> decode x)) H1).*)*)
  iMod (lft_create_strong _ with "LFT"). apply H1.
  iMod (own_gsingleton_up *)
Qed.

  Lemma cinv_alloc_strong' `{cinvG Σ,invG Σ, singletonG Σ} (G : gset gname) E N (α : lft) :
    (*∀ γ, *)(*γ ∉ G → *)(|={E}=> (*∃ γ, ⌜ γ ∉ G ⌝ ∧ *)(*cinv_own γ 1 ∗ *)∀ P, ▷ P ={E}=∗ (*cinv N γ P*)(∃ P', □ ▷ (P ↔ P') ∗ inv N (P' ∨ ∃ γ, singleton_own α γ ∗ cinv_own γ 1)))%I.
  Proof.
    (* iMod (own_alloc_strong 1%Qp G) as (γ) "[Hfresh Hγ]"; first done. *)
    (*iExists (γ).*)
    (* iIntros (γ (*Hfresh*)). *)
    rewrite /cinv_own. iIntros "!>" (P) "HP".
    (*iIntros "!> {$Hγ $Hfresh}" (P) "HP".*)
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
      (*apply lft_incl_syntactic_glb.*)
      by iApply lft_intersect_mono.
    (* rewrite <-  (lft_incl_syntactic_glb κ κ' κ'').
    iPureIntro. 
    iPureIntro. apply lft_incl_syntactic_glb. by apply "Hκ'". by iApply "Hκ''". *)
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
    (*iApply lft_incl_syntactic_trans.
      by iApply lft_intersect_incl_l. by iApply "Hκ'".*)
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
     (*iApply lft_incl_trans.
      by iApply lft_intersect_incl_r. by iApply "Hκ'". *)
  
  Qed.

  Lemma lft_alive'_incl E L κ κ':
    lctx_lft_alive E L κ → lft_incl' E L κ κ' → lctx_lft_alive E L κ'.
  Proof.
    iIntros (Hal Hinc F qL ?) "#HE HL".
    iAssert (κ ⊑ κ')%I with "[#]" as "#Hincl". rewrite Hinc.
    iDestruct ("HL" with "HE") as "#?".
    done.
    (* by iApply lft_incl_syntactic_semantic. *)
    (*iDestruct "#HL" as "HL".*)
    (* iApply (Hinc with "HL HE"). *)
    iMod (Hal with "HE HL") as (q') "[Htok Hclose]". done.
    iMod (lft_incl_acc with "Hincl Htok") as (q'') "[Htok Hclose']". done.
    iExists q''. iIntros "{$Htok}!>Htok". iApply ("Hclose" with "[> -]").
    by iApply "Hclose'".
  Qed.

  (* Lemma elctx_sat_lft_incl E L E' κ κ' :
    lft_incl' E L κ κ' → elctx_sat E L E' → elctx_sat E L ((κ ⊑ₑ κ') :: E').
  Proof.
    iIntros (Hκκ' HE' qL) "HL".
    iDestruct (Hκκ' with "HL") as "#Hincl".
    iDestruct (HE' with "HL") as "#HE'".
    iClear "∗". iIntros "!# #HE". iSplit.
    - by iApply "Hincl".
    - by iApply "HE'".
  Qed. *)

Hint Resolve
     lft_incl'_relf lft_incl'_static lft_incl'_local'
     lft_incl'_external' lft_incl'_intersect
     lft_incl'_intersect_l lft_incl'_intersect_r
     (*elctx_sat_lft_incl'*)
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

Definition ghostcell'_stR (*Σ*) :=
  (*gmapUR gname *)(optionUR (csumR (exclR unitO)
                                    ((*prodR*) (*(agreeR ((*prodO*) lftC (*boolO*)(*(iProp Σ)*)))*)
                                           (prodR (agreeR lftC) fracR)))).
Class ghostcell'G Σ := Ghostcell'G {
  ghostcell'_inG :> inG Σ (authR (ghostcell'_stR (*Σ*)));
  ghostbor'_inG :> inG Σ (authR ((*optionUR unitR)*)optionUR (csumR (exclR unitO)
                                                                    (agreeR lftC))));
}.
Definition ghostcell'Σ (*Σ*) : gFunctors :=
  #[GFunctor (authR (ghostcell'_stR (*Σ*))); GFunctor (authR ((*(optionUR unitR)*)optionUR (csumR (exclR unitO) (agreeR lftC))))].
Instance subG_ghostcell'Σ {Σ} : subG (ghostcell'Σ (*Σ*)) Σ → ghostcell'G Σ.
Proof. solve_inG. Qed.

Definition ghostcell'_st (*{Σ}*) := (*option*) (*gmap gname *)(option (option ((*(lft(* * *)(*Datatypes.bool*)(*(iProp Σ)*)) * *) (lft * frac))))%type.

Definition ghostcell'_st_to_R (*{Σ}*) (st : ghostcell'_st) : ghostcell'_stR (*Σ*) :=
  (option_bind _ _ (λ s, Some (match s with
                               | None => Cinl (Excl ())
                               | Some p => Cinr ((to_agree p.1, p.2)(*p*))
                               end))) (*<$>*) st.

Coercion ghostcell'_st_to_R : ghostcell'_st >-> ucmra_car.

(*Global Instance fupd_timeless `{invG Σ} (E : coPset) (P : iProp Σ) : Timeless P → Timeless (|={E}=> P)%I.
Proof.
  rewrite /Timeless.
  iIntros (Ht) "H".
  (* rewrite bi.later_exist_false. *)
  (* iApply fupd_except_0.
  iApply except_0_fupd.
  iApply fupd_except_0. *)
  rewrite bi.later_false_em.
  (* rewrite except_0_fupd. *)
  iDestruct "H" as "[#?|?]".
  - rewrite /sbi_except_0.
    by iLeft.
  - rewrite /sbi_except_0.
  iRight.
  iAssert (▷ P ).
  done.
  ileft.
  simpl.
  apply _.*)


Section ghostcell'.
  Context `{typeG Σ, cinvG Σ, ghostcell'G Σ, singletonG Σ}.

    (* Definition ghostcell'_inv tid (l : loc) (γ : gname) (β : lft) (α : lft) ty : iProp Σ :=
    (∃ st : optionUR unitR, (*l ↦ #(Z_of_refcell_st st) ∗ *)own γ (● (*(ghostcell'_st_to_R st)*)st) ∗
      match st return _ with
      | None =>
        (* Not borrowed. *)
        &{β}(l ↦∗: ty.(ty_own) tid)
      | Some (*(ν, rw, q)*)() =>
        ∃ γc ν rw q, singleton_own α γc ∗ own γc (◯ (ghostcell'_st_to_R (Some ((ν, rw), q)))) ∗
        (1.[ν] ={↑lftN,∅}▷=∗ &{β}(l ↦∗: ty.(ty_own) tid)) ∗
        (∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν]) ∗
        if rw then (* Mutably borrowed. *) True
        else       (* Immutably borrowed. *) ty.(ty_shr) (β ⊓ ν) tid l
      end)%I. *)

  (* Idea:
     Ghostcell is basically a refcell/rwlock.  Main difference being that current r/w state is
     not directly tied to any physical state (for ty_shr); in other words, you can't really do
     anything with just a Cell.  The ghostset is responsible for tracking the r/w state of any
     ghostcells that are currently open.  A share of a ghostset always tracks the exact fraction
     that it is sharing.  It may not actually be necessary for the ghostset to track these things
     explicitly, since a read borrow is the same as a regular borrow.

     Key point: you don't really need to prove you can go from a borrow back to the original
     resource under normal circumstances.  You just have to show you can do it when the lifetime
     is dead and when  

    (when the lifetime is dead it can
     be removed from the track set).
  *)
  (* Definition ghostset'_inv (*(l : loc) (γ : gname)*) (γ : gname) (*(β : lft)*) (α : lft) (q' : Qp) : iProp Σ :=
    (∃ (st : ghostcell'_st),
      own γ (● (ghostcell'_st_to_R st)) ∗
      match st return _ with
      | None => True
      | Some None => True
      | Some (Some (ν, (*rw*)(*P,*) q%Qp)) =>
        (*if decide (q = 1%Qp) then (*1.[ν]*)True
        else *)(□ (1.[ν] ={↑lftN,∅}▷=∗ (*P*)[†ν])) ∗ (∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν])
      end(* ∗

      match st return _ with
      | None =>
        (* Not borrowed. *)
        True
      | Some (ν, (*rw*)P, q) =>
        (*∃ γc, own γc (◯ (ghostcell'_st_to_R (Some ((ν, rw), q)))) ∗*)
        (1.[ν] ={↑lftN,∅}▷=∗ P) ∗
        (∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν])(* ∗
        if rw then (* Mutably borrowed. *) True
        else       (* Immutably borrowed. *) ty.(ty_shr) (β ⊓ ν) tid l*)
      end*))%I. *)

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
    (* destruct (decide (γ1 = γ2)).
    { subst.
      iLeft.
      done.
      (*iMod (fupd_intro_mask' _ (E ∖ ↑ghostcellN)).*)
      (* iApply step_fupd_intro.
      solve_ndisj. (*set_solver.*) done.*) }
    iRight. *)
    iAlways.
    iMod (inv_open with "Hγ1") as "[> Htok1 Hclose1]". solve_ndisj.
    iMod (inv_open with "Hγ2") as "[> Htok2 Hclose2]". solve_ndisj.
    (* iApply (fupd_mask_mono (↑lftN)). solve_ndisj. *)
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
    (* { apply namespace_subseteq_difference. apply ndot_preserve_disjoint_r. set_solver.
      apply namespace_subseteq_difference. apply ndot_preserve_disjoint_r. set_solver.
      set_solver. } *)
    iIntros "!> !>".
    iMod "Hclose'".
    by iDestruct "Hcontra" as "> ?".
  Qed.

  (* Lemma some_sep `{Fractional φ} (Q : iProp Σ) p q : (R ∗ (|={E}=> P (p + q)) -∗ (|={E} R ∗ P p) * P q)%I. *)

  (* Definition ghostset'_own (α : lft) (q' : Qp) :=
    (∃ γ(*c*), singleton_own α γ(*c*) ∗ (*inv ghostcellN *)(ghostset'_inv γ α q')(* *))%I. *)
  (* Need:

     1. Get back full ownership of ghostset fraction 1 when &shr{κ} (set α) ends.
     2. For β ⊆ κ, β ⊆ κ',
        get back &{κ'} {ty_own ty} when &shr{β} (set α), &shr{β} (cell α ty) ends.
     3. Always be able to get back &{κ'} {ty_own ty} when about to write.

     Seems to me that

   *)

  Program Definition ghostset' (α : lft) :=
    tc_opaque
    {| ty_size := 0;
       ty_own tid vl :=
         (⌜vl = []⌝ ∗
          ∃ γ, ghostset'_idx γ α (*□ (1.[α'] ={↑lftN,∅}▷=∗ (*P*)[†α']) ∗ (α' ⊑ α ∗ α ⊑ α') ∗ singleton_own α' γ ∗ inv (ghostcellN .@ γ) ((1).[α'])*) ∗
          ∃ st : ghostcell'_st,
           (|={↑lftN}=> own γ (● (ghostcell'_st_to_R st)) ∗
           match st return _ with
           | None => True
           | Some None => (*own γ (◯ (ghostcell'_st_to_R (Some None)))*)False
           | Some (Some _) => False
           (* | Some (Some (ν, q%Qp)) =>
             ∃ q' : Qp, own γ (◯ (ghostcell'_st_to_R (Some (Some (ν, q')))))*)
           end))%I;(*

                    own γ (● (ghostcell'_st_to_R st) ⋅ ◯ (ghostcell'_st_to_R (Some (ν, (*[†ν], *)q))))) ∗
                    match st return _ with
                    | None => True
                    ghostset'_own α(*∃ γ(*c*)(* st*), singleton_own α γ(*c*) ∗ inv ghostcellN (ghostset'_inv γ α)(*cinv ghostcellN γc ( *)(*∃ (*γ *)st,*)*)*)
          (*own γc (● (ghostcell'_st_to_R st)) ∗
          ([∗ map] o ∈ omap id st,
           match o return _ with
           | (ν, true, _) => (*(∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗ (q').[ν]*)(*(1).[ν]*)True%I
           | _ => False%I
           end)%I(*) ∗ cinv_own γc 1*)*)(*)%I;*)
         (*∃ γc v rw q, singleton_own α γc ∗
                      own γc (● (ghostcell'_st_to_R (Some ((ν, rw), q)))) ∗

                            (cinv ghostcellN γc (own γ (● n)) ∗ cinv_own γc q)

         ty.(ty_own) tid vl;*)
       ty_shr κ tid l :=
         (∃ γ,
             (*α', ▷ (□ (1.[α'] ={↑lftN,∅}▷=∗ [†α']) ∗ (α' ⊑ α ∗ α ⊑ α')) ∗ singleton_own α' γ ∗
           ▷ inv (ghostcellN .@ γ) ((1).[α'])*)▷ ghostset'_idx γ α ∗
          (*∃ (ν : lft),*)
            (*&at{κ, ghostcellN}((*(∃ q, (∃ q', ⌜(q + q')%Qp = 1%Qp⌝%Qp ∗ [†κ] ={↑lftN}=∗ )*) * own γ ([†κ] ={↑lftN}=∗ ● (ghostcell'_st_to_R (Some (Some q)))))) ∗*)
            ∃ κ', κ ⊑ κ' ∗ &at{κ', ghostsetN}(|={↑lftN}=> (*∃ q, *)own γ (● (ghostcell'_st_to_R (Some (Some ((*ν, *)(*(q'/2)%Qp*)(κ', 1%Qp)))))) ∗ (∃ q' q'', ⌜(q' + q'')%Qp = (*q*)1%Qp⌝%Qp ∗ own γ (◯ (ghostcell'_st_to_R (Some (Some ((*ν, *)(*(q'/2)%Qp*)(κ', q')))))) ∗ ([†κ'] ={↑lftN}=∗ own γ (◯ (ghostcell'_st_to_R (Some (Some ((*ν, *)κ', q''))))))))
           (* match st with
           | None => True
           | Some None => own γ (◯ (ghostcell'_st_to_R None))
           | Some (Some _) => False
           (* | Some (Some (ν, q%Qp)) =>
             ∃ q' : Qp, own γ (◯ (ghostcell'_st_to_R (Some (Some (ν, q')))))*)
           end)*))%I;
         (*(∃ β γ, κ ⊑ β ∗ singleton_own α γ ∗ &at{β,ghostcellN}(ghostset'_inv γ α 1))%I*)
         (*(&frac{κ} (λ q, (*l ↦∗{q} [] ∗ *)ghostset'_own α))%I*)(*(ghostset'_own α)%I*)
         (*(∃ β, κ ⊑ β ∗ &at{β, ghostcellN(*_invN*)}(ghostset'_inv α))%I);*) |}.
  (* Lemma bi.later_intuitionistically_2
  Lemma bi_later_intuitionistically_1 : ◇ <affine> *)
  Next Obligation. by iIntros (??[|]) "[% ?]". Qed.
  Next Obligation.
    iIntros (α E κ l tid q ?) "#LFT Hvl [Htok Htok']".
    iMod (bor_exists with "LFT Hvl") as (vl) "Hvl"; first done.
    iMod (bor_sep with "LFT Hvl") as "[Hvl Hset]"; first done.
    iMod (bor_sep with "LFT Hset") as "[Hp Hset]"; first done.

    (* iMod (bor_exists with "LFT Hset") as (γc) "Hset"; first solve_ndisj.
    iMod (bor_sep with "LFT Hset") as "[Hsing Hset]"; first done.
    iMod (bor_persistent with "LFT Hsing Htok'") as "[> #Hsing Htok']"; first solve_ndisj. *)
    iMod (bor_exists with "LFT Hset") as (γ) "Hset"; first done.
    (* iMod (bor_exists with "LFT Hset") as (α') "Hset"; first done. *)
    iMod (bor_sep with "LFT Hset") as "[Hdead Hset]"; first done.
    iMod (bor_persistent with "LFT Hdead Htok") as "[#Hdead Htok]"; first solve_ndisj.
    (* iMod (bor_exists with "LFT Hset") as (α') "Hset"; first done.  *)
    (* iMod (bor_sep with "LFT Hset") as "[Hα Hset]"; first done. *)
    (* iMod (bor_sep with "LFT Hα") as "[Hα Hα']"; first done. *)
    (*iMod (bor_persistent with "LFT Hα Htok") as "[#Hα Htok]"; first solve_ndisj.*)
    (* iMod (bor_persistent with "LFT Hα' Htok") as "[#Hα' Htok]"; first solve_ndisj. *)
    (*iMod (bor_sep with "LFT Hset") as "[Hsing Hset]"; first done.*)
    (*iMod (bor_persistent with "LFT Hsing Htok") as "[> #Hsing Htok]"; first solve_ndisj.*)
    (*iMod (bor_sep with "LFT Hset") as "[Hinv Hset]"; first done.*)
    (* iMod (bor_persistent with "LFT Hinv Htok") as "[#Hinv Htok]"; first solve_ndisj. *)
    (* iMod (bor_exists with "LFT Hset") as (st) "Hset"; first done. *)

    (* iMod (bor_acc_cons with "LFT Hset Htok") as "[Hset Hclose]"; first done. *)
    iDestruct "Htok" as "[Htok Hq]".
    (*iMod (bor_acc_cons with "LFT Hset Htok") as "[Hset Hclose]"; first done.*)
      (* From iris Require Import base_logic. *)
      (* From iris.base_logic.lib Require Import viewshifts (*fancy_updates*). (*fancy_updates_from_vs*) *)
    iMod (bor_acc_strong with "LFT Hset Htok") as (κ') "(#Hκ & Hset & Hclose)"; first done.
   iDestruct "Hset" as (st) "Hset"; try done.
   iAssert (▷ |={↑lftN}=> own γ (● (ghostcell'_st_to_R (Some (Some ((*κ, *)κ', 1%Qp)))) ⋅
                    ◯ (ghostcell'_st_to_R (Some (Some ((*κ, *)κ', 1%Qp))))))%I with "[Hset]" as "Hauth".
   { (* iApply fupd_plain_soundness.
     admit. *)
     (* iMod (fupd_intro_mask' (↑lftN) ∅) as "Hclose". solve_ndisj.
     done.
     iMod 
     iApply (step_fupd_mask_mono _ (↑lftN) ∅). done. solve_ndisj.
     iModIntro.
     iMod "Hown".
     done. *)
     iApply (fupd_mask_mono (↑lftN)); first done.
     iModIntro.
     (*iDestruct *)iMod "Hset" as "[Hauth Hown]".

     destruct st as [[st|]|]; try done.
      (* - (* iMod (own_update_2 with "Hauth Hown") as "$".
        { by apply auth_update, option_local_update, exclusive_local_update. }
        done. *) *)
      - iMod (own_update with "Hauth") as "$".
        { by apply auth_update_alloc, alloc_option_local_update. }
        done. }
   (* iMod "Hauth" as "[Hauth Hown]"; try done. *)
    (* iDestruct "Hset" as "> [Hauth Hown]"; try done. *)
   iFrame "Htok'".
   iFrame "Hq".
   iMod ("Hclose" $! (|={↑lftN}=> own γ (● (ghostcell'_st_to_R (Some (Some ((*κ, *)κ', 1%Qp)))))
                  ∗ (∃ q' q'' : Qp, ⌜(q' + q'')%Qp = 1%Qp⌝%Qp ∗ (own γ (◯ (ghostcell'_st_to_R (Some (Some ((*κ, *)κ', q'%Qp)))))) ∗ ([†κ'] ={↑lftN}=∗ own γ (◯ (ghostcell'_st_to_R (Some (Some ((*ν, *)κ', q'')))))))) with "[] [Hauth]")%I as "[H $]".
    {
      iIntros "!> H #Hκ'†".
      iModIntro.
      iIntros "!>".
      (* [†ν] -∗ &{κ'} (own γ (◯ (ghostcell'_st_to_R (Some (Some (κ', q')))))).

         Then we can end ν with an atomic borrow of ν.  Either it is dead and we get back the
         full ownership of the token by borrowing ^ from κ, or it isn't and we get

       *)
      (* [†β] -∗ q.[ν] *)
      (* &{κ ⊓ ν}() &frac{κ}(λ q', (q').[ν]) ∗ 
               □ ∀ F q, ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ q.[α ⊓ κ] ={F, F∖↑shrN}▷=∗
               ty.(ty_shr) (α ⊓ κ) tid (l' +ₗ 1) ∗ q.[α ⊓ κ] |}%I. *)
      iExists None.
      iMod "H" as "[Hauth H]".
      iDestruct "H" as (q' q'') "(% & Hown & H†)".
      rename H4 into Hq.
      iAssert (|={↑lftN(*,∅}▷=>*)}=> own γ (◯ (ghostcell'_st_to_R (Some (Some (κ', 1%Qp))))))%I with "[Hown H†]" as "H†".
      { (* iMod (lft_incl_dead with "Hκ Hκ'†") as "Hκ'"; first done.
        iSpecialize ("H†" with "[$Hκ']"). *)
        (* iApply (step_fupd_mask_mono (↑lftN) (↑lftN) ∅ (↑lftN)). solve_ndisj. done.
        iModIntro. *)
        (* iMod (lft_incl_dead with "Hκ Hκ'†") as "Hκ'"; first done. *)
        iRename "Hκ'†" into "Hκ'".
        iSpecialize ("H†" with "[$Hκ']").
        iMod "H†" as "Hown'".
        iCombine "Hown Hown'" as "Hown".
        by rewrite Cinr_op pair_op frac_op' agree_idemp Hq.
        (* by rewrite Cinr_op frac_op' Hq. *)
      }
      iSplitL; last done.
      iMod "H†" as "Hown".
      (* iMod "Hauth" as "Hauth". *)
      iMod (own_update_2 with "Hauth Hown") as "$".
      { apply auth_update_dealloc, delete_option_local_update.
        apply _. }
      done. (*

      
      rewrite uPred_fupd_eq.
      rewrite /uPred_fupd_def.
      iIntros "[? ?]".
      iDestruct "H†" as "#H†".
      iMod "H†".
      iModIntro.
      (* From iris.base_logic.lib Require Import fancy_updates_from_vs. *)
      admit.*) }
    (* iMod (vs_timeless with "Hauth").
    rewrite -vs_timeless.
    iDestruct "Hauth" as "> ?".
    setoid_rewrite (assoc bi_sep).
    iSplit.
    iApply 
      rewrite /fupd /=. rewrite /bi_fupd_fupd /=. rewrite uPred_fupd_eq. simpl. rewrite /uPred_fupd /unseal. rewrite /uPred_fupd_aux. rewrite uPred_fupd_eq. bi_fupd_upd vs.

      iModIntro.
      iSpecialize ("H†" with "[Hκ'†]").
      { iApply lft_tok_dead
      iAssert (∃ R, ).
      rewrite -(bi.True_sep).
      rewrite -wand_fupd_alt.
      iMod (vs_timeless with "H†").
      admit.
      simpl.
      apply _.
      done.
      Set Printing All.
      apply _.
$      iApplyvs_
      
      From iris.base_logic.lib Require Import viewshifts fancy_updates_from_vs.
      
      iExists None; iSplitL; last done.
      iIntros "!>".
      iIntros "!>".
      iMod "H" as "[Hauth H]".
      iDestruct "H" as (q' q'') "(% & Hown & H†)".
      rename H4 into Hq.

      (* iPoseProof (lft_incl_dead with "Hκ") as "Hκ†"; first reflexivity. *)
      iAssert ((*▷ |={↑lftN}=>*) (*|={↑lftN,∅}▷=> *)  |={↑lftN}=> own γ (◯ (ghostcell'_st_to_R (Some (Some q'')))))%I with "[H†]" as "Hκ†".
      { simpl.
        (* iApply (step_fupd_mask_mono (↑lftN) (↑lftN) ∅ (↑lftN)). solve_ndisj. done. *)
        iMod (lft_incl_dead with "Hκ Hκ'†") as "Hκ†". done.
        iSpecialize ("H†" with "[$Hκ†]").
        by iMod "H†" as "> H†". }
      iMod "Hκ†" as "Hown'".
      iMod (own_update_3 with "Hauth Hown Hown'") as "$".
      { rewrite /= -(assoc op) -auth_frag_op -Some_op Cinr_op frac_op' Hq.
        (* apply auth_update_dealloc.
        rewrite /= -(right_id None op (Some _)).
        destruct (Qcanon.Qcle_lt_or_eq (1/2)%Qp q') as [Hq|Hq]; first done.
        - 
        - apply Qp_eq in Hq. subst q'. apply cancel_local_update_unit, _. *)
        apply auth_update_dealloc, delete_option_local_update.
        apply _. }
      done. } *)
    { iIntros "!>".

      (* iMod (vs_timeless with "[Hauth]"). *)
      (* iApply fupd_mask_mono. done. *)
      iMod "Hauth" as "[$ Hown]".
      (* replace (Some (κ', 1%Qp)) with (' ⋅ κ'). *)
      rewrite -Qp_half_half -{1}frac_op' /= -{1}(agree_idemp (to_agree κ')) -pair_op -Cinr_op.
      iDestruct "Hown" as "[Hown Hown']".
      (* iMod "Hauth" as "[$ [Hown Hown']]". *)
      (* iMod "Hauth". *)
      (* iIntros "!>". *)
      (* iExists (1/2)%Qp, (1/2)%Qp.
      iSplitR; first by rewrite Qp_half_half.
      rewrite own_op. *)
      (* iAssert ((|={↑lftN}=> own γ (● Some (Some 1%Qp))) ∗ |={↑lftN}=> own γ (◯ Some (Some 1%Qp)))%I with "[Hauth]" as "?".
      { rewrite own_op.
        iApply 
        iPoseProof (fupd_mask_frame_acc with "Hauth") as "?".

        iSplit.
      admit. *)
      (* rewrite -Qp_half_half /= -{1}frac_op' -Cinr_op. *)
      (* iMod "Hauth" as "[$ [Hown Hown']]". *)
      iExists (1/2)%Qp, (1/2)%Qp.
      iSplitR; first done.
      iFrame.
      by auto.
      (* done.
      iDest

      (* iMod fupd_mask_frame_acc.
      iApply fupd_frame_l.
      iDestruct "Hauth" as "[$ ?]".
      iApply fupd_intro'.
      iMod "Hauth".*)
      rewrite auth_frag_op. Some_op frac_op'. 

      iFrame.
        iMod (own_update with "Hauth Hown") as "$".
        { by apply auth_update, option_local_update, exclusive_local_update. }
        done.
      - iMod (own_update with "Hauth") as "$".
        { by apply auth_update_alloc, alloc_option_local_update. }
        done. }

      destruct st as rewrite -{2 3}Qp_half_half.

      admit. *)}
    (* iFrame "Htok' Htok Hq". *)
    iExists γ.
    iFrame "Hdead".
    (* iMod (bor_acc_atomic_strong with "LFT H") as "[H|[H† Hclose]]". done.
    - iDestruct "H" as (κ'') "(#Hκκ' & Hφ & Hclose)".
      iMod ("Hclose" with "[] [-]") as "Hφ"; last first.
      { iApply (bor_share_lftN with "[Hφ]"). auto.
        iApply (bor_shorten with "[]"); first by iApply lft_incl_trans.
        done. }
      { iModIntro.
        iMod "Hφ".
        iExists 1%Qp, (1/2)%Qp, (1/2)%Qp.
        iSplitR; first by rewrite Qp_half_half.
        iFrame. eauto. }
      iIntros "!>Hφ H†!>". iNext. iDestruct "Hφ" as (q') "(Hφ & _ & [%|Hκ])". by subst.
      iDestruct "Hκ" as (q'') "[_ Hκ]".
      iDestruct (lft_tok_dead with "Hκ H†") as "[]".
    - iMod "Hclose" as "_"; last first.
      iExists γ, κ. iSplitR. by iApply lft_incl_refl.
      by iApply at_bor_fake_lftN. *)
    iExists κ'.
    iSplitR; first by (*iApply lft_incl_refl*)iApply "Hκ".
    iApply bor_share; first solve_ndisj.
    (* iMod (bor_share with "LFT H").
    iMod (bor_sep with "H").
    iMod (bor_sep with "LFT H") as "[? ?]".  done.
    iApply (bor_fracture with "LFT"). done. *)
    (* iApply bor_shorten. done. *)
    done.
    (* (* iApply bor
    iApply bor_iff.
    done.


      iMod (own_update_2 with "Hauth Hown") as "$".
      { apply auth_update_dealloc, delete_option_local_update.
        apply _. }
      done. }
    { iIntros "!>".
      (* iMod "Hauth". *)
      rewrite -own_op.
      destruct st as [[st|]|]; try done.
      - iMod (own_update_2 with "Hauth Hown") as "$".
        { by apply auth_update, option_local_update, exclusive_local_update. }
        done.
      - iMod (own_update with "Hauth") as "$".
        { by apply auth_update_alloc, alloc_option_local_update. }
        done. }


      iIntros "!> > [Hauth Hown]".
      apply auth_update_dealloc.
          rewrite /= -(right_id None op (Some _)).
      destruct st as [[st|]|]; try done.
      - (* iMod (step_fupd_intro with "Hauth"). done. *)
        (* iMod "Hauth". *)
        iExists None; iSplitL; last done.
        iMod (own_update_2 with "Hauth Hown") as "$".
        { by apply auth_update, option_local_update, exclusive_local_update. }
        done.
      - iMod (own_update with "Hauth") as "$".
        { by apply auth_update_alloc, alloc_option_local_update. }
        done.
            (l +ₗ 1) ↦∗: ty.(ty_own) tid) with "[] [-]")%I as "[H [Htok Htok']]".
    { iIntros "!> [Hn Hvl] !>". iDestruct "Hn" as (n') "[Hn >%]".
      iDestruct "Hvl" as (vl') "[H↦ Hvl]".
      iExists (#n'::vl'). rewrite heap_mapsto_vec_cons. iFrame "∗%". }

    iAssert ((q / 2).[κ] ∗ ▷ ∃ γ, rwlock_inv tid l γ κ ty)%I with "[> -Hclose]"
      as "[$ HQ]"; last first.

    iAssert ().
    iMod (bor_acc_strong with "LFT Hset Htok") as (κ') "(#Hκ & Hset & Hclose)"; first done.
    (*iMod (lft_create with "LFT") as (ν) "[Htok #Hdead]". done.*)
   iDestruct "Hset" as (st) "[Hauth Hown]"; try done.
   (* iAssert (|={↑lftN}▷=> (|={↑lftN}=> ∗ own γ (● (ghostcell'_st_to_R (Some (Some ((*κ, *)1%Qp)))) ⋅
                      ◯ (ghostcell'_st_to_R (Some (Some ((*κ, *)1%Qp))))))%I with "[Hauth Hown]" as "Hauth".
   { iApply step_fupd_intro.
     done.
            iMod (fupd_intro_mask' (↑lftN) ∅) as "Hclose". solve_ndisj.
     done.
     iMod 
     iApply (step_fupd_mask_mono _ (↑lftN) ∅). done. solve_ndisj.
     iModIntro.
     iMod "Hown".
     done.
     iApply (fupd_mask_mono (↑lftN)); first done.
     iMod "Hauth".
     destruct st as [[st|]|]; try done.
      - iMod (own_update_2 with "Hauth Hown") as "$".
        { by apply auth_update, option_local_update, exclusive_local_update. }
        done.
      - iMod (own_update with "Hauth") as "$".
        { by apply auth_update_alloc, alloc_option_local_update. }
        done. }
  rewrite own_op. *)
  (* iMod "Hauth" as "[Hauth Hown]". *)
    iAssert ((q / 2).[κ] ∗ ▷ (((*(⌜((1/2)%Qp ≤ q')%Qc⌝) ∗ (*(∃ q'', ⌜(q' + q'')%Qp = 1%Qp⌝%Qp) ∗ *)own γ (● (ghostcell'_st_to_R (Some (Some q'%Qp))))) ∗ (*ghostset'_inv γ α*)*)(|={↑lftN}=> ∃ st', (own γ (● (ghostcell'_st_to_R st'(*(Some (Some 1%Qp))*))))) ∗ (λ q, ∃ q' q'' : Qp, ⌜(q' + q'')%Qp = q%Qp⌝%Qp ∗ own γ (◯ (ghostcell'_st_to_R (Some (Some ((*κ, *)q'))))) ∗ ([†κ] ={↑lftN}=∗ own γ (◯ (ghostcell'_st_to_R (Some (Some ((*ν, *)q''))))))) (1)%Qp)))%I with "[> -Hclose Hq]"
      as "[$ HQ]"; last first.
    { (*iDestruct "HQ"*)
      (* iMod (ghostset'_idx). *)
      iMod ("Hclose" with "[] HQ") as "[Hb $]".
      (* iMod ("Hclose" with "[] HQ") as "[Hb $]". *)
      { iIntros "!> [Hauth H] H†".
        iIntros "!> !>".
        iExists None.
        iSplitL; last done.
        iMod "Hauth" as (st') "Hauth".
        iDestruct "H" as (q' q'') "(% & Hown & Hacc)". rename H4 into Hq.
        (* iMod ("Hacc" with "[> $H† //]"). *)
        (* iSpecialize ("Hacc" with "[> H†]"). *)
        iMod (lft_incl_dead with "Hκ H†") as "H†"; first done.
        iMod ("Hacc" with "H†") as "Hown'".
        iMod (own_update_3 with "Hauth Hown Hown'") as "$".
        { rewrite /= -(assoc op) -auth_frag_op -Some_op Cinr_op frac_op' Hq.
          (* apply auth_update_dealloc.
          rewrite /= -(right_id None op (Some _)).
          destruct (Qcanon.Qcle_lt_or_eq (1/2)%Qp q') as [Hq|Hq]; first done.
          - 
          - apply Qp_eq in Hq. subst q'. apply cancel_local_update_unit, _. *)
          apply auth_update_dealloc, delete_option_local_update.
          apply _. }
        done. }
      (* iMod (bor_acc_atomic_cons with "LFT Hb") as "[[H Hclose]|[H† Hclose]]". done.
      - iMod ("Hclose" with "[] "
      iApply (fupd_trans _ (E ∖ ↑lftN)).
      iMod (bor_acc_atomic_cons with "LFT Hb") as "[H|[H† Hclose]]". done.
      iModIntro.

      iMod 
      iApply fupd_mask_mono.
      iPoseProof (fupd_intro_mask E (E ∖ ↑lftN)) as "?".
      iFrame.
      done.
  iMod (fupd_intro_mask _ (E ∖ ↑lftN)). solve_ndisj.*)
  (* iMod (lft_incl_acc with "Hκ Hq") as (qκ) "[Hq Hclose]"; first done.
  iMod (bor_acc_cons with "LFT Hb Hq") as "[H Hclose']"; first done.
  iAssert ((q / 2).[κ] ∗ ▷ (((*(⌜((1/2)%Qp ≤ q')%Qc⌝) ∗ (*(∃ q'', ⌜(q' + q'')%Qp = 1%Qp⌝%Qp) ∗ *)own γ (● (ghostcell'_st_to_R (Some (Some q'%Qp))))) ∗ (*ghostset'_inv γ α*)*)(|={↑lftN}=> (own γ (● (ghostcell'_st_to_R (Some (Some 1%Qp))))) ∗ (λ q, ∃ q' q'' : Qp, ⌜(q' + q'')%Qp = q%Qp⌝%Qp ∗ own γ (◯ (ghostcell'_st_to_R (Some (Some ((*κ, *)q'))))) ∗ ([†κ] ={↑lftN}=∗ own γ (◯ (ghostcell'_st_to_R (Some (Some ((*ν, *)q''))))))) (1)%Qp))))%I.
  iMod ("Hclose'" with "[] H").
  { 
  - iDestruct "H" as "[HP  Hclose]". iModIntro. iNext.
    iApply ("Hclose" with "[] HP"). by iIntros "!> $".
  - iIntros "!> !>". iMod "Hclose" as "_". by iApply (bor_fake with "LFT").*)
      iFrame.
      iExists γ.
      iFrame "#".
      iMod (bor_sep with "LFT Hb") as "[Hauth Hb]". done.
      iApply (bor_fracture with "LFT"). done.
      iApply bor_shorten. done.
      done.
    (* iMod (bor_acc_atomic_cons with "LFT Hb") as "[[H Hclose]|[H† Hclose]]"; first done.
    - admit.
    - 

      iMod (bor_acc_atomic_

      iMod (bor_sep with "LFT Hb") as "[Hauth Hb]". done.
      iApply (bor_fracture with "LFT"). done.
      iApply bor_shorten. done.
      simpl in *.
      iExact "Hb". *) }
    iFrame "Htok'".
    rewrite -{2 3}Qp_half_half.
    simpl.
    iFrame "Htok'".
    iNext.
    rewrite -Cinr_op Some_op auth_frag_op.
    iSplit.
    iDestruct "Hauth " as "[Hauth [Hown Hown']]".
    iFrame.
    iExists _, _.
    iFrame.
    iSplitR; last by iIntros "!> !>" (?) "_ _".
    eauto.
    iFrame. (*done. iIntros "!> !> _".*)

    
      iApply "Hb".
      iFrame.
      done.
      iFrame.
        admit. *)
        (* iDestruct "Hauth" as (q') "[% Hauth]".
        rename H4 into Hq'.
        destruct (Qcanon.Qcle_lt_or_eq (1/2)%Qp q') as [Hq|Hq]; first done.
        { iDestruct (own_valid_2 with "Hauth Hown") as "%".
          rename H4 into Hv.
          apply auth_valid_discrete_2 in Hv.
          destruct Hv as [Hv _].
          simpl in Hv.
          setoid_rewrite Some_included in Hv.
          destruct Hv as [Hv|Hv].
          - inversion Hv; subst.
            by inversion H6; subst.
          - apply csum_included in Hv.
            destruct Hv as [|[[?[?[]]]|[b [b' [Hb1 [Hb2 Hv]]]]]]; try done.
            inversion Hb2; subst b'; clear Hb2.
            inversion Hb1; subst b; clear Hb1.
            setoid_rewrite frac_included in Hv.
            apply Qp_lt_sum in Hv.
            Destruct Hv as [q'' Hv].
            subst q'.
            iMod (own_update_2 with "Hauth Hown") as "$".

            iMod ().
            iDestruct "Hauth"


            eapply Qcanon.Qcle_not_lt.
            done.
            done.
            done.
            simpl in Hv.
            inversion Hv.
            inversion H4; subst.
            apply leibniz_equiv in H7; subst.
            
            apply csum_included in Hv.
            destruct Hv as [?|[?|?]]; try done.
          setoid_rewrite <- csum_included in Hv.
          inversion Hv; subst.
          apply Some_included in Hv.
          destruct H4
          inversion H4; subst.
          setoid_rewrite csum_included in Hv.
          destruct Hv as [?|[?|[?|?]]]; try done. *)
    rewrite -{2 3}Qp_half_half.
    simpl.
    rewrite -Cinr_op Some_op auth_frag_op.
    iDestruct "Hown" as "[Hown Hown']".
    iFrame.
    iExists _, _.
    iFrame.
    iSplitR; last by iIntros "!> !>" (?) "_ _".
    eauto.
    iFrame. (*done. iIntros "!> !> _".*)
    done.
    iSplit; first done.
    eauto.
            eauto using Qp_half_half. }

    rewrite 
    iDestruct "Hown" as "[Hown Hown']".
    iAssert ([†κ] ={↑lftN}=∗ own γ (◯ Some (Some (1/2)%Qp)))%I as "H".
    { iIntros.
      iMod "H".
    iFrame.
    iExists (1/2, 1/2).
    { (*iDestruct "HQ"*)
      (* iMod (ghostset'_idx). *)
      iMod ("Hclose" with "[Hauth] HQ") as "[Hb $]".
      (* iMod ("Hclose" with "[] HQ") as "[Hb $]". *)
      { iIntros "!> H H†".
        iDestruct "H" as (q' q'') "(> % & > Hown & Hacc)". iExists None.
        iPoseProof (lft_tok_dead) as "H".
        iSpecialize ("Hacc" with "[> H†]").
        admit.
        (* iDestruct "Hauth" as (q') "[% Hauth]".
        rename H4 into Hq'.
        destruct (Qcanon.Qcle_lt_or_eq (1/2)%Qp q') as [Hq|Hq]; first done.
        { iDestruct (own_valid_2 with "Hauth Hown") as "%".
          rename H4 into Hv.
          apply auth_valid_discrete_2 in Hv.
          destruct Hv as [Hv _].
          simpl in Hv.
          setoid_rewrite Some_included in Hv.
          destruct Hv as [Hv|Hv].
          - inversion Hv; subst.
            by inversion H6; subst.
          - apply csum_included in Hv.
            destruct Hv as [|[[?[?[]]]|[b [b' [Hb1 [Hb2 Hv]]]]]]; try done.
            inversion Hb2; subst b'; clear Hb2.
            inversion Hb1; subst b; clear Hb1.
            setoid_rewrite frac_included in Hv.
            apply Qp_lt_sum in Hv.
            destruct Hv as [q'' Hv].
            subst q'.
            iMod (own_update_2 with "Hauth Hown") as "$".

            iMod ().
            iDestruct "Hauth"


            eapply Qcanon.Qcle_not_lt.
            done.
            done.
            done.
            simpl in Hv.
            inversion Hv.
            inversion H4; subst.
            apply leibniz_equiv in H7; subst.
            
            apply csum_included in Hv.
            destruct Hv as [?|[?|?]]; try done.
          setoid_rewrite <- csum_included in Hv.
          inversion Hv; subst.
          apply Some_included in Hv.
          destruct H4
          inversion H4; subst.
          setoid_rewrite csum_included in Hv.
          destruct Hv as [?|[?|[?|?]]]; try done.
          simpl in H4.
          admit.
          simpl in Hv.
          apply Cinr_included in Hv.
          setoid_rewrite Some_valid in Hv.
          rewrite auth

        (* destruct H4 as [q'' Heq]. *) *)
        iMod (own_update_2 with "Hauth Hown") as "$".
        { (* apply auth_update_dealloc.
          rewrite /= -(right_id None op (Some _)).
          destruct (Qcanon.Qcle_lt_or_eq (1/2)%Qp q') as [Hq|Hq]; first done.
          - 
          - apply Qp_eq in Hq. subst q'. apply cancel_local_update_unit, _. *)
          apply auth_update_dealloc, delete_option_local_update.
          apply _. }
        done. }
      (*done.*) (* iDestruct "H" as (γ st) "(H & _ & _)".
        iExists _. iIntros "{$H}!%". destruct st as [[|[[]?]|]|]; simpl; lia. *)
      (* - iMod (bor_exists with "LFT Hb") as (γ) "Hb". done. *)
        iExists γ.
        (* iExists α'. *)
        iFrame "#".
        (*iExists κ. *)
        (* iMod (bor_sep with "LFT Hb") as "[Hauth Hb]". solve_ndisj.
        iSplitL "Hauth"; last first.
        { iApply (bor_fracture with "LFT"). done. done. }
        iMod (bor_acc_cons with "LFT Hauth Htok") as "[Hauth Hclose]"; first done.


        - iApply bor_share. solve_ndisj.
        first by (iApply bor_share; first solve_ndisj).
        -  *)
        iApply (bor_fracture with "LFT"). done.
        (*iApply bor_share.
        iExists κ, γ. iSplitR. by iApply lft_incl_refl. iFrame "#".
        iApply bor_share; try done.
        solve_ndisj.*)done. }
    iFrame.
    by eauto. *)
  Qed.
  (*    iMod ("Hclose" with "[] HQ") as "[Hb Hq]".
      - iIntros "!> H".
        iMod (inv_alloc ghostcellN _ (ghostset'_inv γ α) with "[H]").
        { done. }
        by iFrame.
      - iDestruct "Hq" as "[Hq1 Hq2]".
        iMod (bor_acc_cons with "LFT Hb Hq1") as "[H Hclose]". done.
        iDestruct "H" as ([[ν q']|]) "[> Hown H]"; last first.
        { iMod (lft_create with "LFT") as (ν') "[[Htok1 Htok2] #Hdead]". done.
          iMod (own_update (*_ _ (● ghostcell'_st_to_R (Some (ν', 1%Qp)))*) with "Hown") as "[Hauth Hown]".
          { apply (auth_update_alloc _ (ghostcell'_st_to_R (Some (ν', 1%Qp)))).
            by apply alloc_option_local_update. }
          iDestruct "Hown" as "[Hown1 Hown2]".
          simpl.
          iMod ("Hclose" $! True with "[Hown1 Htok1] [$H]")%I as "[H Htok]".
          { iIntros "!> _".
            iExists (Some (ν', (1/2)%Qp)).
            destruct (decide ((1/2)%Qp = 1%Qp)); first done.
            simpl.
            iFrame "∗#".
            iExists (1/2)%Qp.
            iFrame.
            auto using Qp_half_half. }
          iFrame.
          iExists γ.
          iFrame "#".
          iMod (inv_alloc ghostcellN _ (ghostset'_inv γ α) with "[Htok2 Hown2]").
          { iExists (ν', (1/2)%Qp).
            iFrame.
            destruct (decide ((1/2)%Qp = 1%Qp)); first done.
            iFrame "#".
            iExists (1/2)%Qp.
            iFrame.
            auto using Qp_half_half. }
          done. }
          rewrite auth_both_op. iMod ("Hclose" $! True with "[Hown] [$H]")%I as "[H Htok]".
        (* iPoseProof (own_valid_l with "Hq2") as "[% Hown]". *)
        destruct (decide (q' = 1%Qp)).
        { subst.
          iMod (lft_create with "LFT") as (ν') "[[Htok1 Htok2] #Hdead]". done.
          iMod (own_update _ _ (ghostcell'_st_to_R (ν', 1%Qp)) with "Hown") as "Hown".
          { by apply cmra_update_exclusive. }
          iDestruct "Hown" as "[Hown1 Hown2]".
          simpl.
          iMod ("Hclose" $! True with "[Hown1 Htok1] [$H]")%I as "[H Htok]".
          { iIntros "!> _".
            iExists (ν', (1/2)%Qp).
            destruct (decide ((1/2)%Qp = 1%Qp)); first done.
            iFrame "∗#".
            iExists (1/2)%Qp.
            iFrame.
            auto using Qp_half_half. }
          iFrame.
          iExists γ.
          iFrame "#".
          iMod (inv_alloc ghostcellN _ (ghostset'_inv γ α) with "[Htok2 Hown2]").
          { iExists (ν', (1/2)%Qp).
            iFrame.
            destruct (decide ((1/2)%Qp = 1%Qp)); first done.
            iFrame "#".
            iExists (1/2)%Qp.
            iFrame.
            auto using Qp_half_half. }
          done. }
        { iDestruct "H" as "[#Hdead H]".
          iDestruct "H" as (q'') "> [% Hq'']".
          iMod ("Hclose" $! ((q).[κ]) with "[] []")%I as "[H Htok]".
          { 
            eauto.
            apply _.
            done.
            done.
            done.
            iFrame "#".


            iSplitR.
1          split; first done.
          simpl.
          done.
          rewrite frac_valid'.
          simpl.
          lia.
          field.
          done.
          lia.
          set_solver.
          eauto.
          done.
        iMod ("Hclose" $! ((∃ n:Z, l ↦ #n ∗ ⌜-1 ≤ n⌝) ∗
                          (l +ₗ 1) ↦∗: ty.(ty_own) tid) with "[] [-]")%I as "[H [Htok Htok']]".

        
        iMod (bor_exists with "LFT Hb") as (st) "Hb". done.
        iMod (bor_sep with "LFT Hb") as "[Hown Hb]". done.
        destruct st as [ν q'].
        destruct (decide (q' = 1%Qp)).
        + iMod (bor_acc_cons with "LFT Hown Hq") as "[H Hclose]". done.
          iMod (own_update 1
        
          iFrame.
          subst.
          iExists γ.
          iFrame "#".
          iMod (inv_alloc with "Hown"
          iExists (ν, 1%Qp).
          iExists (Some ((*ν*)κ, (1/2)%Qp(*, n*))).
          , γc.
          iExists st.
        + simpl in *.
        iMod (bor_acc_cons with "LFT Hb Hq") as "[Hset Hclose]"; first done.
        iFrame "Hq".
        iExists γ.
        iFrame "#".
        iMod (inv_alloc ghostcellN _ (ghostset'_inv γ α) with "[Hb]").
        iMod (bor_sep with "LFT Hb") as "[Hown Hb]". done.
        rewrite /ghostset'_own.
        /ghostset'_inv.

        
        iExists γ. iSplitR; first done.
        
        
        iSplitR.
          iIntros "!>".
          iExists _.
          iFrame "#".
          rewrite /ghostset'_own.
          destruct 
          iIntros "{$H}!%".
          

          iExists .
        "!>". iNext.
        
        iApply (inv_alloc ∅ with "H").
        iMod (inv_alloc ghostcellN).
        iDestruct "H" as (γ) "H". "(H & _ & _)".
        iExists _. iIntros "{$H}!%". destruct st as [[|[[]?]|]|]; simpl; lia.
      - iMod (bor_exists with "LFT Hb") as (γ) "Hb". done.
        iExists κ, γ. iSplitR. by iApply lft_incl_refl. iApply bor_share; try done.
        solve_ndisj.
    iMod (bor_persistent with "LFT Hset Htok") as "[#H $]"; first done.
    iFrame.
    iDestruct "H" as (γ) "[> #Hsing Hown]".
    iExists γ.
    iFrame "#".
    iAssert (▷ |={E}=> ghostset'_inv γ α)%I as "Hinv".
    { iIntros "!>".
      iMod (inv_open_timeless with "Hown").
      { rewrite /ghostset'_inv.
        rewrite /Timeless.
        solve_proper_prepare.
        iIntros "H".
        iDestruct "H" as (st) "H".
        iExists st.
        destruct st.
        destruct (decide (q0 = 1%Qp)).
        - by iDestruct "H" as "> $".
        - iDestruct "H" as "[> $ [#I > $]]".
          iIntros "!> !> H".
          iAssert (▷ ).
          iApply "I".
          iMod ("I" with "[H]").
          iDestruct "I" as "> I".
        iIntros "!>".
        iModIntro.
        iFrame.
        done.
        apply _.
    solve_proper_core
      ltac:(fun _ => exact: type_dist2_S || f_type_equiv || f_contractive || f_equiv).
        f_equal.
        solve_proper.
        solve_proper.
        solve_timeless.
      
      solve_proper.
      simpl.
      iExists None.
      apply _.
    iApply bor_share.
    (* iApply bor_fracture; try done. *)
    (* iExists κ.
    iSplitR. by iApply lft_incl_refl.
    iApply bor_share. solve_ndisj.
    destruct o.
    done. *)
    (* rewrite /ghostset'_inv.
    iFrame "#".
    done.
    iSpi
    rewrite /ghostset'_inv.
    iMod (bor_acc_cons with "LFT Hset Htok'") as "[> H Hclose]"; first done.
    iAssert ((q / 2).[κ] ∗ ▷ (ghostset'_inv α))%I with "[> -Htok]"
      as "[$ HQ]"; last first.
    { (*iDestruct "HQ" as (st γc) "HQ".*)
      iFrame "Htok".
      (* iMod (own_alloc (● (ghostcell'_st_to_R None))) as (γc) "H". done. *)
      (* iMod (lft_alloc_name γc with "LFT") as () "[#Hsing [Htok #Hα]]"; first done. (* "[% [Htok #Hα]]"; first done.*) *)

      iExists κ(*, γc*).
      iSplitR. by iApply lft_incl_refl.
      iMod (bor_create _ κ with "LFT HQ") as "[HQ HQ']"; first done.
      iApply bor_share.
      solve_ndisj.
      iFrame "∗". }
    iDestruct "H" as (st) "H". (*try iDestruct "H" as ">[]".*)

    (*iDestruct "H" as ([st|]) "H"; last first. (*try iDestruct "H" as ">[]".*)*)
    - iDestruct ("Hclose" $! ((own γc (● (ghostcell'_st_to_R (None)))))%I with "[] [-]")%I as "H".
    { iIntros "!> Hν". 
      by iExists None. }
    { by iIntros "!>". }
    iMod "H" as "[H Htok]".
    iFrame.
    iMod (bor_acc_atomic_strong with "LFT H") as "[H|H]"; first done.
    + iDestruct "H" as (κ') "(#Hκ' & H1 & H2)".
    iExists None, γc.
    iFrame "#".
    iFrame "H1".
    iSpecialize ("H2" $! (own γc (● (ghostcell'_st_to_R None)))%I).
    iSpecialize ("H2" with "[]").
    { iIntros "!> Hf H".
      by iFrame. }
    
      
    iApply (bor_persistent with "LFT [H2]").
    iModIntro.
    iApply ("H2" with "[]").
    iSplitL; last done.

    iExists (Some ((*ν*)κ, false, (1/2)%Qp(*, n*))), γc.

    iExists ().
    iMod (lft_alive with "LFT H").
    iMod (lft_eternalize with "Htok") as "#Hκ'".
    iPoseProof (bor_shorten with "Hκ' H") as "H".
    iA
    iMod (bor_persistent with "LFT H Htok").
    apply _.
    iIntros "!> !>".
    iExists None, γc.
    iFrame "∗#".
      admit. }
    iFrame "H".
    done.
      done.
      iIntros "!> !>".
      done.
    
    destruct st as [|st]; last first.
    - iDestruct ("Hclose" $! ((own γc (● None)))%I with "[] [-]")%I as "H".

      iExists γc, None. iFrame.

    iDestruct ("Hclose" $! ((∃ st: ghostcell'_st, own γc (● (ghostcell'_st_to_R st))))%I with "[] [-]")%I as "H".
    { iIntros "!> Hν". iMod ("Hhν" with "Hν") as "Hν". iModIntro. iNext. iMod "Hν".

      iIntros "!> !> Hν". iMod ("Hhν" with "Hν") as "Hν". iModIntro. iNext. iMod "Hν".
      iApply fupd_mask_mono; last iApply "Hh". done. rewrite -lft_dead_or. auto.

      iIntros "!> Hst !>". iDestruct "Hst" as (st') "Hst".
      (*iDestruct "Hvl" as (vl') "[H↦ Hvl]".*)
      iExists (Some ((*ν*)κ, false, (1/2)%Qp(*, n*))).
      i

    iExists (
      iExists (#n'::vl'). rewrite heap_mapsto_vec_cons. iFrame. }

    { iIntros "!>".
    iDestruct "Hclose" as "> Hclose".
            (l +ₗ 1) ↦∗: ty.(ty_own) tid) with "[] [-]")%I as "[H [Htok Htok']]".


    iMod 


    iMod (bor_sep with "LFT Hset") as "[Hshr Hown]"; first solve_ndisj.
    iMod (bor_combine with "LFT Hshr Hown") as "Hown"; first solve_ndisj.

    iMod (bor_persistent with "LFT Hown Hκ") as "[> % $]"; first solve_ndisj.

    iMod (bor_exists with "LFT Hset") as (γc) "Hset"; first done.
    iMod (bor_sep with "LFT Hset") as "[Hsing Hset]"; first done.

    iMod (bor_exists with "LFT Hvl") as (vl) "Hown"; first solve_ndisj.
    iIntros (α E κ l tid q ?) "#LFT Hvl [Htok Htok']".
    iMod (bor_exists with "LFT Hown") as (vl) "Hown"; first solve_ndisj.
    iMod (bor_sep with "LFT Hown") as "[Hshr Hown]"; first solve_ndisj.
    iMod (bor_exists with "LFT Hown") as (n) "Hown"; first solve_ndisj.
    (* iMod (bor_exists with "LFT Hown") as (γ) "Hown"; first solve_ndisj. *)
    iMod (bor_sep with "LFT Hown") as "[Hghost Hown]"; first solve_ndisj.
    iMod (bor_exists with "LFT Hghost") as (γ) "Hghost"; first solve_ndisj.
    iMod (bor_exists with "LFT Hghost") as (γc) "Hghost"; first solve_ndisj.
    (* iMod (bor_sep with "LFT Hghost") as "[Hsing Hghost]"; first solve_ndisj. *)
    (* iMod (bor_persistent with "LFT Hown Hκ") as "[> % Hκ]"; first solve_ndisj. *)
    (* iMod (bor_persistent with "LFT Hsing Hκ") as "[> #Hs $]"; first solve_ndisj. *)
    iMod (bor_persistent with "LFT Hown Hκ") as "[> % $]"; first solve_ndisj.
    subst.
    iMod (bor_combine with "LFT Hshr Hghost") as "Hown"; first solve_ndisj.
    iExists n, γ, γc.
    by iApply (bor_fracture with "LFT"); first solve_ndisj.

    (*iIntros (α ty E κ l tid q ?) "#LFT Hb Htok".*)
    (*iMod (bor_acc_cons with "LFT Hb Htok") as "[H Hclose]". done.
    iDestruct "H" as (vl) "[H↦ H]". (*try iDestruct "H" as ">[]".*)
    (* iDestruct "H" as ([|[[| |n]|]vl]) "[H↦ H]"; try iDestruct "H" as ">[]".*)
    iDestruct "H" as "Hown".
    iMod ("Hclose" $! ((∃ n:Z, l ↦ #n) ∗
            (l +ₗ 1) ↦∗: ty.(ty_own) tid) with "[] [-]")%I as "[H [Htok Htok']]".
    { iIntros "!> [Hn Hvl] !>". iDestruct "Hn" as (n') "Hn".
      iDestruct "Hvl" as (vl') "[H↦ Hvl]".
      iExists (#n'::vl'). rewrite heap_mapsto_vec_cons. iFrame. }
    { iNext. rewrite heap_mapsto_vec_cons. iDestruct "H↦" as "[Hn Hvl]".
      iSplitL "Hn"; eauto with iFrame. }
    iMod (bor_sep with "LFT H") as "[Hn Hvl]". done.*)
    (* iMod (bor_acc_cons with "LFT Hn Htok") as "[H Hclose]". done.*)
    iAssert ((q / 2).[κ] ∗ (ghostset'_inv α))%I with "[> -Htok]"
      as "[$ HQ]"; last first.
    { (*iDestruct "HQ" as (st γc) "HQ".*)
      iFrame "Htok".
      (* iMod (own_alloc (● (ghostcell'_st_to_R None))) as (γc) "H". done. *)
      (* iMod (lft_alloc_name γc with "LFT") as () "[#Hsing [Htok #Hα]]"; first done. (* "[% [Htok #Hα]]"; first done.*) *)

      iExists κ(*, γc*).
      iSplitR. by iApply lft_incl_refl.
      iMod (bor_create _ κ with "LFT HQ") as "[HQ HQ']"; first done.
      iApply bor_share.
      solve_ndisj.
      iFrame "∗". }
      (* done.
      rewrite /ghostcell'_inv.
      simpl.
      destruct st as [[]|?].
      iApply bor_create.
      iDestruct "HQ" as "> ?".
      done.
      simpl in "HQ".
      done.

      iIntros "!> H !>". iNext. iDestruct "H" as (γ st) "(H & _ & _)". eauto.
      iExists κ. } *)
    (* iAssert ((q / 2).[κ] ∗ ▷ ∃ γ, refcell_inv tid l γ κ ty)%I with "[> -Hclose]"
      as "[$ HQ]"; last first.
    { iMod ("Hclose" with "[] HQ") as "[Hb $]".
      - iIntros "!> H !>". iNext. iDestruct "H" as (γ st) "(H & _ & _)". eauto.
      - iMod (bor_exists with "LFT Hb") as (γ) "Hb". done.
        iExists κ, γ. iSplitR. by iApply lft_incl_refl. by iApply bor_na. }
    clear dependent n. iDestruct "H" as ([|n|n]) "Hn"; try lia.*)
    (* iMod (own_alloc (● None)) as (γ) "Hst". done. *)
    iMod (bor_exists with "LFT Hvl") as (vl) "Hvl"; first done.
    iMod (bor_sep with "LFT Hvl") as "[Hvl Hset]"; first done.
    iMod (bor_sep with "LFT Hset") as "[Hp Hset]"; first done.
    iMod (bor_exists with "LFT Hset") as (γc) "Hset"; first done.
    iMod (bor_sep with "LFT Hset") as "[Hsing Hset]"; first done.
    iMod (bor_persistent with "LFT Hsing Htok'") as "[>#Hsing Htok']"; first solve_ndisj.
    iMod (bor_sep with "LFT Hset") as "[Hinv Hset]"; first done.
    iMod (bor_persistent with "LFT Hinv Htok'") as "[#Hinv Htok']"; first solve_ndisj.
    iMod (lft_create with "LFT") as (ν) "[[Htok1 Htok2] #Hhν]". done.
    iMod (bor_acc with "LFT Hset Htok'") as "[H Hclose]"; first done.
    iPoseProof (cinv_open (*E*)lftE with "Hinv [H]") as "Hc"; first done. iFrame.
    iMod (own_alloc (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp(*, n*))))) as (γ) "Hst".
      { by apply auth_auth_valid. }
      iApply (fupd_mask_mono (↑lftN)); first done.
      iDestruct ("Hc" with "[]") as "Hc".
      iMod "Hc".
      iAssert ().
    iSpecialize ("Hc" $! γ).
    iDestruct "H" as (γc) "[> #Hsing [#Hinv > Hown]]".
    iPoseProof (cinv_open E with "Hinv [Hown]") as "Hc"; first done. iFrame.
    iMod "Hc".
    iMod (cinv_open with "> Hinv").
    iMod (own_update γc (● ghostcell'_st_to_R st) (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp))) with "Hown").
    
    (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp(*, n*))))) as "Hst".

      (* iMod (own_alloc (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp(*, n*))))) as (γ) "Hst".
      { by apply auth_auth_valid. } *)
    iMod (own_update _ _ (ghostcell'_st_to_R (Some (ν, false, (1/2)%Qp))) with "Hset"). (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp(*, n*))))) as (γ) "Hst".
      { by apply auth_auth_valid. } *)

      (*iApply (fupd_mask_mono (↑lftN)); first done.
      iMod (rebor _ _ (κ ⊓ ν) with "LFT [] Hset") as "[Hset Hh]". done.
      { iApply lft_intersect_incl_l. }
      iDestruct (lft_intersect_acc with "Htok' Htok1") as (q') "[Htok Hclose]".
      (* iMod (ty_share with "LFT Hvl Htok") as "[Hshr Htok]". done. *)
      iDestruct ("Hclose" with "Htok") as "[$ Htok]".
    iMod (bor_acc_cons with "LFT Hset Htok'") as "[> H Hclose]"; first done.
    iDestruct "H" as (st γc) "[#Hsing Hown]".
    iMod (own_update (ghostcell'_st_to_R (Some (ν, false, (1/2)%Qp))) with "Hown"). (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp(*, n*))))) as (γ) "Hst".
      { by apply auth_auth_valid. } *)(*

    iMod 
    rewrite /ghostset'_inv.
    iMod (lft_create with "LFT") as (ν) "[[Htok1 Htok2] #Hhν]". done.
      (* iMod (own_alloc (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp(*, n*))))) as (γ) "Hst".
      { by apply auth_auth_valid. } *)
      iApply (fupd_mask_mono (↑lftN)); first done.
      iMod (rebor _ _ (κ ⊓ ν) with "LFT [] Hset") as "[Hset Hh]". done.
      { iApply lft_intersect_incl_l. }
      iFrame "Htok'".
      rewrite /ghostset'_inv.
      iExists st, γc.

    iMod (bor_persistent with "LFT Hp Htok'") as "[>% Htok']"; first solve_ndisj.
    iMod (bor_exists with "LFT Hset") as (st) "Hset"; first done.
    iMod (bor_exists with "LFT Hset") as (γc) "Hset"; first done.
    iMod (bor_sep with "LFT Hset") as "[Hst Hset]"; first done.
    iMod (bor_persistent with "LFT Hst Htok'") as "[>#Hsing Htok']"; first solve_ndisj.
    iMod (lft_create with "LFT") as (ν) "[[Htok1 Htok2] #Hhν]". done.
      (* iMod (own_alloc (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp(*, n*))))) as (γ) "Hst".
      { by apply auth_auth_valid. } *)
      iApply (fupd_mask_mono (↑lftN)); first done.
      iMod (rebor _ _ (κ ⊓ ν) with "LFT [] Hset") as "[Hset Hh]". done.
      { iApply lft_intersect_incl_l. }
      iFrame "Htok'".
      rewrite /ghostset'_inv.
      iExists st, γc.
      iFrame "#".
      iMod (bor_share).
      
      ν.


      iMod (rebor _ _ (κ ⊓ ν) with "LFT [] Hvl") as "[Hvl Hh]". done.
      { iApply lft_intersect_incl_l. }
      iDestruct (lft_intersect_acc with "Htok' Htok1") as (q') "[Htok Hclose]".
      (* iMod (ty_share with "LFT Hvl Htok") as "[Hshr Htok]". done. *)
      iDestruct ("Hclose" with "Htok") as "[$ Htok]".
    iFrame.
    iExists st, γc.
    iMod (bor_acc with "LFT Hset Htok").
      (*iExists κ.*)
      iExists γ, (Some ()). simpl.
      rewrite /ghostcell'_inv.
      iFrame "Hst".


    iMod (bor_acc with "LFT Hset").
    iFrame "#".
    iFrame "Hst".
    iMod (bor_persistent with "LFT Hset Htok'") as "[>Hsing Htok']"; first solve_ndisj.
    iFrame.
    rewrite /ghostset'_inv.
    iExists None, γc. iFrame.
    simpl.
    (* - iMod (lft_create with "LFT") as (ν) "[[Htok1 Htok2] #Hhν]". done.
      iMod (own_alloc (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp(*, n*))))) as (γ) "Hst".
      { by apply auth_auth_valid. }
      iApply (fupd_mask_mono (↑lftN)); first done.
      iMod (rebor _ _ (κ ⊓ ν) with "LFT [] Hvl") as "[Hvl Hh]". done.
      { iApply lft_intersect_incl_l. }
      iDestruct (lft_intersect_acc with "Htok' Htok1") as (q') "[Htok Hclose]".
      iMod (ty_share with "LFT Hvl Htok") as "[Hshr Htok]". done.
      iDestruct ("Hclose" with "Htok") as "[$ Htok]".
      (*iExists κ.*)
      iExists γ, (Some ()). simpl.
      rewrite /ghostcell'_inv.
      iFrame "Hst".
      iFrame "Hst Hshr".
      iSplitR "Htok2"; last by iExists _; iFrame; rewrite Qp_div_2.
      iIntros "!> !> Hν". iMod ("Hhν" with "Hν") as "Hν". iModIntro. iNext. iMod "Hν".
      iApply fupd_mask_mono; last iApply "Hh". done. rewrite -lft_dead_or. auto.
    - iMod (own_alloc (● (refcell_st_to_R $ Some (static, true, (1/2)%Qp, n)))) as (γ) "Hst".
      { by apply auth_auth_valid. }
      iFrame "Htok'". iExists γ, _. iFrame. iSplitR.
      { rewrite -step_fupd_intro. auto. set_solver+. }
      iSplitR; [|done]. iExists (1/2)%Qp. rewrite Qp_div_2. iSplitR; [done|].
      iApply lft_tok_static.*)*)
  Qed. *)
  Next Obligation.
    iIntros (?????) "#Hκ H".
    iDestruct "H" as (γ) "[#? H]". (*"[[#? #?] [#? [#? H]]]".*)
    iDestruct "H" as (κ'') "[#? ?]".
    (* iDestruct "H" as (γ α') "[[#? #?] [#? [#? H]]]".*)
    iExists _. iFrame "#∗".
    iExists κ''.
    iSplit. by iApply lft_incl_trans.
    done.
    (* iApply at_bor_shorten.
    iApply lft_incl_trans. done. iApply lft_incl_refl.
    done.
    done. *)
    (*iExists _, _. iFrame "#∗".*)
    (* iDestruct "H" as (?) "?".
    iExists _. *)
    (* iSplit; [by iApply at_bor_shorten|by iApply frac_bor_shorten]. *)
    (* iApply lft_incl_trans; auto. *)


    (*iDestruct "H" as (β γ) "[#??]".
    iExists _, _. iFrame. iApply lft_incl_trans; auto.*)
    (* by iIntros (?????) "#Hκ H". *)
    (* by iApply frac_bor_shorten.
    (* iDestruct "H" as (β) "[#??]".
    iExists _. iFrame. iApply lft_incl_trans; auto. *)
    (* iIntros (??????) "#Hκ H". iDestruct "H" as (β γ) "[#??]".
    iExists _, _. iFrame. iApply lft_incl_trans; auto. *) *)
  Qed.
 
  Global Instance ghostset'_wf α (*`{!TyWf ty}*) : TyWf (ghostset' (*ty*)α) :=
    { ty_lfts := (*ty.(ty_lfts)*)[(*α*)]; ty_wf_E := (*ty.(ty_wf_E)*)[] }.

  (* Global Instance ghostset_type_ne : TypeNonExpansive ghostset.
  Proof. solve_type_proper. Qed. *)

  Global Instance ghostset'_ne : NonExpansive ghostset'.
  Proof.
    solve_proper.
  Qed.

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
    iIntros (α1 α2 [EQ1 EQ2] qL) "HL". (*generalize EQ. rewrite eqtype_unfold=>EQ'.*)
    iDestruct (EQ1(*'*) with "HL") as "#EQ1'".
    iDestruct (EQ2(*'*) with "HL") as "#EQ2'".
    (* iDestruct (ghostcell'_inv_proper with "HL") as "#Hty1ty2"; first done.
    iDestruct (ghostcell'_inv_proper with "HL") as "#Hty2ty1"; first by symmetry. *)
    iIntros "!# #HE".
    iSpecialize ("EQ1'" with "HE").
    iSpecialize ("EQ2'" with "HE").
    iSplit; [|iSplit; iIntros "!# * H"].
    - iPureIntro. simpl. congruence.
    - solve_proper_prepare.
      iDestruct "H" as "[$ H]".
      iDestruct "H" as (γ) "[#Hidx ?]".
      iDestruct "Hidx" as (α') "[?[[??]?]]".
      (* iDestruct "H" as (γ α') "[#? [#[??] [#Hsing [#Hinv Hst]]]]". *)
      iExists γ; iFrame "#∗".
      iExists α'; iFrame "#∗".
      iSplit; by iApply lft_incl_trans.
    - simpl.
      iDestruct "H" as (γ) "[#Hidx ?]".
      iDestruct "Hidx" as (α') "[?[[??]?]]".
      (* iDestruct "H" as (γ α') "[#? [#[??] [#Hsing [#Hinv Hst]]]]". *)
      iExists γ; iFrame "#∗".
      iExists α'; iFrame "#∗".
      (*iDestruct "H" as (γ α') "[#[? [??]] #[? ?]]". iExists γ, α'. iFrame "#∗".*)
      iIntros "!>".
      iSplit; by iApply lft_incl_trans. 
  Qed.

  Global Instance ghostset'_mono' E L : Proper (lft_eq' E L ==> eqtype E L) (ghostset').
  Proof.
    intros.
    split; by apply ghostset'_mono.
  Qed.

    (* rewrite /fupd.
    iDestruct "Hcontra" as "> False".
    iContradiction.
    iApply step_fupd_plain.
    rewrite bi.later_false_em.
    iMod "Hclose".
    iIntros "!>".
    iDestruct "Hcontra" as "> ?".
    done.
    
    rewrite -fupd_plain_later.
    rewrite fupd_plain_
    iApply fupd_plainly_mask.
      iMod ("Hcontra" with "[]").
    simpl.
    iModIntro.
    iMod fupd_intro_mask' as "Hclose'"; first solve_ndisj.
    iMod "Hclose'".
    iAssert (|={↑lftN,∅}▷=> (□ False))%I with "[Hcontra]" as "Hcontra".
    { iMod "Hcontra".
      iIntros "!>".
      iIntros "!>".
      iMod "Hcontra" as "#Hcontra".
      by iFrame "Hcontra". }
      iApply fupd_elim; last first.
    iMod ("Hcontra").
    
    iMod ("Hclose" with "[Hcontra]") as "_".
    iApply (fupd_mask_mono (↑lftN)). solve_ndisj.
    iApply fupd_plain_mask_empty.
    iApply (fupd_trans _ ∅).
    iApply fupd_
    iApply fupd_mask_weaken.
    iMod "Hcontra".
    iApply (fupd_mask_mono (↑lftN)). solve_ndisj.
    iApply fupd_plainly_mask.
    iMod ("Hcontra").

    rewrite step_fupd_intro/
    iApply fupd_
    iApply (fupd_trans _ (↑lftN)).
    iMod ("Hcontra").
    iFrame "Hcontra".
    rewrite /fupd.
    iApply fupd_intro_mask.
    iMod ("Hclose2" with "[]")
    
    
    iMod ("Hclose2" with "Htok2").
    rewrite step_fupd_mask_mono.

    iMod "H†1".
    iAssert (|={E ∖ ↑ghostcellN.@γ2 ∖ ↑ghostcellN.@γ1,E,E}▷=> False)%I with "[H†1 Hclose1 Hclose2 Htok2]" as "Hfoo".
    { 
    iDestruct ("Hdead2" with "Htok2") as "H†2".
    iSpecialize ("Hdead2" with "Htok2").
    iApply step_fupd_wand.
    iMod 

    iApply fupd_mask.
    iApply (fupd_mask_mono (↑lftN)). solve_ndisj.
    iMod ("Hdead1" with "Htok1").
    iDestruct "Hγ1" as "[]".

    iFrame. *)

    (* (∃ γc (st : ghostcell'_st), singleton_own α γc ∗ own γc (● (ghostcell'_st_to_R st)) ∗
              ([∗ map] o ∈ omap id st, ∃ q', ⌜((o.2) + q')%Qp = 1%Qp⌝ ∗ (q').[o.1.1])*)(* ∗
      match st return _ with
      | None =>
        (* Not borrowed. *)
        True
      | Some (ν, rw, q) =>
        (*∃ γc, own γc (◯ (ghostcell'_st_to_R (Some ((ν, rw), q)))) ∗*)
        (*(1.[ν] ={↑lftN,∅}▷=∗ _) ∗*)
        (∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν])(* ∗
        if rw then (* Mutably borrowed. *) True
        else       (* Immutably borrowed. *) ty.(ty_shr) (β ⊓ ν) tid l*)
      end*)(*)%I.*)

  (* Definition ghostcell'_inv tid (l : loc) (γ : gname) (β : lft) (α : lft) ty : iProp Σ :=
    singleton_own α y ∗
    (∃ (st : optionUR unitR) γc, (*l ↦ #(Z_of_refcell_st st) ∗ *)own γ (● (*(ghostcell'_st_to_R st)*)st) ∗
      ∃ yc, 
      match st return _ with
      | None =>
        (* Not borrowed. *)
        cinv_own γc 1
        (*&{β}(l ↦∗: ty.(ty_own) tid)*)
      | Some (*(ν, rw, q)*)() =>
        ∃ γc ν (rw : Datatypes.bool) q,
          singleton_own α γc ∗ own γc (◯ (ghostcell'_st_to_R ({[ γ := Some ((ν, rw), q) ]}))) ∗
          (1.[ν] ={↑lftN,∅}▷=∗ &{β}(l ↦∗: ty.(ty_own) tid)) ∗
          (*(∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν])*)q.[ν] ∗
          if rw then (* Mutably borrowed. *) True
          else       (* Immutably borrowed. *) ty.(ty_shr) (β ⊓ ν) tid l
      end)%I.*)

  (* For ghostcell': if None, not borrowed, *)
  (* 
    Idea:

    We know
      &{β ⊓ ν}(l ↦∗: ty.(ty_own) tid) -∗
      (q).[β ⊓ ν] ={E}=∗
      ty.(ty_shr) t (β ⊓ ν) tid l ∗ (q).[β ⊓ ν]

    If ν = static (or whatever) this implies
      &{β}(l ↦∗: ty.(ty_own) tid) -∗
      (q).[β] ={E}=∗
      ty.(ty_shr) t (β) tid l ∗ (q).[β ⊓ ν]

    From frac_bor_lft_incl:
      &frac{κ} (λ q' : Qp, (q * q').[κ']) -∗ κ ⊑ κ'

      &frac{ν) (λ q' : Qp (q * q').[ν])

    Suppose initially we have &{β} (ghostset'_inv γ α).
    Then we can open it to extract ghostset'_inv γ α.
    I think we need an atomic invariant for the cell (at least when not open for reading).
      (∃ β γc, κ ⊑ β ∗
        &at{β, ghostcellN}(
          ∃ st' : option Datatypes.bool,
          own γc (to_agree <$> st') ∗
          match st' with
          | None =>
            &{β}(l ↦∗: ty.(ty_own) tid)
          | Some rw =>
            ∃ γ,
              singleton_own α γ ∗
              inv ghostcellN (ghostset'_inv γ α) ∗
              ∃ (ν : lft) q q',
                own γ (ghostcell'_st_to_R (ν, [†ν])) ∗
                ([†ν] ={↑lftN}=∗ &{β}(l ↦∗: ty.(ty_own) tid)) ∗
                ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν] ∗
                if rw then True
                else ty.(ty_shr) (β ⊓ ν) tid l
          end
        ))%I.

          | Some true => (* locked for write *)
            True (*the owned quantity is extracted*)
          | Some false => (* locked for read *)
            ∃ γ,
              singleton_own α γ ∗
              inv ghostcellN (ghostset'_inv γ α) ∗
              ∃ (ν : lft) q q',
                own γ (ghostcell'_st_to_R (ν, [†ν])) ∗
                ([†ν] ={↑lftN}=∗ &{β}(l ↦∗: ty.(ty_own) tid)) ∗
                ty.(ty_shr) (β ⊓ ν) tid l ∗
                ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν]
          end
        ))%I.
       True
                □ (1.[ν] ={↑lftN,∅}▷=∗ [†ν]) ∗
                ([†ν] ={↑lftN}=∗ &{α}((l +ₗ 1) ↦∗: ty.(ty_own) tid)) ∗

    &at{β, ghostcellN}(
      
    )

    So, initially, we have
      ∃ γ q1 q2 ν,
             singleton_own α γ ∗
             ⌜(q1 + q2)Qp = 1%Qp⌝ ∗
             inv ghostcellN (ghostset'_inv γ α)) ∗
      &frac{ν} (λ q' : Qp, ∃ q,
                           q' = q * q2 ∗
                           own γ (ghostcell'_st_to_R (ν, &{β}(l ↦∗: ty.(ty_own) tid), q * q1) ∗
                           (q').[ν]
      &at{β, ghostcellN}(own γ (ghostcell'_st_to_R (ν, &{β}(l ↦∗: ty.(ty_own) tid), q'')) ∗
                         (q).[ν]
      &frac{β} (λ q' : Qp, own γ (ghostcell'_st_to_R (ν, &{β}(l ↦∗: ty.(ty_own) tid), q'' * q')) 
                           (q ∗ q').[ν]
                           (∃ q'', ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν])
                           own γc v (q ∗ q') (*P'*), (*□ ▷ (P ↔ P') ∗*)


      &frac{β} (λ q' : Qp, ∃ q, singleton_own α γ ∗
                                [1].[ν] =∗ &{β} (ty.(ty_own) tid) ∗ (q * q').[ν] )
     &{β}(l ↦∗: ty.(ty_own) tid) but no sharing.

    If β ⊑ ν, this implies (lft_incl_glb, lft_incl_acc)
      &{β}(l ↦∗: ty.(ty_own) tid) -∗
      (q).[β] ={E}=∗
      ty.(ty_shr) t (β) tid l ∗ (q).[β ⊓ ν]

    If we can get &{β ⊓ ν}
   *)
  (*
          ∃ st : ghostcell'_st,
           own γ (● (ghostcell'_st_to_R st)) ∗
           match st return _ with
           | None => True
           | Some None => own γ (◯ (ghostcell'_st_to_R (Some None)))
           | Some (Some _) => False
           (* | Some (Some (ν, q%Qp)) =>
             ∃ q' : Qp, own γ (◯ (ghostcell'_st_to_R (Some (Some (ν, q')))))*)
           end)%I;(*
*)*)
  Definition ghostcell'_inv tid (l : loc) (*(γ' : gname)*)(γc : gname) (*(κ : lft)*) (β : lft) (α : lft) (ty : type) : iProp Σ :=
    (*(∃ l':loc, (*∀ κ', *)&frac{κ}(λ q', l ↦{q'} #l') ∗
    □ (∀ F q, (*κ' ⊑ κ →  *)⌜↑shrN ∪ lftE ⊆ F⌝ -∗ q.[κ(*'*)] ={F,F∖↑shrN}▷=∗
                    (ty.(ty_shr) κ(*'*) tid l') ∗ q.[κ(*'*)]))%I*)
        ((*∃ st' : option Datatypes.bool,*)
          ∃ st' : option (option lft),
          (*own γc (● ((λ st', match st' with
                             | None => Cinl (Excl ())
                             | Some p => Cinr (to_agree p)
                             end) <$> st')) ∗*)
          match st' with
          | None =>
            &{β}(l ↦∗: ty.(ty_own) tid)
          | Some rw =>
            ∃ γ, ghostset'_idx γ α ∗
            match rw with
            | None => (*(own γ (◯ (ghostcell'_st_to_R (Some None))))*)
              ∃ κ', (*κ' ⊑ β ∗*)
                    &{κ'} (own γ (◯ (ghostcell'_st_to_R (Some None)))) ∗
                    ([†κ'] ={↑lftN}=∗ &{β} (l ↦∗: ty_own ty tid))
            | Some ν =>
              (∃ (*ν*)κ' (*(q q' : Qp)*)q',
                ((*∃ κ', *)(*β ⊑ κ'*)(* ⊑ (*β*)ν*)(*κ' ⊑ ν ∗ *)&{(*ν*)(*β κ'*)(*β ⊓ *)(*β*)κ'(* ⊓ ν*)(*κ'*)(* ⊓ κ'*)} (own γ (◯ (ghostcell'_st_to_R (Some (Some ((κ', q')))))))) ∗
                (*□ (1.[ν] ={↑lftN,∅}▷=∗ [†ν]) ∗*)
                (*([†ν] ={↑lftN}=∗ &{κ'}(own γ (◯ (ghostcell'_st_to_R (Some (Some ((κ', q')))))))) ∗*)
                ([†(*(κ' ⊓ ν)*)(β ⊓ κ')] ={↑lftN}=∗ &{β}(l ↦∗: ty.(ty_own) tid)) ∗
                (*□ ∀ F q, ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ q.[α ⊓ κ] ={F, F∖↑shrN}▷=∗
                          ty.(ty_shr) (α ⊓ κ) tid (l' +ₗ 1) ∗ q.[α ⊓ κ] |}%I.*)
                ty.(ty_shr) (β ⊓ (*(κ' ⊓ ν)*)κ') tid l(* ∗
                            ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν]*))
            end
          end)%I.
            (*∃ γ, singleton_own α γ ∗
                 if rw        own γ (◯ (ghostcell'_st_to_R (Some st))) ∗
            match st with
            | 
                            
            ∃ γ (ν : lft) q,
              singleton_own α γ ∗
              ([†ν] ={↑lftN}▷=∗ &{β}(○ ty.ty_own (ghostset α)))
              own γ (◯ (ghostcell'_st_to_R (Some (ν, (*[†ν], *)q)))) ∗

              match y with
              | None => False
              | 
              (* inv ghostcellN (ghostset'_inv γ α) ∗*)
              ∃ (ν : lft) q (*q'*),
                own γ (◯ (ghostcell'_st_to_R (Some (ν, (*[†ν], *)q)))) ∗
                (*own γ (ghostcell'_st_to_R (ν, (*[†ν], *)q)) ∗*)
                ([†ν] ={↑lftN}▷=∗ &{β}(l ↦∗: ty.(ty_own) tid)) ∗
                (*⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν] ∗*)
                if rw then True
                else ty.(ty_shr) (β ⊓ ν) tid l
          end
        )%I.*)

   (*(∃ st' : option Datatypes.bool, (*l ↦ #(Z_of_rwlock_st st) ∗ *)own γ' ((*● *)to_agree <$> st') ∗*)
    (*∃ γ, singleton_own α γ ∗
    ∃ ν q q' (*P'*), (*□ ▷ (P ↔ P') ∗*)
              own γ (ghostcell'_st_to_R (ν, &{β}(l ↦∗: ty.(ty_own) tid), q)) ∗
              ∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗ (qβ ∗ q')
              if rw then (* Mutably borrowed *) (∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν])
              else (* Immutably borrowed *) ty.(ty_shr) (β ⊓ ν) tid (l +ₗ 1)
   )%I.
      match st' return _ with
      | None =>
        (* Not borrowed. *)
        &{β}(l ↦∗: ty.(ty_own) tid)
      | Some rw =>
        (* Borrowed *)
        □ (1.[ν] ={↑lftN,∅}▷=∗ [†ν])
           ∃ γ β, &{β}((l +ₗ 1) ↦∗: ty.(ty_own) tid) ∗
             α ⊑ β ∗ &at{β,rwlockN}(rwlock_inv tid l γ β ty) ∗

        ∃ γ, singleton_own α γ ∗
        ∃ ν q P', □ ▷ (P ↔ P') ∗
                  own γ (ghostcell'_st_to_R (ν, q, &{β}(l ↦∗: ty.(ty_own) tid))) ∗
        if rw then (* Mutably borrowed. *) True
        else (* Immutably borrowed *)
      (* | Some (ν, rw, q) =>
        if rw then (* Mutably borrowed. *) True
        else (* Immutably borrowed *)
          
          ∃ (ν : lft) q', ν ≡ to_agree ν ∗
                  □ (1.[ν] ={↑lftN,∅}▷=∗ [†ν]) ∗
                  ([†ν] ={↑lftN}=∗ &{α}((l +ₗ 1) ↦∗: ty.(ty_own) tid)) ∗
                  ty.(ty_shr) (α ⊓ ν) tid (l +ₗ 1) ∗
                  ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν]
      | _ => (* Locked for write. *) True *)
      end)%I.*)

  (* Definition ghostcell'_inv tid (l : loc) (γ : gname) (β : lft) (α : lft) ty : iProp Σ :=
    (∃ st : optionUR unitR, (*l ↦ #(Z_of_refcell_st st) ∗ *)own γ (● (*(ghostcell'_st_to_R st)*)st) ∗
      match st return _ with
      | None =>
        (* Not borrowed. *)
        &{β}(l ↦∗: ty.(ty_own) tid)
      | Some (*(ν, rw, q)*)() =>
        ∃ γc ν rw q, singleton_own α γc ∗ own γc (◯ (ghostcell'_st_to_R (Some ((ν, rw), q)))) ∗
        (1.[ν] ={↑lftN,∅}▷=∗ &{β}(l ↦∗: ty.(ty_own) tid)) ∗
        (∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν]) ∗
        if rw then (* Mutably borrowed. *) True
        else       (* Immutably borrowed. *) ty.(ty_shr) (β ⊓ ν) tid l
      end)%I. *)

  Global Instance ghostcell'_inv_type_ne n tid l γ β α :
    Proper (type_dist2 n ==> dist n) (ghostcell'_inv tid l γ (*κ*) β α).
  Proof.
    solve_proper_core
      ltac:(fun _ => exact: type_dist2_S || f_type_equiv || f_contractive || f_equiv).
  Qed.

  Global Instance ghostcell'_inv_ne tid l γ β α : NonExpansive (ghostcell'_inv tid l γ (*κ*) β α).
  Proof.
    intros n ???(*?*). eapply ghostcell'_inv_type_ne, type_dist_dist2. done.
  Qed.

  Lemma ghostcell'_inv_proper E L κ1 κ2 ty1 ty2 qL :
    lft_eq' E L κ1 κ2 →
    eqtype E L ty1 ty2 →
    llctx_interp L qL -∗ ∀ tid l γ (*κ*) β, □ (elctx_interp E -∗
    ghostcell'_inv tid l γ (*κ*) β κ1 ty1 -∗ ghostcell'_inv tid l γ (*κ*) β κ2 ty2).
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
    iDestruct "H" as (rw) (*"[? H]"*)"H"; iExists rw; destruct rw as [[ν|]|]; iFrame "∗";
      last by iApply "Hb".
    iDestruct "H" as (γc (*agν rw ?*)) "(#Hsing&H)".
    (* iDestruct "H" as "(#Hinv& H)". *)
    iExists γc; iFrame "#".
    (*iDestruct "H" as ((*agν q*)) "(Hag&Hh&Hend)";
    iExists _, q; iFrame "∗#".*)
    iSplitR.
    { iDestruct "Hsing" as (α') "[?[[??]?]]".
      (* iDestruct "H" as (γ α') "[#? [#[??] [#Hsing [#Hinv Hst]]]]". *)
      iExists α'; iFrame "#∗".
      iSplit; by iApply lft_incl_trans. }
    (* iDestruct "H" as (κ' (*q *)q') "(Hag&?&Hh&Hend&%&Hq')"; *)
    iDestruct "H" as (κ' (*q *)q') "(Hag&Hh&H)";
    iExists κ', (*q, *)q'; iFrame "∗#%".
    (* iDestruct "H" as (agν q q') "(Hag&Hh&%&Hq'&Hend)";
    iExists _, q, q'; iFrame "∗#%". *)
    iSplitL "Hh".
    { iIntros "Hν". iMod ("Hh" with "Hν") as "Hh". iModIntro. (*iNext.*)
      (*iMod "Hh". *)by iApply "Hb". }
    (*destruct rw; try done. by iApply "Hshr".*)
    by iApply "Hshr".
    (* iFrame.
      iDestruct "H" as "(&Hag&Hh&$&Hend)";
    iDestruct "H" as "(#Hsing&Hag&Hh&$&Hend)";
    iDestruct "H" as (γc (*agν rw ?*)) "H".
    iExists _, _, rw, _; iDestruct "H" as "(#Hsing&Hag&Hh&$&Hend)";
      try iApply "Hb"; iFrame "#".
    (* iDestruct "H" as (ν q') "(Hag & #Hend & Hh & ? & ? & ?)". iExists ν, q'. *)
    iFrame "Hag".
    iSplitL "Hh".
    { iIntros "Hν". iMod ("Hh" with "Hν") as "Hh". iModIntro. iNext.
      iMod "Hh". by iApply "Hb". }
    destruct rw; try done. by iApply "Hshr". *)
    iDestruct "H" as (γ') "H".
    iExists γ'.
    iDestruct "H" as "[#H H']".
    iSplit.
    { 
      iDestruct "H" as (α') "[?[[??]?]]".
      (* iDestruct "H" as (γ α') "[#? [#[??] [#Hsing [#Hinv Hst]]]]". *)
      iExists α'; iFrame "#∗".
      iSplit; by iApply lft_incl_trans. }
    iDestruct "H'" as (κ') "H'".
    iExists κ'. iDestruct "H'" as (*"($ & $ & H')"*)"($ & H')".
    iIntros "Hκ'". iMod ("H'" with "Hκ'"). by iApply "Hb".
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
         (* ∃ (l' : loc),
           &frac{κ} (λ q, l↦∗{q} [ #l']) ∗

         □ (∀ F q, ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ q.[κ] ={F,F∖↑shrN}▷=∗
                         (ty.(ty_shr) κ tid l) ∗ q.[κ]))%I |}. *)
         (∃ β γ, κ ⊑ β ∗ &at{β, ghostcellN(*_invN*)}(ghostcell'_inv tid l γ (*κ*) β α ty))%I |}.
  Next Obligation.
    iIntros (????) "H". by rewrite ty_size_eq.
  Qed.
  Next Obligation.
    iIntros (α ty E κ l tid q ?) "#LFT Hvl [Htok Htok']".
    iAssert ((q / 2).[κ] ∗ ▷ ∃ γ, ghostcell'_inv tid l γ (*κ*) κ α ty)%I with "[> -Htok]"
      as "[$ HQ]"; last first.
    { iDestruct "HQ" as (γ) "HQ".
      iFrame "Htok".
      iExists κ, γ.
      iSplitR. by iApply lft_incl_refl.
      iMod (bor_create _ κ with "LFT HQ") as "[HQ HQ']"; first done.
      iApply bor_share.
      solve_ndisj.
      iFrame "∗". }
    iFrame. iMod (own_alloc (● None)) as (γ) "Hst". done. iExists γ, None. by iFrame.
  Qed.
  Next Obligation.
    iIntros (??????) "#Hκ H". iDestruct "H" as (β γ) "[#? #Hatc]".
    iExists (*_*)(*_*)_, γ. iSplitR; first by iApply lft_incl_trans(*lft_incl_refl*); auto.
    (* iApply (at_bor_shorten with "[]"). by iApply lft_incl_trans; auto. *)
    (* iApply (at_bor_iff with "[] Hatc").
    { iIntros "!> !>".
      iSplit.
      - iIntros "H".
        iDestruct "H" as (rw) (*"[? H]"*)"H"; iExists rw; destruct rw as [[ν|]|]; iFrame "∗"(*;
          last first*).
        (* { iApply lft_incl_trans. } *)
        iDestruct "H" as (γc (*agν rw ?*)) "(#Hsing&H)".
        (* iDestruct "H" as "(#Hinv& H)". *)
        iExists γc; iFrame "#".
        (*iDestruct "H" as ((*agν q*)) "(Hag&Hh&Hend)";
        iExists _, q; iFrame "∗#".*)
        iDestruct "H" as (q q' κ'0) "(Hag&?&Hh&Hend&%&Hq')";
        iExists q, q', κ'0; iFrame "∗#%".
        (* iDestruct "H" as (agν q q') "(Hag&Hh&%&Hq'&Hend)";
        iExists _, q, q'; iFrame "∗#%". *)
        (* iSplitL "Hag"; last admit. *)
        iApply (bor_shorten with "[] Hag").
        { iApply lft_intersect_mono; first done.
          iApply lft_incl_refl. }
      - iIntros "H".
        iDestruct "H" as (rw) (*"[? H]"*)"H"; iExists rw; destruct rw as [[ν|]|]; iFrame "∗".
        iDestruct "H" as (γc (*agν rw ?*)) "(#Hsing&H)".
        (* iDestruct "H" as "(#Hinv& H)". *)
        iExists γc; iFrame "#".
        (*iDestruct "H" as ((*agν q*)) "(Hag&Hh&Hend)";
        iExists _, q; iFrame "∗#".*)
        iDestruct "H" as (κ'0 q q') "(Hag&?&Hh&Hend&%&Hq')";
          iExists κ'0, q, q'.
        iFrame "∗#%".
        (* iDestruct "H" as (agν q q') "(Hag&Hh&%&Hq'&Hend)";
        iExists _, q, q'; iFrame "∗#%". *)
        rewrite !bor_unfold_idx.
        iApply (bor_shorten with "[] Hag").
        { iApply lft_intersect_mono; first done.
          iApply lft_incl_refl. }
        iSplitL "Hh".
        { iIntros "Hν". iMod ("Hh" with "Hν") as "Hh". iModIntro. (*iNext.*)
          (*iMod "Hh". *)by iApply "Hb". }
        (*destruct rw; try done. by iApply "Hshr".*)
        by iApply "Hshr".
        (* iFrame.
          iDestruct "H" as "(&Hag&Hh&$&Hend)";
        iDestruct "H" as "(#Hsing&Hag&Hh&$&Hend)";
        iDestruct "H" as (γc (*agν rw ?*)) "H".
        iExists _, _, rw, _; iDestruct "H" as "(#Hsing&Hag&Hh&$&Hend)";
          try iApply "Hb"; iFrame "#".
        (* iDestruct "H" as (ν q') "(Hag & #Hend & Hh & ? & ? & ?)". iExists ν, q'. *)
        iFrame "Hag".
        iSplitL "Hh".
        { iIntros "Hν". iMod ("Hh" with "Hν") as "Hh". iModIntro. iNext.
          iMod "Hh". by iApply "Hb". }
        destruct rw; try done. by iApply "Hshr". *)
        iDestruct "H" as (γ') "H".
        iExists γ'.
        iDestruct "H" as "[#H $]".
        iDestruct "H" as (α') "[?[[??]?]]".
        (* iDestruct "H" as (γ α') "[#? [#[??] [#Hsing [#Hinv Hst]]]]". *)
        iExists α'; iFrame "#∗".
        iSplit; by iApply lft_incl_trans.

        iDestruct (NN
      last by iApply "Hb".
    iDestruct "H" as (γc (*agν rw ?*)) "(#Hsing&H)".
    (* iDestruct "H" as "(#Hinv& H)". *)
    iExists γc; iFrame "#".
    (*iDestruct "H" as ((*agν q*)) "(Hag&Hh&Hend)";
    iExists _, q; iFrame "∗#".*)
    iSplitR.
    { iDestruct "Hsing" as (α') "[?[[??]?]]".
      (* iDestruct "H" as (γ α') "[#? [#[??] [#Hsing [#Hinv Hst]]]]". *)
      iExists α'; iFrame "#∗".
      iSplit; by iApply lft_incl_trans. }
    iDestruct "H" as (q q' κ') "(Hag&?&Hh&Hend&%&Hq')";
    iExists q, q', κ'; iFrame "∗#%".
    (* iDestruct "H" as (agν q q') "(Hag&Hh&%&Hq'&Hend)";
    iExists _, q, q'; iFrame "∗#%". *)
    iSplitL "Hh".
    { iIntros "Hν". iMod ("Hh" with "Hν") as "Hh". iModIntro. (*iNext.*)
      (*iMod "Hh". *)by iApply "Hb". }
    (*destruct rw; try done. by iApply "Hshr".*)
    by iApply "Hshr".
    (* iFrame.
      iDestruct "H" as "(&Hag&Hh&$&Hend)";
    iDestruct "H" as "(#Hsing&Hag&Hh&$&Hend)";
    iDestruct "H" as (γc (*agν rw ?*)) "H".
    iExists _, _, rw, _; iDestruct "H" as "(#Hsing&Hag&Hh&$&Hend)";
      try iApply "Hb"; iFrame "#".
    (* iDestruct "H" as (ν q') "(Hag & #Hend & Hh & ? & ? & ?)". iExists ν, q'. *)
    iFrame "Hag".
    iSplitL "Hh".
    { iIntros "Hν". iMod ("Hh" with "Hν") as "Hh". iModIntro. iNext.
      iMod "Hh". by iApply "Hb". }
    destruct rw; try done. by iApply "Hshr". *)
    iDestruct "H" as (γ') "H".
    iExists γ'.
    iDestruct "H" as "[#H $]".
    iDestruct "H" as (α') "[?[[??]?]]".
    (* iDestruct "H" as (γ α') "[#? [#[??] [#Hsing [#Hinv Hst]]]]". *)
    iExists α'; iFrame "#∗".
    iSplit; by iApply lft_incl_trans.

        iIntros "Hcell".
        iDestruct "Hcell" as (rw) "Hcell".
        {NN
      - iIntros "H".
    } *)
    done.
  Qed.

  Global Instance ghostcell'_wf α `{!TyWf ty} : TyWf (ghostcell' α ty) :=
    { ty_lfts := ty.(ty_lfts)(*[α]*); ty_wf_E := ty.(ty_wf_E)(*[]*) }.

  Global Instance ghostcell'_type_ne α : TypeNonExpansive (ghostcell' α).
  Proof.
    constructor;
      solve_proper_core ltac:(fun _ => exact: type_dist2_S || (eapply ghostcell'_inv_type_ne; try reflexivity) ||
                                              f_type_equiv || f_contractive || f_equiv).
  Qed.

  Global Instance ghostcell'_ne α : NonExpansive (ghostcell' α).
  Proof.
    constructor; solve_proper_core ltac:(fun _ => (eapply ty_size_ne; try reflexivity) || f_equiv).
  Qed.

  Global Instance ghostcell'_mono E L : Proper (lft_eq' E L ==> eqtype E L ==> subtype E L) (ghostcell').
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
    iSplit; [|iSplit; iIntros "!# * H"].
    - iPureIntro. simpl. congruence.
    - simpl; by iApply "Hown".
    - simpl. iDestruct "H" as (a γ) "[Ha H]". iExists a, γ. iFrame.
      iApply at_bor_iff; last done. iNext; iAlways; iSplit; iIntros "H".
      by iApply "Hty1ty2". by iApply "Hty2ty1".
  Qed.

  Lemma ghostcell'_mono' E L κ1 κ2 ty1 ty2 :
    lft_eq' E L κ1 κ2 → eqtype E L ty1 ty2 → subtype E L (ghostcell' κ1 ty1) (ghostcell' κ2 ty2).
  Proof. intros. by eapply ghostcell'_mono. Qed.
  Global Instance ghostcell'_proper E L : Proper (lft_eq' E L ==> eqtype E L ==> eqtype E L) (ghostcell').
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
    do 5 f_equiv.
    unfold ghostcell'_inv.
    rewrite at_bor_proper; first done.
    do 7(*8*) f_equiv; last first.
    { by (iSplit; iIntros; by iApply Hsend). }
    do 9(*11*) f_equiv; last first.
    { by (iSplit; iIntros; by iApply Hsend). }
    do 6(*11*) f_equiv; last first.
    { by (iSplit; iIntros; by iApply Hsync). }
    do 6(*5*) f_equiv.
    iSplit; iIntros; by iApply Hsend.
  Qed.

  (* Instance ghostset'_fractional γ : Fractional (λ q : Qp, own γ (◯ Some (Cinr q))).
  Proof.
    intros p q.
    by rewrite -own_op -auth_frag_op -Some_op -frac_op'. 
  Qed. *)

  Definition ghostset'_new (call_once : val) (R_F : type) : val :=
    funrec: <> [(*"n";*)"f"] :=
      let: "call_once" := call_once in
      let: "n" := new (#0::nil) in
      (*letalloc: "n" <- (*!#0*) in*)
      letcall: "r" := "call_once" ["f";"n"]%E in
      letalloc: "r'" <-{ R_F.(ty_size)} !"r" in
      delete [ #R_F.(ty_size); "r"];;
      (* delete [ #1; "n"];; *)
      (*letcall: "r" := *)(*return: ["call_once" ["f";#0]]%E*)(*in
      return: ["r"]*)
      (*(*if: !"n" ≤ #-1 then (panic [])
      else*)
      let: "r" := "f" [(*"n"*)#0] in*)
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
    iMod (lctx_lft_alive_tok (ϝ ⊓ lft_intersect_list ϝl) with "HE HL") as (qϝf) "(Hϝf & HL & Hclosef)"; [solve_typing..|].
    iMod (own_alloc (● (None : ghostcell'_stR))) as (γ) "Hown"; first done.

    (* iMod (own_alloc (● (ghostcell'_st_to_R (Some (static, (*True%I, *)1%Qp))))) as (γ) "Hown".
    { (*by apply auth_auth_valid.*) apply auth_auth_valid. by split; last apply frac_valid'. } *)
    (*iMod (lft_alloc_name γ with "LFT") as (α) "[#Hsing [Htok Hα]]"; first done.*)
    iMod (lft_create with "LFT") as (α) "[Htok Hα]"; first done.
    iMod (inv_alloc (ghostcellN .@ γ) with "Htok") as "Hinv".
    iAssert (ghostset'_idx γ α)%I with "[Hα Hinv]" as "#Hidx".
    { iExists α.
      iFrame.
      by iSplit; iApply lft_incl_refl. }
    (* iApply fupd_wp.
    iApply (fupd_mask_mono (↑ghostcellN.@γ)). done.
    iMod (inv_open with "Hinv") as "[>Htok Hclose]". done.
    iModIntro.
    iApply fupd_mask_mono. *)
    (* iMod (inv_alloc ghostcellN _ (ghostset'_inv γ α) with "[Hown]") as "Hown". *)
    (*iMod (bor_create _ α (∃ γ', ghostset'_inv γ' static)%I with "LFT [Hown]") as "[Hown Hdead]". done.*)
    (* { rewrite /ghostset'_inv.
      iExists _, (*_*)None; iFrame "Hown".
      (* iApply lft_tok_static. *)
      (* iSplitR.
      { iIntros "!> H".
        iApply (step_fupd_mask_mono ∅); [done|solve_ndisj|done]. }

      
      iApply step_fupd_plain_forall.
      iApply step_fupd_wand. *)
      (* step_fupd_plain_forall
         step_fupd
         step_fupd_mask_mono
         step_fupdN_mono
      apply _.
      iNext.
      iIntros ">".
      iIntros.
      iModIntro.
      iMod "Hα".
      iSplit; first eauto. *)
    } *)
    wp_let.
    (* iApply fupd_wp. iMod (inv_open with "Hinv") as "[>Htok Hclose]". done.
    iDestruct (lft_intersect_acc with "Htok Hϝf") as (?) "[Hαϝ Hcloseα]". *)
    rewrite !tctx_hasty_val.
    iApply (type_call_iris _ [ϝ ⊓ lft_intersect_list ϝl] α [_;_]  _ _ _ _ with "LFT HE Hna [Hϝf] Hf [Hn Henv Hown]"); try solve_typing.
    (* iApply (type_call_iris _ [α; ϝ ⊓ lft_intersect_list ϝl] α [_;_]  _ _ _ _ with "LFT HE Hna [Hαϝ] Hf [Hn Henv Hown]"); try solve_typing. *)
    (*+ simpl.
      iIntros (ϝ').
      simpl.
      rewrite /elctx_sat.
      iIntros (qL) "L".
      iIntros "!>".
      iIntros "[% Henv]".
      rewrite /elctx_interp.
      rewrite !big_sepL_app.
      iDestruct "Henv" as "($ & ? & ? & ?)".
      rewrite /ty_outlives_E /=.
      iFrame.
      simpl in *.
      
      rewrite /elctx_interp /=.
      rewrite /ty_outlives_E /=.
      rewrite big_sepL_app.
      cbv.
      cbn.
      rewrite /elctx_elt_interp /=.
      simpl.
      iApply elctx_sat_subseteq.
      iApply elctx_sat_lft_incl.
      admit. *)
    + rewrite /=.
      by rewrite right_id.
    + rewrite /= right_id !tctx_hasty_val ownptr_uninit_own.
      iFrame.
      rewrite ownptr_own.
      iDestruct "Hn" as (l vl) "(% & Hl & Hfree)".
      iExists l, vl.
      iFrame "%".
      subst.
      simpl.
      iFrame.
      iSplit; first by refine (match vl with Vector.nil => _ end).
      (* eauto.
      rewrite /ghostset'_own; eauto. *)
      iExists γ.
      iFrame "#".
      iExists None; eauto.
      (* iFrame.
      iMod (bor_exists with "LFT Hown") as (γ') "Hown".
      iExists γ. done. *)
    + iIntros (r) "Hna Hf Hown".
      simpl_subst.
      (* iDestruct ("Hcloseα" with "[Hf]") as "[Htok Hf]"; first by rewrite right_id. *)
      rewrite right_id.
      iMod ("Hclosef" with "Hf HL") as "HL".
      wp_let.
      iApply (type_type _ _ _ [ r ◁ box R_F ]
            with "[] LFT HE Hna HL Hc"); try solve_typing; last by rewrite !tctx_interp_singleton tctx_hasty_val.
      iApply type_letalloc_n; [solve_typing..|].
      iIntros (r').
      simpl_subst.
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.
  Qed.

  Definition ghostcell'_new : val :=
    funrec: <> [(*"n";*)"n"] :=
      (* let: "n'" := !"n" in
      letalloc: "r" (*<-{1}*)<- !"n'" in *)
      return: ["n"].

  Lemma ghostcell'_new_type `{!TyWf ty} :
    typed_val ghostcell'_new (fn(∀ '(α), ∅; ty) → (ghostcell' α ty))%T.
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros (α ϝ ϝl qϝl ret args). inv_vec args=>(*n *)n. simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk Hn".
    rewrite tctx_interp_singleton tctx_hasty_val.
    iAssert (ty_own (box (ghostcell' α ty)) tid [n])%I with "[Hn]" as "Hn".
    { rewrite !ownptr_own.
      iDestruct "Hn" as (l vl) "(% & Hl & Hown & Hfree)".
      by iExists l, vl; simpl; iFrame "%∗". }
    rewrite -tctx_hasty_val -tctx_interp_singleton.
    iApply (type_type with "[] LFT HE Hna HL Hk Hn").
    iApply type_jump; solve_typing.
  Qed.

  Definition ghostcell'_get : val :=
    funrec: <> [(*"n";*)"s";"c"] :=
      Endlft ;;
      Skip ;;
      return: ["c"].
      (* let: "n" := !"s" in
      let: "m" := !"c" in
      if: !"n" + #1 ≤ !"m" then !#☠ else
      let: "r" := new [ #0] in return: ["r"]. *)

(* Lemma frac_bor_lft_incl `{invG Σ, lftG Σ, frac_borG Σ} κ κ' q:
  lft_ctx -∗ &frac{κ}(λ q', (q * q').[κ']) -∗ |={↑lftN}=>
  (□ ((∀ q : Qp, (q).[κ] -∗ ∃ q' : Qp, |={↑lftN}=> (q').[κ'] ∗ ((q').[κ'] ={↑lftN}=∗ (q).[κ]))
     ∗ ([†κ'] ={↑lftN}=∗ [†κ]))).
(* κ ⊑ κ'. *)
Proof.
  iIntros "#LFT #Hbor". (* iApply lft_incl_intro. *)
  iModIntro.
  iAlways.
  iSplitR.
  - iIntros (q') "Hκ'".
    iExists (q' / 2)%Qp.
    iDestruct "Hκ'" as "[Hκ Hκ']".
    iSplitL "Hκ Hκ'".
    + admit.
    + iModIntro.
      iIntros "Hκ".
      iFrame.
      iMod (frac_bor_atomic_acc with "LFT Hbor")  as "[H|[#H†' Hclose]]"; first done.
      iDestruct "H" as (q'') "[H Hclose]".
      assert (Hq : ((q * q'')%Qp ≤ (q' / 2)%Qp)%Qc).
      { admit. }
      iMod ("Hclose" with "H").
      done.
      iFrame.
      iFrame.
      
    iMod (frac_bor_atomic_acc with "LFT Hbor") as "[H|[#H†' Hclose]]"; first done.
    + iDestruct "H" as (q'') "[>? Hclose]".
      iFrame.
    + iMod "Hclose".
      iDestruct (lft_tok_dead with "Hκ' H†'") as "[]".
    last first.
    { iMod "Hclose" as "_". iModIntro. iSplitL. iFrame. 

    iMod (frac_bor_acc with "LFT Hbor Hκ'") as (q'') "[>? Hclose]". done.

    iMod (frac_bor_atomic_acc with "LFT Hbor") as "[H|[#H†' Hclose]]"; first done; last first.
    { iFrame.
  iIntros "#LFT#Hbor". iApply lft_incl_intro. iAlways. iSplitR.
  - iIntros (q') "Hκ'".
    iMod (frac_bor_acc with "LFT Hbor Hκ'") as (q'') "[>? Hclose]". done.
    iExists _. iFrame. iIntros "!>Hκ'". iApply "Hclose". auto.
  - iIntros "H†'".
    iMod (frac_bor_atomic_acc with "LFT Hbor") as "[H|[$ $]]". done.
    iDestruct "H" as (q') "[>Hκ' _]".
    iDestruct (lft_tok_dead with "Hκ' H†'") as "[]".


    
  iMod (frac_bor_atomic_acc with "LFT Hbor") as "[H|[#H†' Hclose]]"; first done; last first.
  { iMod "Hclose" as "_".
    iModIntro.
    iAlways.
    iSplitR.
    iIntros (q') "Hκ".
    iDestruct (lft_tok_dead with "Hκ H†'") as "[]".
    by iIntros. }
  

  
  iDestruct "H" as (q') "[>[Hκ' Hκ''] Hclose]".

  Lemma frac_bor_atomic_acc' `{invG Σ, lftG Σ, frac_borG Σ} `{Fractional _ φ} E κ :
    ↑lftN ⊆ E →
      (lft_ctx -∗
      (* □ ((1).[κ] ={↑lftN,∅}▷=∗ [†κ]) -∗ *)

      &frac{κ} φ ={E,E∖↑lftN}=∗ (∃ q, ▷ φ q ∗ ((∃ q', ▷ φ q' ∗ ⌜if decide (q = 1%Qp)%Qp then (q' = 1%Qp)%Qp else ((*q' ≤ q*)q ≤ q')%Qc⌝) ={E∖↑lftN,E}=∗ True))
                                      ∨ [†κ] ∗ |={E∖↑lftN,E}=> True)%I%I.
  Proof.
    iIntros (?) "#LFT  #Hφ". rewrite /frac_bor. iDestruct "Hφ" as (γ κ') "[Hκκ' Hshr]".
    iMod (at_bor_acc_lftN with "LFT Hshr") as "[[Hφ Hclose]|[H† Hclose]]"; try done.
    - iDestruct "Hφ" as (q) "(Hφ & Hγ & H)".
      iLeft.
      destruct (decide (q%Qp = 1%Qp)).
      { 
        iExists q.
        iFrame.
        iIntros "!>Hφ".  iApply "Hclose".
        iDestruct "Hφ" as (q') "[? %]".
        iExists q'.
        subst.
        simpl in *.
        subst.
        iFrame. }
     iDestruct "H" as "[> %|H]"; first done.
     iDestruct "H" as (q'0) "> [% H]".
     iExists q.
     iFrame.
     iIntros "!>Hφ".  iApply "Hclose".
     iDestruct "Hφ" as (q') "[? %]".
     destruct (decide (q%Qp = 1%Qp)); first by (iExists q'; subst; iFrame).
     simpl in *.
     destruct (Qcanon.Qcle_lt_or_eq q q') as [Hq|Hq]; first done.
     + 
     apply Qp_lt_sum in Hq.
       destruct Hq as [q'' Hq].
       rewrite -{2 3}(Qp_div_2 (1/2)).
       rewrite {1 2 3 4}Hq.

     iDestruct "Hφ" as (q') "[? %]".
       simpl in *.
       iExists q'.

     destruct (Qcanon.Qccompare q q'0) eqn:Heq.
     + apply Qcanon.Qceq_alt, Qp_eq in Heq; subst.
       (* Qcanon.Qcmult_div_r *)
       assert (Hqeq : (q'0%Qp = (1/2)%Qp)).
       { assert (Hfoo : ¬(Qp_car q'0 = (Qcanon.Q2Qc {| QArith_base.Qnum := 0; QArith_base.Qden := 1 |}))).
         { intros Hcontra.
           pose proof (Qp_prf q'0) as Hbar.
           simpl in Hcontra.
           rewrite -Hcontra in Hbar.
           by eapply Qcanon.Qclt_not_eq. }
         assert (Hfoo' : ¬(2%Qc = (Qcanon.Q2Qc {| QArith_base.Qnum := 0; QArith_base.Qden := 1 |}))).
         { done. }
         pose proof (Qcanon.Qcdiv_mult_l q'0 2 Hfoo') as Hcanon.
         simpl in Hcanon.
         apply Qp_eq. rewrite /=.
         rewrite -Hcanon.
         simpl.
         f_equal; last by field_simplify.
         apply Qp_eq in H7.
         by rewrite Qcanon.Qcmult_comm -(Qcplus_diag q'0). }
       subst.
       iExists ((1/2)/2)%Qp.
       rewrite -{1}(Qp_div_2 (1/2)).
       rewrite fractional.
       iDestruct "Hφ" as "[Hφ1 Hφ2]".
       iFrame.
       iIntros "!>Hφ".  iApply "Hclose".
       iDestruct "Hφ" as (q') "[? %]".
       simpl in *.
       iExists q'.
       iFrame.
       destruct (Qcanon.Qcle_lt_or_eq q' (1/2/2)%Qp) as [Hq|Hq]; first done.
       apply Qp_lt_sum in Hq.
       destruct Hq as [q'' Hq].
       rewrite -{2 3}(Qp_div_2 (1/2)).
       rewrite {1 2 3 4}Hq.
       iDestruct "Hγ" as "[? [? ?]]".
       iFrame.
       iRight.
       iExists (q'' + (1/2))%Qp.
       iFrame.
       iDestruct "H" as "[? [? ?]]".
       iFrame.
       pose proof (Qp_bounded_split 1 (1/2)%Qp).
       rewrite Qp_plus_assoc Qp_plus_comm -Hq.
       iSplit; first done.
       iFrame

       
       
       apply Qp_lt_sum in Hq.

       iDestru


         done.

         rewrite 
         field_simplify.
         f_equal.
         done.
         done.
         simpl.
         simpl.
         done.
         apply Qp_eq.
           by apply f_.
         rewrite -H7.


           done.
           simpl in H8.
           done.
           done.
           apply Qp_prf.
         eapply (Finv_l Qcanon.Qcft). first done.
         rewrite Qcanon.test_field.
         apply Qcmult_le_mono_nonneg_l.
         
         field.
        rewrite (Qcplus_diag 1).

       rewrite -(Qp_mult_1_r q'0) in H6.
       rewrite -Qp_mult_plus_distr_r in H6.

         
         field_simplify. f_equiv. f_equiv. f_equal. f_equal. field. eauto. }
       apply Qp_eq in H6.
       simpl in H6.

       assert ().
       rewrite -(Qp_mult_1_r q'0) in H6.
       rewrite -Qp_mult_plus_distr_r in H6.
       rewrite Qp_mult_comm in H6.
       epose proof (Qcanon.Qcmult_inv_r 2%Qp _).
       apply Qp_eq in H6.
       simpl in H6.
       rewrite -H7 in H6.
          rewrite (Qcplus_diag p).

       simpl in H6.
       
       apply Qp_eq in H6.
       assert (1%Qp = 1%Qc) by done.
       pose proof (Qp_eq 1%Qp 1%Qc).
       apply Qp_eq in H7.
       rewrite -H7 in H6.
       rewrite Qcanon.Qcplus_diag.
       pose proof (Qcanon.Qcmult_div_r).
       assert (q'0 = (1/2)%Qp).
       rewrite -Qp_mult_plus_distr_r in H6.
       rewrite -Qp_half_half in H6.
       { Qp_cross_split
     apply Qp_eq in Heq.
     subst.
     destruct (Qcanon.Qcle_lt_or_eq q'0 q) as [Hq|Hq].

     subst.
     iFrame.
      iIntros "!>Hφ".  iApply "Hclose".
      iDestruct "Hφ" as (q') "[? %]".
      destruct (decide (q%Qp = 1%Qp)); first by (iExists q'; subst; iFrame).
      iDestruct "H" as "[> %|H]"; first done.
      iDestruct "H" as (q'0) "[H ?]".
      destruct (Qcanon.Qcle_lt_or_eq q' q) as [Hq|Hq]; first done.
      + apply Qp_lt_sum in Hq.
        destruct Hq as [q'' Hq].
        rewrite {1}Hq.
        iDestruct "Hγ" as "[? ?]".
      iExists q'.
      iFrame.
      iExists q''.
      iFrame.
      iRight.
        subst.
        iDestruct "H" as (q'0) "[H ?]".
        iExists (q'0)%Qp.
        rewrite -Qp_plus_assoc Qp_plus_comm.
        iDestruct "H" as ">%".
        subst.
        iFrame.
        iFrame.
        iFrame.
        iExists q''.
        subst.
        iFrame "%".
        rewrite H7 in Hq.
        subst q.
        exfalso.
 

      iDestruct "H" as (q'') "[>% H]".
      subst.
      iFrame.
      subst.

      iIntros "!>Hφ". iApply "Hclose".

      iIntros "!>Hφ". iApply "Hclose". iExists q. iFrame.

        iDestruct "H" as (q'') "[> %|?]".

      iDestruct "H" as (q'') "[? %]".

      iFrame.
      iDestruct "H" as "[> %|?]".

      destruct (Qcanon.Qcle_lt_or_eq q' q) as [Hq|Hq]; first done.
      + apply Qp_lt_sum in Hq.
        destruct Hq as [q'' Hq].
        rewrite {1}Hq.
        iDestruct "Hγ" as "[? ?]".
        iFrame.
        iRight.
        iExists q''.
        subst.
        iFrame "%".
        rewrite H7 in Hq.
        subst q.
        exfalso.
        eapply Qp_not_plus_q_ge_1.

        admit.
        
        admit.
      + apply Qp_eq in Hq. subst q'.
        iFrame.

      apply Qp_eq in Hq.
      subst.
      iDestruct "H" as "[> %|?]".
      subst.
      iFrame.


        iDestruct "H" as "[> %|?]".
        subst.
        last first.
        subst.
        subst.
        destruct (decide (1%Qp = 1%Qp)); last done.
        subst.
        iFrame.
        by iLeft. }
      destruct (Qcanon.Qcle_lt_or_eq q' q) as [Hq|Hq]; first done.
      iDestruct "H" as "[> %|?]".
      subst.
      iExists 1%Qp.
      iFrame.


      iDestruct 
      iLeft.
      iExists q. 
      iFrame.
      iIntros "!>Hφ". iApply "Hclose".
      iDestruct "Hφ" as (q') "[? %]".
      destruct (Qcanon.Qcle_lt_or_eq q' q) as [Hq|Hq]; first done.
      + apply Qp_lt_sum in Hq.
        destruct Hq as [q'' Hq].
        rewrite {1}Hq.
        iDestruct "Hγ" as "[? ?]".
        iDestruct "H" as "[> %|?]".
        iExists 1%Qp.
        iFrame.
        iRight.
        iExists q''.
        subst.
        iFrame "%".
        rewrite H7 in Hq.
        subst q.
        exfalso.
        eapply Qp_not_plus_q_ge_1.

        admit.
        
        admit.
      + apply Qp_eq in Hq. subst q'.
        iFrame.
      rewrite Qp_le_sum in H6.
      
      iFrame.
    - iRight. iMod "Hclose" as "_". iMod (lft_incl_dead with "Hκκ' H†") as "$". done.
      iApply fupd_intro_mask. set_solver. done.
  Qed.

Lemma frac_bor_lft_incl `{invG Σ, lftG Σ, frac_borG Σ} κ κ' q:
  lft_ctx -∗ &frac{κ}(λ q', (q * q').[κ']) -∗ |={↑lftN}=>
  (□ ((∀ q : Qp, (q).[κ] ={↑lftN}=∗ ∃ q' : Qp, (q').[κ'] ∗ ((q').[κ'] ={↑lftN}=∗ (q).[κ]))
     ∗ ([†κ'] ={↑lftN}=∗ [†κ]))).
(* κ ⊑ κ'. *)
Proof.
  iIntros "#LFT #Hbor". (* iApply lft_incl_intro. *)
  iMod (frac_bor_atomic_acc' with "LFT Hbor") as "[H|[#H†' Hclose]]"; first done; last first.
  { iMod "Hclose" as "_".
    iModIntro.
    iAlways.
    iSplitR.
    iIntros (q') "Hκ".
    iDestruct (lft_tok_dead with "Hκ H†'") as "[]".
    by iIntros. }
  iDestruct "H" as (q') "[>[Hκ' Hκ''] Hclose]".
  iMod ("Hclose" with "[Hκ']").

  iSplitR.
  { ii
  { iDestruct "H" as (q') "[>? Hclose]".
    rewrite lft_tok_sep.
    i
  iMod (at_bor_acc_lftN with "LFT Hshr Hκ1").
  iMod (at_bor_acc_tok with "LFT Hshr Hκ1") as "[H Hclose']"; try done.

  iMod (frac_bor_acc with "LFT Hbor") as (q'') "[>? Hclose]". done.
  iAlways. iSplitR.
  - iIntros (q') "Hκ'".
    iMod (frac_bor_acc with "LFT Hbor Hκ'") as (q'') "[>? Hclose]". done.
    iExists _. iFrame. iIntros "!>Hκ'". iApply "Hclose". auto.
  - iIntros "H†'".
    iMod (frac_bor_atomic_acc with "LFT Hbor") as "[H|[$ $]]". done.
    iDestruct "H" as (q') "[>Hκ' _]".
    iDestruct (lft_tok_dead with "Hκ' H†'") as "[]".
Qed.

  Lemma frac_bor_acc' (φ : Qp → iProp Σ) E q κ :
    ↑lftN ⊆ E →
    lft_ctx -∗ □ (∀ q1 q2, φ (q1+q2)%Qp ↔ φ q1 ∗ φ q2) -∗
    &frac{κ}φ -∗ q.[κ] ={E}=∗ ∃ q', ▷ φ q' ∗ (▷ φ q' ={E}=∗ q.[κ]).
  Proof.
    iIntros (?) "#LFT #Hφ Hfrac Hκ". unfold frac_bor.
    iDestruct "Hfrac" as (γ κ') "#[#Hκκ' Hshr]".
    iMod (lft_incl_acc with "Hκκ' Hκ") as (qκ') "[[Hκ1 Hκ2] Hclose]". done.
    iMod (at_bor_acc_tok with "LFT Hshr Hκ1") as "[H Hclose']"; try done.
    iDestruct "H" as (qφ) "(Hφqφ & >Hown & Hq)".
    destruct (Qp_lower_bound (qκ'/2) (qφ/2)) as (qq & qκ'0 & qφ0 & Hqκ' & Hqφ).
    iExists qq.
    iAssert (▷ (φ qq ∗ φ (qφ0 + qφ / 2)))%Qp%I with "[Hφqφ]" as "[$ Hqφ]".
    { iNext. rewrite -{1}(Qp_div_2 qφ) {1}Hqφ. iApply "Hφ". by rewrite assoc. }
    rewrite -{1}(Qp_div_2 qφ) {1}Hqφ -assoc {1}Hqκ'.
    iDestruct "Hκ2" as "[Hκq Hκqκ0]". iDestruct "Hown" as "[Hownq Hown]".
    iMod ("Hclose'" with "[Hqφ Hq Hown Hκq]") as "Hκ1".
    { iNext. iExists _. iFrame. iRight. iDestruct "Hq" as "[%|Hq]".
      - subst. iExists qq. iIntros "{$Hκq}!%".
        by rewrite (comm _ qφ0) -assoc (comm _ qφ0) -Hqφ Qp_div_2.
      - iDestruct "Hq" as (q') "[% Hq'κ]". iExists (qq + q')%Qp.
        iIntros "{$Hκq $Hq'κ}!%". by rewrite assoc (comm _ _ qq) assoc -Hqφ Qp_div_2. }
    clear Hqφ qφ qφ0. iIntros "!>Hqφ".
    iMod (at_bor_acc_tok with "LFT Hshr Hκ1") as "[H Hclose']"; try done.
    iDestruct "H" as (qφ) "(Hφqφ & >Hown & >[%|Hq])".
    { subst. iCombine "Hown" "Hownq" as "Hown".
      by iDestruct (own_valid with "Hown") as %Hval%Qp_not_plus_q_ge_1. }
    iDestruct "Hq" as (q') "[Hqφq' Hq'κ]". iCombine "Hown" "Hownq" as "Hown".
    iDestruct (own_valid with "Hown") as %Hval. iDestruct "Hqφq'" as %Hqφq'.
    assert (0 < q'-qq ∨ qq = q')%Qc as [Hq'q|<-].
    { change (qφ + qq ≤ 1)%Qc in Hval. apply Qp_eq in Hqφq'. simpl in Hval, Hqφq'.
      rewrite <-Hqφq', <-Qcplus_le_mono_l in Hval. apply Qcle_lt_or_eq in Hval.
      destruct Hval as [Hval|Hval].
      by left; apply ->Qclt_minus_iff. right; apply Qp_eq, Qc_is_canon. by rewrite Hval. }
    - assert (q' = mk_Qp _ Hq'q + qq)%Qp as ->. { apply Qp_eq. simpl. ring. }
      iDestruct "Hq'κ" as "[Hq'qκ Hqκ]".
      iMod ("Hclose'" with "[Hqφ Hφqφ Hown Hq'qκ]") as "Hqκ2".
      { iNext. iExists (qφ + qq)%Qp. iFrame. iSplitR "Hq'qκ". by iApply "Hφ"; iFrame.
        iRight. iExists _. iIntros "{$Hq'qκ}!%".
        revert Hqφq'. rewrite !Qp_eq. move=>/=<-. ring. }
      iApply "Hclose". iFrame. rewrite Hqκ'. by iFrame.
    - iMod ("Hclose'" with "[Hqφ Hφqφ Hown]") as "Hqκ2".
      { iNext. iExists (qφ ⋅ qq)%Qp. iFrame. iSplitL. by iApply "Hφ"; iFrame. auto. }
      iApply "Hclose". iFrame. rewrite Hqκ'. by iFrame.
  Qed.


(* Problem *)
Lemma frac_bor_lft_incl `{invG Σ, lftG Σ, frac_borG Σ} κ κ' q:
  lft_ctx -∗ &frac{κ}(λ q', (q * q').[κ']) -∗ κ ⊑ κ'.
Proof.
  iIntros "#LFT#Hbor". iApply lft_incl_intro. iAlways. iSplitR.
  - iIntros (q') "Hκ'".
    iMod (frac_bor_acc with "LFT Hbor Hκ'") as (q'') "[>? Hclose]". done.
    iExists _. iFrame. iIntros "!>Hκ'". iApply "Hclose". auto.
  - iIntros "H†'".
    iMod (frac_bor_atomic_acc with "LFT Hbor") as "[H|[$ $]]". done.
    iDestruct "H" as (q') "[>Hκ' _]".
    iDestruct (lft_tok_dead with "Hκ' H†'") as "[]".
Qed.


Lemma lft_eternalize' E q κ :
  q.[κ] ={E}=∗ ∀ κ', κ' ⊑ κ.
Proof.
  iIntros "Hκ". iMod (inv_alloc lftN _ (∃ q, q.[κ])%I with "[Hκ]") as "#Hnv".
  { iExists _. done. }
  iAssert (∀ κ', |={E}=> κ' ⊑ κ)%I as "Hincl".
  { 
    iIntros.
  iApply lft_incl_intro. iIntros "!> !#". iSplitL.
  - iIntros (q') "$". iInv lftN as ">Hκ" "Hclose". iDestruct "Hκ" as (q'') "[Hκ1 Hκ2]".
    iMod ("Hclose" with "[Hκ2]") as "_". { iExists _. done. }
    iModIntro. iExists _. iFrame. iIntros "_". done.
  - iIntros "H†". iInv lftN as ">Hκ" "_". iDestruct "Hκ" as (q'') "Hκ".
    iDestruct (lft_tok_dead with "Hκ H†") as "[]". }
  i
  
  iFrame.
Qed. *)

  Lemma ghostcell'_get_type `{!TyWf ty} :
    typed_val ghostcell'_get (fn(∀ '(α, β), ∅; &shr{β} (ghostset' α), &shr{β} (ghostcell' α ty)) → &shr{β} ty)%T.
  (* fn ghostcell_get<'a, 'b>(&'b ghostset<'a>, &'b ghostcell<'a, Ty>) -> &'b Ty *)
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros ([α β] ϝ ϝl qϝl ret args). inv_vec args=>(*n *)s c. simpl_subst.
    (* iApply type_deref; [solve_typing..|]. iIntros (n); simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (m); simpl_subst. *)
    iIntros (tid) "#LFT #HE Hna HL HC (Hs & Hc & _)".
    rewrite !tctx_hasty_val.
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "([Hβ1 [Hβ2 Hβ3]] & HL & Hclose)"; [solve_typing..|].
    iAssert (▷ |={⊤,⊤∖↑ghostsetN∖↑ghostcellN}▷=> ▷ (ty_own (box (&shr{β} ty)) tid [c] ∗ (qβ).[β]))%I with "[Hβ1 Hβ2 Hβ3 Hs Hc]"as "Hc".
    { rewrite (ownptr_own (_ (_ (ghostcell' _ _))))
              (ownptr_own (_ (&shr{β} ty)))%T.
      rewrite ownptr_own.
      (* iApply (step_fupd_mask_mono (↑lftN) _ _ (↑lftN∖↑ghostcellN)). [set_solver..|]. *)
      (* (|={E1,F2}▷=> P) ={E2,F1}=∗ ▷ (|={F1,E2}=> P) *)
      iDestruct "Hs" as (l' vl') "(_ & _ & #Hats & _)".
      iDestruct "Hc" as (l vl) "(% & Hl & #Hatc & Hfree)".
      simpl.
      subst.
      simpl in *.
      inv_vec vl'=>ls'.
      iDestruct (shr_is_ptr with "Hats") as (ls) "> %".
      inversion H3; subst; clear H3.
      inv_vec vl=>lc'.
      iDestruct (shr_is_ptr with "Hatc") as (lc) "> %".
      inversion H3; subst; clear H3.
      simpl in *.
      iDestruct "Hats" as (γ) "[Hsing Hats]".
      iDestruct "Hats" as (κ') "[#Hβκ' Hats]". (*[Hats' Hats]]*)
      (* iDestruct "Hats" as (β' γ) "[#Hκ' [#> Hsing #Hats]]". *)
      (* iDestruct (frac_bor_shorten with "Hκ' Hats") as "Hats'". *)
      (* iDestruct (at_bor_shorten with "Hκ' Hats") as "Hats'". *)
      (* iIntros "!>".
      iMod (frac_bor_acc with "LFT Hats Hβ2") as (q) "(Hset & Hcloses)"; first solve_ndisj. *)
      iDestruct (at_bor_shorten with "Hβκ' Hats") as "Hats'".
      iDestruct "Hatc" as (κ γc) "[#Hκ #Hatc]".
      iDestruct (at_bor_shorten with "Hκ Hatc") as "Hatc'".
      iIntros "!>".
      iMod (at_bor_acc_tok with "LFT Hats' Hβ2") as "[Hset Hcloses]"; try solve_ndisj.
      (* iMod (lft_create with "LFT") as (ν) "[Hν #Hνend]". solve_ndisj. *)

      (* iApply (fupd_intro_mask' ∅). *)
    (* iApply step_fupd_mask_weaken.
      iApply step_fupd_mask_weaken. *)
      (* iApply (step_fupd_mask_mono (↑lftN) _ _ (↑lftN∖↑ghostcellN)). [set_solver..|]. *)
      (* iPoseProof (fupd_intro_mask ⊤ (⊤∖↑ghostcellN)) as "Hx". done. *)
      iMod (at_bor_acc_tok with "LFT Hatc' Hβ1") as "[Hcell Hclosec]"; try solve_ndisj.
      (*iMod (at_bor_acc_tok with "LFT Hatc' Hβ1") as "[Hcell Hclosec]"; try solve_ndisj.*)
      rewrite {3}/ghostcell'_inv.
      simpl.
      (* iApply (fupd_mask_mono (↑ghostcellN)).
      done.
      iApply fupd_mask_weaken. *)

      (* admit. *)
      (* iApply util.delay_sharing_nested; try done. *)
      (* iDestruct "Hcell" as (st') "[> Hauthc Hst']". *)
      iDestruct "Hcell" as (st') "Hst'".
      simpl in *.
      destruct st' as [rw|].
      { simpl.
        iDestruct "Hst'" as (γ') "(#Hsing' & Hst')".
          (* iDestruct "Hst'" as (ν' q) "(> Hst' & Hdead & Hb)". *)
        destruct (decide (γ = γ')) as [Hγ|Hγ]; last first.
        { (* iMod ("Hclosec" with "[Hauthc Hst']") as "$". *)
          iMod ("Hclosec" with "[Hst']") as "$".
          { iExists (Some rw). 
            (* iFrame "Hauthc". *)
            iExists γ'.
            by iFrame. }
          iMod ("Hcloses" with "Hset") as "$".
          iFrame "Hβ3".
          iApply (step_fupd_mask_mono (⊤(* ∖ ↑ghostcellN*)) ⊤ _ (⊤(*∖ ↑ghostcellN*))); try done. 
          iExists l, (Vector.cons #lc Vector.nil).
          iModIntro.
          iIntros "!>".
          (* iMod (fupd_intro_mask' _ (*(⊤ ∖ ↑ghostcellN)*)⊤) as "Hmask". solve_ndisj. *)
          iPoseProof (ghostset'_idx_neq ⊤ α γ γ' with "Hsing Hsing'") as "#Hγ"; try done.
          rewrite step_fupd_plain.
          iMod "Hγ".
          iFrame.
          simpl.
          iAssert (⌜#l = #l⌝)%I as "$". done.
          iApply fupd_except_0.
          iModIntro.
          iIntros "!>".
          iIntros "!>".
          iDestruct "Hγ" as "> []". }
        subst γ'.
        iCombine ("Hsing Hsing'") as "Hs".
        (* rewrite pair_op left_id_L op_singleton.
        iPoseProof (own_valid _ (_ : gsingleton) with "Hs") as "%".
        destruct H0 as [? _].
        apply singleton_valid, agree_op_invL' in H3.
        subst γ'. *)
        (* iClear (H0) "Hsing' Hs". *)
        iIntros "!> !>".
        iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose". solve_ndisj.
        iMod "Hset" as "[Hauth Hset]".
        destruct rw as[ν|]; last first.
        { (* iDestruct "Hst'" as (κ'0) "(#Hκ'0κ & Hbor & Hdead)". *)
          iDestruct "Hst'" as (κ'0) "(Hbor & Hdead)".
          iMod (bor_acc_atomic with "LFT Hbor") as "[[> Hst' Hcloseb]|[H† Hcloseb]]". done.
          - iDestruct (own_valid_2 with "Hauth Hst'") as "%".
            rename H3 into Hvalid.
            exfalso.
            apply auth_valid_discrete_2 in Hvalid.
            destruct Hvalid as [Hvalid _].
            apply Some_included_exclusive in Hvalid; [inversion Hvalid|apply _|done].
          - iMod "Hcloseb" as "_".
            iMod ("Hdead" with "H†") as "Hst'".
            (* iClear "Hκ'0κ". *)
        simpl.
        (* iMod (lft_create with "LFT") as (ν) "[Hν #Hνend]". solve_ndisj. *)
        (* iDestruct (own_valid_l with "Hset") as "[> % Hset]".
        rename H3 into Hvalid.
        setoid_rewrite frac_valid' in Hvalid.
        rewrite -{2}(Qp_div_2 q') -Cinr_op.
        iDestruct "Hset" as "[Hset1 Hset2]". *)
        (* iMod (own_update with "Hauthc") as "[Hauthc Hownc]".
        { apply (auth_update_alloc _ (Some (Cinr (to_agree ν)))).
            by apply alloc_option_local_update. }*)
        (* iMod (fupd_intro_mask' _ ∅). solve_ndisj. *)
        (*iIntros "!> !>".*)
      (* iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose". solve_ndisj.
      iMod "Hset" as "[Hauth Hset]".
      iDestruct "Hset" as (q' q'') "[% [Hown Hdead]]".
      rename H3 into Hq. *)
      simpl.
        iDestruct "Hset" as (q' q'') "[% [Hown Hdead]]".
        rename H3 into Hq.
        simpl.
        (* iDestruct "Hst'" as (κ'0 qst q'st) "(Hst' & #Hνinv & Hνκ & #Hshrκ & % & Hqν)".
        rename H3 into Hqst. *)

      rewrite -{8}(agree_idemp (to_agree κ')) -(Qp_div_2 q') -pair_op -Cinr_op.
      iDestruct "Hown" as "[Hown Hown']".
      iDestruct (own_valid with "Hown") as "%".
      rename H3 into Hvalid'.
      (* iAssert (∃ κ'0, κ'0 ⊑ κ' ∗ &{κ'0} (own γ (◯ (ghostcell'_st_to_R (Some (Some q'0))))))%I as "$". *)
      (* iMod ("Hqclose" with "Hqκ") as "$". *)
      setoid_rewrite Some_valid in Hvalid'. 
      destruct Hvalid' as [_ Hvalid'].
      simpl in Hvalid'.
      setoid_rewrite frac_valid' in Hvalid'.
      destruct (Qcanon.Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ Hvalid') as [Hcanon|Hfoo]; last first.
      { 
        exfalso.
        assert (((q' / 2)%Qp + (q' / 2)%Qp)%Qp = (1 + 1)%Qp).
        { apply Qp_eq. apply Qp_eq in Hfoo. by rewrite Hfoo. }
        rewrite Qp_div_2 in H3.
        subst q'.
        field_simplify in Hvalid'.
        simpl in Hvalid'.
        eapply (Qp_not_plus_q_ge_1 (1 + q'')).
        by rewrite Qp_plus_assoc Hq. }
      apply Qp_lt_sum in Hcanon.
      destruct Hcanon as [q'0 Hq'0].
      symmetry in Hq'0.
      (* rewrite -{11}Hq'0.
      iDestruct "Hν" as "[Hν Hν'1]".
      iMod (bor_create _ κ' with "LFT Hν'1") as "[Hidx Hinh1]". solve_ndisj.
      iMod (bor_fracture (λ q', (_ * q').[ν])%I with "LFT [Hidx]") as "#Hfrac1". solve_ndisj.
      { by rewrite Qp_mult_1_r. }
      iDestruct (frac_bor_lft_incl with "LFT Hfrac1") as "#Hκs". *)
      (* { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
      (* iMod (bor_create _ κ' with "LFT Hν'2") as "[Hidx Hinh2]". solve_ndisj.
      iDestruct (frac_bor_lft_incl with "LFT [>Hidx]") as "#Hκs'".
      { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
      iMod (bor_create _ (*(κ ⊓ κ')*)(*(κ' ⊓ ν)*)(κ'(* ⊓ *)(*ν*)(*κ*))(*κ'*)(*β*)(*(κ ⊓ κ')*)(*ν*) with "LFT Hown") as "[Hown Hdead']"; first done.
      (* iMod (rebor (↑lftN) _ (*κ'*)β _ %I with "LFT [] Hown") as "[Hown Hdead'']"; [done..|]. *)
      (* iMod (rebor _ _ (*(κ ⊓ κ')*)(*κ'*)(*β*)((κ ⊓ κ') ⊓ ν) with "LFT [] Hown") as "[Hown Hdead'']"; first done.
      { iApply lft_intersect_mono.
        iApply lft_intersect_incl_r.
        (* iApply lft_incl_glb.
        iApply lft_incl_trans.
        iApply lft_intersect_incl_r.
        iApply lft_intersect_mono. *)
        iApply lft_incl_refl. } *)
      iAssert ([†(*κ' ⊓ *)(*ν*)(*κ'*)(*ν*)κ'] ={↑lftN}=∗ own γ (◯ (ghostcell'_st_to_R (Some (Some (κ', q'' + (q' / 2)))%Qp))))%I with "[Hdead Hdead']" as "Hdead".
      { iIntros "#Hκ'".
        simpl.
        rewrite -frac_op' -{9}(agree_idemp (to_agree κ')) -pair_op -Cinr_op Some_op auth_frag_op own_op.
        (* iMod (lft_incl_dead with "[] Hκ'") as "Hβ"; first done. 
        { iApply "Hκs'". }
        iMod ("Hdead" with "Hβ") as "$". *)
        iMod ("Hdead" with "Hκ'") as "$".
        (* rewrite -lft_dead_or. *)
        (* iMod (frac_bor_fake (λ q', (1 * q').[ν])%I with "LFT Hκ'") as "#Hfrac". done.
        iDestruct (frac_bor_lft_incl with "LFT Hfrac") as "#Hκs'". *)

        (* iMod (lft_incl_dead with "[] Hκ'") as "Hβ"; first done.
        { iApply "Hβκ'".
          (* iApply lft_incl_trans. iApply "Hυ". iApply lft_incl_refl. *) } *)
        iDestruct "Hκ'" as "Hβ".
        by iMod ("Hdead'" with "[$Hβ]") as "> $". }
      iMod "Hclose" as "_".
        iAssert ((|={⊤ ∖ ↑ghostsetN ∖ ↑ghostcellN}=> ▷ ghostcell'_inv tid lc γc (*β*)κ α ty ∗ ty_shr ty β tid lc ∗ (qβ / 2 / 2).[β]))%I with (*"[Hown Hinh1 Hst' Hν Hβ3]"*)"[Hown Hst' Hβ3]" as "> [Hinv' [#Hshr Hβ3]]".
        { rewrite {3}/ghostcell'_inv.
          (* iApply (step_fupd_mask_mono _ _ _). *)
          (* iDestruct (frac_bor_shorten _ (β ⊓ ν) with "[] Hats") as "Hats'".
          { iApply lft_intersect_incl_l. } *)
          (* change (λ q : Qp, own γ (◯ Some (Cinr q))) with (λ q : Qp, own γ (◯ Some (Cinr q))).
          frac_bor_lft_incl
          iMod (lft_incl_acc with "LFT HE"). *)
          (* iMod (bor_create _ ν with "LFT Hν1") as "[Hidx Hinh]". solve_ndisj.
          iDestruct (frac_bor_lft_incl with "LFT [>Hκ Hidx]") as "#Hκs".
          { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
          iDestruct (fupd_intro_mask' (⊤ ∖ ↑ghostsetN ∖ ↑ghostcellN) (↑lftN)) as "Hmask". solve_ndisj.
          iDestruct "Hβ3" as "[Hβ3_1 Hβ3_2]".
          iMod (lft_incl_acc with "Hκ Hβ3_1") as (q''2) "[Hq'' Hcloseq'']". solve_ndisj.
          iMod (lft_incl_acc with "Hβκ' Hβ3_2") as (q''2_2) "[Hq''_2 Hcloseq''_2]". solve_ndisj.
          iMod "Hmask".
          iMod (rebor (↑lftN) _ ((*κ*)κ ⊓ (*(κ' ⊓ ν)*)κ') (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]".
          (* iMod (rebor (↑lftN) _ κ (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]". *)
          { done. }
          { (* iApply lft_incl_refl. *) iApply lft_intersect_incl_l. }
          { done. }
          iMod "Hmask" as "_".
          iDestruct (lft_intersect_acc with "Hq'' Hq''_2") as (q''3) "[Hq'' Hcloseq''2]".
          (* iDestruct (lft_intersect_acc with "Hq'' Hν") as (q''3) "[Hq'' Hcloseq''2]".  *)
          (* iMod (ty_share with "LFT Hvl Hq''") as "[#Hshrκ Hq'']". solve_ndisj. *)
          (* iRename "Hst'" into "Hvl". *)
          iMod (ty_share with "LFT Hvl Hq''") as "[#Hshr Hq'']". solve_ndisj.
          iDestruct ("Hcloseq''2" with "Hq''") as "[Hq'' Hq''_2]".
          (* iMod (ty_share with "LFT Hvl Hq''") as "[#Hshrκ Hq'']". solve_ndisj. *)
          (* iDestruct ("Hcloseq''2" with "Hq''") as "[Hq'' Hν]". *)
          (* iMod (rebor (↑lftN) _ (κ ⊓ ν) (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]".
          solve_ndisj.  (*(*iApply lft_incl_refl.*)iApply lft_incl_glb. (* iApply lft_intersect_mono.*) *)
          { (* iApply lft_incl_trans. *)
          iApply lft_intersect_incl_l.
          (* iApply "Hκ".*) }
          { done. } *)
          (* iMod "Hmask" as "_". *)
          simpl.
          (* iDestruct (ty_shr_mono with "Hκ Hshrκ") as "$". *)
          (* iDestruct (ty_shr_mono with "[] Hshrκ") as "#Hshr".
          { iApply (lft_intersect_incl_l _ ν). (* iApply lft_incl_refl.*) } *)
          (* iMod (lft_incl_acc with "Hβκ' Hβ3_2") as (q''2_2) "[Hq''_2 Hcloseq''_2]". solve_ndisj.
          (* iApply (fupd_mask_mono (↑lftN)). solve_ndisj. *)
          iDestruct (lft_intersect_acc with "Hq'' Hq''_2") as (q''3) "[Hq'' Hcloseq''2]".
          iMod (bor_acc with "LFT Hown Hq''") as "[> Hown Hclosec]". solve_ndisj.
          (* iMod (bor_acc with "LFT Hown Hβ3") as "[> Hown Hclosec]". solve_ndisj. *)*)
          iMod ("Hcloseq''" with "Hq''") as "$".
          iMod ("Hcloseq''_2" with "Hq''_2") as "$".
          (* iDestruct (own_valid with "Hown") as "%".
          rename H3 into Hvalid'.
          iMod ("Hclosec" with "Hown") as "[Hown $]". *)
          (* iAssert (∃ κ'0, κ'0 ⊑ κ' ∗ &{κ'0} (own γ (◯ (ghostcell'_st_to_R (Some (Some q'0))))))%I as "$". *)
          (* iMod ("Hqclose" with "Hqκ") as "$". *)
          (* setoid_rewrite frac_valid' in Hvalid'.
          destruct (Qcanon.Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ Hvalid') as [Hcanon|Hfoo]; last first.
          { 
            exfalso.
            assert (((q' / 2)%Qp + (q' / 2)%Qp)%Qp = (1 + 1)%Qp).
            { apply Qp_eq. apply Qp_eq in Hfoo. by rewrite Hfoo. }
            rewrite Qp_div_2 in H3.
            subst q'.
            field_simplify in Hvalid'.
            simpl in Hvalid'.
            eapply (Qp_not_plus_q_ge_1 (1 + q'')).
            by rewrite Qp_plus_assoc Hq. }
          apply Qp_lt_sum in Hcanon.
          destruct Hcanon as [q'0 Hq'0].
          symmetry in Hq'0.
          rewrite -{6}Hq'0.
          iDestruct "Hν" as "[Hν Hν']".
          iMod (bor_create _ κ with "LFT Hν'") as "[Hidx Hinh]". solve_ndisj.
          iDestruct (frac_bor_lft_incl with "LFT [>Hidx]") as "#Hκs".
          { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
    (* iMod (bor_fracture (λ q, (q' * q).[ν])%I with "LFT [Hν]") as "H". done.
    { by rewrite Qp_mult_1_r. } *)

          (* iDestruct (frac_bor_lft_incl with "LFT [> Hh]") as "#Hκν".
          { iApply bor_fracture; try done. solve_ndisj. by rewrite Qp_mult_1_r. } *)

          (* iMod (ty_share with "LFT Hvl H") as "[#Hshrκ Hq'']". solve_ndisj.
          (* iDestruct (lft_intersect_acc with "Hβ3 Hν") as (q'') "[Hq'' Hcloseq'']". *)
          iMod (ty_share with "LFT Hvl Hq''") as "[#Hshrκ Hq'']". solve_ndisj.
          iMod (lft_incl_acc with "Hκ Hβ3") as (q''2) "[Hq'' Hcloseq'']". solve_ndisj.
          iDestruct (lft_intersect_acc with "Hq'' Hν") as (q''3) "[Hq'' Hcloseq''2]".
          iMod (ty_share with "LFT Hvl Hq''") as "[#Hshrκ Hq'']". solve_ndisj.
          iDestruct ("Hcloseq''2" with "Hq''") as "[Hq'' Hν]".
          iMod ("Hcloseq''" with "Hq''") as "Hβ3".
          iDestruct (ty_shr_mono with "[] Hshrκ") as "$".
          { iApply lft_intersect_mono. iApply "Hκ". iApply lft_incl_refl. } *)
          (* iAssert (|={⊤∖ ↑ghostsetN ∖ ↑ghostcellN}=> [†(κ' ⊓ ν)] ={↑lftN}=∗ &{κ(*β*)} (lc ↦∗: ty_own ty tid))%I with "[Hinh1]" as "> Hinh1".
          { iModIntro.
            iIntros "#H†ν".
            (* iMod (frac_bor_fake (λ q', (1 * q').[κ])%I with "LFT H†ν") as "#Hfrac". done.
            iDestruct (frac_bor_lft_incl with "LFT Hfrac") as "#Hκs'". *)
            (* iPoseProof (rebor (↑lftN) _ (κ ⊓ ν) (lc ↦∗: ty_own ty tid)%I with "LFT [] ") as "H". done.
            { iApply lft_intersect_incl_l. }
            iAssert ().
iMod (frac_bor_fake (λ q, (q' * q).[ν])%I with "LFT [Hν]") as "H". done. *)
            rewrite -lft_dead_or.
            iDestruct "H†ν" as "#[H†|H†ν]". 
            - (*iMod (lft_incl_dead with "Hκs H†ν") as "H†"; first done.*)
              iMod ("Hinh1" with "H†") as "> Hν".
              iDestruct (lft_tok_dead with "Hν H†ν") as "[]".
            (* rewrite -lft_dead_or.
            iAssert ([†κ(*β*)] ∨ [†ν])%I with "[$H†ν]" as "H†".
            (* rewrite lft_dead_or. *)
            (* iMod (bor_fake with "LFT H†"). done.
            iMod (rebor *)
            iMod ("Hh" with "H†") as "H".
            done. *)
            (*by iMod (rebor (↑lftN) _ (β) (lc ↦∗: ty_own ty tid)%I with "LFT [] [H]") as "[$ _]".*) } *)
          (* iMod (bor_acc_atomic with "LFT Hown") as "[[>Hown Hclosec]|[H Hclosec]]". solve_ndisj.
          iMod ("Hclosec" with "[]"). *)
          (* iMod (lft_incl_acc with "[] Hβ3") as (q'0) "[Hqκ Hqclose]". solve_ndisj.
          { iApply lft_incl_glb. iApply "Hκ". iApply "Hβκ'". }
          iMod (bor_acc with "LFT Hown Hqκ") as "[> Hown Hclosec]". solve_ndisj. *)
          (* iDestruct (ty_shr_mono with "[] Hshrκ") as "$". *)
          iDestruct (ty_shr_mono with "[] Hshr") as "$".
          { by iApply lft_incl_glb.
            (* iApply lft_incl_trans. done. iApply lft_incl_refl.*)
            (* done. *)
            (* iApply lft_incl_glb. iApply "Hκ". iApply lft_incl_trans. iApply "Hβκ'"(*"Hκ"*). done. *)
          }
          iExists (Some (Some (*ν*)static)).
          (* iDestruct (ty_shr_mono with "[] Hshr") as "$".
          { iApply lft_intersect_incl_l. } *)
          iFrame "∗#".
          iExists γ.
          iFrame "∗#".
          iExists κ', (*q'0, (q' / 2)%Qp*)(q' / 2)%Qp.
          (* iExists κ', q'0, (q' / 2)%Qp. *)
          (* iFrame "Hν Hh Hshr". *)
          iFrame "Hh Hshr Hown".
          (* iSplitL "Hown"; last by rewrite (comm _ q'0). *)
          (* iAssert ((*(κ ⊓ ν)*)κ' ⊑ (κ' ⊓ ν))%I as "#H".
          { iApply lft_incl_glb.
            iApply lft_incl_refl.
            done. } *)
          (* rewrite (comm lft_intersect κ κ').
            rewrite -(assoc lft_intersect).
            rewrite (comm lft_intersect ).
            iApply lft_intersect_mono.
            iApply lft_incl_trans.
            done.
            iApply lft_intersect_incl_l.
            rewrite -(assoc lft_intersect).
            iApply lft_incl_trans.
          (*by *)(iExists (*β*)(*ν*)((κ ⊓ κ') ⊓ ν); iFrame). *)
          (* iExists (κ'). *)
          (* by iFrame. *)
          done.
        }
        iMod ("Hclosec" with "Hinv'") as "$".
        iFrame "Hβ3".
      iMod ("Hcloses" with "[Hauth Hown' Hdead]") as "$".
      { iIntros "!> !>".
        iFrame.
        iExists (q'/2)%Qp, (q'' + q' / 2)%Qp.
        iFrame.
        (*iSplitR;
          first *)by rewrite Qp_plus_assoc (Qp_plus_comm _ q'')-Qp_plus_assoc Qp_div_2 Qp_plus_comm Hq.
      }
      iModIntro.
      iExists l, (Vector.cons #lc Vector.nil).
      by iFrame "#∗". }

        iDestruct "Hset" as (q' q'') "[% [Hown Hdead]]".
        rename H3 into Hq.
        simpl.
        (* iDestruct "Hst'" as (κ'0 qst(*q'st*)) "(Hst' & #Hνinv & Hνκ & #Hshrκ & % & Hqν)". *)
        iDestruct "Hst'" as (κ'0 qst(*q'st*)) "(Hst' & Hνκ & #Hshrκ)".
        (* rename H3 into Hqst. *)
        (* iDestruct (own_valid_2 with "Hauth Hown") as "%".
        rename H3 into Hvalidκ'0.
        apply auth_valid_discrete_2 in Hvalidκ'0.
        destruct Hvalidκ'0 as [Hvalidκ'0 _].
        apply Some_included in Hvalidκ'0.
        destruct Hvalidκ'0 as [Hvalidκ'0|Hvalidκ'0].
        { exfalso.
          apply Cinr_inj, pair_equiv_inj in Hvalidκ'0.
          destruct Hvalidκ'0 as [_ Hvalidκ'0].
          apply leibniz_equiv in Hvalidκ'0; subst q'.
          apply (Qp_not_plus_q_ge_1 q'').
          by rewrite Hq. }
        apply csum_included in Hvalidκ'0.
        destruct Hvalidκ'0 as [|[|[b [b' [Hb[Hb' Hvalidκ'0]]]]]]; [done|set_solver|].
        inversion Hb; subst b; clear Hb.
        inversion Hb'; subst b'; clear Hb'. *)
        iDestruct "Hst'" as (*(κ'0) *)"Hκ'0bor". (*"[#Hκ'0κ Hκ'0bor]".*)
        iMod (bor_acc_atomic(*_cons*) with "LFT Hκ'0bor") as "[[>Hownκ'0 Hcloseκ'0]|[Hκ'0† > _]]"; first done; last first.
        { (*iMod ("Hνκ" with "Hκ'0†") as "Hst'".*)
          rewrite -lft_dead_or.
          (* iDestruct "Hκ'0†" as "[#Hκ'0†|Hκ'0†]"; last first.
          { iDestruct (lft_tok_dead with "Hqν Hκ'0†") as "[]". } *)
          (* iMod (lft_incl_dead with "Hκ Hκ'0†") as "Hκ'0†"; first done. *)
          (* iDestruct (lft_tok_dead with "Hβ3 Hκ'0†") as "[]".*)
          iMod ("Hνκ" with "[$Hκ'0†]") as "Hst'".
          (* iClear (ν) "Hshrκ Hνinv Hqν". *)
          iClear (ν) "Hshrκ".
        simpl.
        (* iMod (lft_create with "LFT") as (ν) "[Hν #Hνend]". solve_ndisj. *)
        (* iDestruct (own_valid_l with "Hset") as "[> % Hset]".
        rename H3 into Hvalid.
        setoid_rewrite frac_valid' in Hvalid.
        rewrite -{2}(Qp_div_2 q') -Cinr_op.
        iDestruct "Hset" as "[Hset1 Hset2]". *)
        (* iMod (own_update with "Hauthc") as "[Hauthc Hownc]".
        { apply (auth_update_alloc _ (Some (Cinr (to_agree ν)))).
            by apply alloc_option_local_update. }*)
        (* iMod (fupd_intro_mask' _ ∅). solve_ndisj. *)
        (*iIntros "!> !>".*)
      (* iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose". solve_ndisj.
      iMod "Hset" as "[Hauth Hset]".
      iDestruct "Hset" as (q' q'') "[% [Hown Hdead]]".
      rename H3 into Hq. *)
      simpl.
      rewrite -{8}(agree_idemp (to_agree κ')) -(Qp_div_2 q') -pair_op -Cinr_op.
      iDestruct "Hown" as "[Hown Hown']".
      iDestruct (own_valid with "Hown") as "%".
      rename H3 into Hvalid'.
      (* iAssert (∃ κ'0, κ'0 ⊑ κ' ∗ &{κ'0} (own γ (◯ (ghostcell'_st_to_R (Some (Some q'0))))))%I as "$". *)
      (* iMod ("Hqclose" with "Hqκ") as "$". *)
      setoid_rewrite Some_valid in Hvalid'. 
      destruct Hvalid' as [_ Hvalid'].
      simpl in Hvalid'.
      setoid_rewrite frac_valid' in Hvalid'.
      destruct (Qcanon.Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ Hvalid') as [Hcanon|Hfoo]; last first.
      { 
        exfalso.
        assert (((q' / 2)%Qp + (q' / 2)%Qp)%Qp = (1 + 1)%Qp).
        { apply Qp_eq. apply Qp_eq in Hfoo. by rewrite Hfoo. }
        rewrite Qp_div_2 in H3.
        subst q'.
        field_simplify in Hvalid'.
        simpl in Hvalid'.
        eapply (Qp_not_plus_q_ge_1 (1 + q'')).
        by rewrite Qp_plus_assoc Hq. }
      apply Qp_lt_sum in Hcanon.
      destruct Hcanon as [q'0 Hq'0].
      (* symmetry in Hq'0.
      rewrite -{11}Hq'0.
      iDestruct "Hν" as "[Hν Hν'1]".
      iMod (bor_create _ κ' with "LFT Hν'1") as "[Hidx Hinh1]". solve_ndisj.
      iMod (bor_fracture (λ q', (_ * q').[ν])%I with "LFT [Hidx]") as "#Hfrac1". solve_ndisj.
      { by rewrite Qp_mult_1_r. }
      iDestruct (frac_bor_lft_incl with "LFT Hfrac1") as "#Hκs". *)
      (* { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
      (* iMod (bor_create _ κ' with "LFT Hν'2") as "[Hidx Hinh2]". solve_ndisj.
      iDestruct (frac_bor_lft_incl with "LFT [>Hidx]") as "#Hκs'".
      { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
      iMod (bor_create _ (*(κ ⊓ κ')*)(*(κ' ⊓ ν)*)(κ'(* ⊓ *)(*ν*)(*κ*))(*κ'*)(*β*)(*(κ ⊓ κ')*)(*ν*) with "LFT Hown") as "[Hown Hdead']"; first done.
      (* iMod (rebor (↑lftN) _ (*κ'*)β _ %I with "LFT [] Hown") as "[Hown Hdead'']"; [done..|]. *)
      (* iMod (rebor _ _ (*(κ ⊓ κ')*)(*κ'*)(*β*)((κ ⊓ κ') ⊓ ν) with "LFT [] Hown") as "[Hown Hdead'']"; first done.
      { iApply lft_intersect_mono.
        iApply lft_intersect_incl_r.
        (* iApply lft_incl_glb.
        iApply lft_incl_trans.
        iApply lft_intersect_incl_r.
        iApply lft_intersect_mono. *)
        iApply lft_incl_refl. } *)
      iAssert ([†(*κ' ⊓ *)(*ν*)(*κ'*)(*ν*)κ'] ={↑lftN}=∗ own γ (◯ (ghostcell'_st_to_R (Some (Some (κ', q'' + (q' / 2)))%Qp))))%I with "[Hdead Hdead']" as "Hdead".
      { iIntros "#Hκ'".
        simpl.
        rewrite -frac_op' -{9}(agree_idemp (to_agree κ')) -pair_op -Cinr_op Some_op auth_frag_op own_op.
        (* iMod (lft_incl_dead with "[] Hκ'") as "Hβ"; first done. 
        { iApply "Hκs'". }
        iMod ("Hdead" with "Hβ") as "$". *)
        iMod ("Hdead" with "Hκ'") as "$".
        (* rewrite -lft_dead_or. *)
        (* iMod (frac_bor_fake (λ q', (1 * q').[ν])%I with "LFT Hκ'") as "#Hfrac". done.
        iDestruct (frac_bor_lft_incl with "LFT Hfrac") as "#Hκs'". *)

        (* iMod (lft_incl_dead with "[] Hκ'") as "Hβ"; first done.
        { iApply "Hβκ'".
          (* iApply lft_incl_trans. iApply "Hυ". iApply lft_incl_refl. *) } *)
        iDestruct "Hκ'" as "Hβ".
        by iMod ("Hdead'" with "[$Hβ]") as "> $". }
      iMod "Hclose" as "_".
        iAssert ((|={⊤ ∖ ↑ghostsetN ∖ ↑ghostcellN}=> ▷ ghostcell'_inv tid lc γc (*β*)κ α ty ∗ ty_shr ty β tid lc ∗ (qβ / 2 / 2).[β]))%I with "[Hown Hst' Hβ3]"(*"[Hown Hinh1 Hst' Hν Hβ3]"*) as "> [Hinv' [#Hshr Hβ3]]".
        { rewrite {3}/ghostcell'_inv.
          (* iApply (step_fupd_mask_mono _ _ _). *)
          (* iDestruct (frac_bor_shorten _ (β ⊓ ν) with "[] Hats") as "Hats'".
          { iApply lft_intersect_incl_l. } *)
          (* change (λ q : Qp, own γ (◯ Some (Cinr q))) with (λ q : Qp, own γ (◯ Some (Cinr q))).
          frac_bor_lft_incl
          iMod (lft_incl_acc with "LFT HE"). *)
          (* iMod (bor_create _ ν with "LFT Hν1") as "[Hidx Hinh]". solve_ndisj.
          iDestruct (frac_bor_lft_incl with "LFT [>Hκ Hidx]") as "#Hκs".
          { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
          iDestruct (fupd_intro_mask' (⊤ ∖ ↑ghostsetN ∖ ↑ghostcellN) (↑lftN)) as "Hmask". solve_ndisj.
          iDestruct "Hβ3" as "[Hβ3_1 Hβ3_2]".
          iMod (lft_incl_acc with "Hκ Hβ3_1") as (q''2) "[Hq'' Hcloseq'']". solve_ndisj.
          iMod (lft_incl_acc with "Hβκ' Hβ3_2") as (q''2_2) "[Hq''_2 Hcloseq''_2]". solve_ndisj.
          iMod "Hmask".
          iMod (rebor (↑lftN) _ ((*κ*)κ ⊓ (*(κ' ⊓ ν)*)κ') (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]".
          (* iMod (rebor (↑lftN) _ κ (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]". *)
          { done. }
          { (* iApply lft_incl_refl. *) iApply lft_intersect_incl_l. }
          { done. }
          iMod "Hmask" as "_".
          iDestruct (lft_intersect_acc with "Hq'' Hq''_2") as (q''3) "[Hq'' Hcloseq''2]".
          (* iDestruct (lft_intersect_acc with "Hq'' Hν") as (q''3) "[Hq'' Hcloseq''2]".  *)
          (* iMod (ty_share with "LFT Hvl Hq''") as "[#Hshrκ Hq'']". solve_ndisj. *)
          (* iRename "Hst'" into "Hvl". *)
          iMod (ty_share with "LFT Hvl Hq''") as "[#Hshr Hq'']". solve_ndisj.
          iDestruct ("Hcloseq''2" with "Hq''") as "[Hq'' Hq''_2]".
          (* iMod (ty_share with "LFT Hvl Hq''") as "[#Hshrκ Hq'']". solve_ndisj. *)
          (* iDestruct ("Hcloseq''2" with "Hq''") as "[Hq'' Hν]". *)
          (* iMod (rebor (↑lftN) _ (κ ⊓ ν) (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]".
          solve_ndisj.  (*(*iApply lft_incl_refl.*)iApply lft_incl_glb. (* iApply lft_intersect_mono.*) *)
          { (* iApply lft_incl_trans. *)
          iApply lft_intersect_incl_l.
          (* iApply "Hκ".*) }
          { done. } *)
          (* iMod "Hmask" as "_". *)
          simpl.
          (* iDestruct (ty_shr_mono with "Hκ Hshrκ") as "$". *)
          (* iDestruct (ty_shr_mono with "[] Hshrκ") as "#Hshr".
          { iApply (lft_intersect_incl_l _ ν). (* iApply lft_incl_refl.*) } *)
          (* iMod (lft_incl_acc with "Hβκ' Hβ3_2") as (q''2_2) "[Hq''_2 Hcloseq''_2]". solve_ndisj.
          (* iApply (fupd_mask_mono (↑lftN)). solve_ndisj. *)
          iDestruct (lft_intersect_acc with "Hq'' Hq''_2") as (q''3) "[Hq'' Hcloseq''2]".
          iMod (bor_acc with "LFT Hown Hq''") as "[> Hown Hclosec]". solve_ndisj.
          (* iMod (bor_acc with "LFT Hown Hβ3") as "[> Hown Hclosec]". solve_ndisj. *)*)
          iMod ("Hcloseq''" with "Hq''") as "$".
          iMod ("Hcloseq''_2" with "Hq''_2") as "$".
          (* iDestruct (own_valid with "Hown") as "%".
          rename H3 into Hvalid'.
          iMod ("Hclosec" with "Hown") as "[Hown $]". *)
          (* iAssert (∃ κ'0, κ'0 ⊑ κ' ∗ &{κ'0} (own γ (◯ (ghostcell'_st_to_R (Some (Some q'0))))))%I as "$". *)
          (* iMod ("Hqclose" with "Hqκ") as "$". *)
          (* setoid_rewrite frac_valid' in Hvalid'.
          destruct (Qcanon.Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ Hvalid') as [Hcanon|Hfoo]; last first.
          { 
            exfalso.
            assert (((q' / 2)%Qp + (q' / 2)%Qp)%Qp = (1 + 1)%Qp).
            { apply Qp_eq. apply Qp_eq in Hfoo. by rewrite Hfoo. }
            rewrite Qp_div_2 in H3.
            subst q'.
            field_simplify in Hvalid'.
            simpl in Hvalid'.
            eapply (Qp_not_plus_q_ge_1 (1 + q'')).
            by rewrite Qp_plus_assoc Hq. }
          apply Qp_lt_sum in Hcanon.
          destruct Hcanon as [q'0 Hq'0].
          symmetry in Hq'0.
          rewrite -{6}Hq'0.
          iDestruct "Hν" as "[Hν Hν']".
          iMod (bor_create _ κ with "LFT Hν'") as "[Hidx Hinh]". solve_ndisj.
          iDestruct (frac_bor_lft_incl with "LFT [>Hidx]") as "#Hκs".
          { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
    (* iMod (bor_fracture (λ q, (q' * q).[ν])%I with "LFT [Hν]") as "H". done.
    { by rewrite Qp_mult_1_r. } *)

          (* iDestruct (frac_bor_lft_incl with "LFT [> Hh]") as "#Hκν".
          { iApply bor_fracture; try done. solve_ndisj. by rewrite Qp_mult_1_r. } *)

          (* iMod (ty_share with "LFT Hvl H") as "[#Hshrκ Hq'']". solve_ndisj.
          (* iDestruct (lft_intersect_acc with "Hβ3 Hν") as (q'') "[Hq'' Hcloseq'']". *)
          iMod (ty_share with "LFT Hvl Hq''") as "[#Hshrκ Hq'']". solve_ndisj.
          iMod (lft_incl_acc with "Hκ Hβ3") as (q''2) "[Hq'' Hcloseq'']". solve_ndisj.
          iDestruct (lft_intersect_acc with "Hq'' Hν") as (q''3) "[Hq'' Hcloseq''2]".
          iMod (ty_share with "LFT Hvl Hq''") as "[#Hshrκ Hq'']". solve_ndisj.
          iDestruct ("Hcloseq''2" with "Hq''") as "[Hq'' Hν]".
          iMod ("Hcloseq''" with "Hq''") as "Hβ3".
          iDestruct (ty_shr_mono with "[] Hshrκ") as "$".
          { iApply lft_intersect_mono. iApply "Hκ". iApply lft_incl_refl. } *)
          (* iAssert (|={⊤∖ ↑ghostsetN ∖ ↑ghostcellN}=> [†(κ' ⊓ ν)] ={↑lftN}=∗ &{κ(*β*)} (lc ↦∗: ty_own ty tid))%I with "[Hinh1]" as "> Hinh1".
          { iModIntro.
            iIntros "#H†ν".
            (* iMod (frac_bor_fake (λ q', (1 * q').[κ])%I with "LFT H†ν") as "#Hfrac". done.
            iDestruct (frac_bor_lft_incl with "LFT Hfrac") as "#Hκs'". *)
            (* iPoseProof (rebor (↑lftN) _ (κ ⊓ ν) (lc ↦∗: ty_own ty tid)%I with "LFT [] ") as "H". done.
            { iApply lft_intersect_incl_l. }
            iAssert ().
iMod (frac_bor_fake (λ q, (q' * q).[ν])%I with "LFT [Hν]") as "H". done. *)
            rewrite -lft_dead_or.
            iDestruct "H†ν" as "#[H†|H†ν]". 
            - (*iMod (lft_incl_dead with "Hκs H†ν") as "H†"; first done.*)
              iMod ("Hinh1" with "H†") as "> Hν".
              iDestruct (lft_tok_dead with "Hν H†ν") as "[]".
            (* rewrite -lft_dead_or.
            iAssert ([†κ(*β*)] ∨ [†ν])%I with "[$H†ν]" as "H†".
            (* rewrite lft_dead_or. *)
            (* iMod (bor_fake with "LFT H†"). done.
            iMod (rebor *)
            iMod ("Hh" with "H†") as "H".
            done. *)
            (*by iMod (rebor (↑lftN) _ (β) (lc ↦∗: ty_own ty tid)%I with "LFT [] [H]") as "[$ _]".*) } *)
          (* iMod (bor_acc_atomic with "LFT Hown") as "[[>Hown Hclosec]|[H Hclosec]]". solve_ndisj.
          iMod ("Hclosec" with "[]"). *)
          (* iMod (lft_incl_acc with "[] Hβ3") as (q'0) "[Hqκ Hqclose]". solve_ndisj.
          { iApply lft_incl_glb. iApply "Hκ". iApply "Hβκ'". }
          iMod (bor_acc with "LFT Hown Hqκ") as "[> Hown Hclosec]". solve_ndisj. *)
          (* iDestruct (ty_shr_mono with "[] Hshrκ") as "$". *)
          iDestruct (ty_shr_mono with "[] Hshr") as "$".
          { by iApply lft_incl_glb.
            (* iApply lft_incl_trans. done. iApply lft_incl_refl.*)
            (* done. *)
            (* iApply lft_incl_glb. iApply "Hκ". iApply lft_incl_trans. iApply "Hβκ'"(*"Hκ"*). done. *)
          }
          (* iExists (Some (Some ν)). *)
          iExists (Some (Some static)).
          (* iDestruct (ty_shr_mono with "[] Hshr") as "$".
          { iApply lft_intersect_incl_l. } *)
          iFrame "∗#".
          iExists γ.
          iFrame "∗#".
          iExists κ', (*q'0, (q' / 2)%Qp*)(q' / 2)%Qp.
          (* iFrame "Hν Hh Hshr".
          iSplitL "Hown"; last by rewrite (comm _ q'0).
          (* iAssert ((*(κ ⊓ ν)*)κ' ⊑ (κ' ⊓ ν))%I as "#H".
          { iApply lft_incl_glb.
            iApply lft_incl_refl.
            done. } *)
          (* rewrite (comm lft_intersect κ κ').
            rewrite -(assoc lft_intersect).
            rewrite (comm lft_intersect ).
            iApply lft_intersect_mono.
            iApply lft_incl_trans.
            done.
            iApply lft_intersect_incl_l.
            rewrite -(assoc lft_intersect).
            iApply lft_incl_trans.
          (*by *)(iExists (*β*)(*ν*)((κ ⊓ κ') ⊓ ν); iFrame). *)
          (* iExists (κ'). *)
          by iFrame. *)
          by iFrame "Hh Hshr Hown".
          (* iApply lft_incl_glb.
          (* iAssert (□ ((q' / 2).[ν] ={↑lftN}=∗ κ ⊑ κ'))%I as "?".
          { iAlways.
            iIntros "Hν".
            iMod (bor_create _ κ' with "LFT Hν") as "[Hidx Hinh]". done.
            iMod (bor_fracture (λ q', (_ * q').[ν])%I with "LFT [Hidx]") as "#Hfrac1". solve_ndisj.
            { by rewrite Qp_mult_1_r. }

            iMod (bor_fracture with "LFT [>Hidx]") as "#Hfrac". done.
            { 
          { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)

            iMod (bor_fracture with "H"
           iMod (inv_alloc lftN _ ((q' / 2).[ν])%I with "[$Hν]")%I as "Hinv".
           iApply lft_incl_intro.

           { iFrame "Hv". }
           iAssert (□ ((q' / 2).[ν]  ={↑lftN,∅}▷=∗ [†ν]) with "[Hν]")%I as "#H".
b           { 
             iAlways.
             iIntros.
           iSpecialize ("Hνend" with "[Hν]").
            iApply lft_incl_intro.
            iAlways.
            iSplitL; last first.
            
            done.
            *)
        }
        iMod ("Hclosec" with "Hinv'") as "$".
        iFrame "Hβ3".
      iMod ("Hcloses" with "[Hauth Hown' Hdead]") as "$".
      { iIntros "!> !>".
        iFrame.
        iExists (q'/2)%Qp, (q'' + q' / 2)%Qp.
        iFrame.
        (*iSplitR;
          first *)by rewrite Qp_plus_assoc (Qp_plus_comm _ q'')-Qp_plus_assoc Qp_div_2 Qp_plus_comm Hq.
      }
      iModIntro.
      iExists l, (Vector.cons #lc Vector.nil).
      by iFrame "#∗". }

        (* iMod (own_update with "Hauthc") as "[Hauthc Hownc]".
        { apply (auth_update_alloc _ (Some (Cinr (to_agree ν)))).
            by apply alloc_option_local_update. }
        } *)
        iDestruct (own_valid_2 with "Hauth Hownκ'0") as "%".
        rename H3 into Hvalidκ'0.
        apply auth_valid_discrete_2 in Hvalidκ'0.
        destruct Hvalidκ'0 as [Hvalidκ'0 _].
        apply Some_included in Hvalidκ'0.
        assert (κ' = κ'0).
        {
        destruct Hvalidκ'0 as [Hvalidκ'0|Hvalidκ'0].
        { (* exfalso. *)
          apply Cinr_inj, pair_equiv_inj in Hvalidκ'0.
          destruct Hvalidκ'0 as [Hvalidκ'0 _].
          by apply to_agree_inj in Hvalidκ'0.
          (* destruct Hvalidκ'0 as [_ Hvalidκ'0].
          apply leibniz_equiv in Hvalidκ'0; subst (*q'st*)qst.
          apply (Qp_not_plus_q_ge_1 qst).
          rewrite Qp_plus_comm in Hqst.
          by rewrite Hqst.*) }
        apply csum_included in Hvalidκ'0.
        destruct Hvalidκ'0 as [|[|[b [b' [Hb[Hb' Hvalidκ'0]]]]]]; [done|set_solver|].
        inversion Hb; subst b; clear Hb.
        inversion Hb'; subst b'; clear Hb'.
        apply prod_included in Hvalidκ'0.
        destruct Hvalidκ'0 as [Hvalidκ'0 Hvalidq'st].
        apply to_agree_included in Hvalidκ'0.
        inversion Hvalidκ'0; subst κ'0; clear Hvalidκ'0.
        apply frac_included in Hvalidq'st.
        simpl in Hvalidq'st.
        done. }
        subst κ'0.
        iMod ("Hcloseκ'0" (*$! (own γ (◯ Some (Cinr (to_agree κ', q'st))))%I*) with "Hownκ'0") as "Hκ'0bor".
        iDestruct (ty_shr_mono with "[] Hshrκ") as "#Hshrβ".
        { iApply lft_incl_glb.
          iApply "Hκ".
          done.
          (* by iApply lft_incl_trans; first iApply "Hβκ'".*) }
        iMod "Hclose" as "_".
        (*iMod ("Hclosec" with "[Hνκ Hqν Hκ'0bor]") as "$".*)
        iMod ("Hclosec" with "[Hνκ Hκ'0bor]") as "$".
        { iNext.
          iExists (Some (Some ν)).
          rewrite /=.
          (* iFrame "Hauthc". *)
          iExists γ.
          iFrame "Hsing".
          iExists κ', qst. (* q'st.*)
          by iFrame "Hνκ Hκ'0bor Hshrκ".
          (* by iFrame "Hνκ Hκ'0bor Hqν Hνinv Hshrκ".*) }
        (* (rewrite -{8}(agree_idemp (to_agree κ')) -(Qp_div_2 q') -pair_op -Cinr_op.
        destruct (Qp_bounded_split q'st (q' / 2)%Qp) as [q'stq1 [q'stq2 [Hst1 Hst2]]].
        subst q'st.
        rewrite -(Qp_div_2 q') in Hq.
        iMod "Hclose" as "_".
        iAssert ((|={⊤ ∖ ↑ghostsetN ∖ ↑ghostcellN}=> ▷ ghostcell'_inv tid lc γc (*β*)κ α ty ∗ ty_shr ty β tid lc ∗ (∃ q'0 q''0 : Qp,
                                ⌜(q'0 + q''0)%Qp = 1%Qp⌝
                                ∗ own γ (◯ (ghostcell'_st_to_R (Some (Some (κ', q'0)))))
                                  ∗ ([†κ'] ={↑lftN}=∗ own γ (◯ (ghostcell'_st_to_R (Some (Some (κ', q''0))))))) ∗ (qβ / 2 / 2).[β])%I) with "[Hown Hκ'0bor Hdead Hauthc Hνκ Hqν Hβ3]" as "> [Hinv' [#Hshr [Hinv'' Hβ3]]]".
        {
          rewrite {3}/ghostcell'_inv.
          destruct (Qcanon.Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ Hst1) as [Hcanon|Hfoo]; last first.
          { apply Qp_eq in Hfoo. rewrite Hfoo.
            clear Hst1.
            rewrite Hfoo in Hqst.
            iDestruct (fupd_intro_mask' (⊤ ∖↑ghostsetN ∖ ↑ghostcellN) (↑lftN)) as "Hmask". solve_ndisj.
            iMod "Hmask".
            (* assert ((qst + q'stq2)%Qp = (q'' + (q' / 2))%Qp) as Hqst'.
            { apply (inj (Inj := Qp_plus_inj_l ((q' / 2))%Qp) _).
              rewrite -(Qp_plus_assoc q'').
              rewrite (Qp_plus_comm q'' _).
              rewrite Hq.
              rewrite -Qp_plus_assoc.
              rewrite (Qp_plus_comm q'stq2).
              done. } *)
            iDestruct "Hqν" as "[[Hqν'1 Hqν'2] Hqν]".
            iDestruct "Hown" as "[Hown' Hown]".
            iMod (bor_create _ (*κ'*)β with "LFT Hqν'1") as "[Hidx Hinh1]". solve_ndisj.
            iMod (bor_fracture (λ q', (_ * q').[ν])%I with "LFT [Hidx]") as "#Hfrac1". solve_ndisj.
            { by rewrite Qp_mult_1_r. }
            iDestruct (frac_bor_lft_incl with "LFT Hfrac1") as "#Hκs".
            iMod (bor_create _ ((*κ'0 ⊓ *)(*κ'*)(*ν*)(*κ ⊓ ν*)(κ ⊓ κ')(*κ'*))(*κ'*)(*(*κ'*)β*) with "LFT Hown") as "[Hown Hdead']"; first done.
            iMod (rebor (↑lftN) _ (β ⊓ ν) with "LFT [] Hown") as "[Hown Hdead'']"; first done.
            { iApply lft_incl_trans.
              iApply lft_intersect_incl_l.
              by iApply lft_incl_glb.
              (* iApply lft_intersect_mono. iApply "Hκ". iApply lft_incl_refl. *)
              (* iApply lft_intersect_incl_l. *) }
            iAssert ([†κ'] ={↑lftN}=∗ own γ (◯ (ghostcell'_st_to_R (Some (Some (κ', q'' + (q' / 2)))%Qp))))%I with "[Hdead Hdead']" as "Hdead".
            { iIntros "#Hκ'".
              simpl.
              rewrite -frac_op' -{9}(agree_idemp (to_agree κ')) -pair_op -Cinr_op Some_op auth_frag_op own_op.
              iMod ("Hdead" with "Hκ'") as "$".
              (* rewrite -lft_dead_or. *)
              (* by iMod ("Hdead'" with "[$Hκ']") as "> $". *)
              (* iDestruct "Hκ'" as "[Hκ'|Hκ']".
              { iMod (bor_acc_atomic with "LFT J") as "[[[J1 J2] Hclose]|[J Hclose]]". done.
                { rewrite H3.
                iDestruct "J" as "".

                iMod ("J").
              iMod ("Hdead" with "Hκ") as "$".*)
              (* by iMod ("Hdead'" with "[$Hκ']") as "> $". *)
              (* iMod (lft_incl_dead with "Hβκ' Hκ'") as "Hβ"; first done. *)
              (* iMod (lft_incl_dead with "Hκ'0κ Hκ'") as "Hβ"; first done. *)
              iDestruct "Hκ'" as "Hβ".
              (* by iMod ("Hdead'" with "[$Hβ]") as "> $".*)
              (* rewrite -lft_dead_or.
              iMod ("Hdead''" with "[$Hβ]") as "Hown'". *)
              by iMod ("Hdead'" with "[$Hβ]") as "> $". }
              rewrite -(frac_op' q'stq2) /= -{8}(agree_idemp (to_agree κ')) -pair_op
                      -(Cinr_op _ (_, q'stq2)) Some_op auth_frag_op own_op. 
              iMod (bor_sep with "LFT Hκ'0bor") as "[Hκ'0bor Hκ'0bor']". solve_ndisj.
              (* iMod (rebor (↑lftN) _ (κ'0 ⊓ κ') with "LFT [] Hκ'0bor") as "[Hκ'0βbor Hdead'']"; first done.
              { iApply lft_intersect_incl_l. } *)
              iFrame "Hβ3".
              (* iMod (bor_create _ κ with "LFT Hqν") as "[Hidx Hinh]". solve_ndisj.
              iDestruct (frac_bor_lft_incl with "LFT [>Hidx]") as "#Hκs'".
              { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
              iDestruct (ty_shr_mono with "[] Hshrκ") as "$".
              { iApply lft_incl_glb. done. (*by iApply lft_incl_trans.*)done. }
              iMod "Hmask" as "_".
              iSplitR "Hκ'0bor Hdead Hown'".
              - iExists (Some (Some ν)).
                iFrame "∗#".
                iExists γ.
                iFrame "∗#".
                iExists κ', (q'' + (q' / 2))%Qp, (q'/2)%Qp.
                iFrame "Hqν'".
                rewrite -Hq.
                iSplitL "Hown Hκ'0bor' Hinh"; last by (iPureIntro; rewrite -Qp_plus_assoc Qp_plus_comm).
                (* iExists (κ'0 ⊓ κ'). *)
                iFrame "Hκ'0κ".
                iFrame "Hκ'0bor'".
                by iApply lft_incl_trans; first iApply lft_intersect_incl_l.
              - iExists (q' / 2)%Qp, (q' / 2 + q'')%Qp.
                iSplitR; first by rewrite Qp_plus_assoc.
                rewrite Qp_plus_comm.
                by iFrame.
          }
          { iDestruct (fupd_intro_mask' (⊤ ∖↑ghostsetN ∖ ↑ghostcellN) (↑lftN)) as "Hmask". solve_ndisj.
            iMod "Hmask".
            (* assert ((qst + q'stq2)%Qp = (q'' + (q' / 2))%Qp) as Hqst'.
            { apply (inj (Inj := Qp_plus_inj_l ((q' / 2))%Qp) _).
              rewrite -(Qp_plus_assoc q'').
              rewrite (Qp_plus_comm q'' _).
              rewrite Hq.
              rewrite -Qp_plus_assoc.
              rewrite (Qp_plus_comm q'stq2).
              done. } *)
             apply Qp_lt_sum in Hcanon.
            (* rewrite Qp_plus_comm. *)
            destruct Hcanon as [q'0 Hq'0].
            symmetry in Hq'0.
            clear Hst1.
            iDestruct "Hqν" as "[Hqν' Hqν]".
            iFrame "Hβ3".
            iMod (bor_create _ κ with "LFT Hqν'") as "[Hidx Hinh]". solve_ndisj.
            iDestruct (frac_bor_lft_incl with "LFT [>Hidx]") as "#Hκs".
            { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. }
            iDestruct (ty_shr_mono with "[] Hshrκ") as "$".
            { iApply lft_incl_glb. done. by iApply lft_incl_trans. }
            iMod "Hmask" as "_".
            iSplitR "Hown Hinh Hdead".
            { iExists (Some (Some ν)).
              iFrame.
              iExists γ.
              iFrame "Hsing Hνinv Hshrκ".
              iExists ((qst + q'stq1)%Qp)%Qp, q'stq2%Qp.
              iFrame "Hqν".
              iSplitL; last by rewrite -{6}Hqst Qp_plus_assoc.
              rewrite (*-(frac_op' q'stq2) /= *)-(Cinr_op q'stq1 q'stq2) Some_op auth_frag_op own_op. 
              (* rewrite (*-(frac_op' q'stq2) /= *)Some_op auth_frag_op own_op.  *)
              iExists κ'0.
              iFrame "Hκ'0κ".
              by iMod (bor_sep with "LFT Hκ'0bor") as "[_ $]"; first solve_ndisj.
            }
            iExists q', q''.
            rewrite -{6}Hq Qp_div_2.
            iSplitR; first done.
            rewrite Cinr_op frac_op' Qp_div_2.
            by iFrame. } }
        iMod ("Hclosec" with "Hinv'") as "$". *)
        (* iMod ("Hcloses" with "[$Hauth $Hinv'' //]") as "$". *)
        iMod ("Hcloses" with "[$Hauth Hown Hdead]") as "$".
        { iExists q', q''. by iFrame. }
        iFrame "Hβ3".
        iExists l, (Vector.cons #lc Vector.nil).
        iFrame "#∗".
        done. }
      { simpl.
        (* iMod (lft_create with "LFT") as (ν) "[Hν #Hνend]". solve_ndisj. *)
        (* iDestruct (own_valid_l with "Hset") as "[> % Hset]".
        rename H3 into Hvalid.
        setoid_rewrite frac_valid' in Hvalid.
        rewrite -{2}(Qp_div_2 q') -Cinr_op.
        iDestruct "Hset" as "[Hset1 Hset2]". *)
        (* iMod (own_update with "Hauthc") as "[Hauthc Hownc]".
        { apply (auth_update_alloc _ (Some (Cinr (to_agree ν)))).
            by apply alloc_option_local_update. } *)
        (* iMod (fupd_intro_mask' _ ∅). solve_ndisj. *)
        iIntros "!> !>".
      iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose". solve_ndisj.
      iMod "Hset" as "[Hauth Hset]".
      iDestruct "Hset" as (q' q'') "[% [Hown Hdead]]".
      rename H3 into Hq.
      simpl.
      rewrite -{8}(agree_idemp (to_agree κ')) -(Qp_div_2 q') -pair_op -Cinr_op.
      iDestruct "Hown" as "[Hown Hown']".
      iDestruct (own_valid with "Hown") as "%".
      rename H3 into Hvalid'.
      (* iAssert (∃ κ'0, κ'0 ⊑ κ' ∗ &{κ'0} (own γ (◯ (ghostcell'_st_to_R (Some (Some q'0))))))%I as "$". *)
      (* iMod ("Hqclose" with "Hqκ") as "$". *)
      setoid_rewrite Some_valid in Hvalid'. 
      destruct Hvalid' as [_ Hvalid'].
      simpl in Hvalid'.
      setoid_rewrite frac_valid' in Hvalid'.
      (* destruct (Qcanon.Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ Hvalid') as [Hcanon|Hfoo]; last first.
      { 
        exfalso.
        assert (((q' / 2)%Qp + (q' / 2)%Qp)%Qp = (1 + 1)%Qp).
        { apply Qp_eq. apply Qp_eq in Hfoo. by rewrite Hfoo. }
        rewrite Qp_div_2 in H3.
        subst q'.
        field_simplify in Hvalid'.
        simpl in Hvalid'.
        eapply (Qp_not_plus_q_ge_1 (1 + q'')).
        by rewrite Qp_plus_assoc Hq. }
      apply Qp_lt_sum in Hcanon.
      destruct Hcanon as [q'0 Hq'0].
      symmetry in Hq'0.
      rewrite -{11}Hq'0.
      iDestruct "Hν" as "[Hν Hν'1]".
      iMod (bor_create _ κ' with "LFT Hν'1") as "[Hidx Hinh1]". solve_ndisj.
      iMod (bor_fracture (λ q', (_ * q').[ν])%I with "LFT [Hidx]") as "#Hfrac1". solve_ndisj.
      { by rewrite Qp_mult_1_r. }
      iDestruct (frac_bor_lft_incl with "LFT Hfrac1") as "#Hκs".
      (* { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
      (* iMod (bor_create _ κ' with "LFT Hν'2") as "[Hidx Hinh2]". solve_ndisj.
      iDestruct (frac_bor_lft_incl with "LFT [>Hidx]") as "#Hκs'". *)
      { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
      iMod (bor_create _ (*(κ ⊓ κ')*)(*(κ' ⊓ ν)*)κ'(*κ'*)(*β*)(*(κ ⊓ κ')*)(*ν*) with "LFT Hown") as "[Hown Hdead']"; first done.
      (* iMod (rebor (↑lftN) _ (*κ'*)β _ %I with "LFT [] Hown") as "[Hown Hdead'']"; [done..|]. *)
      (* iMod (rebor _ _ (*(κ ⊓ κ')*)(*κ'*)(*β*)((κ ⊓ κ') ⊓ ν) with "LFT [] Hown") as "[Hown Hdead'']"; first done.
      { iApply lft_intersect_mono.
        iApply lft_intersect_incl_r.
        (* iApply lft_incl_glb.
        iApply lft_incl_trans.
        iApply lft_intersect_incl_r.
        iApply lft_intersect_mono. *)
        iApply lft_incl_refl. } *)
      iAssert ([†(*κ' ⊓ *)(*ν*)(*κ'*)(*ν*)κ'] ={↑lftN}=∗ own γ (◯ (ghostcell'_st_to_R (Some (Some (κ', q'' + (q' / 2)))%Qp))))%I with "[Hdead Hdead']" as "Hdead".
      { iIntros "#Hκ'".
        simpl.
        rewrite -frac_op' -{9}(agree_idemp (to_agree κ')) -pair_op -Cinr_op Some_op auth_frag_op own_op.
        (* iMod (lft_incl_dead with "[] Hκ'") as "Hβ"; first done. 
        { iApply "Hκs'". }
        iMod ("Hdead" with "Hβ") as "$". *)
        iMod ("Hdead" with "Hκ'") as "$".
        (* rewrite -lft_dead_or. *)
        (* iMod (frac_bor_fake (λ q', (1 * q').[ν])%I with "LFT Hκ'") as "#Hfrac". done.
        iDestruct (frac_bor_lft_incl with "LFT Hfrac") as "#Hκs'". *)

        (* iMod (lft_incl_dead with "[] Hκ'") as "Hβ"; first done.
        { iApply "Hβκ'".
          (* iApply lft_incl_trans. iApply "Hυ". iApply lft_incl_refl. *) } *)
        iDestruct "Hκ'" as "Hβ".
        by iMod ("Hdead'" with "[$Hβ]") as "> $". }
      iMod "Hclose" as "_".
        iAssert ((|={⊤ ∖ ↑ghostsetN ∖ ↑ghostcellN}=> ▷ ghostcell'_inv tid lc γc (*β*)κ α ty ∗ ty_shr ty β tid lc ∗ (qβ / 2 / 2).[β]))%I with (*"[Hown Hinh1 Hst' Hν Hβ3]"*)"[Hown Hst' Hβ3]" as "> [Hinv' [#Hshr Hβ3]]".
        { rewrite {3}/ghostcell'_inv.
          (* iApply (step_fupd_mask_mono _ _ _). *)
          (* iDestruct (frac_bor_shorten _ (β ⊓ ν) with "[] Hats") as "Hats'".
          { iApply lft_intersect_incl_l. } *)
          (* change (λ q : Qp, own γ (◯ Some (Cinr q))) with (λ q : Qp, own γ (◯ Some (Cinr q))).
          frac_bor_lft_incl
          iMod (lft_incl_acc with "LFT HE"). *)
          (* iMod (bor_create _ ν with "LFT Hν1") as "[Hidx Hinh]". solve_ndisj.
          iDestruct (frac_bor_lft_incl with "LFT [>Hκ Hidx]") as "#Hκs".
          { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
          iDestruct (fupd_intro_mask' (⊤ ∖ ↑ghostsetN ∖ ↑ghostcellN) (↑lftN)) as "Hmask". solve_ndisj.
          iDestruct "Hβ3" as "[Hβ3_1 Hβ3_2]".
          iMod (lft_incl_acc with "Hκ Hβ3_1") as (q''2) "[Hq'' Hcloseq'']". solve_ndisj.
          iMod (lft_incl_acc with "Hβκ' Hβ3_2") as (q''2_2) "[Hq''_2 Hcloseq''_2]". solve_ndisj.
          iMod "Hmask".
          iMod (rebor (↑lftN) _ (κ ⊓ κ') (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]".
          (* iMod (rebor (↑lftN) _ κ (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]". *)
          { done. }
          { (* iApply lft_incl_refl. *) iApply lft_intersect_incl_l. }
          { done. }
          iDestruct (lft_intersect_acc with "Hq'' Hq''_2") as (q''3) "[Hq'' Hcloseq''2]".
          iMod (ty_share with "LFT Hvl Hq''") as "[#Hshr Hq'']". solve_ndisj.
          iDestruct ("Hcloseq''2" with "Hq''") as "[Hq'' Hq''_2]".
          iMod "Hmask" as "_".
          (* iDestruct (lft_intersect_acc with "Hq'' Hq''_2") as (q''3) "[Hq'' Hcloseq''2]". *)
          (* iDestruct (lft_intersect_acc with "Hq'' Hν") as (q''3) "[Hq'' Hcloseq''2]".  *)
          (* iMod (ty_share with "LFT Hvl Hq''") as "[#Hshrκ Hq'']". solve_ndisj. *)
          (* iRename "Hst'" into "Hvl". *)
          (* iMod (ty_share with "LFT Hvl Hq''") as "[#Hshr Hq'']". solve_ndisj. *)
          (* iDestruct ("Hcloseq''2" with "Hq''") as "[Hq'' Hν]". *)
          (* iMod (ty_share with "LFT Hvl Hq''") as "[#Hshrκ Hq'']". solve_ndisj. *)
          (* iDestruct ("Hcloseq''2" with "Hq''") as "[Hq'' Hν]". *)
          (* iMod (rebor (↑lftN) _ (κ ⊓ ν) (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]".
          solve_ndisj.  (*(*iApply lft_incl_refl.*)iApply lft_incl_glb. (* iApply lft_intersect_mono.*) *)
          { (* iApply lft_incl_trans. *)
          iApply lft_intersect_incl_l.
          (* iApply "Hκ".*) }
          { done. } *)
          (* iMod "Hmask" as "_". *)
          simpl.
          (* iDestruct (ty_shr_mono with "Hκ Hshrκ") as "$". *)
          (* iDestruct (ty_shr_mono with "[] Hshrκ") as "#Hshr".
          { iApply (lft_intersect_incl_l _ ν). (* iApply lft_incl_refl.*) } *)
          (* iMod (lft_incl_acc with "Hβκ' Hβ3_2") as (q''2_2) "[Hq''_2 Hcloseq''_2]". solve_ndisj.
          (* iApply (fupd_mask_mono (↑lftN)). solve_ndisj. *)
          iDestruct (lft_intersect_acc with "Hq'' Hq''_2") as (q''3) "[Hq'' Hcloseq''2]".
          iMod (bor_acc with "LFT Hown Hq''") as "[> Hown Hclosec]". solve_ndisj.
          (* iMod (bor_acc with "LFT Hown Hβ3") as "[> Hown Hclosec]". solve_ndisj. *)*)
          iMod ("Hcloseq''" with "Hq''") as "$".
          iMod ("Hcloseq''_2" with "Hq''_2") as "$".
          (* iDestruct (own_valid with "Hown") as "%".
          rename H3 into Hvalid'.
          iMod ("Hclosec" with "Hown") as "[Hown $]". *)
          (* iAssert (∃ κ'0, κ'0 ⊑ κ' ∗ &{κ'0} (own γ (◯ (ghostcell'_st_to_R (Some (Some q'0))))))%I as "$". *)
          (* iMod ("Hqclose" with "Hqκ") as "$". *)
          (* setoid_rewrite frac_valid' in Hvalid'.
          destruct (Qcanon.Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ Hvalid') as [Hcanon|Hfoo]; last first.
          { 
            exfalso.
            assert (((q' / 2)%Qp + (q' / 2)%Qp)%Qp = (1 + 1)%Qp).
            { apply Qp_eq. apply Qp_eq in Hfoo. by rewrite Hfoo. }
            rewrite Qp_div_2 in H3.
            subst q'.
            field_simplify in Hvalid'.
            simpl in Hvalid'.
            eapply (Qp_not_plus_q_ge_1 (1 + q'')).
            by rewrite Qp_plus_assoc Hq. }
          apply Qp_lt_sum in Hcanon.
          destruct Hcanon as [q'0 Hq'0].
          symmetry in Hq'0.
          rewrite -{6}Hq'0.
          iDestruct "Hν" as "[Hν Hν']".
          iMod (bor_create _ κ with "LFT Hν'") as "[Hidx Hinh]". solve_ndisj.
          iDestruct (frac_bor_lft_incl with "LFT [>Hidx]") as "#Hκs".
          { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
    (* iMod (bor_fracture (λ q, (q' * q).[ν])%I with "LFT [Hν]") as "H". done.
    { by rewrite Qp_mult_1_r. } *)

          (* iDestruct (frac_bor_lft_incl with "LFT [> Hh]") as "#Hκν".
          { iApply bor_fracture; try done. solve_ndisj. by rewrite Qp_mult_1_r. } *)

          (* iMod (ty_share with "LFT Hvl H") as "[#Hshrκ Hq'']". solve_ndisj.
          (* iDestruct (lft_intersect_acc with "Hβ3 Hν") as (q'') "[Hq'' Hcloseq'']". *)
          iMod (ty_share with "LFT Hvl Hq''") as "[#Hshrκ Hq'']". solve_ndisj.
          iMod (lft_incl_acc with "Hκ Hβ3") as (q''2) "[Hq'' Hcloseq'']". solve_ndisj.
          iDestruct (lft_intersect_acc with "Hq'' Hν") as (q''3) "[Hq'' Hcloseq''2]".
          iMod (ty_share with "LFT Hvl Hq''") as "[#Hshrκ Hq'']". solve_ndisj.
          iDestruct ("Hcloseq''2" with "Hq''") as "[Hq'' Hν]".
          iMod ("Hcloseq''" with "Hq''") as "Hβ3".
          iDestruct (ty_shr_mono with "[] Hshrκ") as "$".
          { iApply lft_intersect_mono. iApply "Hκ". iApply lft_incl_refl. } *)
          (* iAssert (|={⊤∖ ↑ghostsetN ∖ ↑ghostcellN}=> [†ν] ={↑lftN}=∗ &{κ(*β*)} (lc ↦∗: ty_own ty tid))%I with "[Hinh1]" as "> Hinh1".
          { iModIntro.
            iIntros "#H†ν".
            (* iMod (frac_bor_fake (λ q', (1 * q').[κ])%I with "LFT H†ν") as "#Hfrac". done.
            iDestruct (frac_bor_lft_incl with "LFT Hfrac") as "#Hκs'". *)
            (* iPoseProof (rebor (↑lftN) _ (κ ⊓ ν) (lc ↦∗: ty_own ty tid)%I with "LFT [] ") as "H". done.
            { iApply lft_intersect_incl_l. }
            iAssert ().
iMod (frac_bor_fake (λ q, (q' * q).[ν])%I with "LFT [Hν]") as "H". done. *)
            iMod (lft_incl_dead with "Hκs H†ν") as "H†"; first done.
            iMod ("Hinh1" with "H†") as "> Hν".
            iDestruct (lft_tok_dead with "Hν H†ν") as "[]".
            (* rewrite -lft_dead_or.
            iAssert ([†κ(*β*)] ∨ [†ν])%I with "[$H†ν]" as "H†".
            (* rewrite lft_dead_or. *)
            (* iMod (bor_fake with "LFT H†"). done.
            iMod (rebor *)
            iMod ("Hh" with "H†") as "H".
            done. *)
            (*by iMod (rebor (↑lftN) _ (β) (lc ↦∗: ty_own ty tid)%I with "LFT [] [H]") as "[$ _]".*) } *)
          (* iMod (bor_acc_atomic with "LFT Hown") as "[[>Hown Hclosec]|[H Hclosec]]". solve_ndisj.
          iMod ("Hclosec" with "[]"). *)
          (* iMod (lft_incl_acc with "[] Hβ3") as (q'0) "[Hqκ Hqclose]". solve_ndisj.
          { iApply lft_incl_glb. iApply "Hκ". iApply "Hβκ'". }
          iMod (bor_acc with "LFT Hown Hqκ") as "[> Hown Hclosec]". solve_ndisj. *)
          (* iDestruct (ty_shr_mono with "[] Hshrκ") as "$". *)
          iDestruct (ty_shr_mono with "[] Hshr") as "$".
          { (* iApply lft_incl_trans. done. iApply lft_incl_refl.*)
            by iApply lft_incl_glb.
            (* iApply lft_incl_glb. iApply "Hκ". iApply lft_incl_trans. iApply "Hβκ'"(*"Hκ"*). done. *)
          }
          (* iExists (Some (Some ν)). *)
          iExists (Some (Some static)).
          (* iDestruct (ty_shr_mono with "[] Hshr") as "$".
          { iApply lft_intersect_incl_l. } *)
          iFrame "∗#".
          iExists γ.
          iFrame "∗#".
          iExists κ', (*q'0, *)(q' / 2)%Qp.
          (* iFrame "Hshr Hν Hh".
          iSplitL "Hown"; last by rewrite (comm _ q'0).
          (* iAssert ((*(κ ⊓ ν)*)κ' ⊑ (κ' ⊓ ν))%I as "#H".
          { iApply lft_incl_glb.
            iApply lft_incl_refl.
            done. } *)
          (* rewrite (comm lft_intersect κ κ').
            rewrite -(assoc lft_intersect).
            rewrite (comm lft_intersect ).
            iApply lft_intersect_mono.
            iApply lft_incl_trans.
            done.
            iApply lft_intersect_incl_l.
            rewrite -(assoc lft_intersect).
            iApply lft_incl_trans.
          (*by *)(iExists (*β*)(*ν*)((κ ⊓ κ') ⊓ ν); iFrame). *)
          (* iExists (κ'). *)
          by iFrame. *)
          by iFrame.
          (* iApply lft_incl_glb.
          (* iAssert (□ ((q' / 2).[ν] ={↑lftN}=∗ κ ⊑ κ'))%I as "?".
          { iAlways.
            iIntros "Hν".
            iMod (bor_create _ κ' with "LFT Hν") as "[Hidx Hinh]". done.
            iMod (bor_fracture (λ q', (_ * q').[ν])%I with "LFT [Hidx]") as "#Hfrac1". solve_ndisj.
            { by rewrite Qp_mult_1_r. }

            iMod (bor_fracture with "LFT [>Hidx]") as "#Hfrac". done.
            { 
          { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)

            iMod (bor_fracture with "H"
           iMod (inv_alloc lftN _ ((q' / 2).[ν])%I with "[$Hν]")%I as "Hinv".
           iApply lft_incl_intro.

           { iFrame "Hv". }
           iAssert (□ ((q' / 2).[ν]  ={↑lftN,∅}▷=∗ [†ν]) with "[Hν]")%I as "#H".
b           { 
             iAlways.
             iIntros.
           iSpecialize ("Hνend" with "[Hν]").
            iApply lft_incl_intro.
            iAlways.
            iSplitL; last first.
            
            done.
            *)
        }
        iMod ("Hclosec" with "Hinv'") as "$".
        iFrame "Hβ3".
      iMod ("Hcloses" with "[Hauth Hown' Hdead]") as "$".
      { iIntros "!> !>".
        iFrame.
        iExists (q'/2)%Qp, (q'' + q' / 2)%Qp.
        iFrame.
        (*iSplitR;
          first *)by rewrite Qp_plus_assoc (Qp_plus_comm _ q'')-Qp_plus_assoc Qp_div_2 Qp_plus_comm Hq.
      }
      iModIntro.
      iExists l, (Vector.cons #lc Vector.nil).
      by iFrame "#∗". } }
    wp_let.
    iApply lifting.wp_pure_step_fupd. done.
    iMod "Hc".
    iIntros "!> !>".
    iMod "Hc".
    iDestruct "Hc" as "[Hshr > Hβ]".
    iMod ("Hclose" with "Hβ HL") as "HL".
    iIntros "!>".
    wp_let.
    wp_let.
    iApply (type_type _ _ _ [c ◁  box (&shr{β} ty)]
              with "[] LFT HE Hna HL HC [Hshr]"); last first.
    { by rewrite tctx_interp_singleton tctx_hasty_val. }
    iApply type_jump; solve_typing.
    (*(*iApply (type_jump with "LFT HE Hna HL").
    eauto.
    done.
    iApply (type_type E L _ _
            with  "LFT HE Hna HL Hc []"). last by rewrite tctx_interp_nil.
    iApply (type_new _); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_jump; solve_typing.
   
    simpl in *.
    simpl.
    wp_let.
    iApply (wp_step_fupd with "Hc [-]"); [done..|].
    simpl.
    iApply wp_wand.
    iApply wp_mask_mono.
    iApply wp_stuck_mono.
    done.
    wp_let.
    done.
    iApply 
    wp_next.
    wp_let.
    iApply wp_fupd. wp_read.

    iApply wp_value.
    
    simpl.
    done.
    wp_let.
    iMod "Hc".
    iApply wp_value.
    iModIntro.
    rewrite -wp_atomic.
    iApply fupd_wp.
    wp_let
    iNext.
    iMod "Hc".
    iApply (fupd_wp (⊤ ∖ ↑ghostsetN ∖ ↑ghostcellN)).
    iMod "Hc".
    iApply fupd_trans.
    iModIntro.
    
    iApply (wp_mask_mono _ (⊤ ∖ ↑ghostsetN ∖ ↑ghostcellN)). done.
    iMod ("Hc").
    iMod (fupd_intro_mask' _ ∅). done.
    (⊤ ∖ ↑ghostsetN ∖ ↑ghostcellN)). done.
    wp_let.
    iApply wp_atomic.
    iApply wp_mask_mono; first done.
    wp_let.
      done.
      iSplitR; first done.


            done.
            simpl.
            apply Qp_eq in Hq.

            rewrite -Hq.
            field_simplify.
            decide (Qcanon.Qc_dec (Qcanon.
            apply Qcanon.Qcle_lt_or_eq.
            simpl.
            contradiction Hq.
            done.
            rewrite 
            assert ().
            setoid_rewrite <- Qp_eq in Hfoo.
            rewrite -Hfoo.
            
            iExists (Some (Some ν)).
            iFrame "∗#".
            iExists γ.
            iFrame "∗#".
            rewrite -{7}(Qp_div_2 (q' / 2)).
            rewrite -frac_op' -Cinr_op Some_op auth_frag_op own_op.
            iMod (bor_sep with "LFT Hown") as "Hown"; first solve_ndisj.
            iExists ((q'/2) / 2)%Qp, ((q'/2) / 2)%Qp.
            iSplitL "Hown"; first by (iExists β; iDestruct "Hown" as "[$ _]").
            iDestruct "Hν" as "[$ _]".
            by rewrite Qp_div_2. }
          apply Qp_lt_sum in Hcanon.
          destruct Hcanon as [q'0 Hq'0].
          symmetry in Hq'0.
          iExists q'0, (q' / 2)%Qp.
          rewrite -{6}Hq'0.
          iDestruct "Hν" as "[$ _]".
          iSplitL "Hown"; first by (iExists β; iFrame).
          by rewrite (comm _ q'0). }
        iMod ("Hclosec" with "Hinv'") as "$".
        iFrame "Hβ3".
      iMod ("Hcloses" with "[Hauth Hown' Hdead]") as "$".
      { iIntros "!> !>".
        iFrame.
        iExists (q'/2)%Qp, (q'' + q' / 2)%Qp.
        iFrame.
        by rewrite Qp_plus_assoc (Qp_plus_comm _ q'') -Qp_plus_assoc Qp_div_2 Qp_plus_comm Hq. }
      iModIntro.
      iExists l, (Vector.cons #lc Vector.nil).
      iFrame "#∗".
      iSplitR; first done.


       simpl.
      iFrame "#".




        f
          done.



          iExists 
          iFrame

          iMod (


          iSplit.
          rewrite -frac_op' -Cinr_op.
          iMod (bor_sep with "LFT Hκ'0βbor").

          
            iDestruct "H".


            iMod (rebor with "") as 


            iMod (bor_create with "Hqυ ").

              rewrite Qp_div_2.
              rewrite 
              
              

              rewrite Hq.

              _ 1%Qp 2%Qp). apply Qp_eq. apply Qp_eq in Hfoo. apply Qp_eq in Hqst. apply Qp_eq in Hq. simpl in *.  field_simplify. 
            rewrite Hq.
            iDestruct "Hown" as "[Hown Hown']".
            iMod (bor_create with 
            (* iApply (fupd_mask_mono (↑lftN)). solve_ndisj. *)
            iDestruct (ty_shr_mono with "[] Hshrκ") as "$".
            { iApply lft_incl_glb. done. admit. }

            iMod (rebor (↑lftN) _ (κ ⊓ ν) (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]".
          solve_ndisj.  (*(*iApply lft_incl_refl.*)iApply lft_incl_glb. (* iApply lft_intersect_mono.*) *)
          { (* iApply lft_incl_trans. *)
          iApply lft_intersect_incl_l.
          (* iApply "Hκ".*) }

            rewrite Hq.
          rewrite Qp_plus_assoc (Qp_plus_comm _ q'') -Qp_plus_assoc Qp_div_2 Qp_plus_comm Hq.
          assert (q'' = (qst + q'stq2)%Qp).

          (* iApply (step_fupd_mask_mono _ _ _). *)
          (* iDestruct (frac_bor_shorten _ (β ⊓ ν) with "[] Hats") as "Hats'".
          { iApply lft_intersect_incl_l. } *)
          (* change (λ q : Qp, own γ (◯ Some (Cinr q))) with (λ q : Qp, own γ (◯ Some (Cinr q))).
          frac_bor_lft_incl
          iMod (lft_incl_acc with "LFT HE"). *)
          (* iMod (bor_create _ ν with "LFT Hν1") as "[Hidx Hinh]". solve_ndisj.
          iDestruct (frac_bor_lft_incl with "LFT [>Hκ Hidx]") as "#Hκs".
          { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
          iFrame "Hβ3".
          iDestruct (fupd_intro_mask' (⊤ ∖↑ghostsetN ∖ ↑ghostcellN) (↑lftN)) as "Hmask". solve_ndisj.
          iMod "Hmask".
          (* iApply (fupd_mask_mono (↑lftN)). solve_ndisj. *)
          iMod (rebor (↑lftN) _ (κ ⊓ ν) (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]".
          solve_ndisj.  (*(*iApply lft_incl_refl.*)iApply lft_incl_glb. (* iApply lft_intersect_mono.*) *)
          { (* iApply lft_incl_trans. *)
          iApply lft_intersect_incl_l.
          (* iApply "Hκ".*) }
          
        destruct (Qcanon.Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ Hst1) as [Hcanon|Hfoo]; last first.
        { apply Qp_eq in Hfoo. rewrite Hfoo.
          clear Hst1.
          rewrite Hfoo in Hqst.
          rewrite Qp_plus_assoc (Qp_plus_comm _ q'') -Qp_plus_assoc Qp_div_2 Qp_plus_comm Hq.
          assert (q'' = (qst + q'stq2)%Qp).
          { 
          done.

        destruct (decide ()).
        iDestruct "Hown" as "[Hown Hown']".
        iMod (bor_create _ (*(κ ⊓ κ')*)(*κ'*)β with "LFT Hown") as "[Hown Hdead']"; first done.
        iAssert ([†κ'] ={↑lftN}=∗ own γ (◯ (ghostcell'_st_to_R (Some (Some (q'' + (q' / 2)))%Qp))))%I with "[Hdead Hdead']" as "Hdead".
        { iIntros "#Hκ'".
          simpl.
          rewrite -frac_op' -Cinr_op Some_op auth_frag_op own_op.
          iMod ("Hdead" with "Hκ'") as "$".
          (* rewrite -lft_dead_or. *)
          iMod (lft_incl_dead with "Hβκ' Hκ'") as "Hβ"; first done. 
          (* iDestruct "Hκ'" as "Hβ". *)
          by iMod ("Hdead'" with "[$Hβ]") as "> $". }
        iMod "Hclose" as "_".
        subst q'st.
        iAssert (own γ (◯ Some (Cinr (q' / 2)%Qp)))%I.
        rewrite frac_op_
        iMod (own_valid_2 with "Hauth Hown").
        iMod (own_val
                
        iCombine ("Hauth Hownc") as "Hownc".


        iCombine ("Hauth Hst'") as "Hown".
          rewrite -auth_both_op.
          rewrite (own_valid γ) auth_validI.
          simpl.
          iDestruct "Hown" as "[Hown _]".
          iDestruct "Hown" as (b') "%".
          inversion H0; subst.
          destruct b'; done.
        destruct "Hst'"
      }
      { simpl.
        iMod (lft_create with "LFT") as (ν) "[Hν #Hνend]". solve_ndisj.
        (* iDestruct (own_valid_l with "Hset") as "[> % Hset]".
        rename H3 into Hvalid.
        setoid_rewrite frac_valid' in Hvalid.
        rewrite -{2}(Qp_div_2 q') -Cinr_op.
        iDestruct "Hset" as "[Hset1 Hset2]". *)
        iMod (own_update with "Hownc") as "[Hauthc Hownc]".
        { apply (auth_update_alloc _ (Some (Cinr (to_agree ν)))).
            by apply alloc_option_local_update. }
        (* iMod (fupd_intro_mask' _ ∅). solve_ndisj. *)
        iIntros "!> !>".
      iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose". solve_ndisj.
      iMod "Hset" as "[Hauth Hset]".
      iDestruct "Hset" as (q' q'') "[% [Hown Hdead]]".
      rename H3 into Hq.
      simpl.
      rewrite -(Qp_div_2 q') -Cinr_op.
      iDestruct "Hown" as "[Hown Hown']".
      iMod (bor_create _ (*(κ ⊓ κ')*)(*κ'*)β with "LFT Hown") as "[Hown Hdead']"; first done.
      iAssert ([†κ'] ={↑lftN}=∗ own γ (◯ (ghostcell'_st_to_R (Some (Some (q'' + (q' / 2)))%Qp))))%I with "[Hdead Hdead']" as "Hdead".
      { iIntros "#Hκ'".
        simpl.
        rewrite -frac_op' -Cinr_op Some_op auth_frag_op own_op.
        iMod ("Hdead" with "Hκ'") as "$".
        (* rewrite -lft_dead_or. *)
        iMod (lft_incl_dead with "Hβκ' Hκ'") as "Hβ"; first done. 
        (* iDestruct "Hκ'" as "Hβ". *)
        by iMod ("Hdead'" with "[$Hβ]") as "> $". }
      iMod "Hclose" as "_".
        iAssert ((|={⊤ ∖ ↑ghostsetN ∖ ↑ghostcellN}=> ▷ ghostcell'_inv tid lc γc (*β*)κ α ty ∗ ty_shr ty β tid lc ∗ (qβ / 2 / 2).[β]))%I with "[Hown Hauthc Hst' Hν Hβ3]" as "> [Hinv' [#Hshr Hβ3]]".
        { rewrite {3}/ghostcell'_inv.
          (* iApply (step_fupd_mask_mono _ _ _). *)
          (* iDestruct (frac_bor_shorten _ (β ⊓ ν) with "[] Hats") as "Hats'".
          { iApply lft_intersect_incl_l. } *)
          (* change (λ q : Qp, own γ (◯ Some (Cinr q))) with (λ q : Qp, own γ (◯ Some (Cinr q))).
          frac_bor_lft_incl
          iMod (lft_incl_acc with "LFT HE"). *)
          (* iMod (bor_create _ ν with "LFT Hν1") as "[Hidx Hinh]". solve_ndisj.
          iDestruct (frac_bor_lft_incl with "LFT [>Hκ Hidx]") as "#Hκs".
          { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
          iDestruct (fupd_intro_mask' (⊤ ∖ ↑ghostsetN ∖ ↑ghostcellN) (↑lftN)) as "Hmask". solve_ndisj.
          iMod (lft_incl_acc with "Hκ Hβ3") as (q''2) "[Hq'' Hcloseq'']". solve_ndisj.
          iMod "Hmask".
          iMod (rebor (↑lftN) _ (κ ⊓ ν) (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]".
          (* iMod (rebor (↑lftN) _ κ (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]". *)
          { done. }
          { (* iApply lft_incl_refl. *) iApply lft_intersect_incl_l. }
          { done. }
          iMod "Hmask" as "_".
          (* iApply (fupd_mask_mono (↑lftN)). solve_ndisj. *)
          (* iMod (ty_share with "LFT Hvl Hq''") as "[#Hshrκ Hq'']". solve_ndisj. *)
          (* iMod (rebor (↑lftN) _ (κ ⊓ ν) (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]".
          solve_ndisj.  (*(*iApply lft_incl_refl.*)iApply lft_incl_glb. (* iApply lft_intersect_mono.*) *)
          { (* iApply lft_incl_trans. *)
          iApply lft_intersect_incl_l.
          (* iApply "Hκ".*) }
          { done. } *)
          (* iMod "Hmask" as "_". *)
          simpl.
          iMod ("Hcloseq''" with "Hq''") as "Hβ3".
          iDestruct (ty_shr_mono with "Hκ Hshrκ") as "$".
          iDestruct (ty_shr_mono with "[] Hshrκ") as "#Hshr".
          { iApply (lft_intersect_incl_l _ ν). }
    (* iMod (bor_fracture (λ q, (q' * q).[ν])%I with "LFT [Hν]") as "H". done.
    { by rewrite Qp_mult_1_r. } *)

          (* iDestruct (frac_bor_lft_incl with "LFT [> Hh]") as "#Hκν".
          { iApply bor_fracture; try done. solve_ndisj. by rewrite Qp_mult_1_r. } *)

          (* iMod (ty_share with "LFT Hvl H") as "[#Hshrκ Hq'']". solve_ndisj.
          (* iDestruct (lft_intersect_acc with "Hβ3 Hν") as (q'') "[Hq'' Hcloseq'']". *)
          iMod (ty_share with "LFT Hvl Hq''") as "[#Hshrκ Hq'']". solve_ndisj.
          iMod (lft_incl_acc with "Hκ Hβ3") as (q''2) "[Hq'' Hcloseq'']". solve_ndisj.
          iDestruct (lft_intersect_acc with "Hq'' Hν") as (q''3) "[Hq'' Hcloseq''2]".
          iMod (ty_share with "LFT Hvl Hq''") as "[#Hshrκ Hq'']". solve_ndisj.
          iDestruct ("Hcloseq''2" with "Hq''") as "[Hq'' Hν]".
          iMod ("Hcloseq''" with "Hq''") as "Hβ3".
          iDestruct (ty_shr_mono with "[] Hshrκ") as "$".
          { iApply lft_intersect_mono. iApply "Hκ". iApply lft_incl_refl. } *)
          iAssert (|={⊤∖ ↑ghostsetN ∖ ↑ghostcellN}=> [†ν] ={↑lftN}=∗ &{κ'(*β*)} (lc ↦∗: ty_own ty tid))%I with "[Hh]" as "> Hh".
          { iModIntro.
            iIntros "H†ν".
            iPoseProof (rebor (↑lftN) _ (κ ⊓ ν) (lc ↦∗: ty_own ty tid)%I with "LFT [] ") as "H". done.
            { iApply lft_intersect_incl_l. }
            iAssert ().
iMod (frac_bor_fake (λ q, (q' * q).[ν])%I with "LFT [Hν]") as "H". done.
            iAssert ([†κ(*β*)] ∨ [†ν])%I with "[$H†ν]" as "H†".
            rewrite lft_dead_or.
            iMod (bor_fake with "LFT H†"). done.
            iMod (rebor
            iMod ("Hh" with "H†") as "H".
            done.
            (*by iMod (rebor (↑lftN) _ (β) (lc ↦∗: ty_own ty tid)%I with "LFT [] [H]") as "[$ _]".*) }
          (* iMod (bor_acc_atomic with "LFT Hown") as "[[>Hown Hclosec]|[H Hclosec]]". solve_ndisj.
          iMod ("Hclosec" with "[]"). *)
          (* iMod (lft_incl_acc with "[] Hβ3") as (q'0) "[Hqκ Hqclose]". solve_ndisj.
          { iApply lft_incl_glb. iApply "Hκ". iApply "Hβκ'". }
          iMod (bor_acc with "LFT Hown Hqκ") as "[> Hown Hclosec]". solve_ndisj. *)
          iMod (bor_acc with "LFT Hown Hβ3") as "[> Hown Hclosec]". solve_ndisj.
          iDestruct (own_valid with "Hown") as "%".
          rename H3 into Hvalid'.
          iMod ("Hclosec" with "Hown") as "[Hown $]".
          (* iAssert (∃ κ'0, κ'0 ⊑ κ' ∗ &{κ'0} (own γ (◯ (ghostcell'_st_to_R (Some (Some q'0))))))%I as "$". *)
          (* iMod ("Hqclose" with "Hqκ") as "$". *)
          setoid_rewrite frac_valid' in Hvalid'.
          iExists (Some (Some ν)).
          iFrame "∗#".
          iExists γ.
          iFrame "∗#".
          destruct (Qcanon.Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ Hvalid') as [Hcanon|Hfoo]; last first.
          { setoid_rewrite <- Qp_eq in Hfoo.
            rewrite -Hfoo.
            rewrite -{7}(Qp_div_2 (q' / 2)).
            rewrite -frac_op' -Cinr_op Some_op auth_frag_op own_op.
            iMod (bor_sep with "LFT Hown") as "Hown"; first solve_ndisj.
            iExists ((q'/2) / 2)%Qp, ((q'/2) / 2)%Qp.
            iSplitL "Hown"; first by (iExists β; iDestruct "Hown" as "[$ _]").
            iDestruct "Hν" as "[$ _]".
            by rewrite Qp_div_2. }
          apply Qp_lt_sum in Hcanon.
          destruct Hcanon as [q'0 Hq'0].
          symmetry in Hq'0.
          iExists q'0, (q' / 2)%Qp.
          rewrite -{6}Hq'0.
          iDestruct "Hν" as "[$ _]".
          iSplitL "Hown"; first by (iExists β; iFrame).
          by rewrite (comm _ q'0). }
        iMod ("Hclosec" with "Hinv'") as "$".
        iFrame "Hβ3".
      iMod ("Hcloses" with "[Hauth Hown' Hdead]") as "$".
      { iIntros "!> !>".
        iFrame.
        iExists (q'/2)%Qp, (q'' + q' / 2)%Qp.
        iFrame.
        by rewrite Qp_plus_assoc (Qp_plus_comm _ q'') -Qp_plus_assoc Qp_div_2 Qp_plus_comm Hq. }
      iModIntro.
      iExists l, (Vector.cons #lc Vector.nil).
      iFrame "#∗".
      iSplitR; first done.
      simpl.
      iFrame "#".

        iSplitR; first done.
        iIntros "Hκ'".
        iMod ("Hdead" with "Hκ'").
        iFrame.

        iMod ("Hcloses" with "[Hdead]"); last first.
        rewrite /ty_own.



          iExists (Some (Some ν)).
          iFrame "∗#".
          iExists γ.
          iFrame "∗#".
          (* pose proof (Qp_prf (q' / 2)) as Hsum.
          pose proof (Qp_lt_sum 1%Qp (q' / 2)%Qp). in Hsum.
          (q'' + q'0)) in Hsum. *)

          (* rewrite -{1}(Qp_div_2 q') -Cinr_op. *)
          (* iDestruct "Hset" as "[Hset1 Hset2]". *)
          (* destruct (Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ H6). *)
          iDestruct (own_valid with "Hown") as "%".
          rename H3 into Hvalid'.
          setoid_rewrite frac_valid' in Hvalid'.
          destruct (Qcanon.Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ Hvalid') as [Hcanon|Hfoo]; last first.
          { setoid_rewrite <- Qp_eq in Hfoo.
            rewrite -Hfoo.
            rewrite -{6}(Qp_div_2 (q' / 2)).
            rewrite -frac_op' -Cinr_op Some_op.
            iExists ((q'/2) / 2)%Qp, ((q'/2) / 2)%Qp.
            iDestruct "Hown" as "[$ _]".
            iDestruct "Hν" as "[$ _]".
            by rewrite Qp_div_2. }
          apply Qp_lt_sum in Hcanon.
          destruct Hcanon as [q'0 Hq'0].
          symmetry in Hq'0.
          iExists q'0, (q' / 2)%Qp.
          rewrite -{6}Hq'0.
          iDestruct "Hν" as "[$ _]".
          iFrame.
          by rewrite (comm _ q'0). }
        iMod ("Hclosec" with "Hinv'") as "$".
        iFrame "Hβ3".
        iMod (bor_
        iMod ("Hcloses" with "[Hset2]"); last first.
        rewrite /ty_own.
        simpl.
        
        iModIntro.
        iApply fupd_mask_mono.
        iMod ("H).
        iApply (fupd_mono with "[Hinv']"); last first.
        iMod ("Hclosec
        
        iModIntro
          iExists l, (Vector.cons #lc Vector.nil).
          iFrame "∗".
          iSplitR; first done.
          simpl.


        

          done.
          subst.
          
            
          destruct (Qcanon.Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ Hvalid') as [Hcanon|Hfoo]; last first.
          { exfalso.
            assert (Hfoo' : ¬(2%Qc = (Qcanon.Q2Qc {| QArith_base.Qnum := 0; QArith_base.Qden := 1 |}))).
            { done. }
            pose proof (Qcanon.Qcmult_div_r q' 2 Hfoo') as Hcanon.
            simpl in Hcanon.
            simpl in *.
            rewrite -Hcanon in Hvalid.
            rewrite -{5}Hfoo in Hvalid.
            rewrite Hcanon in Hvalid.
            field_simplify in Hvalid.
            done.
            simpl in Hvalid.
            apply Hvalid.
            simpl.
            field_simplify.
            done.
            simpl in Hvalid.
            apply Hvalid.
            
            field_simplify in Hvalid.
            contradiction Hvalid.
            simpl.
            field_simplify.

            done.
            apply Qp_eq in Hfoo. rewrite /= in Hfoo.
            simpl in *.
e           ipply Qp_eq in Hvalid. simpl in Hvalid.
            rewrite Hfoo in Hcanon. Hcanon in Hfoo.

         apply Qp_eq. rewrite /=.
         rewrite -Hcanon.
         simpl.
         f_equal; last by field_simplify.
         apply Qp_eq in H7.
         by rewrite Qcanon.Qcmult_comm -(Qcplus_diag q'0). }



            pose proof (Qcanon.Qcmult_div_r).
            assert ((q'%Qp) = 2).
            field_simplify in H3.
            done.
          iExists (q'/2)%Qp, (q'/2)%Qp.
          iFrame "∗#".
          iSplitL "Hh".
          { iModIntro.
            iIntros "H†ν".
            iAssert ([†β] ∨ [†ν])%I with "[$H†ν]" as "H†".
            rewrite lft_dead_or.
            iMod ("Hh" with "H†") as "H".
            by iMod (rebor (↑lftN) _ (β) (lc ↦∗: ty_own ty tid)%I with "LFT [] [H]") as "[$ _]". }
          iSplitL "Hvl Hν1 Hβ3".
          { iDestruct (lft_intersect_acc with "Hβ3 Hν1") as (q'') "[Hq'' Hcloseq'']".
            iMod (ty_share with "LFT Hvl Hq''") as "[$ Hq'']". solve_ndisj.
            iDestruct ("Hcloseq''" with "Hq''") as "[? ?]".
          
          

          solve_ndisj.  (*(*iApply lft_incl_refl.*)iApply lft_incl_glb. (* iApply lft_intersect_mono.*) *)
          done.
          done.
          done.
          iApply lft_incl_trans.

            iMod 
          iM
          iDestruct (lft_dead_or β ν with "[H†ν]") as "H".
          iDestruct (lft_dead_or β _ with "[H†ν]") as "?".
          iApply (lft_dead_or _ β) in "H†ν".
          
          iDestruct "Hν" as "[Hν1 Hν2]".
          iMod (bor_create _ κ with "LFT Hν1") as "[Hidx Hinh]". solve_ndisj.
          iDestruct (frac_bor_lft_incl with "LFT [>Hκ Hidx]") as "#Hκs".
          { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. }
          iMod (lft_intersect_acc with "[] [Hν2]"). solve_ndisj.
          iMod (lft_intersect_acc with "[] [Hν2]"). solve_ndisj.
          iApply lft_incl_refl.
          iApply lft_incl_trans. iApply lft_incl_mono. iApply lft_incl_refl.


          iDestruct (ty_share with "LFT Hvl [Hν]") as "Hshr". solve_ndisj.
          { iMod (lft_incl_acc with "[] Hν").

            iApply (lft

          iSplitL "Hν".
          admit.
          iSplitL "Hvl".
          { iDestruct (ty_share with "LFT Hvl []") as "Hshr". solve_ndisj.
            iMod (lft_incl_acc with "LFT HE Hκ").
          rewrite /ghostset'_idx.
          iFrame "#".
          iSplit.
          
i
          { 


        { apply (auth_update_alloc _ (ghostcell'_st_to_R (Some (ν, 1%Qp)))).

          iMod (own_alloc (● Some (Cinr (to_agree κ, (1/2)%Qp)))) as (γ) "Hst".

          iMod (own_
        iAssert ((▷ |={⊤,⊤ ∖ ↑ghostcellN}=> (&{κ} (lc ↦∗: ty_own ty tid))) ∗ (qβ / 2).[β])%I
           with "[Hclosec]" as "[Hghost $]".
        { iFrame.
        iMod ("Hclosec" 
        iMod (rebor _ _ β (lc ↦∗: ty_own ty tid)%I with "LFT Hκ [Hst']") as "[Hvl Hh]".
        solve_ndisj.

        iAssert (▷ ).
        iMod (fupd_intro_mask' _ (⊤ ∖ ↑ghostcellN)) as "Hclose". solve_ndisj.
        iMod "Hclose".
        
        
        iMod "Hclose".
        iMod (rebor _ _ β (lc ↦∗: ty_own ty tid)%I with "LFT Hκ [Hst']") as "[Hvl Hh]".
        solve_ndisj.


      iIntros "!> !>".
      iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose". solve_ndisj.
      iMod "Hset" as "[Hauth Hset]".
      iMod "Hclose" as "_".
      iDestruct "Hset" as (q' q'') "[% [Hown Hdead]]".
      rename H3 into Hq.
      simpl.
      rewrite -(Qp_div_2 q') -Cinr_op.
      iDestruct "Hown" as "[Hown Hown']".
      iMod ("Hcloses" with "[Hauth Hown' Hdead]").
      { iIntros "!> !>".
        iFrame.
        iExists (q'/2)%Qp, (q'' + q' / 2)%Qp.
        rewrite Qp_plus_assoc (Qp_plus_comm _ q'') -Qp_plus_assoc Qp_div_2 Qp_plus_comm Hq.
        iFrame.
        iSplitR; first done.
        iIntros "Hκ'".
        iMod ("Hdead" with "Hκ'").
        iFrame.
        iFrame.
      (* iDestruct "Hats" as (γ) "(> #Hsing & #Hinvs)". *)
          (* iMod (inv_open with "Hinvs") as "[H Hclose]"; first solve_ndisj.
          { iDestruct "H" as (st) "[Hown Hag]".
            destruct st as (p, q0), p as (v0, P).
            destruct (decide (q0 = 1)).
            iDestruct "Hown" as "> Hown".

      iMod ("Hcloses" with "[]"); first by (rewrite /ghostset'_own; eauto). *)
      iMod (frac_bor_acc with "LFT Hats Hβ2") as (q') "[Hset Hcloses]". solve_ndisj.
      iMod (at_bor_acc_tok with "LFT Hats' Hβ1") as "[Hset' Hcloses']"; try solve_ndisj.
      iDestruct "Hset'" as (qs) "> Hown'".
      destruct (decide (q' = qs)).
      subst.

      
      iDestruct "Hset" as (st) "[> Hauth Hset']".
      iMod (lft_create with "LFT") as (ν) "[Hν #Hνend]". solve_ndisj. *)
      iDestruct "Hatc" as (κ γc) "[#Hκ #Hatc]".

      iDestruct (at_bor_shorten with "Hκ Hatc") as "Hatc'".
      (* iApply (fupd_intro_mask' ∅). *)
    (* iApply step_fupd_mask_weaken.
      iApply step_fupd_mask_weaken. *)
      (* iApply (step_fupd_mask_mono (↑lftN) _ _ (↑lftN∖↑ghostcellN)). [set_solver..|]. *)
      (* iPoseProof (fupd_intro_mask ⊤ (⊤∖↑ghostcellN)) as "Hx". done. *)
      iMod (at_bor_acc_tok with "LFT Hatc' Hβ1") as "[Hcell Hclosec]"; try solve_ndisj.
      (* iMod "Hx". *)
      rewrite {3}/ghostcell'_inv.
      simpl.
      (* iApply (fupd_mask_mono (↑ghostcellN)).
      done.
      iApply fupd_mask_weaken. *)

      (* admit. *)
      (* iApply util.delay_sharing_nested; try done. *)
      iDestruct "Hcell" as (st') "[> Hownc Hst']".
      simpl in *.
      destruct st' as [rw|]; last first.
      { simpl.
        iMod (lft_create with "LFT") as (ν) "[Hν #Hνend]". solve_ndisj.
        iDestruct (own_valid_l with "Hset") as "[> % Hset]".
        rename H3 into Hvalid.
        setoid_rewrite frac_valid' in Hvalid.
        rewrite -{2}(Qp_div_2 q') -Cinr_op.
        iDestruct "Hset" as "[Hset1 Hset2]".
        iMod (own_update with "Hownc") as "[Hauthc Hownc]".
        { apply (auth_update_alloc _ (Some (Cinr (to_agree ν)))).
            by apply alloc_option_local_update. }
        (* iMod (fupd_intro_mask' _ ∅). solve_ndisj. *)
        iIntros "!> !>".
        iAssert ((|={⊤ ∖ ↑ghostcellN}=> ▷ ghostcell'_inv tid lc γc (*β*)κ α ty ∗ ty_shr ty (β ⊓ ν) tid lc ∗ (qβ / 2 / 2).[β]))%I with "[Hset1 Hauthc Hst' Hν Hβ3]" as "> [Hinv' [#Hshr Hβ3]]".
        { rewrite {3}/ghostcell'_inv.
          (* iApply (step_fupd_mask_mono _ _ _). *)
          (* iDestruct (frac_bor_shorten _ (β ⊓ ν) with "[] Hats") as "Hats'".
          { iApply lft_intersect_incl_l. } *)
          (* change (λ q : Qp, own γ (◯ Some (Cinr q))) with (λ q : Qp, own γ (◯ Some (Cinr q))).
          frac_bor_lft_incl
          iMod (lft_incl_acc with "LFT HE"). *)
          (* iMod (bor_create _ ν with "LFT Hν1") as "[Hidx Hinh]". solve_ndisj.
          iDestruct (frac_bor_lft_incl with "LFT [>Hκ Hidx]") as "#Hκs".
          { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
          iDestruct (fupd_intro_mask' (⊤ ∖ ↑ghostcellN) (↑lftN)) as "Hmask". solve_ndisj.
          iMod "Hmask".
          (* iApply (fupd_mask_mono (↑lftN)). solve_ndisj. *)
          iMod (rebor (↑lftN) _ (κ ⊓ ν) (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]".
          solve_ndisj.  (*(*iApply lft_incl_refl.*)iApply lft_incl_glb. (* iApply lft_intersect_mono.*) *)
          { (* iApply lft_incl_trans. *)
          iApply lft_intersect_incl_l.
          (* iApply "Hκ".*) }
          { done. }
          iMod "Hmask" as "_".
          simpl.
          (* iDestruct (lft_intersect_acc with "Hβ3 Hν") as (q'') "[Hq'' Hcloseq'']". *)
          iMod (lft_incl_acc with "Hκ Hβ3") as (q'') "[Hq'' Hcloseq'']". solve_ndisj.
          iDestruct (lft_intersect_acc with "Hq'' Hν") as (q''2) "[Hq'' Hcloseq''2]".
          iMod (ty_share with "LFT Hvl Hq''") as "[#Hshr Hq'']". solve_ndisj.
          iDestruct ("Hcloseq''2" with "Hq''") as "[Hq'' Hν]".
          iMod ("Hcloseq''" with "Hq''") as "$".
          iDestruct (ty_shr_mono with "[] Hshr") as "$".
          { iApply lft_intersect_mono. iApply "Hκ". iApply lft_incl_refl. }
          iAssert (|={⊤ ∖ ↑ghostcellN}=> [†ν] ={↑lftN}=∗ &{κ(*β*)} (lc ↦∗: ty_own ty tid))%I with "[Hh]" as "> Hh".
          { iModIntro.
            iIntros "H†ν".
            iAssert ([†κ(*β*)] ∨ [†ν])%I with "[$H†ν]" as "H†".
            rewrite lft_dead_or.
            iMod ("Hh" with "H†") as "H".
            done.
            (*by iMod (rebor (↑lftN) _ (β) (lc ↦∗: ty_own ty tid)%I with "LFT [] [H]") as "[$ _]".*) }
          iExists (Some (Some ν)).
          iFrame "∗#".
          iExists γ.
          iFrame "∗#".
          (* pose proof (Qp_prf (q' / 2)) as Hsum.
          pose proof (Qp_lt_sum 1%Qp (q' / 2)%Qp). in Hsum.
          (q'' + q'0)) in Hsum. *)

          (* rewrite -{1}(Qp_div_2 q') -Cinr_op. *)
          (* iDestruct "Hset" as "[Hset1 Hset2]". *)
          (* destruct (Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ H6). *)
          iDestruct (own_valid with "Hset1") as "%".
          rename H3 into Hvalid'.
          setoid_rewrite frac_valid' in Hvalid'.
          destruct (Qcanon.Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ Hvalid') as [Hcanon|Hfoo]; last first.
          { setoid_rewrite <- Qp_eq in Hfoo.
            rewrite -Hfoo.
            rewrite -{2}(Qp_div_2 (q' / 2)).
            rewrite -frac_op' -Cinr_op Some_op.
            iExists ((q'/2) / 2)%Qp, ((q'/2) / 2)%Qp.
            iDestruct "Hset1" as "[$ _]".
            iDestruct "Hν" as "[$ _]".
            by rewrite Qp_div_2. }
          apply Qp_lt_sum in Hcanon.
          destruct Hcanon as [q'0 Hq'0].
          symmetry in Hq'0.
          iExists q'0, (q' / 2)%Qp.
          rewrite -{2}Hq'0.
          iDestruct "Hν" as "[$ _]".
          iFrame.
          by rewrite (comm _ q'0). }
        iMod ("Hclosec" with "Hinv'") as "$".
        iFrame "Hβ3".
        iMod ("Hcloses" with "[Hset2]"); last first.
        rewrite /ty_own.
        simpl.
        
        iModIntro.
        iApply fupd_mask_mono.
        iMod ("H).
        iApply (fupd_mono with "[Hinv']"); last first.
        iMod ("Hclosec
        
        iModIntro
          iExists l, (Vector.cons #lc Vector.nil).
          iFrame "∗".
          iSplitR; first done.
          simpl.


        

          done.
          subst.
          
            
          destruct (Qcanon.Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ Hvalid') as [Hcanon|Hfoo]; last first.
          { exfalso.
            assert (Hfoo' : ¬(2%Qc = (Qcanon.Q2Qc {| QArith_base.Qnum := 0; QArith_base.Qden := 1 |}))).
            { done. }
            pose proof (Qcanon.Qcmult_div_r q' 2 Hfoo') as Hcanon.
            simpl in Hcanon.
            simpl in *.
            rewrite -Hcanon in Hvalid.
            rewrite -{5}Hfoo in Hvalid.
            rewrite Hcanon in Hvalid.
            field_simplify in Hvalid.
            done.
            simpl in Hvalid.
            apply Hvalid.
            simpl.
            field_simplify.
            done.
            simpl in Hvalid.
            apply Hvalid.
            
            field_simplify in Hvalid.
            contradiction Hvalid.
            simpl.
            field_simplify.

            done.
            apply Qp_eq in Hfoo. rewrite /= in Hfoo.
            simpl in *.
e           ipply Qp_eq in Hvalid. simpl in Hvalid.
            rewrite Hfoo in Hcanon. Hcanon in Hfoo.

         apply Qp_eq. rewrite /=.
         rewrite -Hcanon.
         simpl.
         f_equal; last by field_simplify.
         apply Qp_eq in H7.
         by rewrite Qcanon.Qcmult_comm -(Qcplus_diag q'0). }



            pose proof (Qcanon.Qcmult_div_r).
            assert ((q'%Qp) = 2).
            field_simplify in H3.
            done.
          iExists (q'/2)%Qp, (q'/2)%Qp.
          iFrame "∗#".
          iSplitL "Hh".
          { iModIntro.
            iIntros "H†ν".
            iAssert ([†β] ∨ [†ν])%I with "[$H†ν]" as "H†".
            rewrite lft_dead_or.
            iMod ("Hh" with "H†") as "H".
            by iMod (rebor (↑lftN) _ (β) (lc ↦∗: ty_own ty tid)%I with "LFT [] [H]") as "[$ _]". }
          iSplitL "Hvl Hν1 Hβ3".
          { iDestruct (lft_intersect_acc with "Hβ3 Hν1") as (q'') "[Hq'' Hcloseq'']".
            iMod (ty_share with "LFT Hvl Hq''") as "[$ Hq'']". solve_ndisj.
            iDestruct ("Hcloseq''" with "Hq''") as "[? ?]".
          
          

          solve_ndisj.  (*(*iApply lft_incl_refl.*)iApply lft_incl_glb. (* iApply lft_intersect_mono.*) *)
          done.
          done.
          done.
          iApply lft_incl_trans.

            iMod 
          iM
          iDestruct (lft_dead_or β ν with "[H†ν]") as "H".
          iDestruct (lft_dead_or β _ with "[H†ν]") as "?".
          iApply (lft_dead_or _ β) in "H†ν".
          
          iDestruct "Hν" as "[Hν1 Hν2]".
          iMod (bor_create _ κ with "LFT Hν1") as "[Hidx Hinh]". solve_ndisj.
          iDestruct (frac_bor_lft_incl with "LFT [>Hκ Hidx]") as "#Hκs".
          { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. }
          iMod (lft_intersect_acc with "[] [Hν2]"). solve_ndisj.
          iMod (lft_intersect_acc with "[] [Hν2]"). solve_ndisj.
          iApply lft_incl_refl.
          iApply lft_incl_trans. iApply lft_incl_mono. iApply lft_incl_refl.


          iDestruct (ty_share with "LFT Hvl [Hν]") as "Hshr". solve_ndisj.
          { iMod (lft_incl_acc with "[] Hν").

            iApply (lft

          iSplitL "Hν".
          admit.
          iSplitL "Hvl".
          { iDestruct (ty_share with "LFT Hvl []") as "Hshr". solve_ndisj.
            iMod (lft_incl_acc with "LFT HE Hκ").
          rewrite /ghostset'_idx.
          iFrame "#".
          iSplit.
          
i
          { 


        { apply (auth_update_alloc _ (ghostcell'_st_to_R (Some (ν, 1%Qp)))).

          iMod (own_alloc (● Some (Cinr (to_agree κ, (1/2)%Qp)))) as (γ) "Hst".

          iMod (own_
        iAssert ((▷ |={⊤,⊤ ∖ ↑ghostcellN}=> (&{κ} (lc ↦∗: ty_own ty tid))) ∗ (qβ / 2).[β])%I
           with "[Hclosec]" as "[Hghost $]".
        { iFrame.
        iMod ("Hclosec" 
        iMod (rebor _ _ β (lc ↦∗: ty_own ty tid)%I with "LFT Hκ [Hst']") as "[Hvl Hh]".
        solve_ndisj.

        iAssert (▷ ).
        iMod (fupd_intro_mask' _ (⊤ ∖ ↑ghostcellN)) as "Hclose". solve_ndisj.
        iMod "Hclose".
        
        
        iMod "Hclose".
        iMod (rebor _ _ β (lc ↦∗: ty_own ty tid)%I with "LFT Hκ [Hst']") as "[Hvl Hh]".
        solve_ndisj.

        iMod (rebor w

      destruct st as [[ν' q']|]; last first.
      { 
        destruct st'.
        - iDestruct "Hst'" as (γ') "(#> Hsing' & Hst')".
          iDestruct "Hst'" as (ν' q) "(> Hst' & Hdead & Hb)".
          iCombine ("Hsing Hsing'") as "Hs".
          rewrite pair_op left_id_L op_singleton.
          iPoseProof (own_valid _ (_ : gsingleton) with "Hs") as "%".
          destruct H0 as [? _].
          apply singleton_valid, agree_op_invL' in H3.
          subst γ'.
          iClear (H0) "Hsing' Hs".
          iCombine ("Hauth Hst'") as "Hown".
          rewrite -auth_both_op.
          rewrite (own_valid γ) auth_validI.
          simpl.
          iDestruct "Hown" as "[Hown _]".
          iDestruct "Hown" as (b') "%".
          inversion H0; subst.
          destruct b'; done.
        - simpl in *.
          (*iMod (lft_create with "LFT") as (ν) "[Hν #Hνend]". solve_ndisj.*)
          iMod (own_update with "Hauth") as "[Hauth Hown]".
          { apply (auth_update_alloc _ (ghostcell'_st_to_R (Some (ν, 1%Qp)))).
          by apply alloc_option_local_update. }
          simpl in *.
          iMod (own_update with "Hownc") as "[Hauthc Hownc]".
          { apply (auth_update_alloc _ ((Some (to_agree true)))).
            by apply alloc_option_local_update. }
          iAssert (|={⊤ ∖ ↑ghostcellN ∖ ↑ghostcellN,⊤ ∖ ↑ghostcellN ∖ ↑ghostcellN}=> ▷ ((|={⊤ ∖ ↑ghostcellN ∖ ↑ghostcellN}=> &{β ⊓ ν} (lc ↦∗: ty_own ty tid)%I) ∗ ([†(β ⊓ ν)] ={↑lftN}=∗ &{κ} (lc ↦∗: ty_own ty tid)%I)))%I with "[Hst']" as "Hvl".
          { 
            rewrite [(&{κ}_)%I]bor_unfold_idx.
            iDestruct "Hst'" as (i) "[#Hbor Hidx]".
            iApply (fupd_mask_mono (↑lftN)). solve_ndisj.
            iMod (bor_create _ (β ⊓ ν) with "LFT Hidx") as "[Hidx Hinh]". solve_ndisj.
  (* iMod (bor_exists with "LFT Hbor") as (i) "Hbor"; [done|].
  iMod (bor_sep with "LFT Hbor") as "[Hidx Hbor]"; [done|].
  iMod (bor_persistent_notok with "LFT Hidx") as "#[Hidx|H†]"; [done| |].
  - iIntros "!>". iNext. by iApply (idx_bor_unnest with "LFT Hidx Hbor").
  - iApply (bor_fake with "LFT"); [done|]. rewrite -lft_dead_or. auto. *)

            (* iMod (idx_bor_unnest with "LFT [Hbor] Hidx") as "Hbor'"; first done. *)
            iAssert (▷ |={⊤ ∖ ↑ghostcellN ∖ ↑ghostcellN,⊤ ∖ ↑ghostcellN ∖ ↑ghostcellN}=> &{β ⊓ ν} (lc ↦∗: ty_own ty tid))%I with "[Hbor Hidx]" as "Hbor'".
            { iModIntro.
              iMod (idx_bor_unnest with "LFT Hbor Hidx") as "Hbor'". solve_ndisj.
              iDestruct (bor_shorten with "[] Hbor'") as "$".
              { iApply lft_incl_glb. iApply lft_incl_trans.
                iApply lft_intersect_incl_l. done. iApply lft_incl_refl. }
              done. }
            (* rewrite -fupd_plain_forall.
$            iApply fupd_plain_mask.
iApply fupd_plainly_mask.
rewrite plain
done. } *)
            iIntros "!> !>".
            iSplitL "Hbor'".
            iMod "Hbor'".
              by iFrame.
              iIntros "H†". 
              iMod ("Hinh" with "H†") as ">Hidx". auto with iFrame. }
          iMod "Hvl" as "[Hvl Hh]".
          (* iApply (fupd_mask_mono (⊤ ∖ ↑ghostcellN ∖ ↑ghostcellN)). done. *)
          (* iIntros "!>". *)
          iMod ("Hclosec" with "[Hauthc Hown Hh]") as "Hq".
          { iExists (Some true). iFrame "Hauthc".
            iExists γ.
            iFrame "#".
            iExists ν, 1%Qp.
            iFrame.
            iSplit.
            iFrame.
            iIntros "!> H†".
            iMod (lft_incl_dead with "[] H†") as "H†". done.
            { iApply lft_incl_trans.
              iApply lft_intersect_incl_r. iApply lft_incl_refl. }
            iMod ("Hh" with "H†").
            done.
            done. }
          iMod ("Hcloses" with "[Hauth]") as "Hq'".
          { iExists (Some (ν, 1%Qp)).
            by iFrame. }
          iDestruct (lft_intersect_acc with "Hq Hν") as (q') "[Htok Hclose]".
          iModIntro.
          iModIntro.
          iApply (fupd_mask_mono (⊤ ∖ ↑ghostcellN ∖ ↑ghostcellN)); first done.
          iMod "Hvl".
          iMod (ty_share with "LFT Hvl Htok") as "[#Hshr Htok]". solve_ndisj.
          iDestruct ("Hclose" with "Htok") as "[$ Hν]".
          (* iApply (fupd_mask_mono (⊤ ∖ ↑ghostcellN ∖ ↑ghostcellN)); first done. *)
          iFrame.
          iExists l, (Vector.cons #lc Vector.nil).
          iFrame "∗".
          iSplitR; first done.
          simpl.
          iMod (lft_eternalize with "Hν") as "#Hν".
          iAssert (β ⊑ ν)%I as "#Hlft".
          { iApply lft_incl_trans. iApply lft_incl_static. done. }(*iApply lft_incl_intro.
            iSplitL.
            - iIntros "!>" (q) "HqB".
              iMod (rebor with "LFT Hq")
              iApply rebor.
              iExists 1.
              
            iIntros "H1".
          iPoseProof (lft_incl_intro ν with "[Hν]") as "hlft".*)
          iApply (ty_shr_mono with "[]").
          iApply lft_incl_glb.
          iApply lft_incl_refl.
          iApply "Hlft".
          done. }
      { destruct (decide (q' = 1%Qp)).
        { subst.
          admit. }
        { destruct st'; last first.
          { 
        { simpl in *.

          iMod (own_update with "Hownc") as "[Hauthc Hownc]".
          { apply (auth_update_alloc _ ((Some (to_agree true)))).
            by apply alloc_option_local_update. }
          subst.
          { iMod (own_update with "Hauth") as "[Hauth Hown]".
            { apply (auth_update_alloc _ (ghostcell'_st_to_R (Some (ν, 1%Qp))) (Some (ν, 1%Qp))).
              apply (option_local_update (.
              apply exclusive_local_update.
              apply exclusive0_l.
              by apply cmra_update_exclusive.
              by apply 
              by apply alloc_option_local_update. }
          simpl in *.

          iAssert (|={⊤ ∖ ↑ghostcellN ∖ ↑ghostcellN,⊤ ∖ ↑ghostcellN ∖ ↑ghostcellN}=> ▷ ((|={⊤ ∖ ↑ghostcellN ∖ ↑ghostcellN}=> &{β ⊓ ν'} (lc ↦∗: ty_own ty tid)%I) ∗ ([†(β ⊓ ν')] ={↑lftN}=∗ &{κ} (lc ↦∗: ty_own ty tid)%I)))%I with "[Hst']" as "Hvl".
          { 
            rewrite [(&{κ}_)%I]bor_unfold_idx.
            iDestruct "Hst'" as (i) "[#Hbor Hidx]".
            iApply (fupd_mask_mono (↑lftN)). solve_ndisj.
            iMod (bor_create _ (β ⊓ ν') with "LFT Hidx") as "[Hidx Hinh]". solve_ndisj.
  (* iMod (bor_exists with "LFT Hbor") as (i) "Hbor"; [done|].
  iMod (bor_sep with "LFT Hbor") as "[Hidx Hbor]"; [done|].
  iMod (bor_persistent_notok with "LFT Hidx") as "#[Hidx|H†]"; [done| |].
  - iIntros "!>". iNext. by iApply (idx_bor_unnest with "LFT Hidx Hbor").
  - iApply (bor_fake with "LFT"); [done|]. rewrite -lft_dead_or. auto. *)

            (* iMod (idx_bor_unnest with "LFT [Hbor] Hidx") as "Hbor'"; first done. *)
            iAssert (▷ |={⊤ ∖ ↑ghostcellN ∖ ↑ghostcellN,⊤ ∖ ↑ghostcellN ∖ ↑ghostcellN}=> &{β ⊓ ν'} (lc ↦∗: ty_own ty tid))%I with "[Hbor Hidx]" as "Hbor'".
            { iModIntro.
              iMod (idx_bor_unnest with "LFT Hbor Hidx") as "Hbor'". solve_ndisj.
              iDestruct (bor_shorten with "[] Hbor'") as "$".
              { iApply lft_incl_glb. iApply lft_incl_trans.
                iApply lft_intersect_incl_l. done. iApply lft_incl_refl. }
              done. }
            (* rewrite -fupd_plain_forall.
$            iApply fupd_plain_mask.
iApply fupd_plainly_mask.
rewrite plain
done. } *)
            iIntros "!> !>".
            iSplitL "Hbor'".
            iMod "Hbor'".
              by iFrame.
              iIntros "H†". 
              iMod ("Hinh" with "H†") as ">Hidx". auto with iFrame. }
          iMod "Hvl" as "[Hvl Hh]".
          (* iApply (fupd_mask_mono (⊤ ∖ ↑ghostcellN ∖ ↑ghostcellN)). done. *)
          (* iIntros "!>". *)
          iMod ("Hclosec" with "[Hauthc Hownc Hh]") as "Hq".
          { iExists (Some true). iFrame "Hauthc".
            iExists γ.
            iFrame "#".
            iExists ν', 1%Qp.
            iFrame.
            iSplit.
            iFrame.
            iIntros "!> H†".
            iMod (lft_incl_dead with "[] H†") as "H†". done.
            { iApply lft_incl_trans.
              iApply lft_intersect_incl_r. iApply lft_incl_refl. }
            iMod ("Hh" with "H†").
            done.
            done. }
          iMod ("Hcloses" with "[Hauth]") as "Hq'".
          { iExists (Some (ν, 1%Qp)).
            by iFrame. }
          iDestruct (lft_intersect_acc with "Hq Hν") as (q') "[Htok Hclose]".
          iModIntro.
          iModIntro.
          iApply (fupd_mask_mono (⊤ ∖ ↑ghostcellN ∖ ↑ghostcellN)); first done.
          iMod "Hvl".
          iMod (ty_share with "LFT Hvl Htok") as "[#Hshr Htok]". solve_ndisj.
          iDestruct ("Hclose" with "Htok") as "[$ Hν]".
          (* iApply (fupd_mask_mono (⊤ ∖ ↑ghostcellN ∖ ↑ghostcellN)); first done. *)
          iFrame.
          iExists l, (Vector.cons #lc Vector.nil).
          iFrame "∗".
          iSplitR; first done.
          simpl.
          iMod (lft_eternalize with "Hν") as "#Hν".
          iAssert (β ⊑ ν)%I as "#Hlft".
          { iApply lft_incl_trans. iApply lft_incl_static. done. }(*iApply lft_incl_intro.
            iSplitL.
            - iIntros "!>" (q) "HqB".
              iMod (rebor with "LFT Hq")
              iApply rebor.
              iExists 1.
              
            iIntros "H1".
          iPoseProof (lft_incl_intro ν with "[Hν]") as "hlft".*)
          iApply (ty_shr_mono with "[]").
          iApply lft_incl_glb.
          iApply lft_incl_refl.
          iApply "Hlft".
          done. }

          (*iMod (lft_create with "LFT") as (ν) "[Hν #Hνend]". solve_ndisj.*)
        - iDestruct "Hst'" as (γ') "(#> Hsing' & Hst')".
          iDestruct "Hst'" as (ν'' q) "(> Hst' & Hdead & Hb)".
          iCombine ("Hsing Hsing'") as "Hs".
          rewrite pair_op left_id_L op_singleton.
          iPoseProof (own_valid _ (_ : gsingleton) with "Hs") as "%".
          destruct H0 as [? _].
          apply singleton_valid, agree_op_invL' in H3.
          subst γ'.
          iClear "Hsing' Hs".
          iCombine ("Hauth Hst'") as "Hown".
          iPoseProof (own_valid _ (_ : authR ghostcell'_stR) with "Hown") as "%".
          apply auth_valid_discrete_2 in H3.
          destruct H3 as [? H3'].
          apply Some_pair_included_total_1 in H3.
          simpl in H3.
          setoid_rewrite to_agree_included in H3.
          destruct H3 as [? ?].
          inversion H3; subst.
          clear H0 H3.
          iDestruct "Hown" as 
          iMod (auth_valid_discrete with "Hown").
          rewrite (own_valid γ) auth_validI.
          simpl.
          iDestruct "Hown" as "[Hown _]".
          setoid_rewrite bi.option_equivI.
          iDestruct "Hown" as (b') "#Hown".
          assert ((to_agree ν'', q) ≡ ).
          destruct b'; last first.
          { simpl in *.
          rewrite -(assoc op (option_unit) (Some (to_agree ν'', q)) _).
          iDestruct "Hown" as "%".
          a
          destruct b'; last first.
          simpl.
          done.
          simpl in "Hown".
          rewrite (left_id ε op _).
          simpl.
          
          iDestruct "Hown" as (b') "#Hown".
          rewrite left_id.
          iDestruct "Hown" as "%".
          assert (Some (to_agree ν', q') ≡ Some (to_agree ν'', q) ⋅ b') by done.
          apply equiv_Some_inv_l' in H3.
          destruct H3 as [[ν'0 q'0] [? ?]].
          inversion H4. simpl in H5, H6; subst.
          
          rewrite to_agree_uninj in H5.
          rewrite to_agree_
            apply agree_op_invL' in H3.
            Some_equiv_inj in H3.
          
          assert (ν' = ).
          simpl in H3.
          rewrite pair_op in H3.
          inversion H3.
          iDestruct "Hown" as "%".
          destruct b'.
          + 
          inversion H0; subst.
          destruct γ.
          rewrite equiv_iff in H5.
          rewrite pair_op' in H1.
          rewrite pair_op' in H0.
          inversion H0; subst.
          inversion H4; subst.
          destruct b'; done.

          
          iFrame.
          iExists 
          iMod "Hvl".
            iApply lft_intersect_mono.
            iMod (lft_incl_acc with "[] [H†]").
            solve_ndisj.
            iApply lft_incl_glb. iApply lft_incl_trans.
            iApply lft_intersect_incl_l. done. iApply lft_incl_refl.
            
            iApply lft_incl_acc.
            iApply solve_ndisj.
            iMod ("Hh" with "[H†]").
            { iApply lft_incl_acc.

            iApply lft_incL_trans.
            iSplit.
            iApply 

            iExists 
            iExists (Some 
          iMod ("Hcloses" with "[Hauth]") as "Hq".
          { iExists ((Some (ν, 1%Qp))); by iFrame. }
          iMod (own_update with "Hownc") as "[Hauthc Hownc]".
          { apply (auth_update_alloc _ ((Some (to_agree false)))).
            by apply alloc_option_local_update. }
          iAssert (|={↑lftN}▷=> (&{β ⊓ ν} (lc ↦∗: ty_own ty tid)%I ∗ ([†(β ⊓ ν)] ={↑lftN}=∗ &{κ} (lc ↦∗: ty_own ty tid)%I)))%I with "[Hst']" as "Hvl".
          { 
            iModIntro.
            iModIntro.
            iMod (rebor _ _ (β ⊓ ν) (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]".
            solve_ndisj.
            { iApply lft_incl_trans. iApply lft_intersect_incl_l. iApply "Hκ". }
            { done.
            (* iApply (bor_iff with "[Hst']").
              { iModIntro.
                iModIntro.
              
              done. }
            by iFrame. }
            iApply lft_intersect_incl_l.*) }
            by iFrame.
          }
          (*{ admit. } (*iDestruct "Hst'" as "> Hst'".*)*)
          rewrite -step_fupd_frame_l.
          iDestruct (lft_intersect_acc with "Hq Hν") as (q') "[Htok Hclose]".
          iMod (ty_share with "LFT [Hvl] Htok") as "[#Hshr Htok]". solve_ndisj.
          iDestruct ("Hclose" with "Htok") as "[$ Hν]".
          iMod ("Hclosec" with "[Hauthc Hown Hh]") as "$".
          { iExists (Some false). iFrame.
            iExists γ.
            iFrame "#".
            iExists ν, 1%Qp.
            iFrame "Hown".
            done.
            done.
          { iExists (Some true). simpl. iFrame.

            iFrame.
            iIntros "!>".
            iSplitL "Hauth". iApply "Hauth".
            iFrame "∗".
            eauto.
            iFrame.

          iMod ("Hclosec" with "[]"). 
          { rewrite /ghostcell'_inv.
          iExists (Some (1/2%Qp, static)). simpl. 
          iExists (Some (.
          simpl.

          admit. }
      destruct st'; last first.
      { 

        simpl.
        iDestruct "Hown" as "[Hown _]".
        iDestruct "Hown" as (b') "> %".
        inversion H0; subst.
        destruct b'; done. }

      destruct st'; last first.
      - simpl.
        iMod (lft_create _ _ with "LFT") as (ν) "[Hν Hνend]".
        iMod (own_update with "Hauth").
        { apply (auth_update_alloc _ (ghostcell'_st_to_R (Some (ν, 1%Qp)))).
          by apply alloc_option_local_update. }
        iMod (own_alloc (● Some (Cinr (to_agree ν, (1/2)%Qp, n)))) as (γ) "Hst".
        iMod (lft_alloc_name γ with "LFT") as (α) "[#Hsing [Htok #Hα]]"; first done.

        iMod (lft_).
        iMod ("Hclosec" with "[]"). 
        { rewrite /ghostcell'_inv.
          iExists (Some (1/2%Qp, static)). simpl. 
          iExists (Some (.
          simpl.
      - iDestruct "Hst'" as (γ') "(#> Hsing' & Hst')".
        iDestruct "Hst'" as (ν q) "(Hst' & Hdead & Hb)".
        iCombine ("Hsing Hsing'") as "Hs".
        rewrite pair_op left_id_L op_singleton.
        iPoseProof (own_valid _ (_ : gsingleton) with "Hs") as "%".
        destruct H0 as [? _].
        apply singleton_valid, agree_op_invL' in H3.
        subst γ'.
        iClear (H0) "Hsing' Hs".
        iCombine ("Hauth Hst'") as "Hown".
        destruct st as [[ν' q']|]; last first.
        { rewrite -auth_both_op.
          rewrite (own_valid γ) auth_validI.
          simpl.
          iDestruct "Hown" as "[Hown _]".
          iDestruct "Hown" as (b') "> %".
          inversion H0; subst.
          destruct b'; done. }
        destruct (decide (q' = 1%Qp)); last first.
        { 
        rewrite pair_op left_id_L op_singleton.

        destruct st as [st|]; last first.
      { destruct st'.
        iDestruct "Hst'" as (γ') "(#> Hsing' & Hst')".
        iDestruct "Hst'" as (ν q) "(Hst' & ? & ?)".
        iCombine ("Hsing Hsing'") as "Hsing''".
        iCombine ("Hauth Hst'") as "Hown".
        simpl.
        rewrite -own_op.
        rewrite -auth_both_op.

      iMod (lft_create with "LFT") as (ν) "[[Htok1 Htok2] #Hhν]". solve_ndisj.
      iMod ("Hclosec" with "[Hownc Htok1 Htok2]") as "$".
      { iExists (Some true).
        simpl.
        iSplit.
        admit.
        iExists γ.
        iFrame "#".
        iExists ν, (1 / 2)%Qp, (1 / 2)%Qp.
        iFrame "∗".
        iSplitL "Hownc".
        { admit. }
        iSplit; last by rewrite Qp_div_2.
        iIntros "!> Hν".
        iDestruct (lft_tok_dead with "Htok1 Hν") as "[]". }
      iFrame.
      iExists l, (Vector.cons #lc Vector.nil).
      iFrame "∗".
      iSplitR; first done.
      destruct st'.
      { iDestruct "Hst'" as (γ') "(> #Hsing2 & ? & Hst')".
        iDestruct "Hst'" as (ν' q' q'') "(> Hown & Hacc & > % & Hq & ?)".
        (* iDestruct "Hst'" as (ν' q' q'') "(Hown & Hacc & > % & Hq & ?)". *)
    iCombine ("Hsing2 Hsing") as "Hs".
    rewrite pair_op left_id_L op_singleton.
    iPoseProof (own_valid _ (_ : gsingleton) with "Hs") as "%".
    destruct H3 as [? _].
    apply singleton_valid, agree_op_invL' in H3.
    subst.
    iClear "Hsing2 Hs".
    simpl.
    destruct b.
    iAssert (▷ |={⊤}=> ▷ [†ν'])%I with "[Hown Hq]" as "Hshr".
    { iIntros "!>".
      iInv "Hinvs" as "H" "Hclose".
      iDestruct "H" as (st) "[> Hown' Hag]".
      destruct st as [(*[v0 P]*)v0 p].
      destruct (decide (p = 1%Qp)).
      { subst.
        iAssert (▷ False)%I with "[Hown Hown']" as "#Hfalse".
        { iModIntro.
          iCombine ("Hown Hown'") as "Hown".
          iPoseProof (own_valid_l _ (_ : ghostcell'_stR (*Σ*)) with "Hown") as "[Hv Hown]".
          
          rewrite uPred.cmra_valid_elim; first done.
          intros Hcontra.
          simpl in Hcontra.
          setoid_rewrite (comm op) in Hcontra.
          apply (exclusive0_l (to_agree (v0(*, P*)), 1%Qp) (to_agree (ν'(*, [†ν']%I*)), q') Hcontra). }
        iMod ("Hclose" with "[]") as "_"; first by iIntros "!>".
        by iDestruct "Hfalse" as "> ?". }
      { iDestruct "Hag" as "(# Hhν' & Hag)".
        (* iPoseProof (bi.later_intuitionistically_2 (((1).[v0] ={↑lftN,∅}▷=∗ [†v0]))%I with "Hhν'") as "Hhν'2". *)
        iDestruct "Hag" as (q'0) "> [% Hq'0]".
        iAssert (▷ ((to_agree (ν'(*, [†ν']*)), q' ⋅ p) ≡ (to_agree (v0(*, P*)), q' ⋅ p) ∗ (own γ (ghostcell'_st_to_R (ν'(*, [†ν']*), q' ⋅ p)))))%I  with "[Hown Hown']" as "[#Hlater Hown]".
        { iModIntro.
          iCombine ("Hown Hown'") as "Hown".
          simpl.
          iPoseProof (own_valid_l _ (_ : ghostcell'_stR(* Σ*)) with "Hown") as "[#Hv Hown]".
          rewrite uPred.prod_validI.
          iDestruct "Hv" as "[Hv1 Hv2]".
          simpl.
          iAssert ((to_agree (ν'(*, [†ν']*)), q' ⋅ p)%I ≡ (to_agree (ν'(*, [†ν']*)) ⋅ to_agree (v0(*, P*)), q' ⋅ p))%I as "#Heq".
          { iApply bi.prod_equivI.
            iSplit; last done.
            rewrite agree_validI.
            simpl.
            iRewrite "Hv1".
            iPureIntro.
            split; set_solver. }
          iAssert ((to_agree (v0(*, P*)), q' ⋅ p)%I ≡ (to_agree (ν'(*, [†ν']*)) ⋅ to_agree (v0(*, P*)), q' ⋅ p))%I as "#Heq'".
          { iApply bi.prod_equivI.
            iSplit; last done.
            rewrite agree_validI.
            simpl.
            iRewrite "Hv1".
            iPureIntro.
            split; set_solver. }
          iRewrite "Heq".
          iRewrite "Heq'".
          iSplit; first done.
          rewrite /ghostcell'_st_to_R.
          simpl.
          by iRewrite "Heq". }
        rewrite bi.prod_equivI agree_equivI(* bi.prod_equivI*).
        simpl in *.
        iDestruct "Hlater" as "[> % > %]".
        (* iDestruct "Hlater" as "[[> % Heq] > %]". *)
        apply leibniz_equiv in H4.
        subst v0.
        iCombine "Hq Hq'0" as "Hq".
        iPoseProof (own_valid_l _ (_ : ghostcell'_stR(* Σ*)) with "Hown") as "[#Hv > Hown]".
        rewrite uPred.prod_validI.
        iDestruct "Hv" as "[#HagP > %]".
        simpl in *.
        setoid_rewrite frac_valid' in H4.
        rewrite frac_op' in H4.
From Coq.QArith Require Import Qcanon.
        assert ((1%Qp ≤ (q'' + q'0)%Qc)).
        { eapply (Qcplus_le_mono_l _ _ q'%Qc).
          rewrite !Qcplus_assoc.
          apply Qp_eq in H0.
          simpl in H0.
          rewrite H0.
          eapply (Qcplus_le_mono_r _ _ p%Qc).
          rewrite -!Qcplus_assoc (Qcplus_comm q'0 p).
          apply Qp_eq in H3.
          simpl in H3.
          rewrite H3.
          rewrite (Qcplus_comm 1%Qp p) Qcplus_assoc.
          by apply Qcplus_le_mono_r. }
        destruct (Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ H6).
        { apply (Qp_lt_sum 1%Qp (q'' + q'0)) in H7.
          destruct H7 as [qz Hqz].
          rewrite Hqz.
          iDestruct "Hq" as "[Hq [Hqcontra1 Hqcontra2]]".
          (* iMod (own_alloc None) as (γc') "Hownn"; first done. *)
          iPoseProof ("Hhν'" with "[$Hq]") as "Hhν'2".
          iAssert (▷ (|={↑lftN,∅}▷=> □ [†ν']))%I with "[Hhν'2]" as "H†".
          { iIntros "!>".
            iMod "Hhν'2".
            iIntros "!> !>".
            iMod "Hhν'2" as "#?".
            by iFrame.
            (* iIntros "!> !>".
            (* by iRewrite "Heq". *)*) }
          destruct (decide (q' ⋅ p = 1%Qp)).
          { (* Can't be true. *)
            admit. }
          destruct (Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ H4);
            last by (rewrite -frac_op' in H7; apply Qp_eq in H7).
          apply (Qp_lt_sum (q' ⋅ p) 1%Qp) in H7.
          destruct H7 as [z Hz].
          assert (z = qz).
          { (*rewrite Hz.*)admit. }
          iAssert (▷ (|={↑lftN,∅}▷=> □ False))%I with "[H† Hqcontra2]" as "H†".
          { iIntros "!>".
            iMod "H†" as "H†".
            iIntros "!> !>".
            iMod "H†" as "H†".
            iDestruct (lft_tok_dead with "Hqcontra2 H†") as "[]". }
          rewrite step_fupd_plain.
          rewrite fupd_plain_later.
          iDestruct "Hclose" as "> Hclose".
          rewrite fupd_plain_later.
          iMod ("Hclose" with "[Hown H†]") as "#_".
          admit.

          iApply fupd_mask_mono.

          iMod ("H†" with "[]") as "H†'".
          iAssert (▷ (|={↑lftN,∅}▷=> False))%I with "[H† Hqcontra1]" as "#H†'".
          { iIntros "!>".
            iMod "H†" as "H†".
            iIntros "!> !>".
            iMod "H†" as "H†".
            iDestruct (lft_tok_dead with "Hqcontra2 H†") as "[]". }
            rewrite /bi_intuitionistically. rewrite -bi.later_persistently.
            rewrite -bi.later_affinely_2.
            iApply bi.later_intro.
            iApply (bi.later_intuitionistically_2 ). bi.later_persistently_2. iNext.

          iAssert (▷ (|={↑lftN,∅}▷=> False))%I with "[H† Hqcontra1]" as "H†".
          { iIntros "!>".
            iMod "H†" as "H†".
            iIntros "!> !>".
            iMod "H†" as "H†".
            iDestruct (lft_tok_dead with "Hqcontra1 H†") as "[]". }
          iMod ("Hclose" with "[Hown Hqcontra1]") as "#_".
          { iIntros "!>". iExists (ν', [†ν']%I, (q' ⋅ p + (qz / 2))%Qp).
            iFrame.
            destruct (decide (q' ⋅ p = 1%Qp)).
            { (* Can't be true. *)
              admit. }

          iMod ("Hclose" with "[Hown]") as "#_".
          { iIntros "!>". iExists (ν', [†ν']%I, q' ⋅ p).
            destruct (decide (q' ⋅ p = 1%Qp)).
            { (* Can't be true. *)
              admit. }
            { iFrame.
              destruct (Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ H4);
                last by (rewrite -frac_op' in H7; apply Qp_eq in H7).
              apply (Qp_lt_sum (q' ⋅ p) 1%Qp) in H7.
  ------------------------------------(static, True%I, 1%Qp).
            simpl.
          rewrite step_fupd_plain.
          rewrite step_fupd_plain.
          iD

            by iRewrite "Heq". }

            in "Hhν'".

            iMod ("Hhν" with "Heq").
            iApply "".
          iRewrite "Heq" in "Hhν'".
          { done.
          iMod ("Hclose" with "[]") as "_".
          { 
          iIntros "!>". iExists (static, True%I, 1%Qp).
          simpl.
            as iExists iiExists (1, static, True%I). simpl. first by iIntros "!>".
          pose proof (Qcplus_inj_r (q'' + q'0)%Qc (q' + p) 1%Qc).
          assert (q' + p + (q'' + q'0) = q' + p + 1%Qc)%Qc.
          { apply Qp_eq in H0. apply Qp_eq in H3.
            simpl in *.
            rewrite (Qcplus_comm q'' q'0).
            rewrite -(Qcplus_assoc).
            rewrite (Qcplus_comm q' _).
            rewrite (Qcplus_assoc).
            rewrite H3.
            rewrite -(Qcplus_assoc).
            rewrite (Qcplus_comm q'' q').
            rewrite H0.
            rewrite -(Qcplus_assoc).
            rewrite (Qcplus_comm q'' q'0).
            rewrite H3.
            Qfield. q' + p + (q'' + q'0) = q' + p + 1
          rewrite (inj
          rewrite (Qcplus_inj_r _ _ (q' + p)) in Hqz.
          eapply (Qcplus_le_mono_r _ _ (q' + p)) in Hqz.
          assert ().
          rewrite Hqz.
          iDestruct "Hq" as "[Hq Hqcontra]".
          iMod ("Hclose" with "[]") as "_". iIntros "!>". iExists (1, static, True%I). simpl. first by iIntros "!>".
          iMod ("Hclose").
          iSplit
          iAssert (True ={↑lftN,∅}▷=∗ [†ν])%I with "[Hq]" as "Hfoo".
          { iIntros "_".
            iSpiIntros.ciali
            iMod ("Hhν" with "Hq").
          iMod ("Hhν" with "Hq").
          done. admit. } 
        { 
        destruct H7.
        
        
          

          assert
        assert (((q'' + q'0)%Qc) ≤ 1%Qp).
        { eapply (Qcle_trans _ (q' + p)%Qc)=>//.
          eapply (Qcplus_le_mono_l _ _ q'%Qc).
          rewrite !Qcplus_assoc.
          apply Qp_eq in H0.
          simpl in H0.
          rewrite H0.
          eapply (Qcplus_le_mono_r _ _ p%Qc).
          rewrite -!Qcplus_assoc (Qcplus_comm q'0 p).
          apply Qp_eq in H3.
          simpl in H3.
          rewrite H3.
          rewrite (Qcplus_assoc q' q' _).
          rewrite (Qcplus_diag 1).
          rewrite (Qcplus_diag q').
          rewrite (Qcplus_diag p).
          rewrite -Qcmult_plus_distr_r.

          (q + q') p-Qcplus_assoc -Qcplus_assoc.
          eapply (Qcplus_le_mono_r _ _ q'0%Qc).
        assert ((1%Qp ≤ (q'' + q'0)%Qc)).
        { 
          eapply (Qcle_trans _ (q' + p)%Qp)=>//.
          eauto.
          auto.
          done.
          rewrite -H4.
          eapply (Qcplus_le_compat _ ).
          eapply (Qcplus_le_mono_l _ _ (q' + p)%Qc).
          rewrite Qcplus_assoc.

          rewrite H4.
          field.
          lia.
          -assocrewrite assoc.
          omega.
          set_solver.
          field.
          lia.
          done.
          rewrite Qp_lt_sum in H4.
          destruct (Qp_bounded_split ((q'' + q'0)%Qp + (q' + p)%Qp)%Qp (q + p)%Qp) as [q1 [q2 [Ha Hb]]].
        rewrite H4 in Ha. frac_op' in H4.
          eapply Qcanon.Qcplus_le_compat.
        assert (((q'' + q'0)%Qp + (q' + p)%Qp)%Qp ≤ (1 + 1)%Qc)%Qc.
        { apply Qp_eq in H3.
          cbv in H4.
          rewrite H4.
          romega.
          
          ring.
          lia.
          
          lia.
          rewrite 
          apply Qp_eq.
          field.

        destruct (decide ((q'' + q'0)%Qp ≤ 1%Qp)%Qc).
        { admit. }
        { assert (). clear. field.
        iPoseProof (own_valid_l _ (_ : ghostcell'_stR Σ) with "Hown") as "[#Hv Hown]".
        
        cbv in H4.
        cbn in H4.
        rewrite frac_valid in H4.
        simpl_subst.
        simpl in *.
        iDestruct "Hlater" as "[Heq]".
        

impl in *.         rewrite agree_equivI.
          eauto.
          congruence.
          rewrite lib.own.own_ne.
          iRewrite -"Heq".
          iRewrite -"Heq'" in "Hown".
          rewrite (own_op (to_agree (ν', [†ν']) (to_agree (ν0, P)))).
          iDestruct "Hown" as "[Ha Hb]".
          
          iRewrite -"Heq'".
iRewrite "Heq" in "Hown".
            set_solver.
            exists (v0, P).
            simpl.
            split; set_solver.
            done.

            eauto.
            cbv.
            done.
            apply leibniz_equiv_iff.
            apply agree_op_invL'.
            rewrite agree_op_inv'.
            rewrite to_agree_valid.
            done.
            simpl.
            rewrite agree_op_inv'.
            done.
            done.
            reflexivity.
            rewrite -agree_op_inv'.
            done.
            Set Printing All.
            iApply agree_op_inv'.
            Set 
            rewrite agree_op_inv'.
            rewrite agree_op_invL.
            iApply (agree_op_inv' (ν', [†ν']%I)).
            iApply to_agree_uninj.
            iDestruct "Hv1" as "%".

            simpl.
            rewrite agree_op_inv'.
            rewrite agree_equivI.
            rewrite (agree_op_inv' (ν', [†ν']%I)).
            admit.
            iPoseProof (agree_op_inv (ν', [†ν'])%I _ with "[Hv1]") as "Hag1".
            rewrite agree_
            iApply (agree_op with "Hv1").
            simpl.
          rewrite bi.prod_equivI.
          iSplit; last done.
          iAssert ((to_agree (ν', [†ν']), q' ⋅ p) ≡ (to_agree (ν', [†ν']) ⋅ to_agree (v0, P), q' ⋅ p))%I as "Heq".
          { iApply bi.prod_equivI.
            simpl.
            iSplit; last done.
            
            simpl.
            iApply 
            admit.
            iSplit
          rewrite 
          rewrite agree_op_inv'.
          rewrite {1}/op /cmra_op /= /agree_op /=.
          rewrite -own_op.
          iPoseProof (own_valid_l _ (_ : ghostcell'_stR Σ) with "Hown") as "[Hv Hown]".

          i
        iAssert (▷ (own γ (ghostcell'_st_to_R (ν', [†ν'], q'))))%I as "Hlater".
        { iCombine ("Hown Hown'") as "Hown".
        iPoseProof (own_valid_l _ (_ : ghostcell'_stR Σ) with "Hown") as "[Hv Hown]".
        simpl.
        rewrite /op /cmra_op /=.
        rewrite /valid.

        (((ν', [†ν'])) ≡
                 ((v0, P))))%I with "[Hown Hown']" as "Heq".

      }
        iAssert (▷ [†ν'])%I as "Hdead"; first by iIntros "!>".
        iFrame "Hfalse".
        done.
        iDestruct "Hdead" as "> Hdead".
        rewrite (timeless [†ν']).
        iClear "#".
        Set Printing All.
        rewrite class_instances_sbi.add_modal_later.
        pose proof (class_instances_sbi.add_modal_later) as H8.
        iDestruct "Hdead" as "> Hdead".
        iApply timeless.
        iApply 
        iApply timeless.
        iApply lft_dead_timeless.
        iExFalso.
        iAssert
        done.
        { by iIntros "!>". } done. iApply "Hfalse".
        iApply "Hfalse".
        done.
          apply pair_exclusive_r.
          iIntros Hcontra.
          iIntros (n').
          eapply exclusive_l.
          eapply $exclusive.
          rewrite exclusive_r.
   with "[Hown]") as "%".
          rewrite -pair_exclusive_r.
          rewrite exclusive_r.
          iPoseProof (own_valid_l _ (_ : ghostcell'_stR Σ) with "Hown") as "[Hv Hown]".
      iAssert (▷ (((ν', [†ν'])) ≡
                 ((v0, P))))%I with "[Hown Hown']" as "Heq".
      { iModIntro.
        iCombine ("Hown Hown'") as "Hown".
        iPoseProof (own_valid_l _ (_ : ghostcell'_stR Σ) with "Hown") as "[Hv Hown]".
        simpl.
        rewrite /op /cmra_op /=.
        rewrite /valid.
        rewrite /uPred_cmra_valid.
        iDestruct "Hv" as "%".
        rewrite auth_valid_discrete_2.
        rewrite /uPred_cmra_valid.
        cmra_valid.
        iApply (agree_op_inv' with "Hv").
        simpl.
        iPoseProof (agree_op_inv' with "Hv") as "Hagree".
        simpl.
        iApply to_agree_uninj.
        Set Printing All.
        rewrite {1}/validN.
        rewrite 
        rewrite -pair_split.
        rewrite /op.
        rewrite -pair_op.
        rewrite pair_op.
        simpl.
        iDestruct "Hv" as "[Hv1 Hv2]".
        iDestruct 
        rewrite left_id_L.
        iPoseProof (agree_op_inv' with "Hv") as "Hagree".
        simpl.
   with "Hv") as "Hagree".
        done.
        simpl.
   with "Hv") as "H".
    destruct H3 as [? _].
    apply singleton_valid, agree_op_invL' in H3.
O

        iApply to_agree_uninj.
        iApply 
    iAssert (▷ |={⊤}=> ty_shr ty β tid lc)%I as "Hshr".
        { iIntros "!>".
          iMod (inv_open with "Hinvs") as "[H Hclose]"; first solve_ndisj.
          { iDestruct "H" as (st) "[Hown Hag]".
            destruct st as (p, q0), p as (v0, P).
            destruct (decide (q0 = 1)).
            iDestruct "Hown" as "> Hown".
        iMod(inv_open with "Hinvs").
        i
        iMod ().
        iMod (ty_share).
        solve_typing. }
      - admit.
      - simpl in *.
        iMod (lft_create with "LFT") as (ν) "[[Htok1 Htok2] #Hhν]". solve_ndisj.
        iMod ("Hclosec" with "[Hownc Htok1 Htok2]").
        { iExists (Some true).
          simpl.
          iSplit.
          admit.
          iExists γ.
          iFrame "#".
          iExists ν, (1 / 2)%Qp, (1 / 2)%Qp.
          iFrame "∗".
          iSplitL "Hownc".
          { admit. }
          iSplitL "Htok1"; last by rewrite Qp_div_2.
          iIntros "!> Hν".
          iDestruct (lft_tok_dead with "Htok1 Hν") as "[]". }
          by rewrite Qp_div_2.
          Set Printing All.
          apply Qp_eq.
          simpl.
          by field.

          eauto.
            { 

            iIntros ">!". iModIntro. iRewrite "Hhν".
          iFrame.
          
          
          ; by iFrame. }
          iFrame.
          eauto.
      - simpl in *.
        admit.
      - iMod ("Hclose" with "[]").
        { 
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "([Hβ1 Hβ2] & HL & Hclose)"; [solve_typing..|].

      iMod (at_bor_acc with "LFT Hownc") as "[Hfoo|[Hκ† >_]]"; try solve_ndisj.
      admit.
      iMod (bor_fake with "LFT Hκ†"); first solve_ndisj.
      iApply shr_mono.
      iMod (ty_share with "LFT").
      iApply shr_mono.
      iIntros "!> !>".
      solve_typing.
      eauto.
      iMod 
      rewrite /ghostcell'_inv.
      iMod (lft_create with "LFT") as (ν) "[[Htok1 Htok2] #Hhν]". done.

      (* iMod (own_alloc (● Some (Cinr (to_agree ν, (1/2)%Qp, n)))) as (γ) "Hst".
      { by apply auth_auth_valid. } *)
      iMod (rebor _ _ (β ⊓ ν) with "LFT [] Hownc") as "[Hvl Hh]". done.
      { iApply lft_intersect_incl_l. }
      iDestruct (lft_intersect_acc with "Htok' Htok1") as (q') "[Htok Hclose]".
      iDestruc
      iMod (frac_bor_acc with "LFT Howns").
      iMod (at_bor_acc with "LFT Hown") as "[Hfoo|[??]]"; try solve_ndisj.
      admit.
      
      
      solve_typing.
      simpl in *.
      iDestruct "Hfoo" as "[A|B]".
      iMod "Hfoo".

      "Hown". 
      iModIntro.
     admit.
      simpl in *.
      simpl in *.
      simpl in *.
      admit.
      simpl in *.
      simpl in *.
      simpl in *.
      simpl in *; try done.
      iFrame.
      destruct vl as [|??] eqn:Hsize;
        try (iExists (Vector.cons #l Vector.nil);
             iSplitL; [by iIntros "!>"| iSplit; by iIntros "!>"]).
      simpl.
      subst.
      admit.
      simpl.
      
      iDestruct "Hc" as (l [|?]) "(% & Hl & #Hown & Hfree)".
      { simpl.
        iExists l.
        iFrame "%".
        iExists (Vector.cons #l Vector.nil).
        iSplitL; first by iIntros "!>".
        iSplit; by iIntros "!>". }
      
      done.
iFrame "∗".
      iNext.
      iApply "Hown".
      iDestruct "Hown" as "> Hown'".
      "Hown".
      iFrame.
      done.
      done.
      admit.
      iExists l, vl; simpl; iFrame "%∗". 
      rewrite {2 3}/ty_own.
      simpl.
      subst. 
      des
      clear dependent .
      destruct vl eqn:Hvl.
      destruct vl as [?|??].
      rewrite !ownptr_own.
      iDestruct "Hn" as (l vl) "(% & Hl & Hown & Hfree)".
      by iExists l, vl; simpl; iFrame "%∗". }

    rewrite /box /=.
    simpl in *.
    rewrite ownptr_own.

    iIntros (tid) "#LFT #HE Hna HL HC (_ & Hm & _ & Hn & _)".
    
    rewrite !tctx_hasty_val.
    iDestruct (shr_is_ptr with "Hm") as (lm) "%"; inversion H3; subst; clear H3.
    iDestruct (shr_is_ptr with "Hn") as (ln) "%"; inversion H3; subst; clear H3.
    simpl in *.
    wp_bind (!#ln)%E.
    iDestruct "Hm" as (γm) "Hm".
    iDestruct "Hn" as (n γn γc) "Hn".
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "([Hβ1 Hβ2] & HL & Hclose)"; [solve_typing..|].
    (* rewrite -{3}(Qp_div_2 qβ) llctx_interp_fractional.
    iDestruct "HL" as "[HL1 HL2]". *)
    iMod (frac_bor_acc with "LFT Hn Hβ1") as (qβn) "[[> Hn↦ [#Hs1 [#Hβcinv Hβcown]]] Hcloseβ1]"; first solve_ndisj.
    iMod (frac_bor_acc with "LFT Hm Hβ2") as (qβm) "[Hβ2 Hcloseβ2]"; first solve_ndisj.
    iDestruct "Hβ2" as (m) "[> Hm↦ [#Hs2 Hown]]".
    rewrite !heap_mapsto_vec_singleton.
    wp_read.
    wp_op.
    wp_read.
    wp_op.
    wp_case.
    iCombine ("Hs1 Hs2") as "Hs".
    rewrite pair_op left_id_L op_singleton.
    iPoseProof (own_valid _ (_ : gsingleton) with "Hs") as "%".
    (* simpl in H3.
    rewrite /valid /cmra_valid /= /gsingleton_valid in H3. *)
    (* change (({[encode α := to_agree γn ⋅ to_agree γm]}, ε).2) with (CoPset ∅) in H3. *)
    destruct H3 as [? _].
    apply singleton_valid, agree_op_invL' in H3.
    subst.
    iApply fupd_wp.
    iMod (cinv_open with "Hβcinv Hβcown") as "[> Hown' [Hβcown Hclosec]]"; first done.
    iCombine "Hown Hown'" as "Hown".
    iPoseProof (own_valid _ (_ : auth mnat) with "Hown") as "%".
    iDestruct "Hown" as "[Hown Hown']".
    iMod ("Hclosec" with "Hown'") as "_".
    iMod ("Hcloseβ2" with "[Hm↦ Hown $Hs2]") as "Hq1";
      first by (iExists m; rewrite heap_mapsto_vec_singleton; iFrame "∗").
    iMod ("Hcloseβ1" with "[Hn↦ $Hs1 Hβcinv Hβcown]") as "Hq2"; first by iFrame "∗#".
    iCombine "Hq1 Hq2" as "Htok".
    iMod ("Hclose" with "Htok HL") as "HL".
    iModIntro.
    setoid_rewrite cmra_comm_L in H3.
    setoid_rewrite auth_valid_discrete_2 in H3.
    destruct H3 as [? ?].
    rewrite /included in H3.
    setoid_rewrite leibniz_equiv_iff in H3.
    destruct H3.
    rewrite /op /cmra_op /mnatUR /ucmra_op /= /ucmra_op /mnat_op in H3.
    pose proof (Max.le_max_l m x).
    rewrite -H3 in H5.
    assert (¬(n + 1%nat ≤ m)) by lia.
    case_bool_decide.
    done.
    iApply (type_type _ _ _ []
            with "[] LFT HE Hna HL HC []"); last by rewrite tctx_interp_nil.
    iApply (type_new _); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_jump; solve_typing.
    (*simpl in H3.
    simpl in H3.

    rewrite {2}/op /cmra_op /authR.
    rewrite 

    setoid_rewrite elem_of_disjoint in H3.
    setoid_rewrite elem_of_gset_to_coPset in H3.
    setoid_rewrite elem_of_dom in H3.
    simpl in H3.
    setoid_rewrite <- elem_of_disjoint in H3.
    specialize (H3 (encode α)).
    rewrite co
    rewrite elem_of in H3.
    rewrite elem_of_of_gset in H3.
    
    apply set_unfold in H3.
    
    simpl in H3.
    rewrite 
    rewrite pair_op in H3.
    rewrite agree_op_invL in H3.
    
    rewrite {1}/op /cmra_op /agreeR /= /agree_op /=.
    rewrite agree_
    rewrite gmap
    change (ε ⋅ ε : coPset_disj) with (ε : coPset_disj).
    rewrite right_id.
    case_bool_decide.
    apply _.
    eauto.
    wp_call.
    iApply (type_type with "LFT").
    wp_value.
    wp_ret.
    iApply type_case_shr; try solve_typing.
    iApply type_if; try solve_typing.
    iApply type_op.
    iApply type_new; [solve_typing..|].
    iIntros (r); simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk (Htm & _ & #Hn' & _)".
    rewrite !tctx_hasty_val.
    iDestruct (shr_is_ptr with "Hn'") as (l) "%".
    inversion H3; subst; clear H3.
    iDestruct "Hn'" as (m γ γc) "#Hn'".
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "(Hβ & HL & Hclose)"; [solve_typing..|].*)*)
  Qed.

  (* Don't reevaluate *)
   Definition ghostcell'_get_mut : val :=
    funrec: <> [(*"n";*)"s";"c"] :=
      Endlft ;;
      Skip ;;
      return: ["c"].
      (* let: "n" := !"s" in
      let: "m" := !"c" in
      if: !"n" + #1 ≤ !"m" then !#☠ else
      let: "r" := new [ #0] in return: ["r"]. *)

  (* Definition ghostset'_idx' (γ : gname) (α : lft) :=
    (∃ α', (□ (1.[α'] ={↑lftN,∅}▷=∗ [†α'])) ∗ (α ⊑ α' ∗ α' ⊑ α) ∗ singleton_own α' γ ∗ inv (ghostcellN .@ γ) ((3/4).[α']))%I.

  Lemma ghostset'_idx'_neq E α (γ1 γ2 : gname) :
    ↑ghostcellN ∪ ↑lftN ⊆ E →
    γ1 ≠ γ2 →
    ghostset'_idx' γ1 α -∗
    ghostset'_idx' γ2 α -∗
    □ |={E,E ∖ ↑ghostcellN}▷=> (*▷ ◇*) False%I.
  Proof.
    iIntros (HE Hγ) "Hγ1 Hγ2".
    iDestruct "Hγ1" as (α1) "[#Hdead1 [#[Hα1 Hα'1] #[Hs1 Hγ1]]]".
    iDestruct "Hγ2" as (α2) "[_ [#[Hα2 Hα'2] #[Hs2 Hγ2]]]".
    (* destruct (decide (γ1 = γ2)).
    { subst.
      iLeft.
      done.
      (*iMod (fupd_intro_mask' _ (E ∖ ↑ghostcellN)).*)
      (* iApply step_fupd_intro.
      solve_ndisj. (*set_solver.*) done.*) }
    iRight. *)
    iAlways.
    iMod (inv_open with "Hγ1") as "[> Htok1 Hclose1]". solve_ndisj.
    iMod (inv_open with "Hγ2") as "[> Htok2 Hclose2]". solve_ndisj.
    (* iApply (fupd_mask_mono (↑lftN)). solve_ndisj. *)
    assert (((3/4) + (3/4))%Qp = (1 + (1/2))%Qp).
    
    { apply Qp_eq.
      by field_simplify. }
    iPoseProof (lft_incl_acc with "Hα'1 Htok1") as "?". done.
    iPoseProof (lft_incl_acc with "Hα'1 Htok1") as "?". done.
    iCombine "Htok1 Htok2" as "Htok".
    rewrite -(lft_tok_fractional (3/4)%Qp).
    rewrite -H3.

    ; try done.
      rewrite /Qcanon.Qcdiv.

      field.
      done.
      fi
      simpl.
      
      simpl.
      field_simplify.
      done.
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
    (* { apply namespace_subseteq_difference. apply ndot_preserve_disjoint_r. set_solver.
      apply namespace_subseteq_difference. apply ndot_preserve_disjoint_r. set_solver.
      set_solver. } *)
    iIntros "!> !>".
    iMod "Hclose'".
    by iDestruct "Hcontra" as "> ?".
  Qed. *)


  Lemma ghostcell'_get_mut_type `{!TyWf ty} :
    typed_val ghostcell'_get (fn(∀ '(α, β), ∅; &uniq{β} (ghostset' α), &shr{β} (ghostcell' α ty)) → &uniq{β} ty)%T.
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros ([α β] ϝ ϝl qϝl ret args). inv_vec args=>(*n *)s c. simpl_subst.
    (* iApply type_deref; [solve_typing..|]. iIntros (n); simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (m); simpl_subst. *)
    iIntros (tid) "#LFT #HE Hna HL HC (Hs & Hc & _)".
    rewrite !tctx_hasty_val.
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "([Hβ1 [Hβ2 Hβ3]] & HL & Hclose)"; [solve_typing..|].
    iAssert (▷ |={⊤,⊤∖↑ghostcellN}▷=> ▷ (ty_own (box (&uniq{β} ty)) tid [c] ∗ (qβ).[β]))%I with "[Hβ1 Hβ2 Hβ3 Hs Hc]"as "Hc".
    {
      rewrite (ownptr_own (_ (_ (ghostcell' _ _))))
              (ownptr_own (_ (&uniq{β} ty)))%T.
      rewrite ownptr_own.
      (* iApply (step_fupd_mask_mono (↑lftN) _ _ (↑lftN∖↑ghostcellN)). [set_solver..|]. *)
      (* (|={E1,F2}▷=> P) ={E2,F1}=∗ ▷ (|={F1,E2}=> P) *)
      iDestruct "Hs" as (l' vl') "(_ & _ & Hats & _)".
      iDestruct "Hc" as (l vl) "(% & Hl & #Hatc & Hfree)".
      simpl.
      subst.
      simpl in *.
      inv_vec vl'=>ls'.
      destruct ls' as [[|ls|]|]; try by iDestruct "Hats" as "> []".
      (* rewrite /ghostset' /ty_own.
      cbn.
      destruct ls' as [[|ls|]|]; try by iDestruct "Hats" as "> []". *)
      (* iDestruct (uniq_is_ptr with "[Hats]") as (ls) "> %". *)
      (* inversion H3; subst; clear H3. *)
      (* inv_vec vl=>lc'. *)
      (* simpl in *.
      inv_vec vl=>lc'. *)
      inv_vec vl=>lc'.
      iDestruct (shr_is_ptr with "Hatc") as (lc) "> %".
      inversion H3; subst; clear H3.
      simpl in *.
      iDestruct "Hatc" as (κ γc) "[#Hκ #Hatc]".
      iDestruct (at_bor_shorten with "Hκ Hatc") as "Hatc'".
      iIntros "!>".
      iMod (bor_acc_strong with "LFT Hats Hβ2") as (κ'1) "[Hκ'κ'1 [Hats Hcloses]]". done.
      iDestruct "Hats" as (vl) "(> Hls & > % & Hats)".
      subst vl.
      iDestruct "Hats" as (γ) "[#Hsing Hset]".
      (* iDestruct "Hats" as (κ') "[#Hβκ' Hats]". (*[Hats' Hats]]*) *)
      (* iDestruct "Hats" as (β' γ) "[#Hκ' [#> Hsing #Hats]]". *)
      (* iDestruct (frac_bor_shorten with "Hκ' Hats") as "Hats'". *)
      (* iDestruct (at_bor_shorten with "Hκ' Hats") as "Hats'". *)
      (* iIntros "!>".
      iMod (frac_bor_acc with "LFT Hats Hβ2") as (q) "(Hset & Hcloses)"; first solve_ndisj. *)
      (* iDestruct (at_bor_shorten with "Hβκ' Hats") as "Hats'". *)
      (* iDestruct "Hatc" as (κ γc) "[#Hκ #Hatc]".
      iDestruct (at_bor_shorten with "Hκ Hatc") as "Hatc'".
      iIntros "!>". *)
      (* iMod (at_bor_acc_tok with "LFT Hats' Hβ2") as "[Hset Hcloses]"; try solve_ndisj. *)
      (* iMod (lft_create with "LFT") as (ν) "[Hν #Hνend]". solve_ndisj. *)

      (* iApply (fupd_intro_mask' ∅). *)
    (* iApply step_fupd_mask_weaken.
      iApply step_fupd_mask_weaken. *)
      (* iApply (step_fupd_mask_mono (↑lftN) _ _ (↑lftN∖↑ghostcellN)). [set_solver..|]. *)
      (* iPoseProof (fupd_intro_mask ⊤ (⊤∖↑ghostcellN)) as "Hx". done. *)
      iMod (at_bor_acc_tok with "LFT Hatc' Hβ1") as "[Hcell Hclosec]"; try solve_ndisj.
      (*iMod (at_bor_acc_tok with "LFT Hatc' Hβ1") as "[Hcell Hclosec]"; try solve_ndisj.*)
      (* rewrite {3}/ghostcell'_inv. *)
      simpl.
      (* iApply (fupd_mask_mono (↑ghostcellN)).
      done.
      iApply fupd_mask_weaken. *)

      (* admit. *)
      (* iApply util.delay_sharing_nested; try done. *)
      iDestruct "Hcell" as (st') "Hst'".
      (* iDestruct "Hcell" as (st') "[> Hauthc Hst']". *)
      simpl in *.
      iAssert ( (|={⊤ ∖ ↑ghostcellN(*,⊤ ∖ ↑ghostcellN,⊤*)}▷=> (own γ ((● (ghostcell'_st_to_R (Some None))) ⋅ (◯ (ghostcell'_st_to_R (Some None))))
                            ∗ (&{κ} (lc ↦∗: ty_own ty tid))(* ∗ (ghostcell'_inv tid lc γc κ α ty ={⊤ ∖ ↑ghostcellN,⊤}=∗ (qβ / 2).[β] ∗ _)*))) ∨ (_ ∗ ▷ ghostcell'_inv tid lc γc κ α ty) ∗ |={⊤(* ∖ ↑ghostcellN,⊤ ∖ ↑ghostcellN,⊤*)}▷=> ▷ ▷ False)%I with "[Hst' Hset]" as "Hown".
      { 
      destruct st' as [rw|].
      { simpl.
        iDestruct "Hst'" as (γ') "(#Hsing' & Hst')".
          (* iDestruct "Hst'" as (ν' q) "(> Hst' & Hdead & Hb)". *)
        destruct (decide (γ = γ')) as [Hγ|Hγ]; last first.
        { iRight.
          iSplitL "Hset Hst'".
          { iSplitL "Hset"; first by iExact "Hset". 
            iExists (Some rw), γ'.
            by iFrame.
          }
          (* iMod ("Hclosec" with "[Hst']") as "$".
          { iExists (Some rw). 
            (* iFrame "Hauthc". *)
            iExists γ'.
            by iFrame. }
          iMod ("Hcloses" with "[Hls] Hset") as "[Hats $]".
          { iIntros "!> H !>".
            iExists vl.
            iFrame.
            iSplit; first done.
            iExists γ.
            by iFrame. }
          iFrame "Hβ3".
          iApply (step_fupd_mask_mono (⊤(* ∖ ↑ghostcellN*)) ⊤ _ (⊤(*∖ ↑ghostcellN*))); try done. 
          iExists l, (Vector.cons #lc Vector.nil). *)
          iModIntro.
          iIntros "!>".
          (*iMod (fupd_intro_mask' _ (*(⊤ ∖ ↑ghostcellN)*)⊤) as "Hmask". solve_ndisj. *)
          iPoseProof (ghostset'_idx_neq ⊤ α γ γ' with "Hsing Hsing'") as "#Hγ"; try done.
          rewrite step_fupd_plain.
          iMod "Hγ".
          (* iFrame. *)
          simpl.
          (* iAssert (⌜#l = #l⌝)%I as "$". done. *)
          iApply fupd_except_0.
          iModIntro.
          iIntros "!>".
          iIntros "!>".
          (* iFrame. *)
          iDestruct "Hγ" as "> []". }
        subst γ'.
        iCombine ("Hsing Hsing'") as "Hs".
        (* rewrite pair_op left_id_L op_singleton.
        iPoseProof (own_valid _ (_ : gsingleton) with "Hs") as "%".
        destruct H0 as [? _].
        apply singleton_valid, agree_op_invL' in H3.
        subst γ'. *)
        (* iClear (H0) "Hsing' Hs". *)
        iLeft.
        iIntros "!> !>".
        iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose". solve_ndisj.
        iDestruct "Hset" as (st) "> [Hauth Hset]".
        destruct rw as [ν|]; last first.
        { destruct st as [[st|]|]; try done; last first.
          (* { iDestruct "Hst'" as (κ'0) "(#Hκ'0κ & Hbor & Hdead)".
            iMod (bor_acc_atomic with "LFT Hbor") as "[[> Hst' Hcloseb]|[H† Hcloseb]]". done.
            - iDestruct (own_valid_2 with "Hauth Hst'") as "%".
              rename H3 into Hvalid.
              exfalso.
              apply auth_valid_discrete_2 in Hvalid.
              destruct Hvalid as [Hvalid _].
              apply Some_included_exclusive in Hvalid; [inversion Hvalid|apply _|done].
            - iMod "Hcloseb" as "_".
              iMod ("Hdead" with "H†") as "Hst'".
              iClear "Hκ'0κ".
              iDestruct (own_valid_2 with "Hauth Hst'") as "%".
              rename H4 into Hvalid.
              exfalso.
              apply auth_valid_discrete_2 in Hvalid.
              destruct Hvalid as [Hvalid _].
              destruct Hvalid as [[|] Hvalid]; (* set_solver*) inversion Hvalid. }
          { iDestruct (own_valid_2 with "Hset Hst'") as "%".
              by exfalso. } } *)
        (* iDestruct "Hst'" as (κ'0) "(#Hκ'0κ & Hbor & Hdead)". *)
        iDestruct "Hst'" as (κ'0) "(Hbor & Hdead)".
        iMod (bor_acc_atomic with "LFT Hbor") as "[[> Hst' Hcloseb]|[H† Hcloseb]]". done.
        { iDestruct (own_valid_2 with "Hauth Hst'") as "%".
          rename H3 into Hvalid.
          exfalso.
          apply auth_valid_discrete_2 in Hvalid.
          destruct Hvalid as [Hvalid _].
          destruct Hvalid as [[|] Hvalid]; (* set_solver*) inversion Hvalid. }
        iMod "Hcloseb" as "_".
        iMod ("Hdead" with "H†") as "Hst'".
        (* iClear "Hκ'0κ". *)
        iMod (own_update with "Hauth") as "$".
        { by apply auth_update_alloc, alloc_option_local_update. }
        by iFrame. }
      { (*iDestruct "Hst'" as (κ' qst q'st) "(Hst' & #Hνinv & Hνκ & #Hshrκ & % & Hqν)".*)
        iDestruct "Hst'" as (κ' qst) "(Hst' & Hνκ & #Hshrκ)".
        (* rename H3 into Hqst. *)
        iDestruct "Hst'" as "Hκ'0bor". (*(κ'0) "[#Hκ'0κ Hκ'0bor]".*)
        (* iMod (bor_create _ κ'0 with "LFT Hqν") as "[Hidx Hinh]". solve_ndisj.
        iDestruct (frac_bor_lft_incl with "LFT [>Hidx]") as "#Hκs".
        { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
        (* iMod (lft_incl_acc with "Hκ'0κ Hqν") as (q'β3) "[Hqκ Hcloseq']". done.
        iMod (lft_incl_acc with 
        iMod (bor_acc with "LFT Hκ'0bor"). *)
        (* iClear (ν) "Hνinv Hqν Hshrκ". *)
        iClear (ν) "Hshrκ".
        destruct st as [[st|]|]; try done.
        iMod (bor_acc_atomic with "LFT Hκ'0bor") as "[[> H Hcloseb]|[H Hcloseb]]"; first done.
        { iDestruct (own_valid_2 with "Hauth H") as "%".
            rename H3 into Hvalid.
            apply auth_valid_discrete_2 in Hvalid.
            destruct Hvalid as [Hvalid _].
            destruct Hvalid as [[|] Hvalid]; inversion Hvalid.
            (* destruct st as [[st|]|]; try done; exfalso.
            - simpl in *.
              setoid_rewrite Some_included in Hvalid.
              destruct Hvalid as [Hvalid|Hvalid]; first (*set_solver*)inversion Hvalid.
              setoid_rewrite csum_included in Hvalid.
              destruct Hvalid as [?|Hvalid]; set_solver.
            - setoid_rewrite option_included in Hvalid.
              set_solver.*) }
        { iMod "Hcloseb" as "_".
          rewrite -lft_dead_or.
          iMod ("Hνκ" with "[$H]") as "$".
          iMod "Hclose".
          (* destruct st as [[st|]|]; try done. *)
          (* - rewrite own_op. by iFrame. *)
          - iMod (own_update with "Hauth") as "$".
            { by apply auth_update_alloc, alloc_option_local_update. }
            done. } } }
      { iLeft.
        iIntros "!> !>".
        iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose". solve_ndisj.
        iDestruct "Hset" as (st) "> [Hauth Hset]".
        { destruct st as [[st|]|]; try done; last first.
          { (* iDestruct (own_valid_2 with "Hauth Hst'") as "%".
            rename H4 into Hvalid.
            exfalso.
            apply auth_valid_discrete_2 in Hvalid.
            destruct Hvalid as [Hvalid _].
            destruct Hvalid as [[|] Hvalid]; (* set_solver*) inversion Hvalid.*)
            iMod (own_update with "Hauth") as "$".
            { by apply auth_update_alloc, alloc_option_local_update. }
            by iFrame.
          }
          (*{ rewrite own_op.
            by iFrame. }*) } } }
      iDestruct "Hown" as "[Hown|[[Hset Hst'] Hown]]"; last first.
      { iMod ("Hclosec" with "Hst'") as "$".
        iMod ("Hcloses" with "[Hls] Hset") as "[Hats $]".
          { iIntros "!> H _ !>".
            iExists _.
            iFrame.
            iSplit; first done.
            iExists γ.
            by iFrame. }
          iFrame "Hβ3".
          iApply (step_fupd_mask_mono (⊤(* ∖ ↑ghostcellN*)) ⊤ _ (⊤(*∖ ↑ghostcellN*))); try done. 
          iExists l, (Vector.cons #lc Vector.nil).
          (* iModIntro.
          iIntros "!>". *)
          iMod "Hown".
          (* iFrame. *)
          simpl.
          iAssert (⌜#l = #l⌝)%I as "$". done.
          iFrame.
          iModIntro.
          iIntros "!>".
          iMod "Hown".
          iIntros "!> !>".
          iMod "Hown" as "[]". }
      iMod "Hown".
      iIntros "!> !>".
      iMod "Hown" as "[[Hauth Hset] Hown]".
      (* iMod (rebor with "Hown"). with  *)
      iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose". solve_ndisj.
      iMod (bor_create (↑lftN) (β) with "LFT Hset") as "[Hset Hcloseb]". solve_ndisj.
      iMod (rebor with "LFT Hκ Hown") as "[Hbor Hcloseβ]". solve_ndisj.
      iMod "Hclose" as "_".
      iDestruct "Hκ'κ'1" as "#Hκ'κ'1".
      iMod ("Hclosec" with "[Hset Hcloseβ]") as "$".
      { iExists (Some None), γ.
        iFrame "Hsing". simpl. iExists β. (* iFrame "Hκ". *) by iFrame. (*admit.*)(*done.*) }
      (* rewrite -{5}(Qp_div_2 (qβ)). *)
      iMod ("Hcloses" $! (|={↑lftN}=> (*▷ own γ (◯ Some None)*)True)%I with "[Hls Hcloseb Hauth] []") as "[Hats Hβ]".
      { iIntros "!> H Hdead !>".
        iExists _.
        iFrame.
        iSplit; first done.
        iExists γ.
        iFrame "Hsing".
        iExists None.
        iModIntro.
        iMod (lft_incl_dead with "Hκ'κ'1 Hdead") as "Hβ". done.
        (* iMod (lft_incl_dead with "Hκ'κ'1 Hdead") as "Hβ". done. *)
        iSplitL; last done.
        iMod ("Hcloseb" with "Hβ") as "> Hown".
        iMod (own_update_2 with "Hauth Hown") as "$".
        { apply auth_update_dealloc, delete_option_local_update.
          apply _. }
        done. }
      { done. }
      iFrame "Hβ3 Hβ".
      iExists l, (Vector.cons #lc Vector.nil).
      iAssert (⌜#l = #l⌝)%I as "$". done.
      simpl.
      iFrame "Hfree Hl".
      (* by iMod (rebor with "LFT Hκ Hown") as "[$ _]".*)done. }

      (* iExists 
      { iMod (lft_incl_acc with "Hκ'κ'1 Hβ") as (q') "H". done.
        iMod ("HHats" with "Hβ").
        iFrame "Hβ3".
        iExists l, (Vector.cons #lc Vector.nil).
        iAssert (⌜#l = #l⌝)%I as "$". done.
        iFrame "Hfree Hl".
        done.

        iExists 
      { iExists vl.
        iFrame.
        iSplit; first done.
        iExists γ.
        iFrame "Hsing".
        iExists (Some None).
        by iFrame.
      iFrame "Hβ3".
          (* iMod (fupd_intro_mask' _ (*(⊤ ∖ ↑ghostcellN)*)⊤) as "Hmask". solve_ndisj. *)
          

        iMod "Hclosec" with "H"
      f
        iDestruct "Hst'" as (κ' qst q'st) "(Hst' & #Hνinv & Hνκ & #Hshrκ & % & Hqν)".
        rename H4 into Hqst.
        iDestruct "Hst'" as "Hκ'0bor". (*(κ'0) "[#Hκ'0κ Hκ'0bor]".*)

        destruct rw as [ν|]; last first.
        { destruct st as [[st|]|]; try done; last first.
          { iDestruct (own_valid_2 with "Hauth Hst'") as "%".
            rename H4 into Hvalid.
            exfalso.
            apply auth_valid_discrete_2 in Hvalid.
            destruct Hvalid as [Hvalid _].
            destruct Hvalid as [[|] Hvalid]; (* set_solver*) inversion Hvalid. }
          { iDestruct (own_valid_2 with "Hset Hst'") as "%".
              by exfalso. } }

        destruct st as [[st|]|]; try done.

        
        done. }

          iMod (
          - iModIntro. iFrame "H".
          - iModIntro. iFrame "Hauth".

            - rewrite -l
            admit.

          destruct 
        iMod (bor_acc_strong with "LFT Hset Htok") as (κ') "(#Hκ & Hset & Hclose)"; first done.

        (* iMod (lft_incl_acc with "Hκ Hβ3") as (q'β3) "[Hqκ Hcloseq']". done. *)
        iMod (rebor (↑lftN) _ (κ'0 ⊓ β) with "LFT [] Hκ'0bor") as "[Hκ'0βbor Hdead'']"; first done.
        { iApply lft_intersect_incl_l. }
        iMod (rebor with "Hκ'0bor")
        iMod (bor_acc with "LFT Hβ3 Hκ'0bor").

        destruct st as [[st|]|]; try done.
        last first.
        { iDestruct "Hst" as (q q') "[Hκ ]".
          o
          iDestruct (own_valid_2 with "Hauth Hset") as "%".
            rename H4 into Hvalid.
            exfalso.
            apply auth_valid_discrete_2 in Hvalid.
            destruct Hvalid as [Hvalid _].
            destruct Hvalid as [[|] ?]; set_solver. }

        }
        { iDestruct "Hst" as (q q') "[Hκ ]".
; last first.        { iDestruct (own_valid with "Hauth Hst'") as "%".
          rename H4 into Hvalid.
          exfalso.
          apply auth_valid_discrete_2 in Hvalid.
          destruct Hvalid as [Hvalid _].
          rewrite /included in Hvalid.
          destruct Hvalid as [[|] ?]; set_solver. }
        { iDestruct (own_valid_2 with "Hset Hst'") as "%".
          by exfalso. } }
        d
        
            done.
            rewrite -auth_frag_op -Some_op in Hvalid.
            done.
            apply algebra.auth.auth_own_valid in Hvalid.
            done.
            setoid_rewrite Some_valid in Hvalid.
            done.
            simpl in Hvalid.
            apply Some-
            apply Some_exclusive_
            destruct Hvalid as [Hvalid _].
            rewrite /included in Hvalid.
            destruct Hvalid as [[|] ?]; set_solver. }
          simpl in *.
        (* iDestruct "Hset" as (q' q'') "[% [Hown Hdead]]".
        rename H3 into Hq.
        simpl.
        iDestruct "Hst'" as (qst q'st) "(Hst' & #Hνinv & Hνκ & #Hshrκ & % & Hqν)". 
        rename H3 into Hqst.
        iDestruct "Hst'" as (κ'0) "[#Hκ'0κ Hκ'0bor]".
        rewrite -(Qp_div_2 q') -Cinr_op.
        destruct (Qp_bounded_split q'st (q' / 2)%Qp) as [q'stq1 [q'stq2 [Hst1 Hst2]]].
        subst q'st.
        rewrite -(Qp_div_2 q') in Hq. *)
        iMod "Hclose" as "_".
        iAssert ((|={⊤ ∖ ↑ghostcellN}=> ▷ ghostcell'_inv tid lc γc (*β*)κ α ty ∗ ty_shr ty β tid lc ∗ (∃ q'0 q''0 : Qp,
                                ⌜(q'0 + q''0)%Qp = 1%Qp⌝
                                ∗ own γ (◯ (ghostcell'_st_to_R (Some (Some q'0))))
                                  ∗ ([†κ'] ={↑lftN}=∗ own γ (◯ (ghostcell'_st_to_R (Some (Some q''0)))))) ∗ (qβ / 2 / 2).[β])%I) with "[Hown Hκ'0bor Hdead Hauthc Hνκ Hqν Hβ3]" as "> [Hinv' [#Hshr [Hinv'' Hβ3]]]".
        {
          rewrite {3}/ghostcell'_inv.
          destruct (Qcanon.Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ Hst1) as [Hcanon|Hfoo]; last first.
          { apply Qp_eq in Hfoo. rewrite Hfoo.
            clear Hst1.
            rewrite Hfoo in Hqst.
            iDestruct (fupd_intro_mask' (⊤ ∖↑ghostsetN ∖ ↑ghostcellN) (↑lftN)) as "Hmask". solve_ndisj.
            iMod "Hmask".
            (* assert ((qst + q'stq2)%Qp = (q'' + (q' / 2))%Qp) as Hqst'.
            { apply (inj (Inj := Qp_plus_inj_l ((q' / 2))%Qp) _).
              rewrite -(Qp_plus_assoc q'').
              rewrite (Qp_plus_comm q'' _).
              rewrite Hq.
              rewrite -Qp_plus_assoc.
              rewrite (Qp_plus_comm q'stq2).
              done. } *)
            iDestruct "Hqν" as "[Hqν' Hqν]".
            iDestruct "Hown" as "[Hown' Hown]".
            iMod (bor_create _ (κ'0 ⊓ κ')(*κ'*)(*(*κ'*)β*) with "LFT Hown") as "[Hown Hdead']"; first done.
            iAssert ([†κ'] ={↑lftN}=∗ own γ (◯ (ghostcell'_st_to_R (Some (Some (q'' + (q' / 2)))%Qp))))%I with "[Hdead Hdead']" as "Hdead".
            { iIntros "#Hκ'".
              simpl.
              rewrite -frac_op' -Cinr_op Some_op auth_frag_op own_op.
              iMod ("Hdead" with "Hκ'") as "$".
              rewrite -lft_dead_or.
              by iMod ("Hdead'" with "[$Hκ']") as "> $".
              (* iDestruct "Hκ'" as "[Hκ'|Hκ']".
              { iMod (bor_acc_atomic with "LFT J") as "[[[J1 J2] Hclose]|[J Hclose]]". done.
                { rewrite H3.
                iDestruct "J" as "".

                iMod ("J").
              iMod ("Hdead" with "Hκ") as "$".
              by iMod ("Hdead'" with "[$Hκ']") as "> $". *)
              (* (* iMod (lft_incl_dead with "Hβκ' Hκ'") as "Hβ"; first done. *)
              iMod (lft_incl_dead with "Hκ'0κ Hκ'") as "Hβ"; first done.
              (* iDestruct "Hκ'" as "Hβ". *)
              iMod ("Hdead'" with "[$Hβ]") as "> $".*) }
              rewrite -(frac_op' q'stq2) /= -(Cinr_op _ q'stq2) Some_op auth_frag_op own_op. 
              iMod (bor_sep with "LFT Hκ'0bor") as "[Hκ'0bor Hκ'0bor']". solve_ndisj.
              (* iMod (rebor (↑lftN) _ (κ'0 ⊓ κ') with "LFT [] Hκ'0bor") as "[Hκ'0βbor Hdead'']"; first done.
              { iApply lft_intersect_incl_l. } *)
              iFrame "Hβ3".
              iMod (bor_create _ κ with "LFT Hqν") as "[Hidx Hinh]". solve_ndisj.
              iDestruct (frac_bor_lft_incl with "LFT [>Hidx]") as "#Hκs".
              { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. }
              iDestruct (ty_shr_mono with "[] Hshrκ") as "$".
              { iApply lft_incl_glb. done. by iApply lft_incl_trans. }
              iMod "Hmask" as "_".
              iSplitR "Hκ'0bor Hdead Hown'".
              - iExists (Some (Some ν)).
                iFrame "∗#".
                iExists γ.
                iFrame "∗#".
                iExists (q'' + (q' / 2))%Qp, (q'/2)%Qp.
                iFrame "Hqν'".
                rewrite -Hq.
                iSplitL "Hown"; last by (iPureIntro; rewrite -Qp_plus_assoc Qp_plus_comm).
                iExists (κ'0 ⊓ κ').
                iFrame.
                by iApply lft_incl_trans; first iApply lft_intersect_incl_l.
              - iExists (q' / 2)%Qp, (q' / 2 + q'')%Qp.
                iSplitR; first by rewrite Qp_plus_assoc.
                rewrite Qp_plus_comm.
                by iFrame.
          }
          { iDestruct (fupd_intro_mask' (⊤ ∖↑ghostsetN ∖ ↑ghostcellN) (↑lftN)) as "Hmask". solve_ndisj.
            iMod "Hmask".
            (* assert ((qst + q'stq2)%Qp = (q'' + (q' / 2))%Qp) as Hqst'.
            { apply (inj (Inj := Qp_plus_inj_l ((q' / 2))%Qp) _).
              rewrite -(Qp_plus_assoc q'').
              rewrite (Qp_plus_comm q'' _).
              rewrite Hq.
              rewrite -Qp_plus_assoc.
              rewrite (Qp_plus_comm q'stq2).
              done. } *)
             apply Qp_lt_sum in Hcanon.
            (* rewrite Qp_plus_comm. *)
            destruct Hcanon as [q'0 Hq'0].
            symmetry in Hq'0.
            clear Hst1.
            iDestruct "Hqν" as "[Hqν' Hqν]".
            iFrame "Hβ3".
            iMod (bor_create _ κ with "LFT Hqν'") as "[Hidx Hinh]". solve_ndisj.
            iDestruct (frac_bor_lft_incl with "LFT [>Hidx]") as "#Hκs".
            { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. }
            iDestruct (ty_shr_mono with "[] Hshrκ") as "$".
            { iApply lft_incl_glb. done. by iApply lft_incl_trans. }
            iMod "Hmask" as "_".
            iSplitR "Hown Hinh Hdead".
            { iExists (Some (Some ν)).
              iFrame.
              iExists γ.
              iFrame "Hsing Hνinv Hshrκ".
              iExists ((qst + q'stq1)%Qp)%Qp, q'stq2%Qp.
              iFrame "Hqν".
              iSplitL; last by rewrite -{6}Hqst Qp_plus_assoc.
              rewrite (*-(frac_op' q'stq2) /= *)-(Cinr_op q'stq1 q'stq2) Some_op auth_frag_op own_op. 
              (* rewrite (*-(frac_op' q'stq2) /= *)Some_op auth_frag_op own_op.  *)
              iExists κ'0.
              iFrame "Hκ'0κ".
              by iMod (bor_sep with "LFT Hκ'0bor") as "[_ $]"; first solve_ndisj.
            }
            iExists q', q''.
            rewrite -{6}Hq Qp_div_2.
            iSplitR; first done.
            rewrite Cinr_op frac_op' Qp_div_2.
            by iFrame. } }
        iMod ("Hclosec" with "Hinv'") as "$".
        iMod ("Hcloses" with "[$Hauth $Hinv'' //]") as "$".
        iFrame "Hβ3".
        iExists l, (Vector.cons #lc Vector.nil).
        iFrame "#∗".
        done. }
      { simpl.
        iMod (lft_create with "LFT") as (ν) "[Hν #Hνend]". solve_ndisj.
        (* iDestruct (own_valid_l with "Hset") as "[> % Hset]".
        rename H3 into Hvalid.
        setoid_rewrite frac_valid' in Hvalid.
        rewrite -{2}(Qp_div_2 q') -Cinr_op.
        iDestruct "Hset" as "[Hset1 Hset2]". *)
        iMod (own_update with "Hauthc") as "[Hauthc Hownc]".
        { apply (auth_update_alloc _ (Some (Cinr (to_agree ν)))).
            by apply alloc_option_local_update. }
        (* iMod (fupd_intro_mask' _ ∅). solve_ndisj. *)
        iIntros "!> !>".
      iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose". solve_ndisj.
      iMod "Hset" as "[Hauth Hset]".
      iDestruct "Hset" as (q' q'') "[% [Hown Hdead]]".
      rename H3 into Hq.
      simpl.
      rewrite -(Qp_div_2 q') -Cinr_op.
      iDestruct "Hown" as "[Hown Hown']".
      iMod (bor_create _ (*(κ ⊓ κ')*)(*κ'*)β with "LFT Hown") as "[Hown Hdead']"; first done.
      iAssert ([†κ'] ={↑lftN}=∗ own γ (◯ (ghostcell'_st_to_R (Some (Some (q'' + (q' / 2)))%Qp))))%I with "[Hdead Hdead']" as "Hdead".
      { iIntros "#Hκ'".
        simpl.
        rewrite -frac_op' -Cinr_op Some_op auth_frag_op own_op.
        iMod ("Hdead" with "Hκ'") as "$".
        (* rewrite -lft_dead_or. *)
        iMod (lft_incl_dead with "Hβκ' Hκ'") as "Hβ"; first done. 
        (* iDestruct "Hκ'" as "Hβ". *)
        by iMod ("Hdead'" with "[$Hβ]") as "> $". }
      iMod "Hclose" as "_".
        iAssert ((|={⊤ ∖ ↑ghostsetN ∖ ↑ghostcellN}=> ▷ ghostcell'_inv tid lc γc (*β*)κ α ty ∗ ty_shr ty β tid lc ∗ (qβ / 2 / 2).[β]))%I with "[Hown Hauthc Hst' Hν Hβ3]" as "> [Hinv' [#Hshr Hβ3]]".
        { rewrite {3}/ghostcell'_inv.
          (* iApply (step_fupd_mask_mono _ _ _). *)
          (* iDestruct (frac_bor_shorten _ (β ⊓ ν) with "[] Hats") as "Hats'".
          { iApply lft_intersect_incl_l. } *)
          (* change (λ q : Qp, own γ (◯ Some (Cinr q))) with (λ q : Qp, own γ (◯ Some (Cinr q))).
          frac_bor_lft_incl
          iMod (lft_incl_acc with "LFT HE"). *)
          (* iMod (bor_create _ ν with "LFT Hν1") as "[Hidx Hinh]". solve_ndisj.
          iDestruct (frac_bor_lft_incl with "LFT [>Hκ Hidx]") as "#Hκs".
          { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
          iDestruct (fupd_intro_mask' (⊤ ∖ ↑ghostsetN ∖ ↑ghostcellN) (↑lftN)) as "Hmask". solve_ndisj.
          iMod (lft_incl_acc with "Hκ Hβ3") as (q''2) "[Hq'' Hcloseq'']". solve_ndisj.
          iMod "Hmask".
          iMod (rebor (↑lftN) _ κ (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]".
          (* iMod (rebor (↑lftN) _ κ (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]". *)
          { done. }
          { iApply lft_incl_refl. (*iApply lft_intersect_incl_l.*) }
          { done. }
          iMod "Hmask" as "_".
          (* iApply (fupd_mask_mono (↑lftN)). solve_ndisj. *)
          (* iDestruct (lft_intersect_acc with "Hq'' Hν") as (q''3) "[Hq'' Hcloseq''2]". *)
          iMod (ty_share with "LFT Hvl Hq''") as "[#Hshrκ Hq'']". solve_ndisj.
          (* iDestruct ("Hcloseq''2" with "Hq''") as "[Hq'' Hν]". *)
          (* iMod (rebor (↑lftN) _ (κ ⊓ ν) (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']") as "[Hvl Hh]".
          solve_ndisj.  (*(*iApply lft_incl_refl.*)iApply lft_incl_glb. (* iApply lft_intersect_mono.*) *)
          { (* iApply lft_incl_trans. *)
          iApply lft_intersect_incl_l.
          (* iApply "Hκ".*) }
          { done. } *)
          (* iMod "Hmask" as "_". *)
          simpl.
          iMod ("Hcloseq''" with "Hq''") as "Hβ3".
          (* iDestruct (ty_shr_mono with "Hκ Hshrκ") as "$". *)
          iDestruct (ty_shr_mono with "[] Hshrκ") as "#Hshr".
          { iApply (lft_intersect_incl_l _ ν). (* iApply lft_incl_refl.*) }
          iMod (bor_acc with "LFT Hown Hβ3") as "[> Hown Hclosec]". solve_ndisj.
          iDestruct (own_valid with "Hown") as "%".
          rename H3 into Hvalid'.
          iMod ("Hclosec" with "Hown") as "[Hown $]".
          (* iAssert (∃ κ'0, κ'0 ⊑ κ' ∗ &{κ'0} (own γ (◯ (ghostcell'_st_to_R (Some (Some q'0))))))%I as "$". *)
          (* iMod ("Hqclose" with "Hqκ") as "$". *)
          setoid_rewrite frac_valid' in Hvalid'.
          destruct (Qcanon.Qcle_lt_or_eq (*1%Qp (q'' + q'0)*)_ _ Hvalid') as [Hcanon|Hfoo]; last first.
          { 
            exfalso.
            assert (((q' / 2)%Qp + (q' / 2)%Qp)%Qp = (1 + 1)%Qp).
            { apply Qp_eq. apply Qp_eq in Hfoo. by rewrite Hfoo. }
            rewrite Qp_div_2 in H3.
            subst q'.
            field_simplify in Hvalid'.
            simpl in Hvalid'.
            eapply (Qp_not_plus_q_ge_1 (1 + q'')).
            by rewrite Qp_plus_assoc Hq. }
          apply Qp_lt_sum in Hcanon.
          destruct Hcanon as [q'0 Hq'0].
          symmetry in Hq'0.
          rewrite -{6}Hq'0.
          iDestruct "Hν" as "[Hν Hν']".
          iMod (bor_create _ κ with "LFT Hν'") as "[Hidx Hinh]". solve_ndisj.
          iDestruct (frac_bor_lft_incl with "LFT [>Hidx]") as "#Hκs".
          { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. }
    (* iMod (bor_fracture (λ q, (q' * q).[ν])%I with "LFT [Hν]") as "H". done.
    { by rewrite Qp_mult_1_r. } *)

          (* iDestruct (frac_bor_lft_incl with "LFT [> Hh]") as "#Hκν".
          { iApply bor_fracture; try done. solve_ndisj. by rewrite Qp_mult_1_r. } *)

          (* iMod (ty_share with "LFT Hvl H") as "[#Hshrκ Hq'']". solve_ndisj.
          (* iDestruct (lft_intersect_acc with "Hβ3 Hν") as (q'') "[Hq'' Hcloseq'']". *)
          iMod (ty_share with "LFT Hvl Hq''") as "[#Hshrκ Hq'']". solve_ndisj.
          iMod (lft_incl_acc with "Hκ Hβ3") as (q''2) "[Hq'' Hcloseq'']". solve_ndisj.
          iDestruct (lft_intersect_acc with "Hq'' Hν") as (q''3) "[Hq'' Hcloseq''2]".
          iMod (ty_share with "LFT Hvl Hq''") as "[#Hshrκ Hq'']". solve_ndisj.
          iDestruct ("Hcloseq''2" with "Hq''") as "[Hq'' Hν]".
          iMod ("Hcloseq''" with "Hq''") as "Hβ3".
          iDestruct (ty_shr_mono with "[] Hshrκ") as "$".
          { iApply lft_intersect_mono. iApply "Hκ". iApply lft_incl_refl. } *)
          iAssert (|={⊤∖ ↑ghostsetN ∖ ↑ghostcellN}=> [†ν] ={↑lftN}=∗ &{κ(*β*)} (lc ↦∗: ty_own ty tid))%I with "[Hh]" as "> Hh".
          { iModIntro.
            iIntros "H†ν".
            (* iPoseProof (rebor (↑lftN) _ (κ ⊓ ν) (lc ↦∗: ty_own ty tid)%I with "LFT [] ") as "H". done.
            { iApply lft_intersect_incl_l. }
            iAssert ().
iMod (frac_bor_fake (λ q, (q' * q).[ν])%I with "LFT [Hν]") as "H". done. *)
            iMod (lft_incl_dead with "Hκs H†ν") as "H†"; first done. 
            (* iAssert ([†κ(*β*)] ∨ [†ν])%I with "[$H†ν]" as "H†".

            rewrite lft_dead_or.
            (* iMod (bor_fake with "LFT H†"). done.
            iMod (rebor *) *)
            iMod ("Hh" with "H†") as "H".
            done.
            (*by iMod (rebor (↑lftN) _ (β) (lc ↦∗: ty_own ty tid)%I with "LFT [] [H]") as "[$ _]".*) }
          (* iMod (bor_acc_atomic with "LFT Hown") as "[[>Hown Hclosec]|[H Hclosec]]". solve_ndisj.
          iMod ("Hclosec" with "[]"). *)
          (* iMod (lft_incl_acc with "[] Hβ3") as (q'0) "[Hqκ Hqclose]". solve_ndisj.
          { iApply lft_incl_glb. iApply "Hκ". iApply "Hβκ'". }
          iMod (bor_acc with "LFT Hown Hqκ") as "[> Hown Hclosec]". solve_ndisj. *)
          iDestruct (ty_shr_mono with "[] Hshrκ") as "$".
          { iApply lft_incl_trans. done. iApply lft_incl_refl. }
          iExists (Some (Some ν)).
          iFrame "∗#".
          iExists γ.
          iFrame "∗#".
          iExists q'0, (q' / 2)%Qp.
          iFrame "∗".
          iSplitL "Hown"; first by (iExists β; iFrame).
          by rewrite (comm _ q'0). }
        iMod ("Hclosec" with "Hinv'") as "$".
        iFrame "Hβ3".
      iMod ("Hcloses" with "[Hauth Hown' Hdead]") as "$".
      { iIntros "!> !>".
        iFrame.
        iExists (q'/2)%Qp, (q'' + q' / 2)%Qp.
        iFrame.
        by rewrite Qp_plus_assoc (Qp_plus_comm _ q'') -Qp_plus_assoc Qp_div_2 Qp_plus_comm Hq. }
      iModIntro.
      iExists l, (Vector.cons #lc Vector.nil).
      by iFrame "#∗". } }
    wp_let.
    iApply lifting.wp_pure_step_fupd. done.
    iMod "Hc".
    iIntros "!> !>".
    iMod "Hc".
    iDestruct "Hc" as "[Hshr > Hβ]".
    iMod ("Hclose" with "Hβ HL") as "HL".
    iIntros "!>".
    wp_let.
    wp_let.
    iApply (type_type _ _ _ [c ◁  box (&shr{β} ty)]
              with "[] LFT HE Hna HL HC [Hshr]"); last first.
    { by rewrite tctx_interp_singleton tctx_hasty_val. }
    iApply type_jump; solve_typing.
 
    }

    (* iApply type_deref; [solve_typing..|]. iIntros (n); simpl_subst. *)
    (* iApply type_plus.
    iApply (type_assign (&uniq{β} (ghostset α)) (ghostset α) (&uniq{β} (ghostset α)) _ _ [] n (!n + #1)).
    + apply solve_typing.
    iApply type_read.
    (* iApply type_assign; [|eapply (write_uniq _ _ β (ghostset α)); solve_typing|].
    solve_typing. *) *)
    iIntros (tid) "#LFT #HE Hna HL HC (_ & Hn & _)".
    rewrite !tctx_hasty_val.
    iDestruct (uniq_is_ptr with "Hn") as (ln) "%"; inversion H3; subst; clear H3.
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "(Hβ & HL & Hclose)"; [solve_typing..|].
    iMod (bor_acc with "LFT Hn Hβ") as "[H↦ Hclose']"; first solve_ndisj.
    iDestruct "H↦" as (vl) "[> H↦ Hn]".
    iDestruct "Hn" as (n) "[Hn > %]".
    inversion H3; subst; clear H4.
    rewrite !heap_mapsto_vec_singleton.
    wp_read.
    wp_op.
    wp_write.
    iDestruct "Hn" as (γ γc) "[#Hs [Hcinv Hcown]]".
    iMod (cinv_cancel with "Hcinv Hcown") as "> Hown"; first solve_ndisj.
    iMod (own_update _ _ (● (n+1 : mnat)%nat ⋅ _) with "Hown") as "[Hown _]".
    { apply auth_update_alloc.
      apply mnat_local_update.
      lia.
    }
    clear γc.
    iMod (cinv_alloc _ ghostcellN with "Hown") as (γc) "Hcinv".
    iMod ("Hclose'" with "[H↦ Hs Hcinv]") as "[Hn Hβ]".
    { iExists (#(n+1)::nil).
      rewrite heap_mapsto_vec_singleton.
      iFrame "∗".
      iIntros "!>".
      iExists (n + 1)%nat.
      iSplitL; last by (iPureIntro; do 3 f_equal; lia).
      iExists γ, γc.
      iFrame "#∗".
    }
    iMod ("Hclose" with "Hβ HL") as "HL". *)
    wp_let.
    iApply lifting.wp_pure_step_fupd. done.
    iMod "Hc".
    iIntros "!> !>".
    iMod "Hc".
    iDestruct "Hc" as "[Hshr > Hβ]".
    iMod ("Hclose" with "Hβ HL") as "HL".
    iIntros "!>".
    wp_let.
    wp_let.
    iApply (type_type _ _ _ [c ◁  box (&uniq{β} ty)]
              with "[] LFT HE Hna HL HC [Hshr]"); last first.
    { by rewrite tctx_interp_singleton tctx_hasty_val. }
    iApply type_jump; solve_typing.
  Qed.
 

  (* Program Definition ghostcell' (α : lft) (ty : type) :=
    tc_opaque
    {| ty_size := ty.(ty_size);
       ty_own tid vl :=
         ty.(ty_own) tid vl;
       ty_shr κ tid l :=
         (∃ β γ, κ ⊑ β ∗ &at{β, ghostcellN(*_invN*)}(ghostcell'_inv  tid l γ β α ty))%I |}.
  Next Obligation.
    iIntros (????) "H". by rewrite ty_size_eq.
  Qed.
  Next Obligation.
    iIntros (α ty E κ l tid q ?) "#LFT Hvl [Htok Htok']".
    (*iIntros (α ty E κ l tid q ?) "#LFT Hb Htok".*)
    (*iMod (bor_acc_cons with "LFT Hb Htok") as "[H Hclose]". done.
    iDestruct "H" as (vl) "[H↦ H]". (*try iDestruct "H" as ">[]".*)
    (* iDestruct "H" as ([|[[| |n]|]vl]) "[H↦ H]"; try iDestruct "H" as ">[]".*)
    iDestruct "H" as "Hown".
    iMod ("Hclose" $! ((∃ n:Z, l ↦ #n) ∗
            (l +ₗ 1) ↦∗: ty.(ty_own) tid) with "[] [-]")%I as "[H [Htok Htok']]".
    { iIntros "!> [Hn Hvl] !>". iDestruct "Hn" as (n') "Hn".
      iDestruct "Hvl" as (vl') "[H↦ Hvl]".
      iExists (#n'::vl'). rewrite heap_mapsto_vec_cons. iFrame. }
    { iNext. rewrite heap_mapsto_vec_cons. iDestruct "H↦" as "[Hn Hvl]".
      iSplitL "Hn"; eauto with iFrame. }
    iMod (bor_sep with "LFT H") as "[Hn Hvl]". done.*)
    (* iMod (bor_acc_cons with "LFT Hn Htok") as "[H Hclose]". done.*)
    iAssert ((q / 2).[κ] ∗ ▷ ∃ γ, ghostcell'_inv tid l γ κ α ty)%I with "[> -Htok]"
      as "[$ HQ]"; last first.
    { iDestruct "HQ" as (γ) "HQ".
      iFrame "Htok".
      iExists κ, γ.
      iSplitR. by iApply lft_incl_refl.
      iMod (bor_create _ κ with "LFT HQ") as "[HQ HQ']"; first done.
      iApply bor_share.
      solve_ndisj.
      iFrame "∗". }
      (* done.
      rewrite /ghostcell'_inv.
      simpl.
      destruct st as [[]|?].
      iApply bor_create.
      iDestruct "HQ" as "> ?".
      done.
      simpl in "HQ".
      done.

      iIntros "!> H !>". iNext. iDestruct "H" as (γ st) "(H & _ & _)". eauto.
      iExists κ. } *)
    (* iAssert ((q / 2).[κ] ∗ ▷ ∃ γ, refcell_inv tid l γ κ ty)%I with "[> -Hclose]"
      as "[$ HQ]"; last first.
    { iMod ("Hclose" with "[] HQ") as "[Hb $]".
      - iIntros "!> H !>". iNext. iDestruct "H" as (γ st) "(H & _ & _)". eauto.
      - iMod (bor_exists with "LFT Hb") as (γ) "Hb". done.
        iExists κ, γ. iSplitR. by iApply lft_incl_refl. by iApply bor_na. }
    clear dependent n. iDestruct "H" as ([|n|n]) "Hn"; try lia.*)
    iFrame. iMod (own_alloc (● None)) as (γ) "Hst". done. iExists γ, None. by iFrame.
    (* - iMod (lft_create with "LFT") as (ν) "[[Htok1 Htok2] #Hhν]". done.
      iMod (own_alloc (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp(*, n*))))) as (γ) "Hst".
      { by apply auth_auth_valid. }
      iApply (fupd_mask_mono (↑lftN)); first done.
      iMod (rebor _ _ (κ ⊓ ν) with "LFT [] Hvl") as "[Hvl Hh]". done.
      { iApply lft_intersect_incl_l. }
      iDestruct (lft_intersect_acc with "Htok' Htok1") as (q') "[Htok Hclose]".
      iMod (ty_share with "LFT Hvl Htok") as "[Hshr Htok]". done.
      iDestruct ("Hclose" with "Htok") as "[$ Htok]".
      (*iExists κ.*)
      iExists γ, (Some ()). simpl.
      rewrite /ghostcell'_inv.
      iFrame "Hst".
      iFrame "Hst Hshr".
      iSplitR "Htok2"; last by iExists _; iFrame; rewrite Qp_div_2.
      iIntros "!> !> Hν". iMod ("Hhν" with "Hν") as "Hν". iModIntro. iNext. iMod "Hν".
      iApply fupd_mask_mono; last iApply "Hh". done. rewrite -lft_dead_or. auto.
    - iMod (own_alloc (● (refcell_st_to_R $ Some (static, true, (1/2)%Qp, n)))) as (γ) "Hst".
      { by apply auth_auth_valid. }
      iFrame "Htok'". iExists γ, _. iFrame. iSplitR.
      { rewrite -step_fupd_intro. auto. set_solver+. }
      iSplitR; [|done]. iExists (1/2)%Qp. rewrite Qp_div_2. iSplitR; [done|].
      iApply lft_tok_static.*)
  Qed.
  Next Obligation.
    iIntros (??????) "#Hκ H". iDestruct "H" as (β γ) "[#??]".
    iExists _, _. iFrame. iApply lft_incl_trans; auto.
  Qed.

  (* Global Instance ghostcell_inv_type_ne n l γ β α :
    Proper (type_dist2 n ==> dist n ==> dist n) (ghostcell'_inv l γ β α).
  Proof.
    solve_proper_core
      ltac:(fun _ => exact: type_dist2_S || f_type_equiv || f_contractive || f_equiv).
  Qed. *)

  (* Global Instance ghostcell'_inv_ne l γ β ty α : NonExpansive (λ tid, ghostcell'_inv tid l γ β ty α).
  Proof.
    apply _.
  Qed. *)


  Global Instance ghostcell'_wf α `{!TyWf ty} : TyWf (ghostcell' α ty) :=
    { ty_lfts := (*ty.(ty_lfts)*)[α]; ty_wf_E := (*ty.(ty_wf_E)*)[] }.

  Global Instance ghostcell'_type_ne α : TypeNonExpansive (ghostcell' α).
  Proof.
    constructor;
      solve_proper_core ltac:(fun _ => exact: type_dist2_S || (eapply ghostcell'_inv_type_ne; try reflexivity) ||
                                              f_type_equiv || f_contractive || f_equiv).
  Qed.

  Global Instance ghostcell'_ne α : NonExpansive (ghostcell' α).
  Proof.
    constructor; solve_proper_core ltac:(fun _ => (eapply ty_size_ne; try reflexivity) || f_equiv).
  Qed.

  Global Instance ghostcell'_mono E L : Proper (eqtype E L ==> subtype E L) (ghostcell' α).
  Proof.
    (* TODO : this proof is essentially [solve_proper], but within the logic.
              It would easily gain from some automation. *)
    iIntros (α ty1 ty2 EQ qL) "HL". generalize EQ. rewrite eqtype_unfold=>EQ'.
    iDestruct (EQ' with "HL") as "#EQ'".
    iDestruct (ghostcell'_inv_proper with "HL") as "#Hty1ty2"; first done.
    iDestruct (ghostcell'_inv_proper with "HL") as "#Hty2ty1"; first by symmetry.
    iIntros "!# #HE". iDestruct ("EQ'" with "HE") as "(% & #Hown & #Hshr)".
    iSplit; [|iSplit; iIntros "!# * H"].
    - iPureIntro. simpl. congruence.
    - simpl; by iApply "Hown".
    - simpl. iDestruct "H" as (a γ) "[Ha H]". iExists a, γ. iFrame.
      iApply at_bor_iff; last done. iNext; iAlways; iSplit; iIntros "H".
      by iApply "Hty1ty2". by iApply "Hty2ty1".
  Qed.

  Lemma ghostcell'_mono' E L ty1 ty2 α :
    eqtype E L ty1 ty2 → subtype E L (ghostcell' α ty1) (ghostcell' α ty2).
  Proof. eapply ghostcell'_mono. Qed.
  Global Instance ghostcell'_proper E L : Proper (eqtype E L ==> eqtype E L) (ghostcell' α).
  Proof. by split; apply ghostcell'_mono. Qed.
  Lemma ghostcell'_proper' E L ty1 ty2 α :
    eqtype E L ty1 ty2 → eqtype E L (ghostcell' α ty1) (ghostcell' α ty2).
  Proof. eapply ghostcell'_proper. Qed.

  Hint Resolve ghostcell'_mono' ghostcell'_proper' : lrust_typing.

  (* Global Instance ghostcell_mono : Proper (lctx_lft_eq E L ==> subtype E L) ghostcell := _.

  Global Instance ghostcell_equiv : Proper (lctx_lft_eq E L ==> eqtype E L) ghostcell := _. *)



  Global Instance ghostcell'_send α ty :
    Send ty → Send (ghostcell' α ty).
  Proof. by unfold ghostcell', Send. Qed.

  Global Instance ghostcell'_sync α ty :
    Send ty → Sync ty → Sync (ghostcell' α ty).
  Proof.
    intros Hsend Hsync ????.
    solve_proper_prepare.
    do 5 f_equiv.
    unfold ghostcell'_inv.
    rewrite at_bor_proper; first done.
    do 8 f_equiv; last first.
    { by (iSplit; iIntros; by iApply Hsend). }
    do 10 f_equiv; last first.
    { by (iSplit; iIntros; by iApply Hsync). }
    do 6 f_equiv.
    iSplit; iIntros; by iApply Hsend.
  Qed.

  Definition ghostset'_inv (*(l : loc) (γ : gname)*) (α : lft) : iProp Σ :=
    (∃ γc (st : ghostcell'_st), singleton_own α γc ∗ own γc (● (ghostcell'_st_to_R st)) ∗
              ([∗ map] o ∈ omap id st, ∃ q', ⌜((o.2) + q')%Qp = 1%Qp⌝ ∗ (q').[o.1.1])(* ∗
      match st return _ with
      | None =>
        (* Not borrowed. *)
        True
      | Some (ν, rw, q) =>
        (*∃ γc, own γc (◯ (ghostcell'_st_to_R (Some ((ν, rw), q)))) ∗*)
        (*(1.[ν] ={↑lftN,∅}▷=∗ _) ∗*)
        (∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν])(* ∗
        if rw then (* Mutably borrowed. *) True
        else       (* Immutably borrowed. *) ty.(ty_shr) (β ⊓ ν) tid l*)
      end*))%I.

  (* Global Instance refcell_inv_ne : NonExpansive (ghostset'_inv).
  Proof.
    apply _.
  Qed.

  Lemma refcell_inv_proper E L ty1 ty2 q :
    eqtype E L ty1 ty2 →
    llctx_interp L q -∗ ∀ tid l γ α, □ (elctx_interp E -∗
    refcell_inv tid l γ α ty1 -∗ refcell_inv tid l γ α ty2).
  Proof.
    (* TODO : this proof is essentially [solve_proper], but within the logic. *)
    (*             It would easily gain from some automation. *)
    rewrite eqtype_unfold. iIntros (Hty) "HL".
    iDestruct (Hty with "HL") as "#Hty". iIntros "* !# #HE H".
    iDestruct ("Hty" with "HE") as "(% & #Hown & #Hshr)".
    iAssert (□ (&{α}((l +ₗ 1) ↦∗: ty_own ty1 tid) -∗
                &{α}((l +ₗ 1) ↦∗: ty_own ty2 tid)))%I as "#Hb".
    { iIntros "!# H". iApply bor_iff; last done.
      iNext; iAlways; iSplit; iIntros "H"; iDestruct "H" as (vl) "[Hf H]"; iExists vl;
      iFrame; by iApply "Hown". }
    iDestruct "H" as (st) "H"; iExists st;
      iDestruct "H" as "($&$&H)"; destruct st as [[[[ν rw] q' ] n]|]; try done;
      last by iApply "Hb".
    iDestruct "H" as "(Hh & $ & H)". iSplitL "Hh".
    { iIntros "Hν". iMod ("Hh" with "Hν") as "Hh". iModIntro. iNext.
      iMod "Hh". by iApply "Hb". }
    destruct rw; try done. by iApply "Hshr".
  Qed. *)

  (* Idea: invariant state just holds None or
           Some ((to_agree (ν, true), q), P) or Some ((to_agree (ν, false), q), P).
     If None, there is no sharing and we hold cinv_own γc 1.
     If Some((to_agree(ν, false), q), P),
     we have a shared borrow at the shared lifetime ν, and we hold
        (1.[ν] ={↑lftN,∅}▷=∗ cinv_own γc 1 ∗ P) and cinv_own γc q.
     If Some((to_agree (ν, true), q), P),
     we have a unique borrow at the exclusive lifetime ν, and we hold
        (1.[ν] ={↑lftN,∅}▷=∗ cinv_own γc 1 ∗ P) and cinv_own γc q.

     Want:
       If None, no sharing, have ∃ qc, cinv_own γc qc.
       If Some(to_agree(ν, P), q), have ∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗ (q').[ν] and
                                        (1.[ν] ={↑lftN,∅}▷=∗ P) and cinv_own γc 1

     The whole thing is a cancelable invariant designed such that without cinv_own γc 1,
     you cannot change the state.  So, it can only protect unique state in P, since q=1
     is the only time the protected state will be updatable.
  *)
  Program Definition ghostset' (α : lft) :=
    tc_opaque
    {| ty_size := 0;
       ty_own tid vl :=
         (⌜vl = []⌝ ∗ ∃ γc st, singleton_own α γc ∗ (*cinv ghostcellN γc ( *)(*∃ (*γ *)st,*)
          own γc (● (ghostcell'_st_to_R st)) ∗
          ([∗ map] o ∈ omap id st,
           match o return _ with
           | (ν, true, _) => (*(∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗ (q').[ν]*)(*(1).[ν]*)True%I
           | _ => False%I
           end)%I(*) ∗ cinv_own γc 1*))%I;
         (*∃ γc v rw q, singleton_own α γc ∗
                      own γc (● (ghostcell'_st_to_R (Some ((ν, rw), q)))) ∗

                            (cinv ghostcellN γc (own γ (● n)) ∗ cinv_own γc q)

         ty.(ty_own) tid vl;*)
       ty_shr κ tid l :=
         (∃ β, κ ⊑ β ∗ &at{β, ghostcellN(*_invN*)}(ghostset'_inv α))%I |}.
  (* Lemma bi.later_intuitionistically_2
  Lemma bi_later_intuitionistically_1 : ◇ <affine> *)
  Set Printing All.
  Next Obligation. by iIntros (??[|]) "[% ?]". Qed.
  Next Obligation.
    iIntros (α E κ l tid q ?) "#LFT Hvl [Htok Htok']".
    iMod (bor_exists with "LFT Hvl") as (vl) "Hvl"; first done.
    iMod (bor_sep with "LFT Hvl") as "[Hvl Hset]"; first done.
    iMod (bor_sep with "LFT Hset") as "[Hp Hset]"; first done.

    (* iMod (bor_exists with "LFT Hset") as (γc) "Hset"; first solve_ndisj.
    iMod (bor_sep with "LFT Hset") as "[Hsing Hset]"; first done.
    iMod (bor_persistent with "LFT Hsing Htok'") as "[> #Hsing Htok']"; first solve_ndisj. *)
    iFrame.
    iExists κ.
    iSplitR. by iApply lft_incl_refl.
    iApply bor_share. solve_ndisj.
    destruct o.
    done.
    (* rewrite /ghostset'_inv.
    iFrame "#".
    done.
    iSpi
    rewrite /ghostset'_inv.
    iMod (bor_acc_cons with "LFT Hset Htok'") as "[> H Hclose]"; first done.
    iAssert ((q / 2).[κ] ∗ ▷ (ghostset'_inv α))%I with "[> -Htok]"
      as "[$ HQ]"; last first.
    { (*iDestruct "HQ" as (st γc) "HQ".*)
      iFrame "Htok".
      (* iMod (own_alloc (● (ghostcell'_st_to_R None))) as (γc) "H". done. *)
      (* iMod (lft_alloc_name γc with "LFT") as () "[#Hsing [Htok #Hα]]"; first done. (* "[% [Htok #Hα]]"; first done.*) *)

      iExists κ(*, γc*).
      iSplitR. by iApply lft_incl_refl.
      iMod (bor_create _ κ with "LFT HQ") as "[HQ HQ']"; first done.
      iApply bor_share.
      solve_ndisj.
      iFrame "∗". }
    iDestruct "H" as (st) "H". (*try iDestruct "H" as ">[]".*)

    (*iDestruct "H" as ([st|]) "H"; last first. (*try iDestruct "H" as ">[]".*)*)
    - iDestruct ("Hclose" $! ((own γc (● (ghostcell'_st_to_R (None)))))%I with "[] [-]")%I as "H".
    { iIntros "!> Hν". 
      by iExists None. }
    { by iIntros "!>". }
    iMod "H" as "[H Htok]".
    iFrame.
    iMod (bor_acc_atomic_strong with "LFT H") as "[H|H]"; first done.
    + iDestruct "H" as (κ') "(#Hκ' & H1 & H2)".
    iExists None, γc.
    iFrame "#".
    iFrame "H1".
    iSpecialize ("H2" $! (own γc (● (ghostcell'_st_to_R None)))%I).
    iSpecialize ("H2" with "[]").
    { iIntros "!> Hf H".
      by iFrame. }
    
      
    iApply (bor_persistent with "LFT [H2]").
    iModIntro.
    iApply ("H2" with "[]").
    iSplitL; last done.

    iExists (Some ((*ν*)κ, false, (1/2)%Qp(*, n*))), γc.

    iExists ().
    iMod (lft_alive with "LFT H").
    iMod (lft_eternalize with "Htok") as "#Hκ'".
    iPoseProof (bor_shorten with "Hκ' H") as "H".
    iA
    iMod (bor_persistent with "LFT H Htok").
    apply _.
    iIntros "!> !>".
    iExists None, γc.
    iFrame "∗#".
      admit. }
    iFrame "H".
    done.
      done.
      iIntros "!> !>".
      done.
    
    destruct st as [|st]; last first.
    - iDestruct ("Hclose" $! ((own γc (● None)))%I with "[] [-]")%I as "H".

      iExists γc, None. iFrame.

    iDestruct ("Hclose" $! ((∃ st: ghostcell'_st, own γc (● (ghostcell'_st_to_R st))))%I with "[] [-]")%I as "H".
    { iIntros "!> Hν". iMod ("Hhν" with "Hν") as "Hν". iModIntro. iNext. iMod "Hν".

      iIntros "!> !> Hν". iMod ("Hhν" with "Hν") as "Hν". iModIntro. iNext. iMod "Hν".
      iApply fupd_mask_mono; last iApply "Hh". done. rewrite -lft_dead_or. auto.

      iIntros "!> Hst !>". iDestruct "Hst" as (st') "Hst".
      (*iDestruct "Hvl" as (vl') "[H↦ Hvl]".*)
      iExists (Some ((*ν*)κ, false, (1/2)%Qp(*, n*))).
      i

    iExists (
      iExists (#n'::vl'). rewrite heap_mapsto_vec_cons. iFrame. }

    { iIntros "!>".
    iDestruct "Hclose" as "> Hclose".
            (l +ₗ 1) ↦∗: ty.(ty_own) tid) with "[] [-]")%I as "[H [Htok Htok']]".


    iMod 


    iMod (bor_sep with "LFT Hset") as "[Hshr Hown]"; first solve_ndisj.
    iMod (bor_combine with "LFT Hshr Hown") as "Hown"; first solve_ndisj.

    iMod (bor_persistent with "LFT Hown Hκ") as "[> % $]"; first solve_ndisj.

    iMod (bor_exists with "LFT Hset") as (γc) "Hset"; first done.
    iMod (bor_sep with "LFT Hset") as "[Hsing Hset]"; first done.

    iMod (bor_exists with "LFT Hvl") as (vl) "Hown"; first solve_ndisj.
    iIntros (α E κ l tid q ?) "#LFT Hvl [Htok Htok']".
    iMod (bor_exists with "LFT Hown") as (vl) "Hown"; first solve_ndisj.
    iMod (bor_sep with "LFT Hown") as "[Hshr Hown]"; first solve_ndisj.
    iMod (bor_exists with "LFT Hown") as (n) "Hown"; first solve_ndisj.
    (* iMod (bor_exists with "LFT Hown") as (γ) "Hown"; first solve_ndisj. *)
    iMod (bor_sep with "LFT Hown") as "[Hghost Hown]"; first solve_ndisj.
    iMod (bor_exists with "LFT Hghost") as (γ) "Hghost"; first solve_ndisj.
    iMod (bor_exists with "LFT Hghost") as (γc) "Hghost"; first solve_ndisj.
    (* iMod (bor_sep with "LFT Hghost") as "[Hsing Hghost]"; first solve_ndisj. *)
    (* iMod (bor_persistent with "LFT Hown Hκ") as "[> % Hκ]"; first solve_ndisj. *)
    (* iMod (bor_persistent with "LFT Hsing Hκ") as "[> #Hs $]"; first solve_ndisj. *)
    iMod (bor_persistent with "LFT Hown Hκ") as "[> % $]"; first solve_ndisj.
    subst.
    iMod (bor_combine with "LFT Hshr Hghost") as "Hown"; first solve_ndisj.
    iExists n, γ, γc.
    by iApply (bor_fracture with "LFT"); first solve_ndisj.

    (*iIntros (α ty E κ l tid q ?) "#LFT Hb Htok".*)
    (*iMod (bor_acc_cons with "LFT Hb Htok") as "[H Hclose]". done.
    iDestruct "H" as (vl) "[H↦ H]". (*try iDestruct "H" as ">[]".*)
    (* iDestruct "H" as ([|[[| |n]|]vl]) "[H↦ H]"; try iDestruct "H" as ">[]".*)
    iDestruct "H" as "Hown".
    iMod ("Hclose" $! ((∃ n:Z, l ↦ #n) ∗
            (l +ₗ 1) ↦∗: ty.(ty_own) tid) with "[] [-]")%I as "[H [Htok Htok']]".
    { iIntros "!> [Hn Hvl] !>". iDestruct "Hn" as (n') "Hn".
      iDestruct "Hvl" as (vl') "[H↦ Hvl]".
      iExists (#n'::vl'). rewrite heap_mapsto_vec_cons. iFrame. }
    { iNext. rewrite heap_mapsto_vec_cons. iDestruct "H↦" as "[Hn Hvl]".
      iSplitL "Hn"; eauto with iFrame. }
    iMod (bor_sep with "LFT H") as "[Hn Hvl]". done.*)
    (* iMod (bor_acc_cons with "LFT Hn Htok") as "[H Hclose]". done.*)
    iAssert ((q / 2).[κ] ∗ (ghostset'_inv α))%I with "[> -Htok]"
      as "[$ HQ]"; last first.
    { (*iDestruct "HQ" as (st γc) "HQ".*)
      iFrame "Htok".
      (* iMod (own_alloc (● (ghostcell'_st_to_R None))) as (γc) "H". done. *)
      (* iMod (lft_alloc_name γc with "LFT") as () "[#Hsing [Htok #Hα]]"; first done. (* "[% [Htok #Hα]]"; first done.*) *)

      iExists κ(*, γc*).
      iSplitR. by iApply lft_incl_refl.
      iMod (bor_create _ κ with "LFT HQ") as "[HQ HQ']"; first done.
      iApply bor_share.
      solve_ndisj.
      iFrame "∗". }
      (* done.
      rewrite /ghostcell'_inv.
      simpl.
      destruct st as [[]|?].
      iApply bor_create.
      iDestruct "HQ" as "> ?".
      done.
      simpl in "HQ".
      done.

      iIntros "!> H !>". iNext. iDestruct "H" as (γ st) "(H & _ & _)". eauto.
      iExists κ. } *)
    (* iAssert ((q / 2).[κ] ∗ ▷ ∃ γ, refcell_inv tid l γ κ ty)%I with "[> -Hclose]"
      as "[$ HQ]"; last first.
    { iMod ("Hclose" with "[] HQ") as "[Hb $]".
      - iIntros "!> H !>". iNext. iDestruct "H" as (γ st) "(H & _ & _)". eauto.
      - iMod (bor_exists with "LFT Hb") as (γ) "Hb". done.
        iExists κ, γ. iSplitR. by iApply lft_incl_refl. by iApply bor_na. }
    clear dependent n. iDestruct "H" as ([|n|n]) "Hn"; try lia.*)
    (* iMod (own_alloc (● None)) as (γ) "Hst". done. *)
    iMod (bor_exists with "LFT Hvl") as (vl) "Hvl"; first done.
    iMod (bor_sep with "LFT Hvl") as "[Hvl Hset]"; first done.
    iMod (bor_sep with "LFT Hset") as "[Hp Hset]"; first done.
    iMod (bor_exists with "LFT Hset") as (γc) "Hset"; first done.
    iMod (bor_sep with "LFT Hset") as "[Hsing Hset]"; first done.
    iMod (bor_persistent with "LFT Hsing Htok'") as "[>#Hsing Htok']"; first solve_ndisj.
    iMod (bor_sep with "LFT Hset") as "[Hinv Hset]"; first done.
    iMod (bor_persistent with "LFT Hinv Htok'") as "[#Hinv Htok']"; first solve_ndisj.
    iMod (lft_create with "LFT") as (ν) "[[Htok1 Htok2] #Hhν]". done.
    iMod (bor_acc with "LFT Hset Htok'") as "[H Hclose]"; first done.
    iPoseProof (cinv_open (*E*)lftE with "Hinv [H]") as "Hc"; first done. iFrame.
    iMod (own_alloc (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp(*, n*))))) as (γ) "Hst".
      { by apply auth_auth_valid. }
      iApply (fupd_mask_mono (↑lftN)); first done.
      iDestruct ("Hc" with "[]") as "Hc".
      iMod "Hc".
      iAssert ().
    iSpecialize ("Hc" $! γ).
    iDestruct "H" as (γc) "[> #Hsing [#Hinv > Hown]]".
    iPoseProof (cinv_open E with "Hinv [Hown]") as "Hc"; first done. iFrame.
    iMod "Hc".
    iMod (cinv_open with "> Hinv").
    iMod (own_update γc (● ghostcell'_st_to_R st) (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp))) with "Hown").
    
    (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp(*, n*))))) as "Hst".

      (* iMod (own_alloc (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp(*, n*))))) as (γ) "Hst".
      { by apply auth_auth_valid. } *)
    iMod (own_update _ _ (ghostcell'_st_to_R (Some (ν, false, (1/2)%Qp))) with "Hset"). (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp(*, n*))))) as (γ) "Hst".
      { by apply auth_auth_valid. } *)

      (*iApply (fupd_mask_mono (↑lftN)); first done.
      iMod (rebor _ _ (κ ⊓ ν) with "LFT [] Hset") as "[Hset Hh]". done.
      { iApply lft_intersect_incl_l. }
      iDestruct (lft_intersect_acc with "Htok' Htok1") as (q') "[Htok Hclose]".
      (* iMod (ty_share with "LFT Hvl Htok") as "[Hshr Htok]". done. *)
      iDestruct ("Hclose" with "Htok") as "[$ Htok]".
    iMod (bor_acc_cons with "LFT Hset Htok'") as "[> H Hclose]"; first done.
    iDestruct "H" as (st γc) "[#Hsing Hown]".
    iMod (own_update (ghostcell'_st_to_R (Some (ν, false, (1/2)%Qp))) with "Hown"). (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp(*, n*))))) as (γ) "Hst".
      { by apply auth_auth_valid. } *)(*

    iMod 
    rewrite /ghostset'_inv.
    iMod (lft_create with "LFT") as (ν) "[[Htok1 Htok2] #Hhν]". done.
      (* iMod (own_alloc (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp(*, n*))))) as (γ) "Hst".
      { by apply auth_auth_valid. } *)
      iApply (fupd_mask_mono (↑lftN)); first done.
      iMod (rebor _ _ (κ ⊓ ν) with "LFT [] Hset") as "[Hset Hh]". done.
      { iApply lft_intersect_incl_l. }
      iFrame "Htok'".
      rewrite /ghostset'_inv.
      iExists st, γc.

    iMod (bor_persistent with "LFT Hp Htok'") as "[>% Htok']"; first solve_ndisj.
    iMod (bor_exists with "LFT Hset") as (st) "Hset"; first done.
    iMod (bor_exists with "LFT Hset") as (γc) "Hset"; first done.
    iMod (bor_sep with "LFT Hset") as "[Hst Hset]"; first done.
    iMod (bor_persistent with "LFT Hst Htok'") as "[>#Hsing Htok']"; first solve_ndisj.
    iMod (lft_create with "LFT") as (ν) "[[Htok1 Htok2] #Hhν]". done.
      (* iMod (own_alloc (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp(*, n*))))) as (γ) "Hst".
      { by apply auth_auth_valid. } *)
      iApply (fupd_mask_mono (↑lftN)); first done.
      iMod (rebor _ _ (κ ⊓ ν) with "LFT [] Hset") as "[Hset Hh]". done.
      { iApply lft_intersect_incl_l. }
      iFrame "Htok'".
      rewrite /ghostset'_inv.
      iExists st, γc.
      iFrame "#".
      iMod (bor_share).
      
      ν.


      iMod (rebor _ _ (κ ⊓ ν) with "LFT [] Hvl") as "[Hvl Hh]". done.
      { iApply lft_intersect_incl_l. }
      iDestruct (lft_intersect_acc with "Htok' Htok1") as (q') "[Htok Hclose]".
      (* iMod (ty_share with "LFT Hvl Htok") as "[Hshr Htok]". done. *)
      iDestruct ("Hclose" with "Htok") as "[$ Htok]".
    iFrame.
    iExists st, γc.
    iMod (bor_acc with "LFT Hset Htok").
      (*iExists κ.*)
      iExists γ, (Some ()). simpl.
      rewrite /ghostcell'_inv.
      iFrame "Hst".


    iMod (bor_acc with "LFT Hset").
    iFrame "#".
    iFrame "Hst".
    iMod (bor_persistent with "LFT Hset Htok'") as "[>Hsing Htok']"; first solve_ndisj.
    iFrame.
    rewrite /ghostset'_inv.
    iExists None, γc. iFrame.
    simpl.
    (* - iMod (lft_create with "LFT") as (ν) "[[Htok1 Htok2] #Hhν]". done.
      iMod (own_alloc (● (ghostcell'_st_to_R $ Some (ν, false, (1/2)%Qp(*, n*))))) as (γ) "Hst".
      { by apply auth_auth_valid. }
      iApply (fupd_mask_mono (↑lftN)); first done.
      iMod (rebor _ _ (κ ⊓ ν) with "LFT [] Hvl") as "[Hvl Hh]". done.
      { iApply lft_intersect_incl_l. }
      iDestruct (lft_intersect_acc with "Htok' Htok1") as (q') "[Htok Hclose]".
      iMod (ty_share with "LFT Hvl Htok") as "[Hshr Htok]". done.
      iDestruct ("Hclose" with "Htok") as "[$ Htok]".
      (*iExists κ.*)
      iExists γ, (Some ()). simpl.
      rewrite /ghostcell'_inv.
      iFrame "Hst".
      iFrame "Hst Hshr".
      iSplitR "Htok2"; last by iExists _; iFrame; rewrite Qp_div_2.
      iIntros "!> !> Hν". iMod ("Hhν" with "Hν") as "Hν". iModIntro. iNext. iMod "Hν".
      iApply fupd_mask_mono; last iApply "Hh". done. rewrite -lft_dead_or. auto.
    - iMod (own_alloc (● (refcell_st_to_R $ Some (static, true, (1/2)%Qp, n)))) as (γ) "Hst".
      { by apply auth_auth_valid. }
      iFrame "Htok'". iExists γ, _. iFrame. iSplitR.
      { rewrite -step_fupd_intro. auto. set_solver+. }
      iSplitR; [|done]. iExists (1/2)%Qp. rewrite Qp_div_2. iSplitR; [done|].
      iApply lft_tok_static.*)*)
  Qed.
  Next Obligation.
    iIntros (?????) "#Hκ H". iDestruct "H" as (β) "[#??]".
    iExists _. iFrame. iApply lft_incl_trans; auto.
    (* iIntros (??????) "#Hκ H". iDestruct "H" as (β γ) "[#??]".
    iExists _, _. iFrame. iApply lft_incl_trans; auto. *)
  Qed.

        (* (∀ (γc : gname) ν, singleton_own α γc -∗ own γc (◯ (to_agree ν) : authR (optionUR (agreeR lftC))) -∗
                 (1.[ν] ={↑lftN,∅}▷=∗ &{β}(l ↦∗: ty.(ty_own) tid)) ∗
                 (∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν])) ∗
        if rw then (* Mutably borrowed. *) True
        else       (* Immutably borrowed. *) ty.(ty_shr) (α(* ⊓ β*)) tid l
      end)%I. *)
 

  (* Type definition:

     Owned 

  *)
  Global Instance ghostset'_wf α (*`{!TyWf ty}*) : TyWf (ghostset' (*ty*)α) :=
    { ty_lfts := (*ty.(ty_lfts)*)[α]; ty_wf_E := (*ty.(ty_wf_E)*)[] }.

  (* Global Instance ghostset_type_ne : TypeNonExpansive ghostset.
  Proof. solve_type_proper. Qed. *)

  Global Instance ghostset'_ne : NonExpansive ghostset'.
  Proof.
    solve_proper.
  Qed.

  Global Instance ghostset'_send α:
    Send (ghostset' α).
  Proof. done. Qed.

  Global Instance ghostset'_sync α :
    Sync (ghostset' α).
  Proof. done. Qed.

  Definition ghostset'_new (call_once : val) (R_F : type) : val :=
    funrec: <> [(*"n";*)"f"] :=
      let: "call_once" := call_once in
      let: "n" := new (#0::nil) in
      (*letalloc: "n" <- (*!#0*) in*)
      letcall: "r" := "call_once" ["f";"n"]%E in
      letalloc: "r'" <-{ R_F.(ty_size)} !"r" in
      delete [ #R_F.(ty_size); "r"];;
      (* delete [ #1; "n"];; *)
      (*letcall: "r" := *)(*return: ["call_once" ["f";#0]]%E*)(*in
      return: ["r"]*)
      (*(*if: !"n" ≤ #-1 then (panic [])
      else*)
      let: "r" := "f" [(*"n"*)#0] in*)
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
    iMod (lctx_lft_alive_tok (ϝ ⊓ lft_intersect_list ϝl) with "HE HL") as (qϝf) "(Hϝf & HL & Hclosef)"; [solve_typing..|].
    iMod (own_alloc (● (ghostcell'_st_to_R ∅))) as (γc) "Hown".
    { by apply auth_auth_valid. }
    iMod (lft_alloc_name γc with "LFT") as (α) "[#Hsing [Htok #Hα]]"; first done.
    iDestruct (lft_intersect_acc with "Htok Hϝf") as (?) "[Hαϝ Hcloseα]".
    wp_let.
    rewrite !tctx_hasty_val.
    iApply (type_call_iris _ [α; ϝ ⊓ lft_intersect_list ϝl] α [_;_]  _ _ _ _ with "LFT HE Hna [Hαϝ] Hf [Hn Henv Hown]"); try solve_typing.
    + rewrite /=.
      by rewrite right_id.
    + rewrite /= right_id !tctx_hasty_val ownptr_uninit_own.
      iFrame.
      rewrite ownptr_own.
      iDestruct "Hn" as (l vl) "(% & Hl & Hfree)".
      iExists l, vl.
      iFrame "%".
      subst.
      simpl.
      iFrame.
      iSplit; first by refine (match vl with Vector.nil => _ end).
      eauto.
    + iIntros (r) "Hna Hf Hown".
      simpl_subst.
      iDestruct ("Hcloseα" with "[Hf]") as "[Htok Hf]"; first by rewrite right_id.
      iMod ("Hclosef" with "Hf HL") as "HL".
      wp_let.
      iApply (type_type _ _ _ [ r ◁ box R_F ]
            with "[] LFT HE Hna HL Hc"); try solve_typing; last by rewrite !tctx_interp_singleton tctx_hasty_val.
      iApply type_letalloc_n; [solve_typing..|].
      iIntros (r').
      simpl_subst.
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.
  Qed. *)
End  ghostcell'.


(* Lemma cinv_equiv  `{typeG Σ, cinvG Σ, singletonG Σ} E P N q l (κ : lft) (α : lft) : lftE ⊆ E → lft_ctx -∗ &{κ}(l ↦∗: P) -∗ (q).[κ] ={E}=∗ ∃ γc, &frac{κ}(λ q : Qp, (∃ P' : iProp Σ, □ ▷ ((l ↦∗: P) ↔ P') ∗ inv N (P' ∨ ∃ γ : gname, singleton_own α γ ∗ ((cinv_own γ 1 ∗ (∃ q' : Qp, cinv_own γc q)) ∨ cinv_own γc 1))) ∗ cinv_own γc q) ∗ (q).[κ]%I.
Proof.
  iIntros (HE) "#LFT H Hκ".
  iMod (own_alloc (H := cinv_inG) 1%Qp) as (γc) "Hγc"; first done.
  iExists γc.
  iMod (bor_acc_strong with "LFT H Hκ") as (κ') "(#Hκκ' & HP & Hbor)"; first solve_ndisj.
  iPoseProof ("Hbor" $! ((λ q0 : Qp, (∃ P' : iProp Σ,
                                         ⌜Timeless P'⌝ ∧
                  □ ▷ (l ↦∗: P ↔ P')
                  ∗ (*inv N*)
                      (P'
                       ∨ (∃ γ : gname,
                            singleton_own α γ
                            ∗ (cinv_own γ 1 ∗ (∃ _ : Qp, cinv_own γc q0) ∨ cinv_own γc 1)))) ∗ cinv_own γc q0) 1%Qp))%I as "Hbor'".
  iMod (inv_alloc N _ ((l ↦∗: P) ∨ (∃ γ : gname,
                                     singleton_own α γ
                                     ∗ (cinv_own γ 1 ∗ (∃ _ : Qp, cinv_own γc 1)
                                        ∨ cinv_own γc 1))) with "[> HP]")%I as "#Hinv".
  { iModIntro.
    iFrame "HP". }
  iSpecialize ("Hbor'" with "[]").
  { iIntros "!> HP Hdead".
    iDestruct "HP" as "[HP1 > HP2]".
    iDestruct "HP1" as (P') "(> % & #HP1 & HP1')".
    iDestruct "HP1" as "[HP10 HP11]".
    (* iMod (inv_open with "Hinv").
    cbv.
    intros
    
    reflexivity.
    done.
    cbn.
    cbv.
    intros.
    cbn.
    iModIntro.
    iDestruct "HP1" as "#HP1".
    iIntros.*)
    (* iDestruct "HP1'". *)
    iIntros "!> !>".
    iDestruct "HP10" as "# HP10".
    iDestruct "HP11" as "# HP11".
    iDestruct "HP1'" as "[HP1'|HP1']".
    { iMod ("HP11" with "[HP1']").
  }
  rewrite /cinv_own.
  iSpecialize ("Hbor'" with "[Hinv $Hγc]").
  { iNext.
    iExists (l ↦∗: P)%I.
    iSplitR; first (iIntros "!>!>"; iSplit; iIntros; iFrame).
    iFrame "#". }
  iMod "Hbor'" as "[Hbor' $]".
  rewrite /cinv_own.
  iApply (bor_fracture with "LFT [Hbor']"); first solve_ndisj.
  by iApply bor_shorten.

  iApply (bor_fracture.

  iAssert (&{κ}
            ((λ q0 : Qp,
               (∃ P' : iProp Σ,
                  □ ▷ (l ↦∗: P ↔ P')
                  ∗ inv N
                      (P'
                       ∨ (∃ γ : gname,
                            singleton_own α γ
                            ∗ (cinv_own γ 1 ∗ (∃ _ : Qp, cinv_own γc q0) ∨ cinv_own γc 1))))
               ∗ cinv_own γc q0) 1%Qp))%I with "[Hγc]" as "Hbor".
  { iExists (l ↦∗: P)%I. iApply bor_proper.

  iMod (). *)
  

Global Instance cinv_own_fractional' `{cinvG Σ, singletonG Σ} (α : lft) :
  Fractional (λ q, ∃ γ, (singleton_own α γ ∗ cinv_own γ q))%I.
Proof.
  intros ??.
  iSplit.
  - iIntros "H".
    iDestruct "H" as (γ) "[#Hs H]".
    iDestruct "H" as "[Hp Hq]".
    iSplitL "Hp"; iExists _; by iFrame.
  - iIntros "[Hp Hq]".
    iDestruct "Hp" as (γ) "[#Hs1 Hp]".
    iDestruct "Hq" as (γ') "[#Hs2 Hq]".
    iCombine "Hs1 Hs2" as "Hs".
    rewrite pair_op left_id_L op_singleton.
    iPoseProof (own_valid _ (_ : gsingleton) with "Hs") as "%".
    destruct H1 as [? _].
    apply singleton_valid, agree_op_invL' in H1.
    subst γ'.
    iExists γ; by iFrame.
Qed.

Definition ghostcell_stR := (*gmapUR lft (*natR*)(*intR*)*)mnatUR. (*(authR mnatUR).*)
(*    optionUR (prodR (prodR
               (agreeR (prodO lftC boolO))
               fracR)
               positiveR).*)
Class ghostcellG Σ := GhostcellG {
  ghostcell_inG :> inG Σ (authR ghostcell_stR);
  (* ghostcell_name : gname; *)
}.

(* Class ghostcellPreG Σ := GhostcellPreG {
  ghostcell_preG_inG :> inG Σ (authR ghostcell_stR);
  (*lft_preG_box :> boxG Σ;
  alft_preG_inG :> inG Σ (authR alftUR);
  ilft_preG_inG :> inG Σ (authR ilftUR);
  lft_preG_bor_inG :> inG Σ (authR borUR);
  lft_preG_cnt_inG :> inG Σ (authR natUR);
  lft_preG_inh_inG :> inG Σ (authR inhUR);*)
}. *)

Definition ghostcellΣ : gFunctors :=
  #[GFunctor (authR ghostcell_stR)].
Instance subG_ghostcellΣ {Σ} : subG ghostcellΣ Σ → ghostcellG Σ.
Proof. solve_inG. Qed.
(* Instance subG_ghostcellPreG Σ :
  subG ghostcellΣ Σ → ghostcellPreG Σ.
Proof. solve_inG. Qed. *)

(* Definition to_ghostcell_stR : gmap lft mnat → ghostcell_stR := fmap (λ x, ● x)%I(*to_lft_stateR*). *)

(* Section defs.
  Context `{invG Σ, ghostcellG Σ}.

  (* Definition own_ghostcell_auth (A : gmap lft mnat) : iProp Σ :=
    own ghostcell_name (● to_ghostcell_stR A(*∅( *)).

  (* Definition ghostcell_inv (A : gmap lft nat) (κ : lft) (l : lft) : iProp Σ :=
    ∀ Λ : atomic_lft, Λ ∈ κ → A !! Λ = Some true.
    (lft_inv_alive κ ∗ ⌜lft_alive_in A κ⌝ ∨
     lft_inv_dead κ ∗ ⌜lft_dead_in A κ⌝)%I. *)

  Definition ghostcells_inv : iProp Σ :=
    (∃ (A : gmap lft mnat)(* (I : gmap lft lft_names)*),
      own_ghostcell_auth A (*∗
      own_ilft_auth I ∗
      [∗ set] κ ∈ dom _ I, lft_inv A κ*))%I.

  Definition ghostcell_ctx : iProp Σ := inv ghostcellN ghostcells_inv.
End defs.

Section primitive.
  Context `{invG Σ, ghostcellG Σ}.
  (*Implicit Types κ : lft.*)
 
  Lemma ghostcell_init `{!ghostcellPreG Σ} E :
    (*↑lftN ⊆ E → *)(|={E}=> ∃ _ : ghostcellG Σ, ghostcell_ctx)%I.
  Proof.
    (*iIntros (?). *)rewrite /ghostcell_ctx.
    iMod (own_alloc (● ∅ : authR ghostcell_stR)) as (γa) "Ha"; first done.
    (* iMod (own_alloc (● ∅ : authR ilftUR)) as (γi) "Hi"; first done. *)
    set (HghostcellG := GhostcellG _ _ γa (*γi _*)). iExists HghostcellG.
    (*set (HlftG := LftG _ _ _ γa _ γi _ _ _). iExists HlftG.*)
    iMod (inv_alloc _ _ ghostcells_inv with "[Ha]"(*"[Ha Hi]"*)) as "$"; last done.
    iModIntro. rewrite /ghostcells_inv /own_ghostcell_auth (*/own_ilft_auth*). iExists ∅(*, ∅*).
    rewrite /to_ghostcell_stR.
    rewrite fmap_empty.
    iFrame.
    (* rewrite /to_alftUR /to_ilftUR !fmap_empty. iFrame.
    rewrite dom_empty_L big_sepS_empty. done. *)
  Qed.
End primitive.*)*)

(* Definition ghostcellΣ : gFunctors := #[GFunctor (authR ghostcell_stR)].
Instance subG_ghostcellΣ {Σ} : subG ghostcellΣ Σ → ghostcellG Σ.
Proof. solve_inG. Qed. *)

Global Instance T_invariant_mono `{typeG Σ} E L T : Proper (lctx_lft_eq E L ==> subtype E L) T.
  intros x y [H1 H2].
  iIntros (qL) "L".
  iPoseProof (H1 with "L") as "#Hxy".
  iPoseProof (H2 with "L") as "#Hyx".
  iIntros "!> #E".
  iDestruct ("Hxy" with "E") as %Hxy. 
  iDestruct ("Hyx" with "E") as %Hyx.
  iClear "Hyx Hxy".
  rewrite (anti_symm _ _ _ Hxy Hyx).
  iApply type_incl_refl.
Qed.

Global Instance T_invariant_equiv `{typeG Σ} E L T : Proper (lctx_lft_eq E L ==> eqtype E L) T.
Proof.
  split; by apply T_invariant_mono.
Qed.

Global Instance lft_countable : Countable lft := _.


Section ghostcell.
  (*Definition ghostcell_name := lrustN .@ "ghostcell".
  Definition ghostcellN := lrustN .@ "ghostcell".
  Definition ghostcellN := lrustN .@ "ghostcell".*)

  (*Definition refcell_st := option ((lft * Datatypes.bool) * frac * positive).
  Definition refcell_st_to_R (st : refcell_st) : refcell_stR :=
    match st with
    | None => None
    | Some (x, q, n) => Some (to_agree x, q, n)
    end.
  Coercion refcell_st_to_R : refcell_st >-> ucmra_car.
  
  Definition Z_of_refcell_st (st : refcell_st) : Z :=
    match st with
    | None => 0
    | Some (_, false, _, n) => Zpos n (* Immutably borrowed *)
    | Some (_, true, _, n) => Zneg n  (* Mutably borrowed *)
    end.*)

  Context `{typeG Σ, cinvG Σ, ghostcellG Σ, singletonG Σ}.

  Definition ghostset_inv (*(l : loc )*)(q : Qp) (α : lft) (γ : gname) (γc : gname) (n : mnat) : iProp Σ :=
    ((*∀ E, ⌜↑ghostcellN ⊆ E⌝ → ghostcell_ctx -∗ |={E}=> ∃ α : lft, *)
      singleton_own α γ ∗ (*γ*)(*ghostcell_name*)(*inv ghostcellN *)(cinv ghostcellN γc (own γ (● n)) ∗ cinv_own γc q (*(◯ ({[ α := (● n ⋅ ◯ n) ]})))*)(*(● n(* ⋅ ◯ n*))*) ))
    (*(&{α} ((*∃ γ,*) (own (*ghostcell_name*)γ (● ({[ α := n ]})) ∗ (3/4).[α]) (*inv (ghostcellN.@γ) *)(*((3/4).[α]*)(* ∨ [†α])*)) ∗ □ ((1).[α] ={↑lftN,∅}▷=∗ [†α] (*∗ ([†α] ={∅}=∗ ▷ ((3/4).[α] ∨ [†α])*))*)
(*      match st return _ with
      | None =>
        (* Not borrowed. *)
        &{α}((l +ₗ 1) ↦∗: ty.(ty_own) tid)
      | Some (ν, rw, q, _) =>
        (1.[ν] ={↑lftN,∅}▷=∗ &{α}((l +ₗ 1) ↦∗: ty.(ty_own) tid)) ∗
        (∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν]) ∗
        if rw then (* Mutably borrowed. *) True
        else       (* Immutably borrowed. *) ty.(ty_shr) (α ⊓ ν) tid (l +ₗ 1)
      end*)%I.
 (*
  Lemma ghostset_inv_unique q (E : coPset) α γ γ' n n' : γ ≠ γ' → (↑lftN ⊆ E) → (↑ghostcellN ⊆ E) → (lft_ctx -∗ q.[α] -∗ ghostset_inv α γ n -∗ ghostset_inv α γ' n' (*▷ *) (*-∗ |={E}=> *)(*(*{(*↑lftN,∅*)E}*)▷=>*) ={↑lftN(* ∪ ↑(ghostcellN.@γ) ∪ ↑(ghostcellN.@γ')*),∅}=∗ |={↑lftN(* ∪ ↑(ghostcellN.@γ) ∪ ↑(ghostcellN.@γ')*),∅}▷=> (*[†α]*)False)%I.
  Proof.
    iIntros (Hγ HE HG) "#LFT Hqq Hγ Hγ'".
    rewrite /ghostset_inv.
    assert (Hqeq : (3/4)%Qp = (1/4 + 2/4)%Qp).
    { apply Qp_eq. rewrite /=. by field. }
    rewrite {1}Hqeq.
    iDestruct "Hγ" as "(Hb & #Hdead)".
    iDestruct "Hγ'" as "(Ha & _)".
    iMod (bor_combine with "LFT Ha Hb") as "Hab"; first done.
    iPoseProof (bor_acc_atomic (↑lftN) with "LFT Hab") as "Hbor"; first solve_ndisj.
    replace (↑lftN ∖ ↑lftN) with (∅ : coPset); last by set_solver.
    iMod "Hbor" as "[[[[Hown2 Hq2] [Hown1 [Hq1 Hq1']]] Hclose2]|Hdead']".
    iCombine "Hq1 Hq2" as "> Hq1".
    rewrite Qp_quarter_three_quarter.
    iModIntro.
    iMod ("Hdead" with "Hq1") as "Hα".
    iModIntro.
    iModIntro.
    iMod "Hα".
    iModIntro.
    iApply (lft_tok_dead with "Hq1' Hα").
    iDestruct "Hdead'" as "[Hα Hdead']".
    by iPoseProof (lft_tok_dead with "Hqq Hα") as "?".
    
    (*rewrite step_fupd_plain.
    iPoseProof (lft_tok_dead with "Hq1' Hα") as "?".





    iDestruct "Hγ" as "(Hb & [Hq1 Hq1'] & #Hdead)".
    iDestruct "Hγ'" as "(Ha & Hq2 & _)".
    iMod (bor_combine with "LFT Ha Hb") as "Hab"; first done.
    iCombine "Hq1 Hq2" as "Hq1".
    rewrite Qp_quarter_three_quarter.
    iPoseProof (bor_acc_atomic (↑lftN) with "LFT Hab") as "Hbor"; first solve_ndisj.
    replace (↑lftN ∖ ↑lftN) with (∅ : coPset); last by set_solver.
    (* decide (lft_tok_dead).
    iDestruct "Hbor" as ">[Ha|Hb]".
    iApply "Hdead".
    iMod (bor_acc with "LFT Hab") as "[Hbor "; first solve_ndisj.
    iApply 
    iMod "Hbor".
    (* rewrite (fupd_mask_same (↑lftN) (↑lftN\↑lftN))); first set_solver. *)
    iAssert ().
    step_fupd_frame_l*)
    iMod "Hbor" as "[[Hown2 Hclose2]|Hdead']".
    (*iMod (bor_acc_atomic with "LFT Hab") as "[[Hown2 Hclose2]|Hdead']"; first solve_ndisj.*)
    iModIntro.
    iMod ("Hdead" with "Hq1") as "Hα".
    iModIntro.
    iModIntro.
    iMod "Hα".
    iModIntro.
    iApply (lft_tok_dead with "Hq1' Hα").
    (* iApply ((step_fupd_wand _ _ _ False%I) with "[Hdead]").
    { rewrite step_fupd_plain.
      iApply fupd_mask_same; first set_solver.
       
       iModIntro.*)
    iDestruct "Hdead'" as "[Hα Hdead']".
    iPoseProof (lft_tok_dead with "Hq1' Hα") as "?".
    done.
       


    (* iApply fupd_mask_same; first set_solver.
    iModIntro.
    

    iApply step_fupd_mask_weaken.
    iApply (fupd_mono with.
    iApply fupd_fupd.
    iApply fupd_mask_same; first set_solver.
    iApply step_fupd_wand.
    rewrite step_fupd_mask_mono.
    iApply "Hdead".
    iApply fupd_mask_weaken.
    iApply fupd_mask.
    iSpecialize ("Hdead" with "Hq1").
    iModIntro.
    iModIntro.
    admit.
    iDestruct "Hdead'" as "[Hα Hdead']".
    iMod "Hdead'".
    iPoseProof (lft_tok_dead with "Hq1 Hα") as "Hα".
    done.
      "Hα".
    iMod "Hα".
    
    rewrite step_fupd_plain.
    iMod "Hdead'".
    iFrame.
    rewrite -fupd_plain_later.
    iApply fupd_plain_mask.
    rewrite /fupd.
    rewrite step_fupd_plain.

    iModIntro.
    iModIntro.
    iFrame.
    done.
    iMod ("Hdead" with "Hα").
    
    done.
    iApply fupd_mask_same; first set_solver.
    iModIntro.
    iFrame "Hdead".
    iDestruct "Hown" as "[]".


    rewrite Qp_quarter_three_quarter.
    (* (∀ q : Qp, AsFractional (Φ q) Ψ (q * p))
      (P q ≡ Ψ (q * p) ∧ Fractional Ψ) → Fractional P *)
    iMod (bor_acc with "LFT Hb Hq1'") as "[Hown1 Hclose1]"; first solve_ndisj.
    iMod ("Hdead" with "Hq1") as "Hq1".
    iIntros "!> !>".
    iMod "Hq1".
    iMod ("Hclose1" with "Hown1") as "[Hown1 Hq1']".
    iPoseProof (lft_tok_dead with "Hq1' Hq1") as "Hq1'".
    iMod "Hq1".
    iMod "Hclose1".
    iModIntro.
    iS"Hdead" as "Hq1".
    iMod (bor_acc_atomic with "LFT Ha") as "[[Hown2 Hclose2]|#Hdead]"; first solve_ndisj.
    iApply fupd_mask_same; first set_solver.
    iApply step_fupd_mask_mono.
    iApply step_fupd_mask_mono.
    iApply fupd_mask_weaken.
    i
    iIntros "!> !>".
    
    
    iMod (bor_sep with "LFT Hb2") as "[Hb2 _]"; first solve_ndisj.
    iMod (bor_fracture (λ q, l ↦{q} #l')%I with "LFT Hb1") as "$"; first solve_ndisj.

    iDestruct "Hγ" as "[Hb [#Hq [#Hdead Hbor]]]".
    iDestruct "Hγ'" as "[Ha [#Hq' [#Hdead' Hbor']]]".
    (* iMod (bor_exists with "LFT Hshr") as (vl) "Hb"; first solve_ndisj.
    iMod (bor_sep with "LFT Hb") as "[Hb1 Hb2]"; first solve_ndisj.
    destruct vl as [|[[|l'|]|][]];
      try (iMod (bor_persistent with "LFT Hb2 Htok") as "[>[]_]"; solve_ndisj).
    iFrame. iExists l'. rewrite heap_mapsto_vec_singleton.
    rewrite bi.later_sep.
    iMod (bor_sep with "LFT Hb2") as "[Hb2 _]"; first solve_ndisj.
    iMod (bor_fracture (λ q, l ↦{q} #l')%I with "LFT Hb1") as "$"; first solve_ndisj.*)
    iMod (bor_s

    (*iAssert (∀ E1 (*E2 : coPset*), ⌜↑lftN ⊆ E1⌝ → |={E1,∅}▷=> (1).[α] -∗ [†α])%I as "Hdead2".
    { iIntros (E1(* E2*)) "%".
      iApply step_fupd_mask_mono; [reflexivity|eassumption|].
      iMod "Hd".
      iApply step_fupd_wand.
      i
      iMod "Hdead".
      iapply step_fupd
      "H".
      iSpecialize ("Hdead" with "H").
      by iApply step_fupd_mask_mono. }
    iSpecialize ("Hdead2" $! (↑lftN ∪ ↑ghostcellN.@γ ∪ ↑ghostcellN.@γ' : coPset)).
    iMod ("Hdead2").*)
    assert (Hqeq : (3/4)%Qp = (1/4 + 2/4)%Qp).
    { apply Qp_eq. rewrite /=. by field. }
    rewrite {1}Hqeq.
    (*iAssert ().
Toplevel    iApply fupd_mono.
    iApply step_fupd_wand; last first.
  with "[Hb Ha Hclose1 Hclose2 Hq1] Hdead2").

    iApply step_fupd_mask_wand.*)
    (*iAssert (∀ κ, □ ((1).[κ] ={↑lftN,∅}▷=∗ [†κ]) -∗ □ ((1).[κ] ={↑lftN,∅}=> [†κ]))%I as "Hg".*)
    (*iApply (step_fupd_mask_mono _ _ _ ∅); last first.*)
    (*iMod (inv_open with "Hq") as "[[Hq1 Hq1'] Hclose1]"; first set_solver.*)
    iInv "Hq" as "[[Hq1 Hq1']|>#Hκdead]"; first set_solver; last first.
    { iFrame "Hκdead".
      iModIntro.
      iApply (step_fupd_mask_mono ∅ _ ∅); [done|solve_ndisj|done]. }
    iInv "Hq'" as "[Hq2|>#Hκdead]"; last first; [| |
      by (apply namespace_subseteq_difference; first solve_ndisj; last by apply union_subseteq_r); last first].
    { iFrame "Hκdead".
      iModIntro.
      iApply (step_fupd_mask_mono ∅ _ ∅); [done|solve_ndisj|done]. }
    iCombine "Hq1 Hq2" as "Hq1".
    rewrite Qp_quarter_three_quarter.
    rewrite (auth_both_op {[ _ := n ]}) (auth_both_op {[ _ := n' ]}) !own_op.
    iPoseProof (bor_sep (↑lftN) with "LFT Ha") as "Ha'"; first done.
    iPoseProof (bor_sep (↑lftN) with "LFT Hb") as "Hb'"; first done.
     iApply (fupd_mask_mono (↑lftN)).
     { apply namespace_subseteq_difference; first solve_ndisj.
       apply namespace_subseteq_difference; first solve_ndisj.
       rewrite -assoc.
       apply union_subseteq_l. }
    iMod "Ha'" as "[Ha Ha']".
    iMod "Hb'" as "[Hb Hb']".
    iPoseProof (bor_persistent_notok _ (↑lftN) with "LFT Ha'") as "Ha'"; first done.
    iPoseProof (bor_persistent_notok _ (↑lftN) with "LFT Hb'") as "Hb'"; first done.
    iMod "Ha'" as "Ha'".
    iMod "Hb'" as "Hb'".
    iPoseProof ("Hdead" with "Hq1") as "Hq1".
    iMod (lft_tok_dead with "Hq1'") as "Hdead2".
    iDestruct "Ha'" as "[Ha'|Ha']"; last by iSpecialize ("Hdead2" with "Ha'").
    iDestruct "Hb'" as "[Hb'|Hb']"; last by iSpecialize ("Hdead2" with "Hb'").

    iMod "Hdead2"

    iMod "[".

    iModIntro.




    iAssert (∀ q, 1.[α] -∗ (q).[α] ={↑lftN,∅}▷=∗ False)%I with "[Hdead Hq]" as "Hdeadnice".
    { iIntros (q) "Ha Hb".
      iSpecialize ("Hdead'" with "Ha").
      iMod "Hdead'".
      iModIntro.
      iIntros "!>".
      iMod "Hdead'".
      iIntros.
      done. }


      iInv "Hq" as "[[Hq1 Hq1']|>#Hκdead]"; first set_solver; last first.
      { iFrame "Hκdead".
        iModIntro.
        iApply (step_fupd_mask_mono ∅ _ ∅); [done|solve_ndisj|iIntros "!>!>!>"]. 
        iModIntro.
        iModIntro.
        iIntros.
        done.

      "Ha'" 
      iMod "".
      iApply ""

    iInv "Hq" as "[[Hq1 Hq1']|>#Hκdead]"; first set_solver; last first.
    { iFrame "Hκdead".
      iModIntro.
      iApply (step_fupd_mask_mono ∅ _ ∅); [done|solve_ndisj|done]. }
    (*iApply fupd_mask_same; first set_solver.*)
    (*iMod (inv_open with "Hq'") as "[Hq2 Hclose2]".*)
    iInv "Hq'" as "[Hq2|>#Hκdead]"; last first; [| |
      by (apply namespace_subseteq_difference; first solve_ndisj; last by apply union_subseteq_r); last first].
    { iFrame "Hκdead".
      iModIntro.
      iApply (step_fupd_mask_mono ∅ _ ∅); [done|solve_ndisj|done]. }
    iCombine "Hq1 Hq2" as "Hq1".
    rewrite Qp_quarter_three_quarter.
    iPoseProof ("Hdead" with "Hq1") as "Hq1".
    iMod (lft_tok_dead with "Hq1'") as "Hdead2".
    rewrite (auth_both_op {[ _ := n ]}) (auth_both_op {[ _ := n' ]}) !own_op.
    iPoseProof (bor_sep (↑lftN) with "LFT Ha") as "Ha'"; first done.
    iPoseProof (bor_sep (↑lftN) with "LFT Hb") as "Hb'"; first done.
     iApply (fupd_mask_mono (↑lftN)).
     { apply namespace_subseteq_difference; first solve_ndisj.
       apply namespace_subseteq_difference; first solve_ndisj.
       rewrite -assoc.
       apply union_subseteq_l. }
    iMod "Ha'" as "[Ha Ha']".
    iMod "Hb'" as "[Hb Hb']".
    iPoseProof (bor_persistent_notok _ (↑lftN) with "LFT Ha'") as "Ha'"; first done.
    iPoseProof (bor_persistent_notok _ (↑lftN) with "LFT Hb'") as "Hb'"; first done.
    iMod "Ha'" as "Ha'".
    iMod "Hb'" as "Hb'".
    iDestruct "Ha'" as "[Ha'|Ha']"; last by iSpecialize ("Hdead2" with "Ha'").
    iDestruct "Hb'" as "[Hb'|Hb']"; last by iSpecialize ("Hdead2" with "Hb'").
    iAssert (▷ |={↑lftN,∅}▷=> False)%I with "[Hq1 Hdead2]" as "Hq1".
    { iModIntro.
      iApply (step_fupd_wand with "Hq1 Hdead2"). }
    rewrite step_fupd_plain.
    rewrite later_plain.
    rewrite later_plain.
2      iModIntro.
      iFrame.
    iModIntro.
    iAssert ().
    iSplitL.
    iNext.
    iApply fupd_step_mono.
    iPoseProof (fupd_mono _ _ _ False%I with "Hdead2") as "Hfupd".
    rewrite fupd_mono.
    admit.
O    rewrite step_fupd_mask_mono.
    iApply fupd_
    rewrite -fupd_mono'.
    iApply (fupd_mask_fupd _ _ _ ∅).
    iModntro.
      by (iModIntro; iMod ("Hdead2" with "Ha'")).
    { 
    iSplitL "Ha'".
    iModIntro.
    iNext.
    cu
    iAssert ((▷ ((3 / 4).[α] ∨ [†α])
  ∗ (|={(↑lftN ∪ ↑ghostcellN.@γ ∪ ↑ghostcellN.@γ') ∖ ↑ghostcellN.@γ}=> 
     ((1 / 4 + 2 / 4).[α] ∨ [†α]) ∗ (|={↑lftN ∪ ↑ghostcellN.@γ ∪ ↑ghostcellN.@γ',∅}▷=> [†α]))) -∗ (▷ (|={↑lftN,∅}▷=> [†α])) -∗ (▷ ((3 / 4).[α] ∨ [†α])
  ∗ (|={(↑lftN ∪ ↑ghostcellN.@γ ∪ ↑ghostcellN.@γ') ∖ ↑ghostcellN.@γ}=> 
     ▷ ((1 / 4 + 2 / 4).[α] ∨ [†α]) ∗ (|={↑lftN ∪ ↑ghostcellN.@γ ∪ ↑ghostcellN.@γ',∅}▷=> [†α]))))%I with "[Hdead2]" as "Hfoo".
    { iIntros "[H1 H] Hg".
      iFrame "H1".
      iMod "H" as "[$ H]".
      iModIntro.
      iMod "H".
      iModIntro.
      iNext.
      iMod "H".
      iApply "H". }
    iApply ("Hfoo" with "[Ha Hb]"); last done.
    
      iFrame "∗".
      iSplitL.
      iMod "H" as "[$ H]".
      iModIntro.
      iApply "H". }
    (*iRevert "Hq1". *)
    
    iSplitL; iApply "Hfoo".
    iApply "Hfoo".
      iApply step_fupd_mask_mono; last first.
      iApply "Hdead2".
      iMod "Hf".
      iDestruct "Hf" as ">Hf".
      iM
      iApply step_fupd_intro_mask.
      iMod "Hg".
      iModIntro.
      iNext.
      i
      iFrame "hf".
      iMod "Hf".
      iMod "Hg".
      iSpecialize ("Hg" with "Hf").
      i"Hf".
    (*iApply (step_fupd_wand with "[Hb Ha Hclose1 Hclose2 Hq1] Hdead2").*)

      iApply step_fupd_mask_mono; last by.
      iApply 
      iModIntro.
      iDestruct "Hf" as 
      iMod "Hf".
      iModIntro.
      iNext.
      iApply "H
      iApply "Hf".
      iMod "Hf".
      iIntros "Hg".
      iMod "Hf
      
      by iFrame "∗". }
    iApply "Hfoo".
    
      iFrame "H".
      iModIntro.
      iFrame
      iFrame.
    iNext.
    iMod "Hq1".
    
    iApply (step_fupd_wand with "[Hb Ha Hclose1 Hclose2 Hq1] Hdead2").

    rewrite step_fupd_mask_frame_r.
    iModIntro.

    set_solver.
    iApply fupd_mask_same; first set_solver.

    iApply (step_fupd_mask_mono _ _ _ ∅); last first.
    iModIntro.
    iMod (inv_open_strong with "Hq'") as "[Hq2 Hclose2]".
    iModIntro.


    iMod (inv_open_strong with "Hq") as "[[Hq1 Hq1'] Hclose1]"; first set_solver.
iNext.
    iApply (step_fupd_mask_mono ( ∪ ↑ghostcellN.@γ').
    rewrite (↑lftN ∪ ↑ghostcellN.@y ∪ ∖ ↑ghostcellN.@γ.
    (* iMod (lft_tok_dead with "Hq1'") as "Hdead2". *)
    (* iInv "Hq" as "[Hq1 Hq1']". *)
    (*first set_solver.*)
    (* iIntros "!>".
    iNext.
    iApply step_fupd_frame_l.
    iApply fupd_mask_weaken. *)
    rewrite /=.
    (* assert (@eq coPset ((↑lftN ∪ (↑ghostcellN.@γ) ∪ ↑(ghostcellN.@γ')) ∖ ↑(ghostcellN.@γ)) ((↑lftN ∪ ↑(ghostcellN.@γ'))  ∖ ↑(ghostcellN.@γ))).
    { set_solver. }
    (* rewrite H1. *) *)
     (*iApply (fupd_mask_same (*((↑lftN ∪ ↑ghostcellN.@γ ∪ ↑ghostcellN.@γ') ∖ ↑ghostcellN.@γ)*) (↑lftN ∪ ↑ghostcellN.@γ' : coPset)).
     { apply namespace_subseteq_difference; first solve_ndisj.
       apply namespace_subseteq_difference; first solve_ndisj.
       rewrite -assoc.
       apply union_subseteq_l. }*)

    (* assert (((↑lftN ∪ ↑(ghostcellN.@γ')) ∖ ↑(ghostcellN.@γ): coPset) ## (↑ghostcellN.@γ))%E.
    { apply ndisj_difference_l.
      solve_ndisj. } *)
    (* clear H1 H2. *)
    (* assert (((↑lftN ∪ ↑(ghostcellN.@γ'))  ∖ ↑(ghostcellN.@γ)) = ((↑lftN ∪ ↑(ghostcellN.@γ')) : coPset)).
    { d
      set_solver.
      rewrite (comm ∪ (↑ghostcellN.@γ)%N _).
    { *)
    iMod (inv_open_strong with "Hq'") as "[Hq2 Hclose2]".
    { apply namespace_subseteq_difference; first solve_ndisj; last by apply union_subseteq_r. }
    (* iInv "Hq'" as "Hq2".
    { apply namespace_subseteq_difference; first solve_ndisj; last by apply union_subseteq_r. } *)
    iCombine "Hq1 Hq2" as "Hq1".
    rewrite Qp_quarter_three_quarter.
    iPoseProof ("Hdead" with "Hq1") as "Hq1".
    iMod (lft_tok_dead with "Hq1'") as "Hdead2".
    iApply (step_fupd_wand with "[Hb Ha Hclose1 Hclose2 Hq1] Hdead2").
    iMod "Hq1".
    { iApply "Hdead1"
    iSpecialize ("Hclose2" $! (↑lftN)).
    iMod "Hclose2".
    iSpecialize ("Hclose1" $! ∅).
    iModIntro.
    iApply step_fupd_mask_mono. }

    iApply step_fupd_intro.
    rewrite -step_fupd_intro.
    
    iModIntro.
    iMod "Hq1".

    "Hdead2".
    
    iMod "Hq1".


    iApply (fupd_mask_mono (↑lftN)).

    
    iApply step_fupd_intro.
     iMod (lft_tok_dead with "Hq1'") as "Hdead2".
     rewrite /fupd.
     iMod "Hdead2".
     
     assert ((↑lftN ∪ ↑ghostcellN.@γ ∪ ↑ghostcellN.@γ') ∖ ↑ghostcellN.@γ ∖ ↑ghostcellN.@γ' ⊆ ).
     {
       apply namespace_subseteq_difference; first solve_ndisj.
       apply namespace_subseteq_difference; first solve_ndisj.
       rewrite -assoc.
       apply union_subseteq_l.
     }
     a
     rewrite /fupd. /fupd.
     Intros "!>".
     iMod "Hq1".


    iPoseProof ("H"


    iApply (fupd_mask_mono (↑lftN)).



    
(*
    

      apply OcoPset.coPset_disj_union.
      c
      clear.
      
      
      naive_solver.
      apply namespace_subseteq_difference; first solve_ndisj.
      solve_ndisj.
      solve_ndisj.*)
    iCombine "Hq1 Hq2" as "Hq1".
    rewrite Qp_quarter_three_quarter.
    (* rewrite -{1}(step_fupd_intro (↑lftN) ∅ ([†α])%I).
    by iApply (lft_tok_dead with "Hq''"). *)
     iApply (fupd_mask_mono (↑lftN)).
     { apply namespace_subseteq_difference; first solve_ndisj.
       apply namespace_subseteq_difference; first solve_ndisj.
       rewrite -assoc.
       apply union_subseteq_l. }
       iPoseProof (lft_tok_dead with "Hq1'") as "Hdead2".
       iDestruct "Hdead2" as "Hdead2".
       iPoseProof ("Hdead" with "Hq1") as "Hq1".
       rewrite step_fupd_mask_frame_r.
       iApply (step_fupd_mask_frame_r _ _ _ ∅); first reflexivity.

       iNext.
       iMod "Hq1".

       iDestruct "Hq1'" as "> Hq1'".
       iPoseProof ("Hdead" with "Hq1") as "Hq1".
       iPoseProof (lft_tok_dead with "Hq1'") as "Hdead2".
       iMod "Hq1".
       iModIntro.
       iMod "Hq1".
       iNext.
       iMod "".
       rewrite (fupd_intro_mask .
       iModIntro.
       iMod "Hq1".
       iNext.
       iModIntro.
       iNext.
       iMod "Hq1".
       iSpecialize ("Hdead2" with "Hq1").
       done.

     iAssert (|={↑lftN,∅}▷=> ((1).[α] ∗  (2 / 4).[α]) ∗ ▷ False)%I with "[Hq1 Hq1']" as "Hfalse".
     { 
       iDestruct "Hq1" as "> Hq1".
       iDestruct "Hq1'" as "> Hq1'".
       iPoseProof ("Hdead" with "Hq1") as "Hq1".
       iPoseProof (lft_tok_dead with "Hq1'") as "Hdead2".
       iMod "Hq1".
       iModIntro.
       iNext.
       iMod "Hq1".
       iSpecialize ("Hdead2" with "Hq1").
       done.
     }
     
     IDestruct 
     iPoseProof ("Hdead" with "Hq1") as "Hq1".

     iApply (fupd_mask_mono (↑lftN)).
     { apply namespace_subseteq_difference; first solve_ndisj.
       apply namespace_subseteq_difference; first solve_ndisj.
       rewrite -assoc.
       apply union_subseteq_l. }
     iModIntro.
     rewrite fupd_mask_mono.
     iApply fupd_intro
     iApply (fupd_mask_weaken (∅).
     
     iMod "Hfalse".
     iSplitL.
     iModIntro.
     iModIntro.

    iMod "Hfalse".
    done.
    (* iApply (fupd_mask_mono (↑lftN)); first done.
    rewrite -(fupd_plain_mask _ ∅).
    iMod "Hfalse".
    iMod "Hfalse".
    rewrite -step_fupd_intro.
    rewrite -step_fupd_intro.
    fupd_plain_mask.
    rewrite fupd_plain_mask.
    (fupd_plain_mask _ ∅).

    iMod "Hfalse".
    iNext.
    
    done. *)
     (* (*iApply fupd_mask_mono; first done.*)
     fupd_intro_mask.
     iApply step_fupd_fupd.
     iMod "Hfalse".
     iModIntro.
     iNext.
     iMod "Hfalse".
     done.
     iModIntro.
     iNext.
     iApply "Hfalse".
     iMod "Hfalse".
     iMod (fupd_plain_mask with "Hfalse").
    iClear "LFT Hdead Hdead'".
    rewrite /fupd /=.
    iApply fupd_plain_mask.
     rewrite /fupd.
     rewrite -fupd_mask_mono.
    rewrite -(step_fupd_intro (↑lftN) ∅ ((*[†α]*)False)%I); first solve_ndisj.
  with "Hfalse"); last first.
      rewrite /fupd.
      Set Printing All.
      iApply "Hq". iMod "Hq". iIntros  "!>". iNext.
      
      iApply fupd_intro. iNext. iMod "Hq". iNext. }

    
    
    iApply fupd_plain_mask_empty.
    iApply (fupd_plain_mask _ E).
iApply fupd_plain_later.

    iApply fupd_plain_mask.


        iMod (bor_acc_strong with "LFT Ha Hq''") as "Hbor"; first solve_ndisj.


    iApply fupd_mask_mono; first done.
    iMod (bor_acc_strong with "LFT Ha Hq''") as "Hbor"; first solve_ndisj.
    iDestruct "Hbor" as (α') "(Hαkα' & Hown & Hclose)".
    iApply fupd_mask_mono; first done.
    iMod ("Hdead" with "Hq") as "Hq".
    rewrite /fupd.
    Set Printing All.
    iAssert (▷ |={∅,↑lftN}=> False)%I with "[Hq Hq'']" as "Hfalse".
    { by iApply (lft_tok_dead with "Hq''"). }

    iApply (fupd_mono with "[Hdead]").
    iIntros "H".
    iModIntro.
    iExact "H".
    iFrame.
    rewrite -fupd_intro_mask.
    iApply step_fupd_fupd.

    done.
    iApply _.
    apply _.
    iApply fupd_
    rewrite fupd_intro.
    
    iDestruct "Hbor".
    iMod "Hbor".

    iApply fupd_mask_mono; first done.
    iMod ("Hdead" with "Hq") as "Hq".
    iAs
    iPoseProof (bor_later (↑lftN) α (own γ' (● {[α := n']})) with "LFT [Ha]") as "Hbor"; first done.
    { iApply (bor_proper with "Ha").
      iSplit; iFrame.
      iIntros "H".
      iDestruct "H" as "> H".
      lft_dead Timeless
               Set Printing All.
               lft_tok_dead Timeless 
               lft_tok Timeless 

      iDestruct "H" as "> H".
      Timeless auth
      Timeless own
      Discrrr

    iSp
    iMod (bor_later _ α (own γ' (● {[α := n']}))%I with "LFT Ha").
    bor_create

    iApply (fupd_mono with "[Hq]").
    rewrite -fupd_mono'.
    iAssert (▷ |={∅,↑lftN}=> False)%I with "[Hq Hq'']" as "Hfalse".
    { by iApply (lft_tok_dead with "Hq''"). }
    iApply step_fupd_fupd.
    iApply (step_fupd_wand _ _ _ (|={↑lftN,∅}▷=> False)%I with "[Hfalse]").
    { iApply Intros "H". iFrame.

    iModIntro.
      by iNext. }
      

    iAssert (
    
    iApply step_fupd_intro.
    rewrite -fupd_intro_mask.

    iAssert (▷ |={↑lftN,∅}=> False)%I with "[Hq Hq'']" as "Hfalse".
    { iApply (lft_tok_dead with "Hq''").
      iNext.
      iApply fupd_mask_mono.
    rewrite step_fupd_fupd.

      rfupd_mask_mono.
      iMod "Hq". }
    iApply st
    iDestruct "Hfalse" as "> Hq".
      iFrame "∗".
lft_tok_dead

    iApply (step_fupd_intro  (↑lftN) E with "[]").
    iSpecialize ("Hdead" with "Hq").
    iApply fupd_mask_mono; first done.
    iMod "Hdead".
      as "Hq".
    iApply fupd_mask_mono; first done.

    rewrite step_fupd_fupd.
    (* iMod (step_fupd_intro with "Hdead"). *)
    iMod ("Hdead" with "Hq") as "Hq".
    rewrite -step_fupd_fupd.
    rewrite -step_fupd_fupd.

    iApply fupd_mask_mono.
    iIntros "H'".
    iNext.
    (* iDestruct "Hq" as "> Hq". *)
    iIntros "!>".
    iNext. fupd sbi_later
    iMod ("Hq"). fupd step
    iModIntro.
    
O    
    rewrite 
    done.
    field.
require    romega.
    Add Ring Qp.
      lra 4.
    iCombine "Hq Hq'" as "Hq".
    replace (3/4)%Qp with (1/4 + 2/4)%Qp; last first.
    { rewrite /=.
      replace (4)%positive with (2 * 2)%positive; last done.
      replace 

    Require Import Psatz.
    { psatz 4. }
    rewrite Qp_quarter_three_quarter.
    rewrite
    iFrame.
    iFrame. *)*)*)
  Qed.*)

  Program Definition ghostset (α : lft) (*(ty : type)*) : type :=
    {| ty_size := (*ty.(ty_size)*)int.(ty_size);
       (*ty_own*)ty_own tid vl := (∃ (n : mnat), (∃ γ γc, (*ty.(ty_own)*)(*ghostset_inv vl α γ*)(*(&{α} ((*∃ γ,*) own (*ghostcell_name*)γ (● ({[ α := n ]}))))*)(*□ *)(ghostset_inv 1 α γ γc n)) ∗ ⌜vl = #n::nil⌝)%I;
       ty_shr κ tid l := (∃ (n : mnat) γ γc, (&frac{κ}(λ q : Qp, l ↦∗{q} (#n::nil) ∗ ghostset_inv q α γ γc n)%I))%I;
       (* ty_shr κ tid l := (∃ vl : list val, &frac{κ} (λ q : Qp, l ↦∗{q} vl) ∗ ▷ (∃ n, ghostset_inv α n ∗ ⌜vl = #n::nil⌝))%I;*)
       (*ty_shr κ tid l := ((*&frac*)&at{κ, shrN.@l}(∃ vl, (*λ q : Qp,*) (l ↦∗ vl) ∗ ∃ n γ, (*l ↦∗: *)(*□*) (ghostset_inv α γ n(*)*)) ∗ ⌜vl = #n::nil⌝))%I*)
       (*ty_shr κ tid l := (&na{κ, tid, shrN.@l}(l ↦∗: ty.(ty_own) tid))%I*) |}.
  (* Next Obligation.
    iIntros (???). rewrite /Persistent.
    iIntros (l).
    iIntros (vl).
    iIntros "H". iDestruct "H" as (n) "[H %]".

    iIntros "* H". iDestruct "H" as (?(*?*)) "[_ %]". by subst vl. Qed. *)
  Next Obligation. iIntros "* H". iDestruct "H" as (?) "[_ %]". by subst vl. Qed.
  (*Next Obligation.
    iIntros (???). rewrite /Persistent. iIntros "H". iDestruct "H" as (n) "[H %]".
    iExists n.
    iSplit; last done.
    rewrite /ghostset_inv.
    rewrite /ghostcell_stR.
    rewrite /=.

    apply _.
  Qed.
    done.

    rewrite /pcore.
    rewrite /auth_own /cmra_pcore.
    rewrite auth_own.
    rewrite own_update.
    wn
    iApply own_update.
    
    
    rewrite own_core_persistent.
    rewrite core.
    
    rewrite .
    iFrame "H".
    iFrame.
    iModIntro.
    iFrame "∗".
    eauto.
    solve_proper. ". iDestruct "H" as (?(*?*)) "[_ %]". by subst vl. Qed.*)
  (* Next Obligation.
    iIntros (???).
    rewrite /Persistent. iIntros "H".
    iDestruct "H" as (n γ) "[[#Hs Hown] %]".
    iExists n, γ.
    iFrame "# %".
    iFrame "A".

    iD
    iApply 
    iSplitL; last done.
    iDestruct "H" as "[A B]".
    iFrame "A".
    iFrame "H".
    iFrame "H".
    iFrame.
    done.

    iIntros. *)
  Next Obligation.
    iIntros (ty E κ l tid q ?) "#LFT Hown Hκ".
    iMod (bor_exists with "LFT Hown") as (vl) "Hown"; first solve_ndisj.
    iMod (bor_sep with "LFT Hown") as "[Hshr Hown]"; first solve_ndisj.
    iMod (bor_exists with "LFT Hown") as (n) "Hown"; first solve_ndisj.
    (* iMod (bor_exists with "LFT Hown") as (γ) "Hown"; first solve_ndisj. *)
    iMod (bor_sep with "LFT Hown") as "[Hghost Hown]"; first solve_ndisj.
    iMod (bor_exists with "LFT Hghost") as (γ) "Hghost"; first solve_ndisj.
    iMod (bor_exists with "LFT Hghost") as (γc) "Hghost"; first solve_ndisj.
    (* iMod (bor_sep with "LFT Hghost") as "[Hsing Hghost]"; first solve_ndisj. *)
    (* iMod (bor_persistent with "LFT Hown Hκ") as "[> % Hκ]"; first solve_ndisj. *)
    (* iMod (bor_persistent with "LFT Hsing Hκ") as "[> #Hs $]"; first solve_ndisj. *)
    iMod (bor_persistent with "LFT Hown Hκ") as "[> % $]"; first solve_ndisj.
    subst.
    iMod (bor_combine with "LFT Hshr Hghost") as "Hown"; first solve_ndisj.
    iExists n, γ, γc.
    by iApply (bor_fracture with "LFT"); first solve_ndisj.
    (* rewrite /ghostset_inv.
    iMod (bor_fracture with "LFT [Hshr Hghost]"); first solve_ndisj.
    iApply bor_combine.
    iApply (bor_combine with "LFT Hshr [Hs Hghost]"); first solve_ndisj.
    
    iFrame "Hs".
    iFrame "#".
    iMod (bor_fracture with "LFT [Hown]") as "Hfrac"; first solve_ndisj. iFrame "Hown". iFrame. eauto with iFrame. by eauto with iFrame.

    iMod (bor_fracture. ; first solve_ndisj. 

    by iApply bor_share; first solve_ndisj. *)

    (*iIntros (ty E κ l tid q ?) "#LFT Hown Hκ".
    iFrame "Hκ".
    iMod (bor_exists with "LFT Hown") as (vl) "Hown"; first solve_ndisj.
    iMod (bor_sep with "LFT Hown") as "[Hshr Hown]"; first solve_ndisj.
    iMod (bor_exists with "LFT Hown") as (n) "Hown"; first solve_ndisj.
    iMod (bor_sep with "LFT Hown") as "[Hghost Hown]"; first solve_ndisj.
    rewrite -fupd_sep.

    iMod (bor_persistent with "LFT Hown Hκ") as "[Hown $]". first solve_ndisj.

    iMod (bor_persistent with "").
    iSplit.
    rewrite fupd_frame_r.
    
    rewrite -fractional_sep.
    iMod (bor_persistent_notok with "[Hown]").
    iMod (bor_acc with "LFT Hghost Hκ") as "[Hghost Hclose]"; first solve_ndisj.
    iMod (bor_fracture with "LFT [Hshr]") as "#Hshr"; first solve_ndisj.



    iSplit. "Hclose Hown"; last first.
    iMod ("Hclose" with "Hown") as "[_ $]".
    by iFrame "∗".
    iExists vl.
    iModIntro.
    iFrame "Hshr".
    
    iApply (bor_sep with "LFT []").
    iFrame "Hshr".
    byiModIntro.
    iExists vl.
    iFrame.
    iMod"Hclose".
    iExists 
    iFrame "∗".
    eauto.

    iApply "Hshr".
    eauto with iFrame.

    iDestruct "Hown" as "> Hown".
    iExists 
    iFrame.
    iFrame "Hown".

    iMod (bor_persistent with "LFT Hown Hκ") as "[Hown $]". first solve_ndisj.
  iMod (bor_fracture with "LFT [Hmt]") as "Hfrac"; by eauto with iFrame.

    iMod (bor_fracture with "LFT [Hown]"); first solve_ndisj.

    iApply bor_fracture. ; first solve_ndisj. 
    by iApply bor_share; first solve_ndisj. 
    (*by iApply bor_na.*)
    (* rewrite /ghostset_inv /=.
    iApply bor_na; first done.
    iApply bor_proper; last done.
    iSplit.
    iIntros "H".
    iDestruct "H" as (vl) "[? H]".
    iExists vl.
    iFrame "∗".
    iDestruct "H" as (γ n
    iExists γ.
    iFrame.
    iIntros (vl) "H".
    iFrame.
    done.
    iIntros (vl) "H".
    f_equal.
    set_solver.
    done.
    iModIntro.
    iFrame.

    iApply bor_na; first done.
    iMod (bor_acc_cons with "LFT Hown Htok") as "[H Hclose]". done.
    
    iFrame.
    iApply bor_na; first done.

    rewrite /ghostset_inv /=.
    iApply (bor_iff with "[Hown]").
    iIntros "!> !>".
    eauto.
    iFrame.
    
    iMod (bor_na tid (shrN.@l) with "Hown") as "Hna"; first done.
    rewrite /=.
    rewrite /ghostset_inv.
    iModIntro.
    iFrame "Hna".
    iFrame.
    iFrame "Hna".
    iApply ("Hna" with "[[]").
    
    done.
    { *)*)
  Qed.
  Next Obligation.
    iIntros (ty ?? tid l) "#H⊑ H".
    iDestruct "H" as (n γ γc) "H".
    iExists n, γ, γc.
    by iApply (frac_bor_shorten with "H⊑").
    (*by iApply (at_bor_shorten with "H⊑").*)
  Qed.

  Global Instance ghostset_wf α (*`{!TyWf ty}*) : TyWf (ghostset (*ty*)α) :=
    { ty_lfts := (*ty.(ty_lfts)*)[α]; ty_wf_E := (*ty.(ty_wf_E)*)[] }.

  (* Global Instance ghostset_type_ne : TypeNonExpansive ghostset.
  Proof. solve_type_proper. Qed. *)

  Global Instance ghostset_ne : NonExpansive ghostset.
  Proof.
    solve_proper.
  Qed.

  (* Global Instance ghostset_mono : Proper (lctx_lft_eq E L ==> subtype E L) ghostset := _.

  Global Instance ghostset_equiv : Proper (lctx_lft_eq E L ==> eqtype E L) ghostset := _. *)

  Global Instance ghostset_send α :
    Send (ghostset α).
  Proof. by unfold ghostset, Send. Qed.

  Global Instance ghostset_sync α :
    Sync (ghostset α).
  Proof. by unfold ghostset, Sync. Qed.

  (* Global Instance ghostset_copy α :
    Copy (ghostset α).
  Proof.
  Qed. *)


  Definition ghostcell_inv (*(l : loc )*) (α : lft) (γ : gname) (m : mnat) : iProp Σ :=
    (singleton_own α γ ∗ own (*ghostcell_name*)γ (*(◯ {[ α := ◯ m ]})*)(◯ m))
    (*(∀ γ n q, □ ((q).[α] ∗ ghostset_inv α γ n ={↑lftN,∅}=∗ |={↑lftN,∅}▷=> |={∅,↑lftN}=> &{α} ((*(n : nat), ⌜m ≤ n⌝*)(*∃ γ, *)own γ(*ghostcell_name*) ((*◯*) (◯ {[ α := m ]}))))
(*      match st return _ with
      | None =>
        (* Not borrowed. *)
        &{α}((l +ₗ 1) ↦∗: ty.(ty_own) tid)
      | Some (ν, rw, q, _) =>
        (1.[ν] ={↑lftN,∅}▷=∗ &{α}((l +ₗ 1) ↦∗: ty.(ty_own) tid)) ∗
        (∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν]) ∗
        if rw then (* Mutably borrowed. *) True
        else       (* Immutably borrowed. *) ty.(ty_shr) (α ⊓ ν) tid (l +ₗ 1)
      end*)*)%I.

  (*Lemma ghostcell_inv_unique (E : coPset) α γ n m :
    (↑lftN ⊆ E) →
    (lft_ctx -∗
     □ ghostset_inv α γ n -∗
     □ (&{α} ((*(n : nat), ⌜m ≤ n⌝*)(*∃ γ, *)own γ(*ghostcell_name*) ((*◯*) (◯ {[ α := m ]})))) -∗
     (*ghostset_inv α γ m -∗*)
     ghostcell_inv α m ∗ ghostset_inv α γ n)%I.
  Proof.
    iIntros (HE) "#LFT #Hset #Hown".
    (* iPoseProof (bor_persistent_notok ((own γ (◯ {[α := m]}))) with "LFT Hown'") as "Hbor"; try solve_ndisj.
    done.*)
    iAssert (ghostcell_inv α m) with "[Hset]" as "#Hinv".
    rewrite /ghostcell_inv.
    rewrite /=.
    iIntros (γ' n' q).
    iIntros "!> Hset'".
    iDestruct "Hset'" as "[Hauth Hset']".
    (* iPoseProof ((bor_persistent_notok ((own γ' (● {[α := n]})))) with "LFT Hown")%I as "Hbor'"; try solve_ndisj.
    done.*)
    (* iMod (inv_alloc _ _ ghostcells_inv with "[Hauth]"(*"[Ha Hi]"*)) as "$"; last done. *)

    destruct (decide (γ = γ')).
    { subst γ'. 
      iFrame "Hown".
      iApply (step_fupd_mask_mono ∅ _ ∅ ∅); [done|solve_ndisj|].
      iApply step_fupd_intro; first solve_ndisj.
      by iApply step_fupd_intro; first solve_ndisj.
      (*iApply (step_fupd_mask_mono ∅ _ ∅ ∅); first done.
      done.
      done.*) }
    (* Idea I'd like to use: since we have an owned part at α, it must agree with an authoritative
       part at α.
       But it is an invariant that any authoritative part at α must be associated with an
       instance of ghostset α, which includes (3/4).[α].  If the owned token γ ≠ γ', we can open
       the invariant at both ghostsets at the same time; this lets us read the 3/4 of a token
       from both, which lets us derive a contradiction. *)
    { iPoseProof (ghostset_inv_unique q (↑ghostcellN ∪ ↑lftN) α γ γ' n n' n0 with "LFT Hauth Hset Hset'") as "Hfoo"; [set_solver|set_solver|].
      iMod "Hfoo".
      iModIntro.
    iMod "Hfoo".
    iModIntro.
    iModIntro.
    iMod "Hfoo".
    done.
    (*iMod "Hfoo".
    iApply step_fupd_intro; first solve_ndisj.
    iModIntro.
    
    iModIntro.
    rewrite /ghostset_inv.

    iFrame "Hown".
    
    
    done.
    ∗ (3 / 4).[α] ∗ □ ((1).[α] ={↑lftN,∅}▷=∗ [†α]))) _ α)%I with "LFT [Hset]") as "Hbor'"; try solve_ndisj.
    done.
    rewrite /=.
    rewrite /fupd /=.
    iExact "Hset".
    iApply "Hset".

    rewrite /=.
    rewrite auth_both_op.
    
    iPoseProof (auth_empty) as "Hown".
    rewrite /= in "Hset".

    rewrite /ghostset_inv.


    ghostcell_inv α γ n -∗ ghostset_inv α γ' n' (*▷ *) -∗ (*|={E}=> *)(*(*{(*↑lftN,∅*)E}*)▷=>*)|={↑lftN,∅}▷=> False)%I.*) }
    by iFrame "∗ #".
  Qed.*)


  Program Definition ghostcell (α : lft) (*(ty : type)*) :=
    {| ty_size := (*ty.(ty_size)*)int.(ty_size);
       ty_own tid vl := (∃ γ m, (*ty.(ty_own)*)(*ghostset_inv vl α γ*)(*∃ γ*) (ghostcell_inv α γ m(*(∀ γ n, ghostset_inv α γ n -∗ &{α}((*∃ γ (n : nat), ⌜m ≤ n⌝ ∗*) own γ(*ghostcell_name*) ((*◯*)◯ ({[ α := m ]}))))*)) ∗ ⌜vl = #m::nil⌝)%I;
       ty_shr κ tid l := (∃ γ, &frac{κ}(λ q, ∃ m : mnat, l ↦∗{q} (#m::nil) ∗ ghostcell_inv α γ m))%I;

       (* ty_shr κ tid l := (&at{κ, shrN.@l}(∃ vl, (l ↦∗ vl) ∗ ∃ m γ,(*∃ n*)(*γ*)((*∃ m, *)(*l ↦∗: *)ghostcell_inv (*l*) (*γ*) α γ m(*)*) ∗ ⌜vl = #m::nil⌝)))%I *)
       (*ty_shr κ tid l := (&na{κ, tid, shrN.@l}(l ↦∗: ty.(ty_own) tid))%I*) |}.

  (*Definition ghostcell_inv (l : loc ) (γ : gname) (α : lft) : iProp Σ :=
    ((∃ n, own γ (◯ ({[ α := n ]})))
(*      match st return _ with
      | None =>
        (* Not borrowed. *)
        &{α}((l +ₗ 1) ↦∗: ty.(ty_own) tid)
      | Some (ν, rw, q, _) =>
        (1.[ν] ={↑lftN,∅}▷=∗ &{α}((l +ₗ 1) ↦∗: ty.(ty_own) tid)) ∗
        (∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν]) ∗
        if rw then (* Mutably borrowed. *) True
        else       (* Immutably borrowed. *) ty.(ty_shr) (α ⊓ ν) tid (l +ₗ 1)
      end*))%I.

  Program Definition ghostcell (α : lft) (*(ty : type)*) :=
    {| ty_size := (*ty.(ty_size)*)0;
       ty_own tid vl := (∃ γ, (*ty.(ty_own)*)(*ghostcell_inv vl α γ*)(∃ n, own γ (◯ ({[ α := n ]}))) ∗ ⌜vl = []⌝)%I;
       ty_shr κ tid l := (&at{κ, shrN.@l}(∃ vl, (l ↦∗ vl) ∗ ∃ γ, (*l ↦∗: *)ghostcell_inv l γ α(*)*) ∗ ⌜vl = []⌝))%I
       (*ty_shr κ tid l := (&na{κ, tid, shrN.@l}(l ↦∗: ty.(ty_own) tid))%I*) |}.*)
  Next Obligation. iIntros "* H". iDestruct "H" as (??) "[_ %]". (*"[_ %]".*) by subst vl. Qed.
  Next Obligation.
    iIntros (ty E κ l tid q ?) "#LFT Hown $".
    iPoseProof (bor_iff κ _ (∃ γ (m : mnat), l ↦∗ (#m::nil) ∗ ghostcell_inv ty γ m)%I with "[] Hown") as "Hown".
    { iIntros "!> !>".
      iSplit.
      - iIntros "H".
        iDestruct "H" as (vl) "[Hvl H]".
        iDestruct "H" as (γ m) "[Hghost %]".
        subst.
        iExists γ, m.
        eauto.
      - iIntros "H".
        iDestruct "H" as (γ m) "[? H]".
        iExists (#m::nil).
        iFrame "∗".
        iExists γ, m.
        eauto. }
    iMod (bor_exists with "LFT Hown") as (γ) "Hown"; first solve_ndisj.
    iExists γ.
    by iApply (bor_fracture with "LFT [Hown]"); first solve_ndisj.
    (* iMod (bor_exists with "LFT Hown") as (vl) "Hown"; first solve_ndisj.
    iMod (bor_sep with "LFT Hown") as "[Hown Hghost]"; first solve_ndisj.
    iMod (bor_exists with "LFT Hghost") as (γ) "Hghost"; first solve_ndisj.
    iMod (bor_exists with "LFT Hghost") as (n) "Hghost"; first solve_ndisj.
    iMod (bor_sep with "LFT Hghost") as "[Hghost Hn]"; first solve_ndisj.
    iMod (bor_persistent with "LFT Hn Hκ") as "[> % $]"; first solve_ndisj.
    iMod (bor_combine with "LFT Hown Hghost") as "H"; first solve_ndisj.
    subst.
    iPoseProof (bor_iff κ _ (∃ m : mnat, l ↦∗ (#m::nil) ∗ ghostcell_inv ty γ m)%I with "[] H") as "H".
    { iIntros "!> !>".
      iSplit.
      - iIntros "[Hvl Hm]".
        iExists n.
        iFrame.
      - iIntros.
        iExists 
        iDestruct "Hm" as (m) "[Hm %]".
        subst.
        iExists m.
        eauto.
      - iIntros "H".
        iDestruct "H" as (m) "[Hm Hinv]".
        
      eauto.
    iMod (bor_exists with "LFT Hghost") as (n) "Hghost"; first solve_ndisj.
    iMod (bor_sep with "LFT Hghost") as "[Hghost Hn]"; first solve_ndisj.
    iMod (bor_persistent with "LFT Hn Hκ") as "[> % $]"; first solve_ndisj.
    iMod (bor_combine with "LFT Hown Hghost") as "H"; first solve_ndisj.
    subst.
    iExists γ.
    iApply (bor_fracture with "LFT [H]"); first solve_ndisj.
    simpl.
    iExists (n).
    
    (* by iApply bor_share; first solve_ndisj.  *)
    (* rewrite /ghostcell_inv.
    - iApply "Hown".
    iApply bor_proper; last done.
    iSplit.
    - iIntros "H".
      iDestruct "H" as (vl) "[Hlvl Hx]".
      iExists vl.
      iFrame "∗".
      iDestruct "Hx" as (m) "[Hinv Hvl]".
      iExists m; iFrame.
      iIntros (γ n) "Hinv'".
      iPoseProof ("Hinv" $! γ n with "Hinv'") as "Hfoo".
      iDestruct "H" as (vl)
    done. *)
    (*by iApply bor_na.*)
    (* rewrite /ghostcell_inv /=.
    iApply bor_na; first done.
    iApply bor_proper; last done.
    iSplit.
    iIntros "H".
    iDestruct "H" as (vl) "[? H]".
    iExists vl.
    iFrame "∗".
    iDestruct "H" as (γ n
    iExists γ.
    iFrame.
    iIntros (vl) "H".
    iFrame.
    done.
    iIntros (vl) "H".
    f_equal.
    set_solver.
    done.
    iModIntro.
    iFrame.

    iApply bor_na; first done.
    iMod (bor_acc_cons with "LFT Hown Htok") as "[H Hclose]". done.
    
    iFrame.
    iApply bor_na; first done.

    rewrite /ghostcell_inv /=.
    iApply (bor_iff with "[Hown]").
    iIntros "!> !>".
    eauto.
    iFrame.
    
    iMod (bor_na tid (shrN.@l) with "Hown") as "Hna"; first done.
    rewrite /=.
    rewrite /ghostcell_inv.
    iModIntro.
    iFrame "Hna".
    iFrame.
    iFrame "Hna".
    iApply ("Hna" with "[[]").
    
    done.
    { *)*)
  Qed.
  Next Obligation.
    iIntros (ty ?? tid l) "#H⊑ H".
    iDestruct "H" as (γ) "H".
    iExists γ.
    by iApply (frac_bor_shorten with "H⊑").
  Qed.

  Global Instance ghostcell_wf α (*`{!TyWf ty}*) : TyWf (ghostcell (*ty*)α) :=
    { ty_lfts := (*ty.(ty_lfts)*)[α]; ty_wf_E := (*ty.(ty_wf_E)*)[] }.

  (* Global Instance ghostcell_type_ne : TypeNonExpansive ghostcell.
  Proof. solve_type_proper. Qed. *)

  Global Instance ghostcell_ne : NonExpansive ghostcell.
  Proof.
    solve_proper.
  Qed.

  (* Global Instance ghostcell_mono : Proper (lctx_lft_eq E L ==> subtype E L) ghostcell := _.

  Global Instance ghostcell_equiv : Proper (lctx_lft_eq E L ==> eqtype E L) ghostcell := _. *)

  Global Instance ghostcell_send α :
    Send (ghostcell α).
  Proof. by unfold ghostcell, Send. Qed.

  Global Instance ghostcell_sync α :
    Sync (ghostcell α).
  Proof. by unfold ghostcell, Sync. Qed.


  (* Global Instance cell_copy :
    Copy ty → Copy (cell ty).
  Proof.
    intros ty Hcopy. split; first by intros; simpl; unfold ty_own; apply _.
    iIntros (κ tid E F l q ??) "#LFT #Hshr Htl Htok". iExists 1%Qp. simpl in *.
    (* Size 0 needs a special case as we can't keep the thread-local invariant open. *)
    destruct (ty_size ty) as [|sz] eqn:Hsz; simpl in *.
    { iMod (na_bor_acc with "LFT Hshr Htok Htl") as "(Hown & Htl & Hclose)"; [solve_ndisj..|].
      iDestruct "Hown" as (vl) "[H↦ #Hown]".
      simpl. assert (F ∖ ∅ = F) as -> by set_solver+.
      iDestruct (ty_size_eq with "Hown") as "#>%". rewrite ->Hsz in *.
      iMod ("Hclose" with "[H↦] Htl") as "[$ $]".
      { iExists vl. by iFrame. }
      iModIntro. iSplitL "".
      { iNext. iExists vl. destruct vl; last done. iFrame "Hown".
        by iApply heap_mapsto_vec_nil. }
      by iIntros "$ _". }
    (* Now we are in the non-0 case. *)
    iMod (na_bor_acc with "LFT Hshr Htok Htl") as "($ & Htl & Hclose)"; [solve_ndisj..|].
    iDestruct (na_own_acc with "Htl") as "($ & Hclose')"; first by set_solver.
    iIntros "!> Htl Hown". iPoseProof ("Hclose'" with "Htl") as "Htl".
    by iMod ("Hclose" with "Hown Htl") as "[$ $]".
  Qed.

  Global Instance cell_send :
    Send ty → Send (cell ty).
  Proof. by unfold cell, Send. Qed.
End cell.

Section typing.
  Context `{typeG Σ}.

  (** The next couple functions essentially show owned-type equalities, as they
      are all different types for the identity function. *)
  (* Constructing a cell. *)
  Definition cell_new : val := funrec: <> ["x"] := return: ["x"].

  Lemma cell_new_type ty `{!TyWf ty} : typed_val cell_new (fn(∅; ty) → cell ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (_ ϝ ϝl qϝl ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=. done.
  Qed.

  (* The other direction: getting ownership out of a cell. *)
  Definition cell_into_inner : val := funrec: <> ["x"] := return: ["x"].

  Lemma cell_into_inner_type ty `{!TyWf ty} :
    typed_val cell_into_inner (fn(∅; (cell ty : type)) → ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (_ ϝ ϝl qϝl ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=. done.
  Qed.

  Definition cell_get_mut : val :=
    funrec: <> ["x"] := return: ["x"].

  Lemma cell_get_mut_type ty `{!TyWf ty} :
    typed_val cell_get_mut (fn(∀ α, ∅; &uniq{α} (cell ty)) → &uniq{α} ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ϝl qϝl ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=. done.
  Qed.

  Definition cell_from_mut : val :=
    funrec: <> ["x"] := return: ["x"].

  Lemma cell_from_mut_type ty `{!TyWf ty} :
    typed_val cell_from_mut (fn(∀ α, ∅; &uniq{α} ty) → &uniq{α} (cell ty)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ϝl qϝl ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=. done.
  Qed.

  Definition cell_into_box : val :=
    funrec: <> ["x"] := return: ["x"].

  Lemma cell_into_box_type ty `{!TyWf ty} :
    typed_val cell_into_box (fn(∅;box (cell ty)) → box ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ϝl qϝl ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=. done.
  Qed.

  Definition cell_from_box : val :=
    funrec: <> ["x"] := return: ["x"].

  Lemma cell_from_box_type ty `{!TyWf ty} :
    typed_val cell_from_box (fn(∅; box ty) → box (cell ty)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ϝl qϝl ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=. done.
  Qed.

  (** Reading from a cell *)
  Definition cell_get ty : val :=
    funrec: <> ["x"] :=
      let: "x'" := !"x" in
      letalloc: "r" <-{ty.(ty_size)} !"x'" in
      delete [ #1; "x"];; return: ["r"].

  Lemma cell_get_type ty `{!TyWf ty} `(!Copy ty) :
    typed_val (cell_get ty) (fn(∀ α, ∅; &shr{α} (cell ty)) → ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ϝl qϝl ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (x'). simpl_subst.
    iApply type_letalloc_n; [solve_typing| |iIntros (r); simpl_subst].
    { apply (read_shr _ _ _ (cell ty)); solve_typing. }
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.

  (** Writing to a cell *)
  Definition cell_replace ty : val :=
    funrec: <> ["c"; "x"] :=
      let: "c'" := !"c" in
      letalloc: "r" <-{ty.(ty_size)} !"c'" in
      "c'" <-{ty.(ty_size)} !"x";;
      delete [ #1; "c"] ;; delete [ #ty.(ty_size); "x"] ;; return: ["r"].

  Lemma cell_replace_type ty `{!TyWf ty} :
    typed_val (cell_replace ty) (fn(∀ α, ∅; &shr{α}(cell ty), ty) → ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ϝl qϝl ret arg). inv_vec arg=>c x. simpl_subst.
    iApply type_deref; [solve_typing..|].
    iIntros (c'); simpl_subst.
    iApply type_new; [solve_typing..|]; iIntros (r); simpl_subst.
    (* Drop to Iris level. *)
    iIntros (tid) "#LFT #HE Htl HL HC".
    rewrite 3!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val.
    iIntros "(Hr & Hc & #Hc' & Hx)".
    destruct c' as [[|c'|]|]; try done. destruct x as [[|x|]|]; try done.
    destruct r as [[|r|]|]; try done.
    iMod (lctx_lft_alive_tok α with "HE HL") as (q') "(Htok & HL & Hclose1)"; [solve_typing..|].
    iMod (na_bor_acc with "LFT Hc' Htok Htl") as "(Hc'↦ & Htl & Hclose2)"; [solve_ndisj..|].
    iDestruct "Hc'↦" as (vc') "[>Hc'↦ Hc'own]".
    iDestruct (ty_size_eq with "Hc'own") as "#>%".
    iDestruct "Hr" as "[Hr↦ Hr†]". iDestruct "Hr↦" as (vr) "[>Hr↦ Hrown]".
    iDestruct (ty_size_eq with "Hrown") as ">Heq". iDestruct "Heq" as %Heq.
    (* FIXME: Changing the order of $Hr↦ $Hc'↦ breaks applying...?? *)
    wp_apply (wp_memcpy with "[$Hr↦ $Hc'↦]").
    { by rewrite Heq. }
    { f_equal. done. }
    iIntros "[Hr↦ Hc'↦]". wp_seq.
    iDestruct "Hx" as "[Hx↦ Hx†]". iDestruct "Hx↦" as (vx) "[Hx↦ Hxown]".
    iDestruct (ty_size_eq with "Hxown") as "#%".
    wp_apply (wp_memcpy with "[$Hc'↦ $Hx↦]"); try by f_equal.
    iIntros "[Hc'↦ Hx↦]". wp_seq.
    iMod ("Hclose2" with "[Hc'↦ Hxown] Htl") as "[Htok Htl]"; first by auto with iFrame.
    iMod ("Hclose1" with "Htok HL") as "HL".
    (* Now go back to typing level. *)
    iApply (type_type _ _ _
           [c ◁ box (&shr{α}(cell ty)); #x ◁ box (uninit ty.(ty_size)); #r ◁ box ty]
    with "[] LFT HE Htl HL HC"); last first.
    { rewrite 2!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val.
      iFrame "Hc". rewrite !tctx_hasty_val' //. iSplitL "Hx↦ Hx†".
      - iFrame. iExists _. iFrame. iNext. iApply uninit_own. done.
      - iFrame. iExists _. iFrame. }
    iApply type_delete; [solve_typing..|].
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.

  (** Create a shared cell from a mutable borrow.
      Called alias::one in Rust.
      This is really just [cell_from_mut] followed by sharing. *)
  Definition fake_shared_cell : val :=
    funrec: <> ["x"] :=
      let: "x'" := !"x" in
      letalloc: "r" <- "x'" in
      delete [ #1; "x"];; return: ["r"].

  Lemma fake_shared_cell_type ty `{!TyWf ty} :
    typed_val fake_shared_cell (fn(∀ α, ∅; &uniq{α} ty) → &shr{α}(cell ty)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ϝl qϝl ret arg). inv_vec arg=>x. simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk HT".
    rewrite tctx_interp_singleton tctx_hasty_val.
    iApply (type_type _ _ _ [ x ◁ box (&uniq{α}(cell ty)) ]
            with "[] LFT HE Hna HL Hk [HT]"); last first.
    { by rewrite tctx_interp_singleton tctx_hasty_val. }
    iApply type_deref; [solve_typing..|]. iIntros (x'). simpl_subst.
    iApply (type_letalloc_1 (&shr{α}(cell ty))); [solve_typing..|]. iIntros (r). simpl_subst.
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.*)

End ghostcell.

  (* Axiom lft_create_strong :
    ∀ (Σ : gFunctors) (H : invG Σ) (lftG : lftG Σ) (E : coPset) (G : gset lft),
    ↑lftN ⊆ E → lft_ctx ={E}=∗ ∃ κ : lft, ⌜κ ∉ G⌝ ∧ (1).[κ] ∗ □ ((1).[κ] ={↑lftN,∅}▷=∗ [†κ]).

  Arguments lft_create_strong {_ _ _} _ _ _.*)

Section typing.
  Context `{cinvG Σ, typeG Σ, ghostcellG Σ, singletonG Σ}.

(*
Lemma spawn_spec (Ψ : val → iProp Σ) e (f : val) :
  IntoVal e f →
  {{{ ∀ c, finish_handle c Ψ -∗ WP f [ #c] {{ _, True }} }}}
    spawn [e] {{{ c, RET #c; join_handle c Ψ }}}.
Proof.
  iIntros (<- Φ) "Hf HΦ". rewrite /spawn /=.
  wp_let. wp_alloc l as "Hl" "H†". wp_let.
  iMod (own_alloc (Excl ())) as (γf) "Hγf"; first done.
  iMod (own_alloc (Excl ())) as (γj) "Hγj"; first done.
  rewrite heap_mapsto_vec_cons heap_mapsto_vec_singleton.
  iDestruct "Hl" as "[Hc Hd]". wp_write.
  iMod (inv_alloc N _ (spawn_inv γf γj l Ψ) with "[Hc]") as "#?".
  { iNext. iRight. iExists false. auto. }
  wp_apply (wp_fork with "[Hγf Hf Hd]").
  - iApply "Hf". iExists _, _, _. iFrame. auto.
  - iIntros "_". wp_seq. iApply "HΦ". iExists _, _.
    iFrame. auto.
Qed.
*)

  (* Constructing a cell. *)
  (* Definition spawn (call_once : val) : val :=
    funrec: <> ["f"] :=
      let: "call_once" := call_once in
      let: "join" := spawn [λ: ["c"],
                            letcall: "r" := "call_once" ["f":expr] in
                            finish ["c"; "r"]] in
      letalloc: "r" <- "join" in
      return: ["r"]. *)
 
  (*   Definition cell_new : val := funrec: <> ["x"] := return: ["x"]. *)
  Definition ghostset_new (call_once : val) (R_F : type) : val :=
    funrec: <> [(*"n";*)"f"] :=
      let: "call_once" := call_once in
      letalloc: "n" <- #0 in
      letcall: "r" := "call_once" ["f";"n"]%E in
      letalloc: "r'" <-{ R_F.(ty_size)} !"r" in
      delete [ #R_F.(ty_size); "r"];;
      (* delete [ #1; "n"];; *)
      (*letcall: "r" := *)(*return: ["call_once" ["f";#0]]%E*)(*in
      return: ["r"]*)
      (*(*if: !"n" ≤ #-1 then (panic [])
      else*)
      let: "r" := "f" [(*"n"*)#0] in*)
      return: ["r'"].

  Lemma ghostset_new_type F R_F call_once `{!TyWf F, !TyWf R_F} :
    typed_val call_once (fn(∀ α, ∅; F, ghostset α) → R_F) →
    typed_val (ghostset_new call_once R_F) (fn(∅; (*int, *)(*(fn(∀ α, ∅; F, ghostset α) → R_F)*)F) → R_F).
  Proof.
    iIntros (Hf E L). iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros (_ ϝ ϝl qϝl ret args). inv_vec args=>(*n *)env. simpl_subst.
    (* Foo *)
    iApply type_let; [apply Hf|solve_typing|]. iIntros (f); simpl_subst.
    (*iIntros (tid) "#LFT'".
    iMod (lft_create with "LFT'") as (α) "[Htok #Hα]"; first done.
    (*iMod (@ghostcell_init _ _ (GhostcellPreG Σ _)) as (GC) "GC".*)
    (*iMod (inv_open with "GC") as "HGC".*)
    (* iMod ().*)
    
    
    iAssert lft_ctx with "[LFT']" as "LFT"; first done.
    iClear "LFT'".
    iRevert (tid) "LFT".*)
    iIntros (tid) "#LFT #HE Hna HL Hc (Hf & Henv & _)".
    wp_let.
    wp_op.
    wp_case.
    wp_alloc n as "Hn" "Hdead".
    wp_let.
    rewrite !heap_mapsto_vec_singleton.
    wp_write.
    iAssert (∀ E : coPset, (*⌜↑ghostcellN ⊆ E⌝ → *)⌜↑lftN ⊆ E⌝ → |={E}=> ∃ α, tctx_elt_interp tid ((LitV n : expr) ◁ box (ghostset α)) ∗ 1.[α])%I with "[Hn Hdead]" as "Hn'".
    { iIntros (E' (*Hghost*) Hlft).
      iMod (own_alloc (● (0%nat : mnat))) as (γ) "Hown"; first done.
      iMod (cinv_alloc _ ghostcellN ((*∃ n' : mnat, *)own γ (● (0%nat : mnat)))%I with "[Hown]") as (*(γ') *)"Hinv"; first by eauto.
      iMod (lft_alloc_name γ with "LFT") as (α) "[#Hsing [Htok #Hα]]"; first done. (* "[% [Htok #Hα]]"; first done.*)
      
      (* iMod (lft_create_strong _ (gset_dom A) with "LFT") as (α) "[% [Htok #Hα]]"; first solve_ndisj.
      iMod (own_update with "Hinv") as "[Hinv Hown]".
      { apply auth_update_alloc.
        apply (alloc_singleton_local_update _ α (((λ k : mnatUR, ● k) (0%nat : mnatUR)))); last done.
        apply (lookup_gset_to_gmap_None (gset_dom A)) in H1.
        rewrite lookup_fmap fmap_None.
        rewrite gset_to_gmap_dom lookup_fmap in H1.
        by apply fmap_None in H1. }
      iMod ("Hcancel" with "[Hinv]") as "_".
      { iExists (<[ α := 0%nat]> A). by rewrite -fmap_insert. } *)
      iExists (α).
      rewrite !tctx_hasty_val.
      rewrite ownptr_own.
      rewrite -heap_mapsto_vec_singleton.
      iFrame "Htok".
      iExists n, (Vector.cons (LitV 0) Vector.nil).
      iSplitR; first done.
      simpl.
      rewrite freeable_sz_full.
      iFrame.
      iExists 0%nat.
      (* iExists 0%nat, γ. *)
      iSplitL; last done.
       (* pose proof (auth_frag_op (({[α := ● n]}) : ghostcell_stR) (({[ α := ◯ n]}) : ghostcell_stR)).
    Set Printing All.

    rewrite H2.*)
      (* rewrite -{1}(right_id (A := gsingletonUR) _ _ (_, T)) pair_op cmra_comm_L -pair_op own_op.
      iDestruct "Hsing" as "[$ _]". *)
      (* iMod (cinv_alloc _ ghostcellN with "Hown") as (γ') "Hinv". *)
      iExists γ.
      iFrame "#".
      (* by iMod (inv_alloc ghostcellN with "Hown") as "$". *)
      (* iFrame "Hinv".
      iFrame. *)
      iFrame "∗".
      done.
      (* rewrite /ghostset_inv.
      by iFrame. *)
      (* rewrite {1}(comm op T (ε : coPset_disjUR)).
      rewrite -(left_id_L _ _ T).
      
      pose proof ucmra_unit_right_id {[ encode α := to_agree γ ]}.
      rewrite -{1}H2.
      pose proof (({[encode α := to_agree γ]}, T)) with (({[encode α := to_agree γ]}, ε) ⋅ (ε, T)); last first.
      { rewrite pair_op (left_id_L _ _ T). rewrite ucmra_right_id. (right_id _ _ ε). pose proof (ucmra_unit_left_id_L (A := coPset_disjUR)). rewrite H2. pose proof ()ε. apply leibniz_equiv. iff.
                               rewrite . done. set_solver. eauto.
      { rewr eauto.
      rewrite -{1}(Nat.max_id 0) -mnat_op_max.
    replace (0%nat : nat) with (mnat_op 0%nat 0%nat : nat); last set_solver.
    (* pose proof (auth_frag_op (({[α := ● n]}) : ghostcell_stR) (({[ α := ◯ (mnat_op 0%nat 0%nat)]}) : ghostcell_stR)).*)
    rewrite -{2}(Nat.max_id n) -mnat_op_max -op_singleton.
    rewrite /mnat_op /Nat.max.
    rewrite H2.

      rewrite -op_singleton.
      rewrite -op_singleton auth_frag_op -{2}(Nat.max_id n) -mnat_op_max auth_frag_op.

      rewrite -op_singleton auth_frag_op -{2}(Nat.max_id n) -mnat_op_max auth_frag_op.
      rewrite -op_singleton auth_frag_op cmra_assoc own_op -auth_frag_op op_singleton.

      rewrite auth_both_op.
      rewrite auth_update_alloc.
      rewrite (auth_update_alloc with "Hinv").

      iFrame "Hown".
      iFrame "∗".
      iFrame.
      iFrame.

      rewrite /freeable_sz.
      efz5sizdpliy; lsdy fonr.vniNext.
      iExists 0%mnat.
      iSplit.
      iExists 0, γ.
      iExists γ.
      loc : loc).
      rewrite /own_ghostcell_auth /ghostcells_inv /=.
      iSplitR "Htok"; last done.
      iExists n.
      iExists (Vector.cons (LitV 0) Vector.nil).
      iSplitR; first done.
      iSplitL "Hn"; first done.
      rewrite /to_val.
      rewrite freeable_sz_full.
      iSplitR "Hdead"; last by iFrame.
      iExists 0%nat.
      iModIntro.
      iModIntro.
      iSplitL; last done.
      by iFrame.

      (* iExists n.
      iExists (Vector.cons (LitV 0) Vector.nil).
      rewrite /to_val.
      rewrite freeable_sz_full.
      iSplitR "Hdead"; last by iFrame.
      (* iMod (@ghostcell_init _ _ (GhostcellPreG Σ _)) as (GC) "GC". *)
      rewrite /ghostset_inv /=.
      iExists 0%nat.
      iModIntro.
      iModIntro.
      iSplitL; last done.
      iIntros (E'' Hghost') "GC".
      iInv "GC" as (A) "> Hinv" "Hcancel".
      rewrite /own_ghostcell_auth /ghostcells_inv /=.
      iMod (own_update with "Hinv") as "[Hinv Hown]".
      { apply auth_update_alloc.
        apply (alloc_singleton_local_update _ α (((λ k : mnatUR, ● k) (0%nat : mnatUR)))); last done.
        apply (lookup_gset_to_gmap_None (gset_dom A)) in H2.
        rewrite lookup_fmap fmap_None.
        rewrite gset_to_gmap_dom lookup_fmap in H2.
        by apply fmap_None in H2. }
      iMod ("Hcancel" with "[Hinv]") as "_".
      { iExists (<[ α := 0%nat]> A). by rewrite -fmap_insert. }
      by iFrame.
      (* done.
      iModIntro.
      iSplit; last done.
      done.
      Set Printing All.
      iApply "Hown".
      Set Printing All.
      iFrame "Hown".
      iFrame "∗".
      
      
        done.
        rewrite gset_to_gmap_dom in H1.
        rewrite /to_ghostcell_stR.
        rewrite lookup_fmap.
        rewrite lookup_fmap in H1.
        rewrite fmap_None.
        by apply fmap_None in H1.
        rewrite option_fmap in H1.

        rewrite /const /= in H1.
        rewrite /=.
        rewrite -H1.
        rewrite H1.
        rewrite lookup_gset_to_gmap_Some.
        rewrite 
        rewrite /const /= in H1.
        
        
        rewrite -(imap_const in H1.
        rewrite (const_fmap _ _ (gset_dom A)) in H1.
        rewrite /const /= in H1.
        rewrite /gset_to_gmap /=.
        
        eauto.
        apply _.
        done.*)

      rewrite auth_both_op.
      rewrite auth_update_alloc.
      rewrite (auth_update_alloc with "Hinv").
      iMod ("Hcancel" with "[]").
      iNext.
      iSplitL; last done.
      iSplitL.
      iSplit; last done. *)*)}
      iMod ("Hn'" with "[%]") as (α) "[Hn Htok]"; [solve_typing..|].
      (* iSpecialize ("Hn'" $! ⊤ with "[%] [%]"); [solve_typing..|].*)
      (*rewrite -!tctx_interp_singleton.
      iCombine "Ht Htctx" as "Ht".
      rewrite -tctx_interp_app. *)
      (* wp_let.
      iMod ("Hn'" with "[]") as (α) "[Hn Htok]".
      admit. *)
      wp_let.
      (* rename n into n'.
      simpl.
      remember (Lit (LitLoc n')) as n.
      clear n' Heqn. *)
      (* iApply (type_type _ _ _ [n ◁ box (ghostset α); f ◁ (fn(∀ α0 : lft, ∅; F, ghostset α0) → R_F); env ◁ box F] with "[] LFT HE Hna HL Hc [$Hf $Henv $Hn //]").
      (* done.
      admit. *)
      clear tid.
      iClear "HE LFT". *)
    (* iIntros (tid) "#LFT #HE Hna HL Hk (Hn & Hf & Henv & _)". *)
    (* iMod (lctx_lft_alive_tok α _ 1%Qp with "HE [Htok]") as (?) "(Hα' & HL' & Hclose1)";[try solve_typing..|].
    iModIntro.
    rewrite /=.

    rewrite /=.*)
    iMod (lctx_lft_alive_tok (ϝ ⊓ lft_intersect_list ϝl) with "HE HL") as (qϝf) "(Hϝf & HL & Hclosef)"; [solve_typing..|].
    (* iMod (lctx_lft_alive_tok (ϝ ⊓ lft_intersect_list ϝl) with "HE HL") as (?) "(Hϝ & HL & Hclose2)";[solve_typing..|]. *)

    iDestruct (lft_intersect_acc with "Htok Hϝf") as (?) "[Hαϝ Hcloseα]".
    rewrite !tctx_hasty_val.
    iApply (type_call_iris _ [α; ϝ ⊓ lft_intersect_list ϝl] α [_;_]  _ _ _ _ (*(λ α, (*[_; #0 ◁ ghostset α]*)_)*) with "LFT HE Hna [Hαϝ] Hf [Hn Henv]"); try solve_typing.
    + rewrite /=.
      by rewrite right_id.
    + rewrite /= right_id.
      rewrite !tctx_hasty_val.
      by iFrame.
    + iIntros (r) "Hna Hf Hown".
      simpl_subst.
      iDestruct ("Hcloseα" with "[Hf]") as "[Htok Hf]"; first by rewrite right_id.
      iMod ("Hclosef" with "Hf HL") as "HL".
      wp_let.
      iApply (type_type _ _ _ [ r ◁ box R_F ]
            with "[] LFT HE Hna HL Hc"); try solve_typing; last by rewrite !tctx_interp_singleton tctx_hasty_val.
      iApply type_letalloc_n; [solve_typing..|].
      iIntros (r').
      simpl_subst.
      iApply type_delete; [solve_typing..|].
      (* iApply type_delete; [try solve_typing..|]. *)
      iApply type_jump; solve_typing.

      (*iApply type_delete; [solve_typing..|].


    admit.
    by rewrite right_id. 

    done.

      iApply type_letalloc_n; [solve_typing..|].
      iIntros (r').
      simpl_subst.
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.

      iApply type_delete; [solve_typing..|].

    iApply (type_memcpy R_A); [solve_typing..|].


      admit.
      iExists 
      
      


      
      iFrame.


      i
      iExists n.
      rewrite /=.
      iFF
      iModIntro.
      iIntros.
    wp_case_false.
    case_bool_decide.

    iApply (type_letalloc_1 (ghostset α) with "[Htok]"); try solve_typing.
    { iIntros (tid qL) "#LFT #E $ $".
      rewrite (tctx_hasty_val _ #0).
      iMod (lft_create with "LFT") as (α) "[Htok #Hα]"; first done.
      iMod (@ghostcell_init _ _ (GhostcellPreG Σ _)) as (GC) "GC".

      (*iExists 0%nat.*)
      (*iSplitL; last done.*)
      iPoseProof (Hty $! 0%nat ⊤ with "[LFT]") as "Hty"; first done.
      iSpecialize ("Hty" with "LFT").
      iMod "Hty" as (γ) "Hty".
      iExists γ, 0%nat.
      by iSplitL; last by iFrame.
      
      (* iIntros "!>".
      rewrite /=.
      rewrite /ghostset_inv.
      iApply "Hty".
      iModIntro "!>".
      iMod "Hty".
      by iApply "Hty".
      iMod "Hty".
      iMod "Hty".
      by iApply Hty.*) }

    assert (∀ (n : nat) E, ⌜↑lftN ⊆ E⌝ → lft_ctx -∗ |={E}=> ∃ γ, (ghostset_inv α (*γ*) n(*∃ (a' : authR ghostcell_stR),  ⌜a' = (● {[α := 0%nat]})⌝ ∧ *)(*own ghostcell_name (*a'*)(● {[α := 0%nat]})*)))%I as Hty. (*with "[]" as "Hty".*)
    { 
      (* iInv ghostcellN as (b) "[>Hty _]". *)
      iIntros (n E' HE) "#LFT".
      iMod (own_alloc (● ∅ : authR ghostcell_stR)) as (γ) "Hown".
      done.
      iMod (bor_create E' α ((*{E'}*)|==> own γ(*ghostcell_name*) ((*◯*) (● {[ α := n ]})))%I with "LFT [Hown]") as "[Hbor Hclose]"; first done.
      { iModIntro.
        (*iExists γ.*)
        iApply (own_update with "Hown").
        rewrite -(op_singleton α n n%nat).
        rewrite (auth_both_op {[ _ := _]}).

        (* eapply auth_update_alloc. *)
        rewrite (auth_both_op {[ _ := _]}).
        eapply auth_update_alloc.

        
        eapply alloc_unit_singleton_update.
        (* rewrite auth_both_op. *)
        replace n with (n ⋅ 0%nat); last first.
        { rewrite nat_op_plus. lia. }
        rewrite 

          (*omega.
          rewrite mnat_op_max.
        -  
        rewrite mnat_op_max.*)
        rewrite -(op_singleton α n n%nat).
        rewrite (auth_both_op {[ _ := _]}).
        eapply auth_update_alloc.
        rewrite /local_update.
        intros ??.
        intros.
        rewrite /=.
        simpl in *.
        split; first by apply singleton_valid.
        
        
        by apply singleton_valid.
        set_solver.
        eauto.
        set_solver.
        eapply auth_local_update.
        rewrite cmra_update_op_r.

        eapply insert_local_update.

        eapply auth_update_alloc.
        rewrite /cmra_update.
        iApply (own_update_2 _ _  (◯ {[ α := n ]}) with "Hown").
        rewrite -auth_both_op.
        iFrame.
        rewrite /op /=.
        rewrite /=.
        rewrite -auth_frag_op.
        iApply (own_update with "Hown").
        Rewrite cmra_update_op_r.

        rewrite (auth_both_op {[ _ := _]}).
        eapply (auth_update_alloc).
        

        rewrite {1}auth_both_op.

        eapply insert_local_update.
        rewrite prod_local_update.
        pose p(insert_alloc_local_update ∅ ε α n).
        rewrite alloc

        eapply (alloc_singleton_local_update ).
      iApply alloc_unit_singleton_update.

        apply alloc_local_iupdate.
        apply auth_local_update.
        apply _.
        done.
        eapply auth_update.
        iApply own_update.
        iApply own_alloc.
        admit.
        (* iSplitL; first by (iPureIntro; lia).
        iMod (own_alloc (● ∅ : authR ghostcell_stR)) as (γ) "Hown".
        admit.
        admit.*) }
      iExists γ. done. }




        (*iExact (∃ γ (m : nat), ⌜m ≤ n⌝ ∗ own γ(*ghostcell_name*) ((*◯*) (◯ {[ α := n ]})))%I.
        iExact (ghostcell_inv α 0)%I.
      iMod (bor_acc_atomic with "LFT [Hbor]") as "[H|[??]]"; first done.
      iApply "Hbor".
      

      iMod (bor_acc_atomic_strong with "LFT [Hbor]") as "[H|[??]]"; first done.
      done.
      iMod (bor_acc_atomic_strong with "LFT [Hbor] []") as (?) "(_ & Hbor & _)".
      iMod bor_acc_strong.

      iMod (at_bor_acc_tok with "LFT Htok Hα").
      iMod (inv_alloc_open ghostcellN _ ghostcells_inv)as "[#Hinv Hclose]"; first solve_ndisj.
      iModIntro "!>".
      iInv ghostcellN as (b) "Hty".
      [Hty H]".


      rewrite /=.
      iApply own_alloc_strong.
      iApply (own_alloc _ b; last first.
      iApply alloc_unit_singleton_update.
      iApply (own_update _  with "[Htok]").

      iApply (own_update ).
      eapply auth_update_alloc.
      iApply own_updateP.
      eapply alloc_updateP_strong.
      iApply own_updateP.
      iApply (own_update _  with "[Htok]").
      iApply alloc_updateP_strong.
      iApply auth_update_alloc.
      alloc_updateP_strong'.

      rewrite /=.
      iApply fuctions.ofe_insert_
      Set Printing All.
      epose proof (alloc_updateP' (K := lft) (H := lft_countable) (A := (authR natUR)) (∅ : gmapUR _ _) (● 0%nat)).
      intros (?).
      eapply (insert_update ∅ α ).
      eapply insert_updateP.

      eapply alloc_unit_singleton_update=>//.
      by apply auth_valid_discrete.
      rewrite /LeftId.
      iIntros (?).

      apply auth_valid.
 
      {[ α := ● 0%nat ]}).
      eapply alloc_updateP.
      eapply insert_updateP.
      eapply insert_valid.
      eapply gmap_insert_discrete.
      eapply alloc_unit_singleton_update=>//.
      by apply auth_valid_discrete.
      apply _.
      done.
      Set Printing All.
      apply (auth_valid.
      pose proof (@auth_valid).
      rewrite auth_valid.
      apply auth_own_valid.
      apply auth_own_valid.
      apply auth_vaild_discrete.

      set_solver.
      rewrite insert_update.
      
      
      (*iPoseProof (own_update ghostcell_name) as "Hown".
      iApply fupd_mask_mono.
      rewrite -bupd_fupd.
      iApply bupd_mono.
      iMod (own_update with "[]") as "!> _".
      iApply own_alloc.
      iApply (bupd_trans (own ghostcell_name _))%I.
      iApply bupd_elim.
      iApply own_update.
      iIntros "H".
      iApply own_valid.
      rewrite auth_own_valid.*)
    }*)
      
    iApply (type_letalloc_1 (ghostset α) with "[Htok]"); try solve_typing.
    { iIntros (tid qL) "#LFT #E $ $".
      rewrite (tctx_hasty_val _ #0).
      (*iExists 0%nat.*)
      (*iSplitL; last done.*)
      iPoseProof (Hty $! 0%nat ⊤ with "[LFT]") as "Hty"; first done.
      iSpecialize ("Hty" with "LFT").
      iMod "Hty" as (γ) "Hty".
      iExists γ, 0%nat.
      by iSplitL; last by iFrame.
      
      (* iIntros "!>".
      rewrite /=.
      rewrite /ghostset_inv.
      iApply "Hty".
      iModIntro "!>".
      iMod "Hty".
      by iApply "Hty".
      iMod "Hty".
      iMod "Hty".
      by iApply Hty.*) }
    iIntros (n).
    simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk (Hn & Hf & Henv & _)".
    wp_let.
    (* iMod (lctx_lft_alive_tok α _ 1%Qp with "HE [Htok]") as (?) "(Hα' & HL' & Hclose1)";[try solve_typing..|].
    iModIntro.
    rewrite /=.

    rewrite /=.*)
    iMod (lctx_lft_alive_tok (ϝ ⊓ lft_intersect_list ϝl) with "HE HL") as (qϝf) "(Hϝf & HL & Hclosef)"; [solve_typing..|].
    (* iMod (lctx_lft_alive_tok (ϝ ⊓ lft_intersect_list ϝl) with "HE HL") as (?) "(Hϝ & HL & Hclose2)";[solve_typing..|]. *)

    iDestruct (lft_intersect_acc with "Htok Hϝf") as (?) "[Hαϝ Hcloseα]".
    rewrite !tctx_hasty_val.
    iApply (type_call_iris _ [α; ϝ ⊓ lft_intersect_list ϝl] α [_;_]  _ _ _ _ (*(λ α, (*[_; #0 ◁ ghostset α]*)_)*) with "LFT HE Hna [Hαϝ] Hf [Hn Henv]"); try solve_typing.
    + rewrite /=.
      by rewrite right_id.
    + rewrite /= right_id.
      rewrite !tctx_hasty_val.
      by iFrame.
    + iIntros (r) "Hna Hf Hown".
      simpl_subst.
      iDestruct ("Hcloseα" with "[Hf]") as "[Htok Hf]"; first by rewrite right_id.
      iMod ("Hclosef" with "Hf HL") as "HL".
      wp_let.
      iApply (type_type _ _ _ [ r ◁ box R_F ]
            with "[] LFT HE Hna HL Hk"); try solve_typing; last by rewrite !tctx_interp_singleton tctx_hasty_val.
      iApply type_letalloc_n; [solve_typing..|].
      iIntros (r').
      simpl_subst.
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.

      iApply type_delete; [solve_typing..|].

    iApply (type_memcpy R_A); [solve_typing..|].


      rewrite ownptr_own.
      iDestruct "Hown" as (l vl) "[% [> Hl Hown]]".
      subst r'.

    iApply (type_memcpy R_A); [solve_typing..|].

      wp_apply (wp_memcpy with "[Hl] []"). $Hc'↦]").

      (* rewrite (heap_mapsto_vec_singleton l 1%Qp vl). *)
      wp_bind (! _)%E.
      wp_apply (wp_memcpy with "[Hl] []"). $Hc'↦]").

      iApply (wp_read_na with "[Hl] []").
      iFrame.

      wp_read.
      wp_bind (! _)%E.
      iApply (wp_read_na with "[] []").
      iApply tac_wp_read.
      iApply wp_read.

      wp_read.
      iApply (type_type _ _ _ [ r' ◁ box R_F ]
            with "[] LFT HE Hna HL Hk"); try solve_typing; last by rewrite !tctx_interp_singleton tctx_hasty_val.

      rewrite /box /=.

      rewrite heap_mapsto_vec_singleton. wp_read. wp_let.

      wp_delete.
      wp_apply (wp_delete _ _ _ [_] with "[]")=>//.
      Hr Hr†]")=>//.

      wp_bind (! _)%E.
      wp_read.
      wp_read.
      iApply (type_type _ _ _ [ r' ◁ box R_F ]
            with "[] LFT HE Hna HL Hk"); try solve_typing; last by rewrite !tctx_interp_singleton tctx_hasty_val.
      iApply type_jump.
      rewrite /tctx_interp !tctx_hasty_val.

    + iApply type_type.
    rewrite /box /=.
    iFrame "∗".
    iFrame.
    solve_typing.
    
    iFrame.
lctx_lft_alive_tok
    rewrite /=.
    rewrite right_id.
    rewrite /llctx_interp /llctx_elt_interp /=.
    solve_typing.
    HE Hna [] Hf [Henv]").

    iApply (type_call_iris _ [ϝ ⊓ lft_intersect_list ϝl] ϝ [_;_] _ _ _ _ (λ α, (*[_; #0 ◁ ghostset α]*)_) with "LFT HE Hna [Hϝf] Hf [Henv]").

    wp_lam.
    wp_apply wp_new; try done.


    iApply type_delete; [solve_typing..|].

    iApply type_let; try solve_typing..|].
    iIntros (tid) "#LFT #HE Hna HL Hk (Hn & Hf & Henv & _)".
    iApply type_call_iris.
(*      i
      rewrite /=.
      rewrite /tctx_extract_hasty /= /tctx_incl. iIntros (qL) "LFT".
      iApply tctx_extract_hasty_further.

    [apply Hf|solve_typing|]. iIntros (f); simpl_subst.
*)
   (* 
    
    iFrame.
    rewrite type_new.
    iApply type_new=>//.
    iApply type_let; [apply Hf|solve_typing|]. iIntros (f); simpl_subst.

    (* Drop to Iris. *)
    pose (ghostset_new).
    unfold ghostset_new in v.*)
    iIntros (tid) "#LFT #HE Hna HL Hk (Hf & Henv & _)".

    iApply type_let; [apply Hf|solve_typing|]. iIntros (f); simpl_subst.
    iApply type_jump.

    re
    Set Printing All.
    iApply type_jump.
    solve_typing. 

    iIntros (tid) "#LFT #HE Hna HL Hk (Hf & Henv & _)".
    iMod (lft_create with "LFT") as (α) "[Htok #Hhα]"; first done.
    rewrite !tctx_hasty_val.

    iApply (wp_app [_; λ (x : val), (*typed_val x (ghostcell α)*)(*ghostcell_inv *)(∃ (n : nat) γ, (*ty.(ty_own)*)(*ghostset_inv vl α γ*)(∃ m : nat, own γ (● ({[ α := 0 ]}))) ∗ ⌜x = #n⌝)%I] _ f [env;#0]%E _ with "[Henv] [Hf]").
    { done. }
    { apply _. }
    { rewrite /=.
      iSplitL.
      rewrite !tctx_hasty_val.
      admit. admit. }
    { iIntros.
      rewrite /=.
      rewrite /box ownptr_own.

      rewrite 
      rewrite /tctx_elt_interp /box.
      ownptr_own.

      rewrite /tctx_elt_interp /=.
      rewrite /=.
      
      first done.
    first done.

    iApply wp_app.
    admit.
    admit.
    iIntros.
    r
    
    (*iMod na_alloc as (tid') "Htl".*)
    iMod (lctx_lft_alive_tok (ϝ ⊓ lft_intersect_list ϝl) with "HE HL") as (qϝf) "(Hϝf & HL & Hclosef)"; [solve_typing..|].
    rewrite !tctx_hasty_val.
    iMod (lft_create with "LFT") as (α) "[Htok #Hhα]"; first done.

    iApply (type_call_iris _ [ϝ ⊓ lft_intersect_list ϝl] ϝ [_;_] _ _ _ _ (λ α, (*[_; #0 ◁ ghostset α]*)_) with "LFT HE Hna [Hϝf] Hf [Henv]").
      as "Hfoo".
    iApply (type_call_iris _ [ϝ ⊓ lft_intersect_list ϝl] () [_;_] with "LFT HE Hna [Hϝf] Hf [Henv]").


    iApply (type_call_iris _ [ϝ ⊓ lft_intersect_list ϝl] () [_] with "LFT HE Htl [Hϝ1] HfA [HenvA]").
    
    rewrite !tctx_interp_singleton.

    iApply (type_let _ _ _ _ ([(*n ◁ int; *)f ◁ (fn(∀ α, ∅; ghostset α) → ty)])
                             (λ r, [r ◁ box R_F])); try solve_typing;[ | |].

    admit.
    { 
      iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=.
      done.

      rewrite /tctx_extract_ctx.
      rewrite /=.
      rewrite /tctx_interp /tctx_elt_interp /=.

      rewrite tctx_interp_singleton.
      iIntros "!> *". rewrite tctx_interp_singleton tctx_hasty_val.
      iIntros "?". by iFrame. }

 
      admit.
    }

    iIntros (v).
    simpl_subst.
    iApply type_jump; solve_typing. 

    iApply type_let; [|solve_typing|].
    admit.
    iIntros (r).
    simpl_subst.
    iApply type_jump. admit.
    solve_typing.
      
       [solve_typing..|].
      iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=.


      
      iIntros (qL) "#LFT #E Hna L C [Hn Hf]".
simpl_subst. iIntros (c) "Hfin". iMod na_alloc as (tid') "Htl". wp_let. wp_let.
      wp_bind (BinOp _ _ _).
      wp_bind (! _)%E.
      rewrite !tctx_hasty_val.
      rewrite {2}/box ownptr_own.
      iDestruct "Hn" as (l_n vl_n) "[% [Hl_n [Hown_n Hfree_n]]]".
      rewrite {2}/int /ty_of_st {1}/ty_own /=.
      inv_vec vl_n=>n'.
      rewrite /=.
      destruct n'=>//; rewrite /=; try by iDestruct "Hown_n" as "> ?".
      destruct l=>//; rewrite /=; try by iDestruct "Hown_n" as "> ?".
      iClear "Hown_n".
      subst n.
      iDestruct "Hl_n" as "> Hl_n".
      rewrite heap_mapsto_vec_singleton.
      wp_read.
      wp_op; case_bool_decide.
      wp_case.
      rewrite /panic.
      iApply wp_hasty.
      rewrite /tctx_elt_interp.
      iExists _.
      rewrite /=.
      wp_rec.
      iApply (type_call_iris with "LFT E Hna [] [] [] []").
      wp_apply
      iApply type_fn.
      wp_
      wp_bind (LitV ☠%V).
      iApply wp_value=>//.
      solve_typing.
      apply _.
      simple_subst.
      
      iApply wp_value.
      iApply panic_type.
      wp_apply panic_type.
      w_read.
      iApply "Hown_n".
      o
      admit.
      destruct l=>//.
      rewrite /=.
      iAssert (▷ ∃ n' : Z, ⌜vec_to_list (vl_n) = [(#n' : val)]⌝)%I with "[Hown_n]" as "> %".
      { iModIntro.
        destruct (vec_to_list (vl_n)) eqn:Hvl; first by rewrite Hvl.
        rewrite Hvl /=.
        destruct v as [v'|v']; last done.
        destruct v'=>//.
        iExists n0.
        by destruct l. }
      destruct H2 as [n' H2].
        iDestruct "Hn" as "> %".
        destruct l; last done.
        iPureIntro.
        rewrite /= in Hvl.
        destruct vl_n.
        O
        rewrite Hvl.
        rewrite /=.
        solve_typing.
        subst.
        subst vl_n.
        rewrite Hvl.
        rewrite Hvl /=.
        destruct l; last done.
        (*rewrite heap_mapsto_vec_singleton.*)
        rewrite (heap_mapsto_vec_singleton l_n).
        subst n.
        
        iPureIntro.
        eauto.
        rewrite /=.
        destruct l
        destruct l eqn:Hl; subst l; last first.
        destruct v.
        rewrite /=.
        
        rewrite Hl.
        { by rewrite {2}Hvl.
        
        iDestruct "Hown_n" as "[?|?]".
        iExists n.
      

      iDestruct "Hown_n" as "[Hown_n | _]".
      rewrite /ty_own.
      iSpecialize ("Hn" with "[] Hn1").
      iApply read.
      iApply tac_wp_read.
eapply (tac_wp_read _).
      wp_read.
      rewrite /Read.
      rewrite /Read.
      wp_read.
      iAssert (∃ n' : Z, ⌜n = #n'⌝)%I with "[Ht]" as "%".
      { rewrite /tctx_interp /= !tctx_hasty_val [box int]lock.
        i
      }
      
      destruct (bool_decide (#n ≤ 0)).
      case_bool_decide.
      n ≤ 0.
      iApply wp_var.
      wp_bind (LitV 0).
      iApply wp_value.
      iApply wp_value; firs.
      wp_lit.
      wp_read.
      wp_bind(0).

      wp_bind (#n).
      wp_case.


      case_bool_decide (n ≤ #0).

      wp_pure (BinOp _ _ _).

      wp_op; case_bool_decide; wp_if.
      wp_bind.
      wp_op.
      wp_case.
      case_bool_decide.
      iApply type_if; try solve_typing.
      rewrite /elem_of.
      solve_typing.
      done.
      rewrite /=.
      [| |].
      iApply (type_let _ _ _ _ ([n ◁ int; f ◁ (fn(∀ α, ∅; ghostcell α) → ty)])
                             (λ r, [r ◁ box ty])); try solve_typing; [ | |].
      { iIntros (tid) "#LFT #HE $ $ [Hn [Hf _]]". rewrite !tctx_hasty_val [fn _]lock.
        iMod (lft_create with "LFT") as (α) "[Htok #Hhα]"; first done.
        iApply (wp_app [λ (x : val), (*typed_val x (ghostcell α)*)(*ghostcell_inv *)(∃ (n : nat) γ, (*ty.(ty_own)*)(*ghostset_inv vl α γ*)(∃ m : nat, own γ (● ({[ α := n ]}))) ∗ ⌜x = #n⌝)%I] _ f [n : expr] _ with "[Hn]"); first done.
        simpl_subst.
        iSplitL; last done.
        iApply wp_value.
        rewrite /int /=.
        iExists n.
        admit.
        iExists n.
        wp_seq.
        iIntros "H".
        iIntros (?).
        simpl_subst.
        wp_pure #.
        iApply wp_value.
        apply wp_pure.
        wp_pur.
        wp_value_head.
        wp_apply wp_pure.
        eauto 10.
        set_solver.
        solve_typing.

        
        solve_typing.
        wp_apply wp_app.
        rewrite /tctx_interp /tctx_elt_interp /=.
        rewrite /=.
        
        iFrame.
        wp_apply wp_fork.
        iApply wp_app.
        wp_apply wp_app.
        wp_lam.
        wp_apply wp_app. admit.
        rewrite /=.
        first reflexivity.
        (wp_fork with "[Hγf Hf Hd]").

                iFrame.wp_call.
        iFrame.
        iIntros "Hf HΦ". rewrite /spawn /=.

        
        simpl_subst. iIntros (c) "Hfin". iMod na_alloc as (tid') "Htl". wp_let. wp_let.

        
        unlock.
        iApply (spawn_spec _ (join_inv retty) with "[-]"); last first.
      { iIntros "!> *". rewrite tctx_interp_singleton tctx_hasty_val.
        iIntros "?". by iFrame. }

 
        admit.
      }
      iIntros (r).
      simpl_subst.
      iApply type_jump; solve_typing.
      
       [solve_typing..|].
      iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=.
      done.


      iApply Otype_finish.
      iApply type_call_iris.
      solve_typing.
            iApply type_let.

      iApply type_jump; [solve_typing..|].

      iApply type_let.
      iApply type_jump.

      iApply type_jump; try solve_typing.
      iIntros (qL) "#LFT #E Hna L C Ht".
      iApply (type_call_iris _ [] () [_] _ _ f with "LFT E Hna [] [] [] []").
      L Ht [Henv]").
O      i
      iApply type_jump; last first.
      iApply tctx_incl nil.
      - 
      [| |solve_typing].
    iApply type_jump; [solve_typing..|].

    iApply type_letalloc_1; [solve_typing..|]. iIntros (r). simpl_subst.

    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=. done.*)
  Qed.

  Definition ghostcell_new : val :=
    funrec: <> [(*"n";*)"n"] :=
      let: "n'" := !"n" in
      letalloc: "r" (*<-{1}*)<- !"n'" in
      return: ["r"].

  Lemma ghostcell_new_type :
    typed_val ghostcell_new (fn(∀ '(α, β), ∅; &shr{β} (ghostset α)) → (ghostcell α))%T.
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros ([α β] ϝ ϝl qϝl ret args). inv_vec args=>(*n *)n. simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (n'); simpl_subst.
    iApply type_new; [solve_typing..|].
    iIntros (r); simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk (Htm & _ & #Hn' & _)".
    rewrite !tctx_hasty_val.
    iDestruct (shr_is_ptr with "Hn'") as (l) "%".
    inversion H3; subst; clear H3.
    iDestruct "Hn'" as (m γ γc) "#Hn'".
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "(Hβ & HL & Hclose)"; [solve_typing..|].
    iMod (frac_bor_acc with "LFT Hn' Hβ") as (qβ') "[[> Hn'↦ [#Hs [#Hβcinv Hβcown]]] Hcloseβ]"; first done.
    (* { apply fractional_sep; first apply _.
      apply fractional_sep; first apply _.
      
      apply fractional_sep; last apply _. } *)
    rewrite !heap_mapsto_vec_singleton.
    (* iPoseProof (cinv_open with "Hβcinv Hβcown") as "Hinv"; first done. *)
    (* iInv "Hβcinv" as "HA". as "HA" "HB". *)
    
    (* eapply fractional_sep; first apply _.
    eapply fractional_sep; first apply _.
 apply persistent_fractional.
    simpl.
    apply _.
    iMod (lft_create with "LFT") as (ν) "[[Htok1 Htok2] #Hhν]". done.

    iDestruct (lft_intersect_acc with "Hβtok2 Htok2") as (q) "[Htok Hclose]".

    iApply (fupd_mask_mono (↑lftN)); first done.

    iMod (lft_
    iApply fupd_wp.
    iM
    iMod (frac_bor_atomic_acc with "LFT Hn'"); first done. *)

    wp_read.
    iApply fupd_wp.
    iMod (cinv_open with "Hβcinv Hβcown") as "[> Hown [Hβcown Hclosec]]"; first done.
    iAssert (|==> own γ (● m) ∗ own γ (◯ m))%I with "[Hown]" as "> [Hown #Hr]".
    { rewrite -own_op. iApply (own_update with "Hown"). apply auth_update_alloc.
      by apply mnat_local_update. }
    (* iDestruct "Hown" as (γ') "Hown". *)

    iMod ("Hclosec" with "Hown") as "_".
    iMod ("Hcloseβ" with "[$Hn'↦ $Hs $Hβcinv $Hβcown]") as "Hβ".
    iMod ("Hclose" with "Hβ HL") as "HL".
    rewrite ownptr_own.
    iDestruct "Htm" as (l' vl) "(% & > Hvl & _ & > Hfree)".
    subst.
    inv_vec vl=>rl'.
    simpl_subst.
    rewrite heap_mapsto_vec_singleton.
    iIntros "!>".
    wp_write.
    iApply (type_type _ _ _ [(LitV l') ◁ box (ghostcell α)] with "[] LFT HE Hna HL Hk").
    { iApply type_jump; solve_typing. }
    rewrite tctx_interp_singleton tctx_hasty_val ownptr_own.
    iExists l', (Vector.cons #m Vector.nil).
    iSplit; first done.
    rewrite heap_mapsto_vec_singleton.
    iFrame "∗".
    simpl_subst.
    iExists γ, m.
    iSplit; last done.
    rewrite /ghostcell_inv.
    by iFrame "#".
    (* iSplitL "Hvl"; first by rewrite -heap_mapsto_vec_singleton.
    iSplitR "Hfree"; last done.
    iIntros "!>". iApply "Hvl". iApply "Hvl".

    
    

    ; #x ◁ box (uninit ty.(ty_size)); #r ◁ box ty]).

    wp_eauto
    wp_bind.
    wp_bind (r <- #m)%E.

    wp_write.
    wp_write.
    wp_read.
    wp_write.
    iApply (type_letalloc_n (ghostcell α) ((*&uniq{β} *)own_ptr 1 (ghostcell α)) ((*&uniq{β} (ghostcell α)*)own_ptr 1 (uninit 1)) _ _ _); [| |].
    { eapply tctx_extract_hasty_further.
      eapply tctx_extract_hasty_here; first done.
      iIntros (qL) "HL !> #HE".
      iSplit; first done.
      iSplit; iIntros "!>".
      - iIntros (tid vl) "#Hshr".
        destruct vl as [|v vl]; first done.
        destruct vl; last done.
        rewrite ownptr_own.
        rewrite /=.
        iDestruct (shr_is_ptr with "Hshr") as (l) "%".
        inversion H2; subst.
        iDestruct "Hshr" as (m γ) "Hshr".
        iExists l, _.
        iSplit; first done.
        iMod (frac_bor_atomic_acc).
        iMod (frac_bor_acc).
        iMod 
        rewrite /

        iFrame "%".
        

    iMod
    iSplit; first done.
    rewrite /type_incl.
    iIntros "Ht".
    eapply tctx_extract_hasty_borrow_share. first done.
    
    admit.
    eapply read_own_move.
    (* eapply read_shr.
    iIntros (vl).  "#LFT #HE $ (Htm & Htn & _)". 

    iIntros 
    simpl.
    admit.*)
    iIntros (r'); simpl_subst.
    iApply type_jump; solve_typing.

    iApply (type_letalloc_n (ghostcell α) _ _ []). [solve_typing..|].

    iApply type_letalloc_n; [solve_typing..|]. iIntros (r'); simpl_subst.

    iApply type_new; [solve_typing..|]. iIntros (r'); simpl_subst.

    iApply type_let.
    admit.
    admit.

    iApply type_let; [| solve_typing | ].
    iApply type_deref. [solve_typing..|].
    iApply type_deref; [| | | solve_typing].

    iApply type_new; [solve_typing..|].
    iIntros (r'); simpl_subst.
    iApply type_memcpy.
    
    iApply type_deref.

    iApply (type_assign ); [|solve_typing|].
    admit.
    iApply type_jump; solve_typing.
    
    iApply type_let; [|solve_typing|].
    iApply typed_read.
    iApply wp_shr_read.
    admit.
    iIntros (?).
    simpl_subst.
    admit.
    iApply type_assign; [|solve_typing..|].
    iApply type_letalloc.
    iApply type_let; [solve_typing|].
    admit.
    iIntros (r'); simpl_subst.
    
    iApply type_new; [solve_typing..|].
    iIntros (r'); simpl_subst.
    admit.
    iIntros (r''); simpl_subst.
    iApply type_jump; try solve_typing.
    [apply type_deref_instr|solve_typing|done].
    iApply type_deref; [solve_typing..|]. iIntros (r); simpl_subst.
    iApply type_assign; [solve_typing..|]. iIntros (r'); simpl_subst.

    
    iIntros (tid) "#LFT #HE Hna HL Hk (Htm & Htn & _)".
    rewrite !tctx_hasty_val. rewrite ownptr_own.
    wp_read.

    iApply type_deref.
    iApply (type_deref ).
    iApply (type_letalloc_1 (ghostcell α) _ _ []); [| |].
    { 
      iIntros (tid qL) "#LFT #HE $ (Htm & Htn & _)". 
      rewrite !tctx_interp_singleton !tctx_hasty_val.
      rewrite tctx_elt_interp_hasty_path; last first.
      simpl.
      rewrite tctx_hasty_val'; last first.
      simpl.
      iApply 


      rewrite tctx_hasty_val.
      rewrite tctx_interp_singleton.
      wp_read.
      wp_read.
      rewrite !tctx_interp_cons tctx_interp_singleton !tctx_hasty_val.

      iApply type_deref_instr.
      iIntros (tid qL) "#LFT".
      rewrite -tctx_hasty_val.
      eapply type_deref_instr. |solve_typing|done].

      [apply type_deref_instr|solve_typing|done].

      eapply tctx_extract_hasty_here.
       iIntros (tid) "#LFT #HE Hna HL Hk (Htm & #Htn & _)".

      apply (type_deref_instr _ _). (ghostcell α)).
      solve_typing.
      rewrite tctx_hasty_val.
      rewrite 3!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val.

      admit. (*rewrite tctx_extract_hasty_here_copy.*)
    }
    iIntros (r'). simpl_subst.
    iApply type_jump; solve_typing.

    iApply type_letalloc_1.
    iApply type_deref; [solve_typing..|]. iIntros (r); simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk (Htm & #Htn & _)".
    rewrite !tctx_hasty_val.
    (*rewrite tctx_extract_hasty_share.*)
    rewrite ownptr_own /=.
    iDestruct "Htm" as (lm vlm) "(% & > Hlm & #Hown & _)".
    inv_vec vlm=>vl. subst n.
    rewrite !heap_mapsto_vec_singleton /=.
    rewrite /ty_own /=.
    destruct vl; last by iDestruct "Hown" as "> Hown".
    destruct l=>//; try by iDestruct "Hown" as "> Hown".
    destruct r; last done.
    destruct l0=>//.
    simpl_subst.
    (* rewrite !shr_is_ptr /=.
    iDestruct "Htm" as (lr) "%".
    iDestruct "Hown" as "> Hown".
    iDestruct "Hown" as (ll) "%". *)
    (* iPoseProof (at_bor_acc with "LFT Htn") as "Hbor"; [solve_ndisj..|]. *)
    iApply fupd_wp.
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "(Hβ & HL & Hclose)"; [try solve_typing..|].
    iApply fupd_trans.
    (* iMod (at_bor_acc_tok _ _ (*(↑lftN ∪ ↑shrN.@l0)*) with "LFT Htn Hβ") as "[> Hβ Hcloseβ]"; [done..|]. *)
    rewrite /ghostset_inv /=.
    rewrite -op_singleton auth_frag_op -{2}(Nat.max_id n) -mnat_op_max auth_frag_op.

    iDestruct "Hβ" as (vl) "[Hlβ Hβ]".
    iDestruct "Hβ" as (n) "[Hβ %]".
    rewrite /ghostset_inv /=.
    rewrite -op_singleton auth_frag_op -{2}(Nat.max_id n) -mnat_op_max auth_frag_op.
    rewrite -op_singleton auth_frag_op cmra_assoc own_op -auth_frag_op op_singleton.
    iDestruct "Hβ" as "(Hβ & Hβ')".
    iMod ("Hcloseβ" with "[Hlβ Hβ]").
    { iExists vl. iFrame. iExists n. by iFrame. }
    

    rewrite auth_frag_op.
    rewrite -(op_singleton α n n).


    iAssert (ghostcell_ctx) as "#GC"; first by admit.

    iMod (own_update with "Hβ").
    { AR
      auth_update.
    rewrite auth_both_op.
    pose proof (auth_frag_op (({[α := ● n]}) : ghostcell_stR) (({[ α := ◯ n]}) : ghostcell_stR)).
    Set Printing All.

    rewrite H2.
    pose proof (auth_frag_op (({[α := ● n]}) : ghostcell_stR) (({[ α := ◯ (mnat_op n n)]}) : ghostcell_stR)).
    rewrite -{2}(Nat.max_id n) -mnat_op_max -op_singleton.
    rewrite /mnat_op /Nat.max.
    rewrite H2.
    Set Printing All.
               (@singletonM lft (auth nat) (ucmra_car ghostcell_stR)
                  (@map_singleton lft (auth nat) (ucmra_car ghostcell_stR)
                     (@gmap_partial_alter lft lft_eq_dec lifetime.lft_countable
                        (cmra_car (authR mnatUR)))
                     (@gmap_empty lft lft_eq_dec lifetime.lft_countable
                        (cmra_car (authR mnatUR)))) α
                  (@Auth nat (@Some (excl nat) (@Excl nat n)) (@ε nat (ucmra_unit natUR)))

    rewrite H2.
    rewrite auth_frag_op.
    auth_update.

    rewrite auth_frag_op.
    rewrite (auth_both_op (◯ {[α := ● (n ⋅ n)]})).
    iMod (auth_update with "Hβ").
    alloc.
    rewrite (auth_both_op with "Hβ").
    rewrite auth_update.
    rewrite auth_frag_op.
    rewrite (auth_both_op.
    rewrite auth_both_op.
    rewrite 
    rewrite auth_valid.
    rewrite auth_frag_op.
    rewrite -(op_singleton α n n).
    replace (n : nat) with (mnat_op n n : nat); last set_solver.
    rewrite mnat_op.
    rewrite mnat_local_update.
    rewrite mnat_local_update.
    rewrite mnat_op.
    rewrite mnat_local_update.
    rewrite -
    rewrite -op_singleton.
    rewrite auth_both_op.

    iMod "[H↦ Hcloseβ]"; [solve_ndisj..|]. as (qlx') "[H↦ Hcloseβ]". done.
.

    iApply fupd_elim.
    rewriteiApply (fupd_mask_weaken _ ((↑lftN ∪ ↑shrN.@l0) ∖ ↑shrN.@l0) with "[]").
    
    iApply (fupd_mask_weaken ((↑lftN ∪ ↑shrN.@l0) ∖ ↑shrN.@l0) with "[] []").
    iMod "Hat".

    iApply (wp_mask_mono _ (↑lftN ∪ ↑shrN.@l0)); first done.
    { apply union_subseteq_l. }
    iPoseProof (at_bor_acc_tok _ _ (↑lftN ∪ ↑shrN.@l0) with "LFT Htn Hβ") as "Hat"; [set_solver..|].
    replace ((↑lftN ∪ ↑(shrN.@l0)) ∖ ↑(shrN.@l0) : coPset) with (↑lftN : coPset); last first.
    
    { (*eapply namespace_subseteq_difference.*)
      rewrite union_comm_L.
      apply leibniz_equiv.
      eapply difference_union.
      eapply union_difference.

      rewrite (coPset_comm _ (↑lftN) (↑shrN.@l0)).
      rewrite -(union_difference).
      (↑lftN : coPset)).
      { eapply namespace_subseteq_difference.  eapply union_subseteq.
      rewrite coPset.coPset_disj_union.
      iApply iApply fupd_mask_fupd.
    last by set_solver.
    rewrite (fupd_mask_same (; try set_solver.
    (* rewrite (fupd_mask_same (↑lftN) (↑lftN\↑lftN))); first set_solver. *)

    rewrite /wp.
    rewrite /wp'.
    rewrite /wp_pre.
    rewrite /wp_aux.
    iMod "Hat".
    wp_let.
    iMod "Hat".
      as (qlx') "[H↦ Hcloseβ]". done.
    rewrite /⊤
    rewrite /wp' /=.
    Set Printing All.

    iMod (
    iMod "Htn".
    (* wp_read. *) wp_let.
    wp_op; wp_case.
    iDestruct "Hown" as "> Hown".
    inversion H1; inversion H2; subst.
    clear H1 H2.
    

    iApply type_letalloc_1; [solve_typing..|].
    iIntros (r'); simpl_subst.
    [apply type_deref_instr|solve_typing|done].
    iApply type_deref; [solve_typing..|]. iIntros (r); simpl_subst.
    iApply type_assign; [solve_typing..|]. iIntros (r'); simpl_subst.
    iApply type_jump; [solve_typing..|].
    iApply type_let; [try solve_typing..|].
    iApply (type_letalloc_1 (ghostcell α) _ _ [](*_ [_]*) (*[n ◁ box (&shr{β} (ghostset α))]*)); [|solve_typing..|].
    {
      iIntros (tid qL) "#LFT #HE $ Ht". 
      rewrite !tctx_interp_singleton.
      rewrite !tctx_hasty_val.
      (* iApply tctx_extract_hasty_here.
      rewrite tctx_interp_cons tctx_interp_singleton !tctx_hasty_val.

      iApply tctx_extract_hasty. tctx_hasty_val. *)
      iAssert (ghostcell_ctx) as "#GC"; first by admit.
      iInv "GC" as (A) "> H" "Hclose".
      rewrite /own_ghostcell_auth /=.
      rewrite ownptr_own.
      iDestruct "Ht" as (l vl) "(% & Hl & Hown & _)".
      subst n.
      inv_vec vl=>n'. simpl_subst.
      rewrite !heap_mapsto_vec_singleton.
      
      wp_read.
      wp_load.
      rewrite tctx_hasty_val.
      rewrite /tctx_elt_interp.
    }
    iIntros (r).
    simpl_subst.
    iApply type_jump; solve_typing.*)
    Qed.

  Global Instance ghostcell_inv_fractional lm α γm :
    Fractional (λ q : Qp, (∃ m : mnat, lm ↦∗{q} (#m::nil) ∗ ghostcell_inv α γm m)%I).
  Proof.
    intros ??.
    iSplit.
    - iIntros "H".
      iDestruct "H" as (m) "[H #Hghost]".
      iDestruct "H" as "[H1 H2]".
      iSplitL "H1"; iExists m; eauto.
    - iIntros "[H1 H2]".
      iDestruct "H1" as (m1) "[Hm1 #H1]".
      iDestruct "H2" as (m2) "[Hm2 #H2]".
      iCombine "Hm1 Hm2" as "Hm".
      rewrite heap_mapsto_vec_op; last done.
      iDestruct "Hm" as "[% Hm]".
      inversion H3; subst; clear H3.
      apply Z_of_nat_inj in H5; subst.
      iExists m2; eauto.
  Qed.

  Definition ghostcell_get : val :=
    funrec: <> [(*"n";*)"s";"c"] :=
      let: "n" := !"s" in
      let: "m" := !"c" in
      if: !"n" + #1 ≤ !"m" then !#☠ else
      let: "r" := new [ #0] in return: ["r"].


  Lemma ghostcell_get_type :
    typed_val ghostcell_get (fn(∀ '(α, β), ∅; &shr{β} (ghostset α), &shr{β} (ghostcell α)) → unit)%T.
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros ([α β] ϝ ϝl qϝl ret args). inv_vec args=>(*n *)s c. simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (n); simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (m); simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL HC (_ & Hm & _ & Hn & _)".
    rewrite !tctx_hasty_val.
    iDestruct (shr_is_ptr with "Hm") as (lm) "%"; inversion H3; subst; clear H3.
    iDestruct (shr_is_ptr with "Hn") as (ln) "%"; inversion H3; subst; clear H3.
    simpl in *.
    wp_bind (!#ln)%E.
    iDestruct "Hm" as (γm) "Hm".
    iDestruct "Hn" as (n γn γc) "Hn".
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "([Hβ1 Hβ2] & HL & Hclose)"; [solve_typing..|].
    (* rewrite -{3}(Qp_div_2 qβ) llctx_interp_fractional.
    iDestruct "HL" as "[HL1 HL2]". *)
    iMod (frac_bor_acc with "LFT Hn Hβ1") as (qβn) "[[> Hn↦ [#Hs1 [#Hβcinv Hβcown]]] Hcloseβ1]"; first solve_ndisj.
    iMod (frac_bor_acc with "LFT Hm Hβ2") as (qβm) "[Hβ2 Hcloseβ2]"; first solve_ndisj.
    iDestruct "Hβ2" as (m) "[> Hm↦ [#Hs2 Hown]]".
    rewrite !heap_mapsto_vec_singleton.
    wp_read.
    wp_op.
    wp_read.
    wp_op.
    wp_case.
    iCombine ("Hs1 Hs2") as "Hs".
    rewrite pair_op left_id_L op_singleton.
    iPoseProof (own_valid _ (_ : gsingleton) with "Hs") as "%".
    (* simpl in H3.
    rewrite /valid /cmra_valid /= /gsingleton_valid in H3. *)
    (* change (({[encode α := to_agree γn ⋅ to_agree γm]}, ε).2) with (CoPset ∅) in H3. *)
    destruct H3 as [? _].
    apply singleton_valid, agree_op_invL' in H3.
    subst.
    iApply fupd_wp.
    iMod (cinv_open with "Hβcinv Hβcown") as "[> Hown' [Hβcown Hclosec]]"; first done.
    iCombine "Hown Hown'" as "Hown".
    iPoseProof (own_valid _ (_ : auth mnat) with "Hown") as "%".
    iDestruct "Hown" as "[Hown Hown']".
    iMod ("Hclosec" with "Hown'") as "_".
    iMod ("Hcloseβ2" with "[Hm↦ Hown $Hs2]") as "Hq1";
      first by (iExists m; rewrite heap_mapsto_vec_singleton; iFrame "∗").
    iMod ("Hcloseβ1" with "[Hn↦ $Hs1 Hβcinv Hβcown]") as "Hq2"; first by iFrame "∗#".
    iCombine "Hq1 Hq2" as "Htok".
    iMod ("Hclose" with "Htok HL") as "HL".
    iModIntro.
    setoid_rewrite cmra_comm_L in H3.
    setoid_rewrite auth_valid_discrete_2 in H3.
    destruct H3 as [? ?].
    rewrite /included in H3.
    setoid_rewrite leibniz_equiv_iff in H3.
    destruct H3.
    rewrite /op /cmra_op /mnatUR /ucmra_op /= /ucmra_op /mnat_op in H3.
    pose proof (Max.le_max_l m x).
    rewrite -H3 in H5.
    assert (¬(n + 1%nat ≤ m)) by lia.
    case_bool_decide.
    done.
    iApply (type_type _ _ _ []
            with "[] LFT HE Hna HL HC []"); last by rewrite tctx_interp_nil.
    iApply (type_new _); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_jump; solve_typing.
    (*simpl in H3.
    simpl in H3.

    rewrite {2}/op /cmra_op /authR.
    rewrite 

    setoid_rewrite elem_of_disjoint in H3.
    setoid_rewrite elem_of_gset_to_coPset in H3.
    setoid_rewrite elem_of_dom in H3.
    simpl in H3.
    setoid_rewrite <- elem_of_disjoint in H3.
    specialize (H3 (encode α)).
    rewrite co
    rewrite elem_of in H3.
    rewrite elem_of_of_gset in H3.
    
    apply set_unfold in H3.
    
    simpl in H3.
    rewrite 
    rewrite pair_op in H3.
    rewrite agree_op_invL in H3.
    
    rewrite {1}/op /cmra_op /agreeR /= /agree_op /=.
    rewrite agree_
    rewrite gmap
    change (ε ⋅ ε : coPset_disj) with (ε : coPset_disj).
    rewrite right_id.
    case_bool_decide.
    apply _.
    eauto.
    wp_call.
    iApply (type_type with "LFT").
    wp_value.
    wp_ret.
    iApply type_case_shr; try solve_typing.
    iApply type_if; try solve_typing.
    iApply type_op.
    iApply type_new; [solve_typing..|].
    iIntros (r); simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk (Htm & _ & #Hn' & _)".
    rewrite !tctx_hasty_val.
    iDestruct (shr_is_ptr with "Hn'") as (l) "%".
    inversion H3; subst; clear H3.
    iDestruct "Hn'" as (m γ γc) "#Hn'".
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "(Hβ & HL & Hclose)"; [solve_typing..|].*)
  Qed.

  Definition ghostset_push : val :=
    funrec: <> ["s"] :=
      let: "n" := !"s" in
      "n" <- !"n" + #1;;
      let: "r" := new [ #0] in return: ["r"].

  Lemma ghostset_push_type :
    typed_val ghostset_push (fn(∀ '(α, β), ∅; &uniq{β} (ghostset α)) → unit).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros ([α β] ϝ ϝl qϝl ret args). inv_vec args=>(*n *)s. simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (n); simpl_subst.
    (* iApply type_plus.
    iApply (type_assign (&uniq{β} (ghostset α)) (ghostset α) (&uniq{β} (ghostset α)) _ _ [] n (!n + #1)).
    + apply solve_typing.
    iApply type_read.
    (* iApply type_assign; [|eapply (write_uniq _ _ β (ghostset α)); solve_typing|].
    solve_typing. *) *)
    iIntros (tid) "#LFT #HE Hna HL HC (_ & Hn & _)".
    rewrite !tctx_hasty_val.
    iDestruct (uniq_is_ptr with "Hn") as (ln) "%"; inversion H3; subst; clear H3.
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "(Hβ & HL & Hclose)"; [solve_typing..|].
    iMod (bor_acc with "LFT Hn Hβ") as "[H↦ Hclose']"; first solve_ndisj.
    iDestruct "H↦" as (vl) "[> H↦ Hn]".
    iDestruct "Hn" as (n) "[Hn > %]".
    inversion H3; subst; clear H4.
    rewrite !heap_mapsto_vec_singleton.
    wp_read.
    wp_op.
    wp_write.
    iDestruct "Hn" as (γ γc) "[#Hs [Hcinv Hcown]]".
    iMod (cinv_cancel with "Hcinv Hcown") as "> Hown"; first solve_ndisj.
    iMod (own_update _ _ (● (n+1 : mnat)%nat ⋅ _) with "Hown") as "[Hown _]".
    { apply auth_update_alloc.
      apply mnat_local_update.
      lia.
    }
    clear γc.
    iMod (cinv_alloc _ ghostcellN with "Hown") as (γc) "Hcinv".
    iMod ("Hclose'" with "[H↦ Hs Hcinv]") as "[Hn Hβ]".
    { iExists (#(n+1)::nil).
      rewrite heap_mapsto_vec_singleton.
      iFrame "∗".
      iIntros "!>".
      iExists (n + 1)%nat.
      iSplitL; last by (iPureIntro; do 3 f_equal; lia).
      iExists γ, γc.
      iFrame "#∗".
    }
    iMod ("Hclose" with "Hβ HL") as "HL".
    iApply (type_type _ _ _ []
            with "[] LFT HE Hna HL HC []"); last by rewrite tctx_interp_nil.
    iApply (type_new _); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_jump; solve_typing.
  Qed.

End typing.

(* For the real thing...

   First, we should always be able to either allocate a new entry in the map, or learn that one
   already exists (independently of the disjointness constraint).

   Second, we should always be able to own empty at any name, so whatever name is selected in the
   map entry, we can use that one at empty.

   Now, if we make the entry at that name a gmap, we can merge into it as long as we can prove
   that we have a fresh one.  We can just allocate a fresh name straightaway as the owner of some
   iProp (using the infinite set of tokens available as usual to prove it's disjoint) and use it
   to store the owned proposition for the underlying type; then we can allocate that name from the
   shared map since it's from the infinite set.  But I guess what we should actually store is the
   fractional token required to access the invariant storing the owned proposition... I guess the
   trick would be to be able to allocate new stuff in the invariant map (owned by the token)
   without actually having access to the token.  Not that that's strictly necessary to implement
   the API, but it would be cool since it's the way it's currently written and I'd like to know
   that that pattern is safe.

   We start by "loading" the token into the invariant, and then we "fire" it on access... but for
   that to work seems difficult, since how can we fire it if we only have shared access?

   cinv_open only requires *part* of an invariant, but it doesn't really let you modify it.

   Wait, maybe we can do something with authoritative?  If we have the owned version then the
   auth version must include it, right?

   Nah, that can't work.  But maybe it's actually fine...

   The *map* doesn't exactly need to be authoritative.  But the actual transferred entity does,
   so the authoritative fragment probably needs to be stored or accessible through just one of
   the two.

   Can we give everyone a fraction of ownership to use the invariant?

   Actually, we can allocate a cinv without needing the token, can't we?

   ∃ P', □ ▷ (P ↔ P') ∗ inv N (P' ∨ cinv_own γ 1)

   How about:
   ∀ qL : ● M, ○ M ⋅ { [γ] := iProp Σ }

   that name in the owned GhostCell; then it can own its own iProp.
  *)