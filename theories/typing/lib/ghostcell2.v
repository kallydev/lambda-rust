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

(* Definition foo := fix go (n : nat) {struct n} := 3%nat.

Definition foo' : forall n, foo n = 3%nat :=
  fun n =>
    match n as n0 return (foo n0 = 3%nat) with
    | S n' => eq_refl
    | O => eq_refl
    end.
    (*match (foo n) as n0 return (match n0 with S n0' => foo (S n0') = 3%nat | O => True end) with
    | S n' => eq_refl
    | O => I
    end.
*)

Definition foo'' := fun n =>
                      let fp := (fun m : nat => fix go (n : nat) {struct n} := m) in fp 3%nat n.

Eval cbv in (foo'' = fun n : nat => 3%nat).
Check (fun n => (let n := 3%nat in fix go (m : nat) {struct m} := n) n).
Definition foo_go' := 
               fix go' (m'' : nat) {struct m''} :=
                 match m'' with
                 | O => Type
                 | S m'' => nat -> (go' m'')%type
                 end.
Definition foo_ungo' := 
               fix ungo' (m'' : nat) (xs : vec nat m'') (T : foo_go' m'') {struct xs} : Type :=
                 (match xs as xs' in (vec _ m') return forall (H : m'' = m'), Type
                  with
                  | Vector.nil =>
                    fun H => match H in _ = m' return foo_go' m' with eq_refl => T end
                  | @Vector.cons _ x n tl =>
                    fun H =>
                      ungo' n tl (match H in _ = n' return foo_go' n' with eq_refl => T end x)
                  end) eq_refl.

Definition endless := (fix go u := (fun u => tt) (go tt)).
Eval cbn in (endless tt).
(* Eval cbv in (endless tt). (* Stack overflow! *) *)

(*Lemma retract_impossible (A : Type) (B := Type) (f : A -> (A -> B)) (g: (A -> B) -> A)
      (*¬(forall (x : B), x = x) ->*)
  (* (ff : B) *)
  :
    forall (y : A), exists (x : A -> B), ¬(f (g x) y = x y).
Proof.
  subst B.
  intros w.
  set (y (x : A) := (f w w) -> False).
  exists y.
  intros Hretract.
  pose proof (Hretract) as H2.
  rewrite /y Hretract in H2.
  assert (y (g y) -> False) as H.
  { intros Hx.
    by apply (match H2 in (_ = T) return T with eq_refl => Hx end). }
  apply H.
  symmetry in H2.
  exact (match H2 in (_ = T) return T with eq_refl => H end).
Qed.
*)

Definition is_Some' {A : Type} (mx : option A) := { x : A & mx = Some x }.

Lemma is_Some'_Some {A : Type} {a : option A} : is_Some a -> is_Some' a.
Proof.
  intros Hx.
  apply is_Some_alt in Hx.
  destruct a as [a|]; last done.
  by exists a.
Defined.

Lemma lawvere_fixpoint (A : Type) (B : Type) (b : B) (lfp : B -> B)
                       (f : forall a : A, option (A -> B)) :
  { fx : forall a : A, B &
              forall (g : (forall a : A, B) -> A),
                { Hsome : is_Some (f (g fx)) &
                          (is_Some_proj Hsome (g fx)) = fx (g fx) } ->
                lfp (fx (g fx)) = fx (g fx) }.
Proof.
  (*set (lfa_fix (x : A) := match g x with Some v => lfa v | None => b' end).*)
  set (fixpoint (x : A) := match f x with Some g => lfp (g x) | None => b end).
  exists fixpoint.
  intros g [Hsome Hretract].
  (* exists (fixpoint (g fixpoint)). *)
  rewrite {3}/fixpoint.
  unfold is_Some_proj in Hretract.
  destruct (f (g fixpoint)).
  simpl in *.
  congruence.
  simpl in *.
  by destruct Hsome.
  (*by rewrite Hretract.*)
Qed.

Lemma lawvere_fixpoint' (A : Type) (B : A -> Type) (b' : A) (b : B b')
      (* (g : (forall a : A, match f a with Some _ => B a | None => B b' end)) *)
      (lfa : A -> A := _)
      (lfp : forall a : A, B a -> B (lfa a))
      (f : forall a : A, option (A -> B a))
       :
  { fx : forall a : A, match f a with Some _ => B (lfa a) | None => B b' end &
              forall (g : (forall a : A, match f a with Some _ => B a | None => B b' end) -> A)
                (Hf : { Hsome : is_Some (f (g fx)) &
                           let Hsome' := is_Some'_Some Hsome in
                           (*match projT2 Hsome' as e
                                 in (_ = a')
                                 return B a' (*match A' with Some _ => _ | None => _ end*)
                                with eq_refl => fx (g fx)
                                end (*(is_Some_proj Hsome (g fx))*)(*(match f (g fx) as x' return match x' with | Some _ => B (g fx) | None => B b' end with Some x =>  x (g fx) | None => b end)
                           end*)*)
                           (is_Some_proj Hsome (g fx)) =
                           match (projT2 Hsome')
                                 in (_ = a')
                                 return match a' with Some _ => B (g fx) | None => B b' end
                           with
                           | eq_refl => fx (g fx)
                           end }),
                { Heqx : g fx = lfa (g fx) &
                         let Hsome' := is_Some'_Some (projT1 Hf) in
                         let x := match (projT2 Hsome')
                                      in (_ = a')
                                      return match a' with Some _ => B (g fx) | None => B b' end
                                with
                                | eq_refl => fx (g fx)
                                end in
                         lfp _ x = match Heqx with eq_refl => x end } }.
Proof.
  (*set (lfa_fix (x : A) := match g x with Some v => lfa v | None => b' end).*)
  set (fixpoint (x : A) := match f x as a'
                                 return match a' with Some _ => _ | None => _ end
                           with Some g => lfp _ (g x) | None => b end).
  exists fixpoint.
  intros g [Hsome Hretract].
  (* exists (fixpoint (g fixpoint)). *)
  (* rewrite {3}/fixpoint. *)
  exists eq_refl.
  intros Hsome' x.
  unfold Hsome' in x.
  simpl in Hretract.
  unfold is_Some_proj in Hretract.
  unfold is_Some'_Some in Hretract.
  unfold is_Some'_Some in x.
  unfold projT1, projT2 in Hretract.
  unfold is_Some_proj in x.
  unfold is_Some'_Some in x.
  unfold projT1, projT2 in x.
  simpl in *.
  clear Hsome'.
  unfold x at 1.
  change (fixpoint (g fixpoint)) with ((λ x : A,
                match
                  f x as a' return match a' with
                                   | Some _ => B (lfa x)
                                   | None => B b'
                                   end
                with
                | Some g => lfp x (g x)
                | None => b
                end) (g fixpoint)) in x.
  simpl in *.
  destruct (is_Some_alt (f (g fixpoint))) as [y i].
  destruct (match
                    f (g fixpoint) as o
                    return (match o with
                            | Some _ => True
                            | None => False
                            end → is_Some' o)
                  with
                  | Some a => λ _ : True, existT a eq_refl
                  | None => λ Hx : False, False_rect (is_Some' None) Hx
                  end) as [x0 e].
  simpl in *.
  clear y i.
  simpl in x.
  subst lfa.
  simpl in *.
  set (z := match e in (_ = a') return match a' with
                               | Some _ => B (g fixpoint)
                               | None => B b'
                               end with
    | eq_refl => fixpoint (g fixpoint)
    end).
  simpl in *.
  unfold x.
  refine (match e with eq_refl => _ end).
  unfold z.
  simpl in *.
  clear z.
  clear x.
  rewrite -Hretract.
  clear Hretract.
  by destruct (f (g fixpoint)); last done.
Qed.

(*Lemma lawvere_fixpoint (A : Type) (B : Type) (b : B) (lfp : B -> B)
                         (f : A -> option (A -> B)) :
  { fx : A -> B &
              forall (g : (A -> B) -> A),
                (forall x : (A -> B), f (g x) = Some x) -> lfp (fx (g fx)) = fx (g fx) }.
Proof.
  set (fixpoint (x : A) := match f x with Some g => lfp (g x) | None => b end).
  exists fixpoint.
  intros g Hretract.
  (* exists (fixpoint (g fixpoint)). *)
  rewrite {3}/fixpoint.
  by rewrite Hretract.
Qed.*)


Lemma retract_impossible (A : Type) (B : Type) (b : B) (neg : B -> B)
      (f : forall (a : A), option (A -> B))
  :
  { fx : forall a : A, B &
    forall (g : (forall a, B) -> A),
    let x := g fx in
    (*(neg (fx x) = fx x -> False)*)
    (neg (fx x) = fx x -> False) ->
    ¬({ Hsome : is_Some (f x (*(g x)*)) & is_Some_proj Hsome x = fx x(*(g x)*) }) }.
Proof.
  pose proof (lawvere_fixpoint A B b neg f) as [fixpoint Hfix].
  exists fixpoint.
  intros g x Hneg Hretract.
  eapply Hneg.
  apply (Hfix g Hretract).
Qed.


Lemma retract_impossible' (A : Type) (B : A -> Type) (b' : A) (b : B b') (neg : forall a, B a -> B a)
      (f : forall (a : A), option (A -> B a))
      (g : (forall a, B a) -> A)
  :
  (∀ x y, neg x y = y -> False) ->
  { fx : forall a : A, B a &
    (*forall (g : (forall a, B a) -> A),*)
    let x := g fx in
    (*(neg (fx x) = fx x -> False)*)
    { Hsome : is_Some (f x (*(g x)*)) & is_Some_proj Hsome x = fx x(*(g x)*) } } -> False.
Proof.
  intros Hneg.
  pose proof (lawvere_fixpoint' A B b' b neg f) as [fixpoint Hfix].
  specialize (Hfix g).
  exists fixpoint.
  specialize (Hfix g).
  pose proof (Hfix g).
  exists fixpoint.
  intros g x Hneg Hretract.
  eapply Hneg.
  apply (Hfix g Hretract).
Qed.

Lemma eq_retract (A B : Type) :
  (B = A) ->
  { fg : (A -> option B) * (B -> A) &
         { Hsome : ∀ x : A, is_Some (fg.1 x) & 
           (∀ x : B, fg.1 (fg.2 x) = Some x) &
           (∀ x : A, fg.2 (is_Some_proj (Hsome x)) = x) }
  }%type.
Proof.
  (* file:///Users/pythonesque/Downloads/LN-12%20(2).pdf *)
  intros Heq.
  set (f (x : A) :=
         match
           match Heq in (_ = A') return A' = B with
           | eq_refl => eq_refl
           end with
         | eq_refl => Some x
         end).
  set (g (x : B) :=
         match Heq in (_ = A') return A' with
         | eq_refl => x
         end).
  exists (f, g); destruct Heq; simpl.
  eexists; eauto.
Qed.

Lemma retract_impossible_prop (A : Type)
      (f : A -> option (A -> Prop))
  :
  { x : A -> Prop &
    forall (g : (A -> Prop) -> A),
    ¬({ Hsome : is_Some (f (g x) (*(g x)*)) & is_Some_proj Hsome (g x) = x (g x)(*(g x)*) })
    (*¬(f (g x) = Some x)*) }.
Proof.
  pose proof (retract_impossible A Prop False not f) as [fixpoint Hfix].
  exists fixpoint.
  intros g.
  intros [Hsome Hretract].
  apply (Hfix g); last eauto.
  (* set (x := g fixpoint).
  fold x in Hretract.
  clear Hretract.*)
  intros Hx.
  assert (fixpoint (g fixpoint) -> False) as H.
  { intros Hy.
    symmetry in Hx.
    by apply (match Hx in (_ = T) return T with eq_refl => Hy end). }
  apply H.
  exact (match Hx in (_ = T) return T with eq_refl => H end).
Qed.

Lemma retract_impossible_type (A : Type)
      (f : A -> option (A -> Type))
  :
  { x : A -> Type &
    forall (g : (A -> Type) -> A),
    ¬({ Hsome : is_Some (f (g x) (*(g x)*)) & is_Some_proj Hsome (g x) = x (g x)(*(g x)*) })
    (*¬(f (g x) = Some x)*) }.
Proof.
  pose proof (retract_impossible A Type False (fun P => P -> False) f) as [fixpoint Hfix].
  exists fixpoint.
  intros g.
  intros Hretract.
  apply (Hfix g); last eauto.
  (* set (x := g fixpoint).
  fold x in Hretract.
  clear Hretract.*)
  intros Hx.
  assert (fixpoint (g fixpoint) -> False) as H.
  { intros Hy.
    symmetry in Hx.
    by apply (match Hx in (_ = T) return T with eq_refl => Hy end). }
  apply H.
  exact (match Hx in (_ = T) return T with eq_refl => H end).
Qed.

Lemma is_some_Some (A : Type) (x : A) : is_Some (Some x).
Proof. eauto. Qed.

Lemma some_proj (A : Type) (x : A) (H : is_Some (Some x)) : is_Some_proj H = x.
Proof. done. Qed.

Lemma eq_intersect_impossible_type (A : Type) : ¬((A -> Type) = A :> Type).
Proof.
  intros Heq.
  destruct (eq_retract _ _ Heq) as [[f g] [Hsome Hretract _]].
  destruct (retract_impossible_type A f) as [fixpoint Hfix].
  apply (Hfix g).
  simpl in *.
  rewrite Hretract.
  by exists (is_some_Some _ _).
Qed.

Lemma eq_intersect_impossible_prop (A : Prop) : ¬((A -> Prop) = A :> Type).
Proof.
  intros Heq.
  destruct (eq_retract _ _ Heq) as [[f g] [_ Hretract _]].
  destruct (retract_impossible_prop A f) as [fixpoint Hfix].
  apply (Hfix g).
  simpl in *.
  rewrite Hretract.
  by exists (is_some_Some _ _).
  (* apply (Hfix g (Hretract _)). *)
Qed.

Inductive string_thing (sigma: Type) : nat -> Prop :=
| empty_string : string_thing sigma (0%nat)
| cons_string (a : sigma) (n : nat) (w : string_thing sigma n) : string_thing sigma (S n).

(* Lemma nndec (X : Type) (Y : Type) (x : X) :
  ((X -> Y) = X) -> ((∀ y, Decision (x ≠ y)) -> False) -> False.
Proof.
  intros Heq Hdec.
  destruct (eq_retract _ _ Heq) as [[f g] Hsome Hretract].
  apply Hdec.
  intros y.
set (x' := is_Some_proj (Hsome x)).
  set (y' := is_Some_proj (Hsome y)).
  pose proof (lawvere_fixpoint X Y (x' x) (fun P => y' x) f) as [fixpoint Hfix].
  apply (Hdec x).
  right.
  intuition congruence.
  left.
  done.
  (* set (x' := is_Some_proj (Hsome x)).
  set (y' := is_Some_proj (Hsome y)).
  pose proof (lawvere_fixpoint X Y (x' x) (fun P => y' x) f) as [fixpoint Hfix].
  specialize (Hfix g).

  pose proof (retract_impossible X Y (x' x) (fun P => y' x) f) as [fixpoint Hfix].
  pose proof (lawvere_fixpoint (X -> Y) X).
  intros Hdec'.
  :w
     Orewrite /Decision in Hdec.
  
  intros y Hy.
  d *)
Qed. *)

Lemma nfoo A (x y : A) f : (∀ y, f y = true -> x = y) -> (Decision (x = y) -> False) -> False.
Proof.
  intros Hdec.
  intros Hcontra.
  apply Hcontra.
  pose proof (Hdec y).
  destruct (f y) eqn:Hz.
  { left.
    auto. }
  right.
  intros Hcontra'.
  subst.
  apply Hcontra.
  left.
  done.
Qed.

Lemma nfoo' A (x y : A) f : (∀ y, f y = true -> x ≠ y) -> (Decision (x = y) -> False) -> False.
Proof.
  intros Hdec.
  intros Hcontra.
  apply Hcontra.
  pose proof (Hdec y).
  destruct (f y) eqn:Hz.
  { right.
    auto. }
  right.
  intros Hcontra'.
  subst.
  apply Hcontra.
  left.
  done.
Qed.

(* Note: for old behavior, let P x := ¬(P' x). for the original P'.

   Basic point is: if for any P and Q, you can show that for all points in B, either P or Q holds,
   you can do this using a decision procedure, *and* you can show that Q does not hold for a and
   P does not hold for b, then you can show that ¬((A -> B) = A).

   This subsumes things like a decision procedure for equality, or for some other proposition R,
   and others.  To see why, note that if you have Decision (∀ x, R x), you also have
   Decision (∀ x, ¬R x) and Decision (∀ x, ¬¬(R x)),
   so you can pass in P := (fun x => ¬R x) and Q := (fun x => ¬¬R x) and
   everything will work as long as you know ¬(R a) and (R b) (since you will then have
   ¬(¬¬(R a)) = ¬(Q a) and ¬¬(R b) = ¬(¬(R b)) = ¬(P b)).

   Clearly this is more general than specializing that relation to something like (a = x).

   It also seems more general than any decision procedure since P and Q may overlap; that means
   that even for types with no nontrivial decidable properties, this theorem can still apply,
   as long as you can find two concrete terms that don't fall into each category.
   However, it's not totally obvious whether there *can* be a non-decision procedure with which
   you could define these properties.
   For example, for λ calculus terms, the properties "t is strongly normalizing" and
   "t is not well-typed under the simply-typed lambda calculus" cover the whole program;
   we can find terms that are strongly normalizing by typechecking them, and then if the term
   doesn't typecheck we can at least announce that it's not well-typed under STLC.
   Then we can easily find concrete examples of a term that doesn't type check and a term that
   does.

   It also applies to retracts, not just equality, so even with subtyping this would still fail
   (in the sense that x : A in the environment can't map via subtyping to x : A -> B at the head,
   even if not every x : A has to map to x : A -> B, only the ones that came from A -> B; though
   it does still allow establishing A as a retract of (A -> B), but [fortunately?] Coq
   definitional equality doesn't let you do that).
*)
Lemma eq_intersect_impossible_fun (A : Type) (B : A -> Type) (P : forall a, B a -> Prop) (Q : forall a, B a -> Prop) a' b' (a : B a') (b : B b') (*(dec_f : B -> Datatypes.bool)*) :
  (*(forall x, dec_f x = true -> x = b) ->*)
  ¬((*(b = a)*)Q a' a)(*(P a)*) ->
  ¬(P b' b) ->
  (*(∀ x, Decision (P x)) ->*)
  (∀ x' x, { P x' x } + { (*b = x*)Q x' x }) ->
  (*(forall x, Decision (b ≠ x)) ->*)
  (*((forall x, Decision (b = x) -> False) -> False) ->*)
  (*¬(forall x : B, b = x) ->*)
  ¬((forall a : A, B a) = A :> Type).
Proof.
  intros HP HQ Hdec (*Hnirrel*) (*Hb*) Heq.
  destruct (eq_retract _ _ Heq) as [[f g] [_ Hretract _]].
  simpl in *.
  
  (* assert (((({ x : B & x ≠ b })) -> False) -> False) as Ha.
  { intros Hcontra.
    (* apply Hdec
    intros y Hdec_y.*)
    apply Hnirrel.
    intros x.
    destruct (Hdec x); first done.
    contradiction Hcontra; eauto. }
  apply Ha.
  clear Ha.
  intros [a Hb]. *)
  pose proof (retract_impossible A B b
                                 (fun x => match (*decide*) Hdec (((*b ≠ x*)(*P*) x)) with
                                           | right _ => a
                                           | left _ => b end) f) as [fixpoint Hfix].
  apply (Hfix g); last first.
  { simpl in *.
    rewrite Hretract.
    by exists (is_some_Some _ _). }
  (* apply (Hfix g (Hretract _)). *)
  (* apply (Hfix g); last apply Hretract. *)
  intros Hx.
  destruct (Hdec (fixpoint (g fixpoint))) as [p|n] eqn:Hy; by subst.
  (*{ subst.
    done. }
  subst.
  done.
    (* set (dtrue := let s := Hdec (fixpoint (g fixpoint)) in
      match s as s0 return ((P (fixpoint (g fixpoint))) -> (if s0 then b else a) = b) with
      | left _ => λ _ : (P (fixpoint (g fixpoint))), eq_refl
      | right n => λ H0 : (P (fixpoint (g fixpoint))), let H1 : False := n H0 in False_ind (a = b) H1
      end). *)
  (*set (dtrue := let s := Hdec (fixpoint (g fixpoint)) in
      match s as s0 return ((P (fixpoint (g fixpoint))) -> (if s0 then b else a) = b) with
      | left _ => λ _ : (P (fixpoint (g fixpoint))), eq_refl
      | right n => λ H0 : (P (fixpoint (g fixpoint))),
                          let H1 : False := (match n with eq_refl => HP end) H0 in False_ind (a = b) H1
      end).*)
  (* set (dtrue := let s := Hdec (fixpoint (g fixpoint)) in
      match s as s0 return ((P (fixpoint (g fixpoint))) -> (if s0 then b else a) = b) with
      | left _ => λ _ : (P (fixpoint (g fixpoint))), eq_refl
      | right n => λ H0 : (P (fixpoint (g fixpoint))),
                          let H1 : False := (match n with eq_refl => HP end) H0 in False_ind (a = b) H1
      end). *)
  set (dtrue := let s := Hdec (fixpoint (g fixpoint)) in
      match s as s0 return (b ≠ fixpoint (g fixpoint) -> (if s0 then b else a) = b) with
      | left _ => λ _ : b ≠ fixpoint (g fixpoint), eq_refl
      | right n => λ H0 : b ≠ fixpoint (g fixpoint),
                          let H1 : False := (*(match n with eq_refl => Hb end) H0*)H0 n in False_ind (a = b) H1
      end).
  assert (b ≠ fixpoint (g fixpoint)).
  { intros Hcontra.
    pose proof (Hx) as Hy.
    set (dfalse := let s := Hdec (fixpoint (g fixpoint)) in
      match s as s0 return (b = fixpoint (g fixpoint) -> (if s0 then b else a) = a) with
      | left p => λ H0 : b = fixpoint (g fixpoint), let H1 : False := match H0 in (_ = b') return ¬(P b') with eq_refl => HP end p in False_ind (b = a) H1
      | right _ => λ _ : b = fixpoint (g fixpoint), eq_refl
      end).
    subst.
    rewrite dfalse in Hy.
    { subst.
      (* simpl in *.
      rewrite dtrue in Hx.
      subst.*)
      simpl in *.
      (* done. *)
      by destruct (Hdec (fixpoint (g fixpoint))).
    }
    simpl in *.
    done.
    (*(* intros Hcontra.*)
    rewrite dtrue in Hx.
    (*rewrite decide_True in Hx; last done.*)
    intuition congruence.
    simpl in *.
    subst.
    done.*)
  }
  pose proof (Hx) as Hy.
  rewrite dtrue in Hx; first done.
  destruct (Hdec (fixpoint (g fixpoint))).
  { done. }
  done.
  (*subst.
  done.
  

  assert ((P (fixpoint (g fixpoint)))).
  { pose proof (Hx) as Hy.
    (* set (dfalse := let s := Hdec (fixpoint (g fixpoint)) in
      match s as s0 return (¬ (P (fixpoint (g fixpoint))) -> (if s0 then b else a) = a) with
      | left p => λ H0 : ¬ (P (fixpoint (g fixpoint))), let H1 : False := H0 (match p with eq_refl => Hb end) in False_ind (b = a) H1
      | right _ => λ _ : ¬ (P (fixpoint (g fixpoint))), eq_refl
      end). *)
    set (dfalse := let s := Hdec (fixpoint (g fixpoint)) in
      match s as s0 return (b = fixpoint (g fixpoint) -> (if s0 then b else a) = a) with
      | left p => λ H0 : b = fixpoint (g fixpoint), let H1 : False := match H0 in (_ = b') return ¬(P b') with eq_refl => HP end p in False_ind (b = a) H1
      | right _ => λ _ : b = fixpoint (g fixpoint), eq_refl
      end).
    rewrite dtrue in Hy.
    { subst.
      done. }

    rewrite dfalse in Hy.
    { subst.
      (* simpl in *.
      rewrite dtrue in Hx.
      subst.*)
      done.
    }
    done.
    (* intros Hcontra.*)
    rewrite dtrue in Hx.
    (*rewrite decide_True in Hx; last done.*)
    intuition congruence.
    simpl in *.
    rewrite dfalse in Hx.
  }
  rewrite dtrue in Hx; last done.
  (*rewrite decide_True in Hx; last done.*)
  intuition congruence.*)*)
Qed.

Lemma eq_intersect_impossible_fun_weird : ((forall n : nat, string_thing Type n) = nat :> Type) -> False.
Proof.
  intros.
  eapply (eq_intersect_impossible_fun (.

Lemma eq_BFalse_False (A : Type) (B : Type) :
  (B -> A) -> ((B -> A) = A) -> A.
Proof.
  intros Hcontra Heq.
  by pose (match Heq in (_ = A') return A' with eq_refl => Hcontra end).
Defined.

Definition eq_BFalse_False' (B : Type) (H : (B -> False)) :
  ((B -> False) = False :> Type) -> False :=
  eq_BFalse_False False B H.

(*Lemma eq_BFalse_True (B : Type) :
  (B -> False) -> ¬¬((B -> False) = False).
Proof.
  intros Hcontra.
  pose proof (eq_BFalse_False B Hcontra).
  intros H'.
  exact (match Heq in (_ = A') return A' with eq_refl => Hcontra end).
  r
  
  assert (((((B -> False)) -> False) -> False) -> False).
  { intros Hcontra'.
    apply Hcontra'.
    intros HB.
    apply Hcontra.
    destruct Hcontra'.
    split; last done.
    intros HB.
    apply HB.
    by pose proof (match Hcontra in (_ = A') return A' with eq_refl => HB end). }
  apply H.
  intros b.
  
    intros b.
    
    
    apply HB.

    apply Hcontra.
  pose proof (B -> False = False -> ).
  assert (∀ x : B -> False, False).
  { intros H. done. }

  apply Hcontra.*)

Lemma eq_intersect_impossible_False (A : Type) (B : Type) :
  (B -> False) -> ¬((A -> B) = A :> Type).
Proof.
  intros Hfalse Heq.
  destruct (eq_retract _ _ Heq) as [[f g] [Hsome Hretract Hretract']].
  simpl in *.
  symmetry in Heq.
  pose (z := fun a : A => match Heq in (_ = A') return A' with eq_refl => a end a).
  pose Heq as Heq'.
  symmetry in Heq'.
  pose (match Heq' in (_ = A') return A' with eq_refl => z end) as x.
  by pose (z x).
Qed.

(* So we can't do Prop, Type, False, or anything with at least two distinct elements and a
   decision procedure that can tell one of them apart from all the others, as B.

   The only remaining types are those that either have exactly one element, or have no
   decision procedure that can tell any of the elements apart.
*)

Lemma eq_intersect_impossible_fun' (A : Type) (B : Type) (a : A) (b : A) :
  (forall x, Decision (b = x)) ->
  a ≠ b ->
  ¬((A -> B) = A :> Type).
Proof.
  intros Hdec Hneq Heq.
  destruct (eq_retract _ _ Heq) as [[f g] [Hsome Hretract Hretract']].
  assert (∀ x, Decision ((is_Some_proj (Hsome b)) = x)) as Hdec'.
  { intros x.
    destruct (decide (b = g x)) as [Hn|Hn].
    { subst. left.
      simpl in *.
      unfold is_Some_proj.
      clear -Hretract Hsome.
      remember (Hsome (g x)) as C.
      clear HeqC.
      destruct (f (g x)) eqn:Heq.
      { rewrite Hretract in Heq.
        congruence. }
      by rewrite Hretract in Heq. }
    right.
    intros Hcontra.
    simpl in *.
    subst x.
    by rewrite Hretract' in Hn. }
  (* assert (∀ x, Decision ((is_Some_proj (Hsome b) b) = x)) as Hdec''.
  { intros x.
    destruct (decide (is_Some_proj (Hsome b) = (fun a => x))) as [Hn|Hn].
    { left.
      by rewrite Hn. }
    { right.
      intros Hcontra.
      subst x.
      assert ((∀ y, is_Some_proj (Hsome b) y = y) -> False).
      simpl in *.
      apply Hn.
    { right.
      intros Hcontra.
      simpl in *.
      rewrite Hn in Hcontra.
      subst x.
      
      apply Hcontra.
      by rewrite Hn. }
    { left.
      simpl in *.
      intros Hcontra.
      subst x.
      rewrite -Hn in Hcontra.
      intros Hcontra.
      subst x.
      simpl in *.
      apply Hn.
    { right.
      intros Hcontra.
      simpl in *.
      apply Hcontra.
      by rewrite Hn. }
    { left.
      intros Hcontra.
      subst x.
      simpl in *.
     apply Hn.
      rewrite -Hcontra.
      subst b.
      intros Hcontra.
      pose p
      simpl in *.
      subst x.
      assert (f b = f (g (λ _ : A, is_Some_proj (Hsome b) b))).
      { f_equal.
        done. }
      rewrite Hretract in H.
        rewrite Hretract.
      rewrite Hretract' in Hn.
      intuition congruence.
      done.
      subst x.
      
      rewrite 
    { subst. left.
      simpl in *.
      unfold is_Some_proj.
      clear -Hretract Hsome.
      remember (Hsome (g x)) as C.
      clear HeqC.
      destruct (f (g x)) eqn:Heq.
      { rewrite Hretract in Heq.
        congruence. }
      by rewrite Hretract in Heq. }
    right.
    intros Hcontra.
    simpl in *.
    subst x.
    by rewrite Hretract' in Hn. }*)

  (* assert (∀ x, Decision (is_Some_proj (Hsome b) = x)) as Hdec'.
  { intros x.
    destruct (decide (b = g x)) as [Hn|Hn].
    { subst. left.
      simpl in *.
      unfold is_Some_proj.
      clear -Hretract Hsome.
      remember (Hsome (g x)) as C.
      clear HeqC.
      destruct (f (g x)) eqn:Heq.
      { rewrite Hretract in Heq.
        congruence. }
      by rewrite Hretract in Heq. }
    right.
    simpl in *.
    unfold is_Some_proj.
    intros Hcontra.
    subst x.
    assert (f (g (match f b as mx return (is_Some mx → A → B) with
            | Some x => λ _ : is_Some (Some x), x
            | None => False_rect (A → B) ∘ is_Some_None
            end (Hsome b))) = f b).
    {
      rewrite Hretract.
      destruct (Hsome b).
      rewrite {3}e.
      f_equal.
      remember ((ex_intro (λ x0 : A → B, f b = Some x0) x e)).
      clear Heqe0.
      destruct (f b); congruence. }
    
      last done.
    { congruence. }
done.
      done.

      rewrite Hsome.
      cbv.
    }
    done.
    subst b.
    destruct (decide (b = g x)) as [Hm|Hm].
    { 
    apply Hn.
    pose proof (Hretract (is_Some_proj (Hsome b))) as Hb.
    cbn in Hb.
    simpl in Hb.
    apply Hn.
    remember (Hsome b) as C.
    destruct (decide (f b = x)).
    wwwrewrite some_proj.
    destruct (f b) eqn:Heq'.
    clear -Hretract Hsome Hn.
    destruct (f b) eqn:Heq.
    { 
    

    remember (Hsome (g x)) as C.
    clear HeqC.
    clear Hn.
    destruct (f b).
    remember (f b) as D.
    destruct (f b) eqn:Heq'.
    
    intros Hcontra.
    apply Hn.
    remember (g x) as C.
    clear HeqC.
    clear -Hretract Hsome Hn.
    remember (f b) as D.
    destruct (f b) eqn:Heq'.
    apply Hn.
    remember (g x).
    destruct (f b) eqn:Heq'.
    clear Hn.
    remember (Hsome b) as C.
    clear HeqC.
    destruct (f b) eqn:Heq'.
    subst.
    
      destruct (f (g x)) eqn:Heq.
    assert (f b ≠ f (g x)).
    { intros Hcontra.
      apply Hn.
    simpl in *.
    intros Hcontra.
    destruct (Hsome b).
    subst.
    apply Hn.
    cbv.
    simpl.
    unfold is_Some_proj in Hcontra.
    simpl in *.
    rewrite Hretract in Hcontra.
    unfold is_Some_proj in *.
    subst x.
    apply Hn.
    simpl in *.
    unfold is_Some_proj.
    clear -Hretract Hsome Hn.
      remember (Hsome b) as C.
      clear HeqC.
      simpl in *.
      destruct (f b) eqn:Heq.
      { 
      admit.
      rewrite Hretract 
      { rewrite Hretract in Heq.
        congruence. }
      by rewrite Hretract in Heq. }


    simpl in *.
  :w
     cbv.
      done.
      done.
      done.
      
      
      done.
      pose proof (Hretract x) as Hz.
      assert (is_Some (f (g x))) as Hw.
      { rewrite Hretract. eauto. }
      clear -Hz Hsome.
      revert x Hz.
      destruct (f (g x)).
      clear Hneq.
      refine (match Hz in (_ = x') return
                    (is_Some x' -> A -> B) with
                eq_refl => _
              end).
                
                  match f (g x) as mx return (is_Some mx → A → B) with
  | Some x0 => λ _ : is_Some (Some x0), x0
  | None => False_rect (A → B) ∘ is_Some_None
  end (Hsome (g x)) = x

      simpl.
      cbv.
      
      refine (match Hz in (_ = x') return forall (e : is_Some x'),
                  match x' as mx return is_Some mx -> (A -> B) with
  | Some x0 => λ _ : is_Some (Some x0), x0
  | None => False_rect (A → B) ∘ is_Some_None
  end e = x 
              with
              eq_refl => _ end).
  match x' as mx return (A → B) with
  | Some x0 => λ _ : is_Some (Some x0), x0
  | None => False_rect (A → B) ∘ is_Some_None
  end Hw = x with eq_refl => _ end).

      refine (match Hz in (_ = A') return
                    match A' as mx return (is_Some mx -> A -> B) with
                                          | Some x0 => λ _ : is_Some (Some x0), x0
                                          | None => False_rect (A → B) ∘ is_Some_None
                                          end _(*(Hsome (g x))*)
             with eq_refl => _ end).
                                            
      refine (match Hz in (_ = A') return forall (r : is_Some A'), match A' as mx return (is_Some mx → A → B) with
  | Some x0 => _
  | None => _
  end (Hsome (g x)) = r with eq_refl => _ end (*(Hsome (g x))*)(mk_is_Some (f (g x)) x Hz)).

      refine (match Hz in (_ = A') return forall (r : is_Some A'), match A' as mx return (is_Some mx → A → B) with
  | Some x0 => λ _ : is_Some (Some x0), x0
  | None => False_rect (A → B) ∘ is_Some_None
  end r = x with eq_refl => _ end (*(Hsome (g x))*)(mk_is_Some (Some x) x eq_refl)).
      symmetry in Hz.
      refine (match (H
      cbv.
      cbv.
      simpl in *.
      pose proof (Hretract x).
    remember (A -> B) as C.
    clear HeqC.
    
    subst.
    Set Printing All.
      case (f (g x)).
      destruct (Some x).
      rewrite H.
      destruct (f (g x)) eqn:Hf.
      refine (match (Hretract x) return _ with eq_refl => _ end).
      rewrite Hretract.
      rewrite /=.
b      cbv.
      rewrite /Decision 
      rewrite /Decision /=. cbv.
      simpl in *.
      destruct (Hretract x).
      rewrite Hretract.
      simpl.
    symmetry in Heq.
    rewrite /Decision /=.
    destruct Heq.
    simpl.
    Set Printing All.
    simpl.
    destruct Heq.
    refine (match Heq in (_ = A')
                  return ∀ (b : A') (H : ∀ x, Decision (b = x)), ∀ x : A', Decision (b = x) with
            | eq_refl => fun b => _
            end (is_Some_proj (Hsome b)) Hdec). (is_Some_proj (Hsome b)) x).

    intros x.
    refine (match Heq in (_ = A')
                  return ∀ (b : A') (H : ∀ x, Decision (b = x)), ∀ x : A', Decision (b = x) with eq_refl => fun b => _ end (is_Some_proj (Hsome b)) Hdec). (is_Some_proj (Hsome b)) x).

    refine (match Heq in (_ = A') return ∀ (b : A') (H : ∀ x, Decision (b = x)), ∀ x : A', Decision (b = x) with eq_refl => fun b => _ end (is_Some_proj (Hsome b)) Hdec). (is_Some_proj (Hsome b)) x).
    done.
    remember (A -> B) as C.
    clear HeqC.
    destruct Heq.
    done.*)
  (* assert (∀ x, Decision (is_Some_proj (Hsome b) b = x)) as Hdec''.
  { intros x.
    destruct (Hdec' (fun a => x)).
    left.
    by rewrite e.
    right.
    simpl in *.
    intros Hcontra.
    apply n.
    subst x.
    
    simpl in *.
    simpl in *.
    intros Hcontra.
    apply n.
    intuition congruence.
    subst.
:w    cbv.
    cbn.
    congr
    done.
  :w
     Odone.iOsubst.    rewrite -e.
    subst e.
    apply Hdec'.
    simpl.
    simpl in *.

    destruct (is_Some_proj b = (fun x => x)).
    
    pose proof (Hdec 
    pose proof (Hdec (is_ x)).
    refine (match Heq return _ with eq_refl => _ end). }*)
  (*set (Hdec' := match Heq in (_ = A') return (∀ x : A', Decision (is_Some_proj (Hsome b) b =
                                                                  is_Some_proj (Hsome x) x))
    with eq_refl => _
      end
).*)
  simpl in *.
  (* set (z (x : A) := fun (a : A) => match decide (b = a) with | left _ => x | right _ => x end). *)
  pose proof (retract_impossible A B (is_Some_proj (Hsome b) b)
                                 (fun x => match decide (is_Some_proj (Hsome b) ≠
(fun (a : A) => match decide (b = a) with | left _ => x | right _ => is_Some_proj (Hsome a) a end))
                                                                      (*((fun a : A => match decide (a = b) with
                                                                                | left _ => x : B
                                                        | right _ => (is_Some_proj (Hsome a) a : B) end) : A -> B)*) with
                                           | left _ => x
                                           | right _ => (is_Some_proj (Hsome a) a) end) f) as [fixpoint Hfix].
  apply (Hfix g); last first.
  { simpl in *.
    rewrite Hretract.
    by exists (is_some_Some _ _).  }
  intros Hx.
  destruct (decide (is_Some_proj (Hsome b) ≠ (fun _ => fixpoint (g fixpoint)))).
  { simpl in *.
    apply n.
    admit. }
  { apply n.
    intros Hcontra'.
    rewrite -Hcontra' in n.
    apply n.
    assert ((∀ y : A, (is_Some_proj (Hsome b) y ≠ fixpoint (g fixpoint)) -> False) -> False).
    { intros Heq'.
      apply (Heq' (g fixpoint)).
      intros Hcontra.
      rewrite -Hcontra in Heq'.
      specialize (Heq' b).
      apply Heq'.
      unfold x.
      rewrite Hcontra.
      intros Ha.
      intros Hcontra'.
      
      simpl in *.
      intros y Heq'.
      apply n.
      apply Heq'.
      
      apply n.
      
      done.
    rewrite -Hx in e.
    assert ( is_Some_proj (Hsome b) b = is_Some_proj (Hsome a) a).
    { by rewrite e. }
    assert (g (is_Some_proj (Hsome b)) = g (is_Some_proj (Hsome a))).
    assert (g b = a).
    { cbv in H.
      remember (Hsome b) as C.
      clear HeqC.
      remember (Hsome a) as D.
      clear HeqD.
      destruct (f b) eqn:Heq1.
      destruct (f a) eqn:Heq2.
      simpl in *.
      subst b0.
      
      intuition congruence.
      subst b1.
      
  :w
     Odone.
    rewrite {1}(some_proj _ (f b) (Hsome b)) in H.
    rewrite -H in Hx.
    
    rewrite e in Hx.
    rewrite -Hx in e. simpl in *.
    rewrite e in Hx.
    assert (is_Some_proj (Hsome b) b = 
    pose (is_Some_proj (Hsome b) b).
    rewrite e in b0.
    rewrite e in Hx. subst 
    by subst.
  destruct (decide (b = fixpoint (g fixpoint))); by subst.
Qed.

(*  *)
  apply H.

  apply H.

  
  pose (z := match f x as z' return match z' with None => True | _ => fixpoint x end
             with Some z => z | None => I end).
  rewrite Hretract in z.
  pose (z2 := fixpoint x).
  rewrite Hx in z2.
  refine (match Hx in (_ = T) with eq_refl => z end).
  simpl in w.
  admit.
  pose (z := match Hretract in (_ = T) return T with eq_refl => match f x with Some g => g end end).
  
  pose (z := match Hx in (_ = T) return T with
           eq_refl =>
           match match Hretract in (_ = T) return (option (A -> Prop)) with eq_refl => f x end with
           | Some fx => fx
           end
             end
               ).
             
  intuition eauto.
  apply False.

     

Lemma retract_impossible (A : Type) (B := Type) (f : A -> (A -> B)) :
  exists (x : A -> B), 
  forall (g : (A -> B) -> A),
      (*¬(forall (x : B), x = x) ->*)
  (* (ff : B) *)
  ¬(f (g x) (g x) = x (g x)).
Proof.
  subst B.
  set (y (x : A) := (f x x) -> False).
  exists y.
  intros g Hretract.
  pose proof (Hretract) as H2.
  rewrite /y Hretract in H2.
  assert (y (g y) -> False) as H.
  { intros Hx.
    by apply (match H2 in (_ = T) return T with eq_refl => Hx end). }
  apply H.
  symmetry in H2.
  exact (match H2 in (_ = T) return T with eq_refl => H end).
Qed.

Lemma retract_impossible (A : Type) (B := Type) (f : A -> (A -> B)) (g: (A -> B) -> A)
      (*¬(forall (x : B), x = x) ->*)
  (* (ff : B) *)
  :
    exists (x : A -> B) (y : A), ¬(f (g x) y = x y).
Proof.
  subst B.
  set (y (x : A) := (f x x) -> False).
  exists y, (g y).
  intros Hretract.
  pose proof (Hretract) as H2.
  rewrite /y Hretract in H2.
  assert (y (g y) -> False) as H.
  { intros Hx.
    by apply (match H2 in (_ = T) return T with eq_refl => Hx end). }
  apply H.
  symmetry in H2.
  exact (match H2 in (_ = T) return T with eq_refl => H end).
Qed.

Lemma retract_impossible (A : Type) (f : A -> (A -> Type)) (g: (A -> Type) -> A) :
  ¬(forall (x : A -> Type) (y : A), f (g x) y = x y : Prop).
Proof.
  intros Hretract.
  set (y (x : A) := (f x x) -> False).
  assert (H0 : forall x : A, (forall z, f x z = y z : Prop) -> (False : Prop)).
  { intros x Hx.
    assert (Hy : forall z, f (g y) z = f x z : (Prop)).
    { intros z.
      (* rewrite -Hx. *)
      rewrite Hx.
      apply Hretract. }
    assert (H1 : y x -> (False : (Prop))).
    { subst y.
      simpl.
      simpl in *.
      intros HA.
      pose proof (HA).
      apply HA.
      (* clear -H0 HA. *)
      subst.
      (* subst f. *)
      simpl in *.
      by rewrite Hx. }
    simpl in *.
    subst y.
    apply H1.
    by rewrite Hx. }
  apply (H0 (g y)).
  apply Hretract.
Qed.

Definition f_impossible (A : Prop) (Heq : ((A -> Prop) = A :> Type)) (x : A):=
         match
           match Heq in (_ = A') return A' = (A -> Prop) :> Type with
           | eq_refl => eq_refl
           end with
         | eq_refl => x
         end : A -> Prop.

Definition g_impossible (A : Prop) (Heq : ((A -> Prop) = A :> Type))  (x : A -> Prop) :=
         match Heq in (_ = A') return A' with
         | eq_refl => x
         end : A.

(* Lemma eq_test_a (A : Prop) (Heq : (A -> Prop) = A :> Type) (x : A -> Prop) :
  match
    match Heq in (_ = A') return (A' = (A → Prop)) with
    | eq_refl => eq_refl
    end in (_ = T) return T
  with
  | eq_refl => match Heq in (_ = A') return A' with
               | eq_refl => x
               end
end = x.
  match Heq in (_ = A') return A' with
               | eq_refl => x
               end = x. *)
 (*match
    match Heq in (_ = A') return (A' = (A → Prop)) with
    | eq_refl => eq_refl
    end in (_ = T) return T
  with
  | eq_refl => match Heq in (_ = A') return A' with
               | eq_refl => x
               end
  end = match Heq in (_ = A') return A' with
               | eq_refl => x
               end. *)

(* Lemma foo (A : Prop) (Heq : (A -> Prop) = A :> Type) (Heq' : A = (A -> Prop) :> Type) (x : A -> Prop) :
  (forall y, ((fun x : A -> Prop => match Heq' in (_ = T) return T with
    | eq_refl => match Heq in (_ = A') return A' with
                 | eq_refl => x
                 end
    end) x) =
((match Heq' in (_ = T) with
    | eq_refl => fun x : A -> Prop => match Heq in (_ = A') return A' with
                 | eq_refl => x
                 end
    end) x y)). *)

Lemma eq_intersect_impossible (A : Type) : ¬((A -> Type) = A :> Type).
Proof.
  intros Heq.
  (* file:///Users/pythonesque/Downloads/LN-12%20(2).pdf *)
  set (f (x : A) :=
         match
           match Heq in (_ = A') return A' = (A -> Type) with
           | eq_refl => eq_refl
           end with
         | eq_refl => x
         end).
  set (g (x : A -> Type) :=
         match Heq in (_ = A') return A' with
         | eq_refl => x
         end).
  apply (retract_impossible A f g).
  intros x y.
  apply (f_equal (fun f => f y)).
  remember (A -> Type) as B.
  by destruct Heq.
Qed.

Definition evil (f : forall (A : Type), A -> Prop) :=
  fix go (u : Datatypes.unit) := fun (y : go tt _) => f (go tt _) y.

Fixpoint evil (u : Datatypes.unit) (*(u : Datatypes.unit)*) := fun (y : evil tt) => forall f : forall (A : Type), A -> Prop, f (evil tt) y.


Fixpoint evil (B : _ -> _ -> Prop) (*(u : Datatypes.unit)*) := fun (y : evil B B) => B y.

Polymorphic Fixpoint evil @{u} (B : Type@{u+1}) (*(u : Datatypes.unit)*) := fun (y : Type@{u}) => B y.
Polymorphic Definition evil B := fix A (u : Datatypes.unit) := fun (y : A) => B y.

Fixpoint foo_go (m'' : nat) (T : foo_go' m'') : forall (xs : vec nat m''), foo_ungo' m'' xs T :=
  match m'' with
  | O => fun _ => T
  end.
    
  (match xs as xs' in (vec _ m') return forall (H : m'' = m'), _ with
   | Vector.nil =>
     fun H => match H in _ = m' return foo_go' m' with eq_refl => T end
   | @Vector.cons _ x n tl =>
     fun H =>
       _
  end) eq_refl.
    .
Check (fun n =>
               fix ungo' (m'' : nat) (xs : vec nat m'') (T : foo_go' m'') {struct xs} : foo_ungo' m'' xs T :=
                 (match xs as xs' in (vec _ m') return forall (H : m'' = m'), foo_ungo' m'' xs T
                  with
                  | Vector.nil =>
                    fun H => match H in _ = m' return foo_go' m' with eq_refl => T end
                  | @Vector.cons _ x n tl =>
                    fun H =>
                      ungo' n tl (match H in _ = n' return foo_go' n' with eq_refl => T end x)
                  end) eq_refl).

         fix go (m'' : nat) (xs : vec nat m'') (*: foo_ungo' m'' xs*) :=
         (match xs as xs' in (vec _ m') return forall (T : foo_go' m'),
              (*match xs' with
              | Vector.nil =>*)
                (match m' as m''' return forall (H : m' = m'''), Type with
                | O => fun H => match H in _ = m4 return foo_go' m4 with eq_refl => T end -> foo_ungo' m' xs' T
                | S m'' => fun H => forall (v : forall x : nat, (match H in _ = m4 return foo_go' m4 with eq_refl =>T end) x), foo_ungo' m' xs' T
                end) eq_refl
              (*| Vector.cons x tl => _
              end*) with
          | Vector.nil => _
          | Vector.cons x tl => _
          end
      )).
                
              match m' with
              | O => forall (v : foo_go' m'), foo_ungo' m' xs'
              | S m''' => forall (v : T), foo_ungo' m'' xs
              (*| O => forall (T : match H in _ = m' return foo_go' m' with eq_refl => T end) (v : T), T
              | S m''' => forall (T : match H in _ = m' return foo_go' m' with eq_refl => T end) (v : T), foo_ungo' m' xs T*)
              end
          with
          | Vector.nil => _
          | Vector.cons x tl => _
          end)
      ).
            
                        
                
 
              match xs with
              | Vector.nil => _
              | Vector.cons x tl => _
              end
                
              T -> foo_ungo' m' xs T
                  with
                  | Vector.nil =>
                    fun H => match H in _ = m' return foo_go' m' with eq_refl => T end
                  | @Vector.cons _ x n tl =>
                    fun H =>
                      go n tl (match H in _ = n' return foo_go' n' with eq_refl => T end x)
                  end) eq_refl).

         match xs as xs' in (vec _ m') return
               match xs' return Type with
               | Vector.nil => Type -> foo_ungo' m xs T
               | Vector.cons x tl => forall (H : m' = m), T -> foo_ungo' m xs T
               end
             (*match xs' with
             | Vector.nil =>
               fun (v : match H in _ = m'' return foo_go' m' with eq_refl => T end) =>
                 foo_ungo' m xs T
             | Vector.cons x tl => T -> foo_ungo' m xs T
             end*)
               
             (*match xs' with
             | O => Type
             | S m' => (match H in _ = m' return foo_go' m' with eq_refl => T end) -> _
             end*)
         with
         | Vector.nil => fun H v => v
         | @Vector.cons _ x n tl =>
           fun v => go n (v x) (T x) tl
         end).
           
           match foo_go' 

Check (fun n =>
           let go' :=
               fix go' (m'' : nat) {struct m''} :=
                 match m'' with
                 | O => Type
                 | S m'' => nat -> (go' m'')%type
                 end in
           let ungo' :=
               fix ungo' (m'' : nat) (xs : vec nat m'') (T : go' m'') {struct m''} : type :=
                 (match xs as xs' in (vec _ m') return
                        forall (T' : go' m'), Type
                  with
                  | Vector.nil => fun T' => T'
                  | Vector.cons x tl => ungo' _ xs tl
                  end)
                   (* 
                    fun T' =>
                      
                      ungo' ) T' in*)
           n).
                         match xs' with
                         | Vector.nil => Type
                         | Vector.cons => T
                 | Vector.nil => 
                 match m'' as m''' return
                       forall xs' : vec nat m''',
                         match xs' as xs'' return (vec _ m4) with
                         | O => Type
                         | S m' => 
                 match xs as xs' in (vec _ m') return
                       match xs' with
                       | Vector.nil => forall (T' : go' O), Type
                       | Vector.cons x tl =>
                         (forall (H : ),
                          match m' with
                          | O => (*forall (T' : go' O), Type*)True
                          | S m' => forall (T' : go' (S m')), Type
                          end)
                       end
                 with
                 | Vector.nil => fun T' => T'
                 | Vector.cons x tl =>
                   match m'' with
                   | O => fun T' v => I
                   | S m' => fun T' v => ungo' m' (go' m') (v x)
                   end
                 end in
 
           let ungo' :=
               fix ungo' (m'' : nat) (xs : vec nat m'') (T : go' m'') {struct m''} : type :=
                 match xs as xs' in (vec _ m') return
                       match xs' with
                       | Vector.nil => forall (T' : go' O), T' -> (*Type*)T'
                       | Vector.cons x tl =>
                         match m' with
                         | O => forall (T' : go' O), T' -> Type
                         | S m' => forall (T' : go' (S m')), Type
                         end
                       end
                 with
                 | Vector.nil => fun T' v => v
                 | Vector.cons x tl =>
                   match m'' with
                   | O => fun T' v => I
                   | S m' => fun T' v => ungo' m' (go' m') (v x)
                   end
                 end in
           n).
                   n
                     
                   
                   
                 match xs as xs' in (vec _ m') return
                       forall (T' : go' m'),
                         match m' as m'' return
                               match xs' with
                               | Vector.nil => T'
                               | Vector.cons x xs => T' x
                               end in
                         | O => go' O
                         | S m'' =>
                           match xs' as xs'' return _ with
                           | Vector.nil => I
                           | Vector.cons x tl => _
                           end
                         end
                                            
                       (*match xs' with
                       | Vector.nil => go' m''
                       | Vector.cons x tl =>
                         
                         (*(match m' as m'' return
                               match m'' with
                               | O => True
                               | S m''' => (forall T' : go' (S m'''), go' m''')%type
                               end with
                         | O => I
                         | S m''' => (fun T' => T' x)
                         end)*)
                                 
                       end*)
                       (*match m' as m'' return
                             match m'' with
                             | O => go' m''
                             | S m'' =>
                               match xs' with
                               | Vector.nil => True
                               | Vector.cons x tl =>
                                 T x
                               end
                             end
                               
                       with
                       | O =>
                         match m' as m''
                               return (match m'' with | O => go' m'' | S m'' => Type end) with | O => Type | S m'' => True end
                       | S m'' => nat -> go' m'
                       end*)
                 with
                 | Vector.nil => (fun T' => T')
                 | Vector.cons x tl =>
                   (fun T' => ungo' _ tl T')
                   (*match m'' as m''' return _ with
                   | O => I
                   | S m'' => ungo' (*m''*)_ tl T
                   end*)
                 end in
           n).
                   
                     
                                    (match m'' (*as m''' return
                                           match m''' with
                                           | O => True
                                           | S m''' => go' (S m''')%type
                                           end with*)return match m'' with | O => True | S m'''
                                                             => _ end with
                                     | O => I
                                     | S m''' => T
                                     end)
                   end
                 end in
           n).
                  
                   
                                 forall (T : nat -> go' m'') (x : nat), 
           (fix go (m : nat) {struct m} :=
              match m as m' return
                    match m' with
                    | O => (nat -> Type) -> nat -> Type
                    | S m'' => forall (T : nat -> go' m'') (x : nat), T x end
              with
              | O => (fun T x => T x)
              | S m' => (fun T x => go m' (T x))
              end
                ) n).
                    (match m' with | O => (forall x : nat, T x) | S m'' => go' (S m'') end) with
              | O => (fun (x : nat) => T x)
              | S m' => (fun x v => go m' (v x))
              end) n).
                
              match m as m'
                    return (match m' with | O => Type | S m'' => nat -> (go' m'')%type end)
              with
              | O => (fun v : type) 
                           
                                     (forall (T : go' m), T) with
             | O => fun (v : T) => v
             | S m' => fun (v : T) => go m'
             end) n).
               
               fun (v : nat -> (go m'')) (x : nat) => go m' (
               (fun (x : nat) => go m' (nat * go' T m')%type (x, v)) : go' T (S m')
             end) n).
               
                   
                               (nat * go' m'')%type end in
                                                                       fix go (m : nat) (T : Type) (v : T) {struct m} :=
                   match m as m' return (
                           fix go' m'' :=
                             match m'' with
                             | O => T
                             | S m'' => (nat -> nat * go' m'')%type
                             end
                         ) m'
                   with
                   | O => v
                   | S m' => fun (x : nat) => go m' (nat * T)%type (x, v)
                   end)).
                     
                   ) n).
    match n as n0 return (foo n0 = 3%nat) with
    | S n' => eq_refl
    | O => eq_refl
    end.
      
    (eq_refl (foo n)) in (_ = x') return (x' = 3%nat) with | eq_refl => eq_refl end.
                                                        eq_refl. *)

(* Add Field Qp_field : Qcanon.Qcft. *)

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

Definition ghostcell'_stR :=
  (optionUR (csumR (exclR unitO) ((prodR (agreeR lftC) fracR)))).
Class ghostcell'G Σ := Ghostcell'G {
  ghostcell'_inG :> inG Σ (authR (ghostcell'_stR));
  (* ghostbor'_inG :> inG Σ (authR ((*optionUR unitR)*)optionUR (csumR (exclR unitO)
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

  (* This enables cell projections. *)
  Definition ghostcell'_inv_proj tid l tid' l' ty' ty :=
     (
        (*□ ((Send' ty → Send' ty') ∧ (Sync' ty → Sync' ty')) ∗*)
        □ (∀ κ', &{κ'} (l' ↦∗: ty'.(ty_own) tid') ={↑lftN}=∗ &{κ'} (l ↦∗: ty.(ty_own) tid)) ∗
        □ (∀ κ', ty'.(ty_shr) κ' tid' l' ={↑lftN}=∗ ty.(ty_shr) κ' tid l)
    )%I.
  (*Definition ghostcell'_inv_proj tid l l' ty' β ty :=
    (
        (⌜Send ty⌝ → ⌜Send ty'⌝) ∧ (⌜Sync ty⌝ → ⌜Sync ty'⌝) ∗
        □ (∀ κ', κ' ⊑ β → &{κ'} (l' ↦∗: ty'.(ty_own) tid) ={↑lftN}=∗ &{κ'} (l ↦∗: ty.(ty_own) tid) ∗ (&{κ'} (l ↦∗: ty.(ty_own) tid) ={↑lftN}=∗ &{κ'} (l' ↦∗: ty'.(ty_own) tid))) ∗
        □ (∀ κ', κ' ⊑ β → ty'.(ty_shr) κ' tid l' ={↑lftN}=∗ ty.(ty_shr) κ' tid l ∗ (ty.(ty_shr) κ' tid l ={↑lftN}=∗ ty'.(ty_shr) κ' tid l'))
    )%I.*)

  Global Instance ghostcell'_inv_proj_type_ne tid l tid' l' ty' :
        Proper (type_dist2 n ==> dist_later n) (ghostcell'_inv_proj tid l tid' l' ty').
  Proof.
    solve_proper_prepare;
      solve_proper_core
        ltac:(fun _ => exact: type_dist2_S || f_type_equiv || f_contractive || f_equiv).
  Qed.

  (* Global Instance ghostcell'_inv_proj_type_ne n tid l l' ty' β :
    Proper (type_dist n ==> dist n) (ghostcell'_inv_proj tid l l' ty' β).
  Proof.
    solve_proper.
    (* solve_proper_prepare.
    do 8 f_equiv.
    apply ty_own_ne; try done.
    solve_proper.
    solve_proper.
    solve_proper.
    eapply type_contractive_ne.
    apply type_dist2_S.
    f_contractive.
    type_2_contractive.
    f_equiv.
    f_equiv.
    apply type_contractive_ne.
    eapply type_2_contractive.
    f_type_equiv.
    
    rewrite /ghostcell'_inv_proj.
    do 6 f_equiv; last first.
    f_type_equiv.
    
    apply ty_own_ne.
    solve_proper_core
      ltac:(fun _ => exact: type_dist2_S || f_type_equiv || f_contractive || f_equiv).
    
    eapply own_type_contractive.
    f_type_equiv.
    
    eapply (type_dist2_S). _ _ _ H3).
    admit.
    f_type_equiv.
    done.
    solve_proper_core
      ltac:(fun _ => exact: type_dist2_S || f_type_equiv || f_contractive || f_equiv).

    eapply ty_own_type_dist.
    eapply type_2_contractive.
    type_dist2_S.
    f_type_equiv.

    rewrite at_bor_proper; first done.
    f_type_equiv.
    apply f_contractive.
    apply type_dist2_S.
    done.
    f_contract
    apply type_dist2_S.


    solve_proper_core
      ltac:(fun _ => exact: type_dist2_S || f_type_equiv || f_contractive || f_equiv).*)
  Qed. *)

  Global Instance ghostcell'_inv_proj_ne tid l tid' l' ty' : NonExpansive (ghostcell'_inv_proj tid l tid' l' ty').
  Proof.
    unfold ghostcell'_inv_proj.
    solve_proper.
  Qed.

  Lemma ghostcell'_inv_proj_proper E L ty1 ty2 qL :
    eqtype E L ty1 ty2 →
    llctx_interp L qL -∗ ∀ tid l tid' l' ty', □ (elctx_interp E -∗
    ghostcell'_inv_proj tid l tid' l' ty' ty1 -∗ ghostcell'_inv_proj tid l tid' l' ty' ty2).
  Proof.
    (* TODO : this proof is essentially [solve_proper], but within the logic. *)
    (*             It would easily gain from some automation. *)
    rewrite eqtype_unfold. iIntros (Hty) "HL".
    iDestruct (Hty with "HL") as "#Hty".
    rewrite /ghostcell'_inv_proj.
    (*iIntros "* !# #HE [#[#Hsend #Hsync] [#A #B]]".*)
    iIntros "* !# #HE #[#A #B]".
    iDestruct ("Hty" with "HE") as "(% & #Hown & #Hshr)".
    iAssert (□ (∀ κ', (&{κ'} (l ↦∗: ty_own ty1 tid) ∗-∗
                      &{κ'} (l ↦∗: ty_own ty2 tid))))%I as "#Hb".
    { iIntros (κ').
      iSplitL; iIntros "!# H"; iApply bor_iff; try done;
        iApply heap_mapsto_pred_iff_proper; iNext; iAlways; iIntros (vl);
        iSplit; iIntros; by iApply "Hown". }
    (*iSplit.
    { iIntros "!>".
      iSplit.
      { iIntros "#Hsend'".
        iApply "Hsend".
        iIntros (tid1 tid2 vl) "!> X".
        iApply "Hown".
        iApply "Hsend'".
          by iApply "Hown". }
      iIntros "#Hsync'".
      iApply "Hsync".
      iIntros (κ tid1 tid2 loc) "!> X".
      iApply "Hshr".
      iApply "Hsync'".
      by iApply "Hshr". }*)
    iSplit.
    { iIntros (κ') "!> X".
      iMod ("A" with "X") as "X".
      iApply ("Hb" with "X"). }
    (*{ iIntros "!> X".
      iMod ("A" with "X") as "[X Hclose]".
      iDestruct ("Hb" with "X") as "$".
      iIntros "!> X".
      iDestruct ("Hb" with "X") as "X".
      by iApply "Hclose". }*)
    iIntros (κ') "!> X".
    iMod ("B" with "X") as "X".
    by iApply "Hshr".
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
         (∃ ty' tid' l' β, κ ⊑ β ∗ &at{β, ghostcellN}(ghostcell'_inv tid' l' β α ty') ∗
                      ghostcell'_inv_proj tid l tid' l' ty' ty)%I |}.
  Next Obligation.
    iIntros (????) "H". by rewrite ty_size_eq.
  Qed.
  Next Obligation.
    iIntros (α ty E κ l tid q ?) "#LFT Hvl [Htok Htok']".
    iAssert ((q / 2).[κ] ∗ ▷ ghostcell'_inv tid l κ α ty)%I with "[> -Htok]"
      as "[$ HQ]"; last first.
    { iFrame "Htok".
      iExists ty, tid, l, κ.
      iSplitR. by iApply lft_incl_refl.
      iMod (bor_create _ κ with "LFT HQ") as "[HQ HQ']"; first done.
      iSplitL; last first.
      { iIntros "!>"; iSplit(*; first auto.
        iSplit*); iIntros "!#".
        { by iIntros. }
        { by iIntros. } }
      iApply bor_share; first solve_ndisj.
      iFrame "∗". }
    iFrame. iMod (own_alloc (● None)) as (γ) "Hst". done. iExists None. by iFrame.
  Qed.
  Next Obligation.
    iIntros (??????) "#Hκ H". iDestruct "H" as (β) "H".
    iExists β; iDestruct "H" as (tid' l' β') "[? [? ?]]".
    iExists tid', l', β'; iFrame.
    by iApply lft_incl_trans.
  Qed.

  Global Instance ghostcell'_wf α `{!TyWf ty} : TyWf (ghostcell' α ty) :=
    { ty_lfts := ty.(ty_lfts); ty_wf_E := ty.(ty_wf_E) }.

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
    (* iDestruct (ghostcell'_inv_proper _ _ κ κ' with "HL") as "#Hty1ty2"; [done|done|]. *)
    iAssert (∀ ty1 ty2 (tid : thread_id) (l : loc) (β : lft) (_ : eqtype E L ty1 ty2),
                □ (elctx_interp E
                   -∗ ghostcell'_inv tid l β κ ty1 -∗ ghostcell'_inv tid l β κ' ty2))%I as "#Hty1ty2".
    { iIntros; by iApply (ghostcell'_inv_proper _ _ κ κ' with "HL"). }
    iAssert (∀ ty1 ty2 (tid : thread_id) (l : loc) (β : lft) (_ : eqtype E L ty1 ty2),
                □ (elctx_interp E
                   -∗ ghostcell'_inv tid l β κ' ty2 -∗ ghostcell'_inv tid l β κ ty1))%I as "#Hty2ty1".
    { iIntros; by iApply (ghostcell'_inv_proper _ _ κ' κ with "HL"). }
    iAssert (∀ tid l tid' l' ty',
□ (elctx_interp E -∗ ghostcell'_inv_proj tid l tid' l' ty' ty1 -∗ ghostcell'_inv_proj tid l tid' l' ty' ty2))%I as "#Hty1ty2'".
    { by iApply (ghostcell'_inv_proj_proper with "HL"). }
    iIntros "!# #HE". iDestruct ("EQ'" with "HE") as "(% & #Hown & #Hshr)".
    iSplit; [|iSplit; iIntros "!# * H"]; simpl.
    - iPureIntro; congruence.
    - by iApply "Hown".
    - iDestruct "H" as (ty' tid' l' a) "H".
      iExists ty', tid', l', a; iDestruct "H" as "[$ [H H2]]".
      iSplit.
      { iApply at_bor_iff; last done.
        by iNext; iAlways; iSplit; iIntros "H"; [iApply ("Hty1ty2" $! ty' ty')|
                                                 iApply ("Hty2ty1" $! ty' ty')]. }
      by iApply "Hty1ty2'".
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
    do 10 f_equiv.
    unfold ghostcell'_inv_proj.
    do 6 f_equiv; last first.
    { by iApply Hsync. }
    { iIntros; iApply bor_iff; last done;
      iApply heap_mapsto_pred_iff_proper;
      iIntros "!> !# *"; iSplit; iIntros; by iApply Hsend. }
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
      iDestruct "Hatc" as (ty'0 tid'0 l'0 κ) "[#Hκ [Hatc [_ Hproj2]]]".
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
            iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first solve_ndisj.
            iMod ("Hproj2" with "Hshr") as "Hshr".
            iMod "Hclose" as "_".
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
          iMod ("Hcloses" with "[$Hauth $Hset //]") as "$".
          iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first solve_ndisj.
          iMod ("Hproj2" with "Hshr") as "Hshr".
          iMod "Hclose" as "_".
          iFrame "Hβ3".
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
        iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first solve_ndisj.
        iMod ("Hproj2" with "Hshrβ") as "Hshrβ".
        iMod "Hclose" as "_".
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
      iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first solve_ndisj.
      iMod ("Hproj2" with "Hshr") as "Hshr".
      iMod "Hclose" as "_".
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
      iDestruct "Hatc" as (ty'0 tid'0 l'0 κ) "[#Hκ [Hatc [Hproj1 _]]]".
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
                 (&{κ} (l'0 ↦∗: ty_own ty'0 tid'0)))) ∨
               (_ ∗ ▷ ghostcell'_inv tid'0 l'0 κ α ty'0 ∗ |={⊤}▷=> ▷ ▷ False))%I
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
      iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first solve_ndisj.
      iMod ("Hproj1" with "Hbor") as "Hbor".
      iMod "Hclose" as "_".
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

  Definition ghostcell'_from_mut : val :=
    funrec: <> ["x"] := return: ["x"].

  Lemma ghostcell'_from_mut_type `{!TyWf ty} :
    typed_val ghostcell'_from_mut (fn(∀ '(α, β), ∅; &uniq{β} ty) → &uniq{β} (ghostcell' α ty)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros ([α β] ϝ ϝl qϝl ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton !tctx_hasty_val /= !ownptr_own.
    iDestruct "Hty" as (l vl) "(% & Hl & Hown & Hfree)".
    iExists l, vl; rewrite /ty_own /=. by iFrame "Hl Hown Hfree".
  Qed.

  Definition ghostcell'_product_of_cells : val :=
    funrec: <> ["x"] :=
      (*Endlft ;;*)
      Skip ;;
      return: ["x"].

  Program Definition ty_wf_map `{!TyWfLst tyl} (f : type -> type) (Hf : forall ty : type, TyWf ty -> TyWf (f ty)) :
    TyWfLst (map f tyl).
  Proof.
    induction TyWfLst0 as [|a tyl'].
    - constructor.
    - constructor.
      + apply Hf.
        apply TyWf0.
      + apply IHTyWfLst0.
  Defined.

  Global Instance ghostcell_product_of_cells_wf `{!TyWfLst tyl} α :
    TyWfLst (map (ghostcell' α) tyl) := ty_wf_map (ghostcell' α) _.

  Lemma ghostcell'_product_of_cells_type (tyl : list type) `{!TyWfLst tyl} :
    typed_val ghostcell'_product_of_cells (fn(∀ '(α, β), ∅; &shr{β} (ghostcell' α (Π tyl))) →
                                                 &shr{β} (Π (map (ghostcell' α) tyl))).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros ([α β] ϝ ϝl qϝl ret arg). inv_vec arg=>x. simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk Hc".
    iMod (lctx_lft_alive_tok β with "HE HL")
      as (qβ) "(Hβ & HL & Hcloseβ)"; [solve_typing..|].
    rewrite tctx_interp_singleton tctx_hasty_val.
    iAssert (▷ |={⊤}=> (ty_own (box (&shr{β} (Π (map (ghostcell' α) tyl)))) tid [x] ∗ ((qβ).[β])))%I with "[Hβ Hc]" as "Hc".
    { rewrite !ownptr_own.
      iDestruct "Hc" as (l vl) "(% & Hl & Hatc & Hfree)".
      inv_vec vl.
      subst.
      iIntros (x).
      simpl_subst.
      destruct x as [[|ls|]|]; try by iDestruct "Hatc" as "> []".
      simpl_subst.
      iIntros "!>".
      iDestruct "Hatc" as (ty'0 tid'0 l'0 κ) "[#Hκ [#Hatc #Hproj]]".
      rewrite /ty_shr /product.
      iClear "HE".
      iFrame "Hβ".
      iExists l, (Vector.cons #ls Vector.nil); rewrite /ty_own /=.
      iFrame "% Hl Hfree".
      iSplitR; first (iPureIntro; done).
      iIntros "!> !>".
      clear.
      iInduction tyl as [|x xl] "IH" forall (ls) "Hproj"; first done.
      iAssert (ghostcell'_inv_proj tid ls tid'0 l'0 ty'0 x)%I as "H".
      { iDestruct "Hproj" as "[#Hproj1 #Hproj2]".
        iSplit; iIntros "!#" (κ') "H".
        - iMod ("Hproj1" with "H") as "Hown".
          rewrite {2}split_prod_mt.
          iMod (bor_sep with "LFT Hown") as "[Hx Hown]"; first done.
          by iFrame "Hx".
        - iMod ("Hproj2" with "H") as "#Hshr".
          by iDestruct "Hshr" as "[$ Hshr']". }
      simpl.
      iSplitL "H"; first by (simpl; eauto 7).
      iApply "IH".
      iDestruct "Hproj" as "[#Hproj1 #Hproj2]".
      iIntros "!#".
      iSplit; iIntros "!#" (κ') "H".
      - iMod ("Hproj1" with "H") as "Hown".
        rewrite {2}split_prod_mt.
        iMod (bor_sep with "LFT Hown") as "[Hx Hown]"; first done.
        by iFrame "Hown".
      - iMod ("Hproj2" with "H") as "#Hshr".
        by iDestruct "Hshr" as "[Hshr' $]". }
    wp_let.
    iApply fupd_wp.
    iMod "Hc" as "[Hc Hβ]".
    iIntros "!>".
    wp_let.
    iMod ("Hcloseβ" with "Hβ HL") as "HL".
    iApply (type_type _ _ _ [x ◁  box (&shr{β} (Π (map (ghostcell' α) tyl)))]
              with "[] LFT HE Hna HL Hk [Hc]"); last first.
    { by rewrite tctx_interp_singleton tctx_hasty_val. }
    iApply type_jump; solve_typing.
  Qed.

End ghostcell'.

  Lemma type_newlft `{typeG Σ} {E L C T} κs e :
    Closed [] e →
    (∀ κ, typed_body E (((lft_intersect_list κs ⊓ κ, (1%Qp, static)) ⊑ₗ κs) :: L) C T e) -∗
    typed_body E L C T (Newlft ;; e).
  Proof.
    clear.
    iIntros (Hc) "He". iIntros (tid) "#LFT #HE Htl HL HC HT".
    iMod (lft_create with "LFT") as (Λ) "[Htk #Hinh]"; first done.
    set (κ' := lft_intersect_list κs). wp_seq.
    iApply ("He" $! (((*κ' ⊓ *)Λ)(*,(1%Qp,static)*)) with "LFT HE Htl [HL Htk] HC HT").
    rewrite /llctx_interp /=. iFrame "HL".
    iExists Λ. iSplit; first by rewrite /= right_id. iFrame.
    rewrite /= -lft_tok_static.
    by iSplitL.
  Qed.

  (* Lemma type_newlft' {E L C T} κs e :
    Closed [] e →
    (∀ κ, typed_body E (((κ,((1)%Qp,static))  ⊑ₗ κs) :: L) C T e) -∗
    typed_body E L C T (Newlft ;; e).
  Proof.
    iIntros (Hc) "He". iIntros (tid) "#LFT #HE Htl HL HC HT".
    iMod (lft_create with "LFT") as (Λ) "[Htk #Hinh]"; first done.
    set (κ' := lft_intersect_list κs). wp_seq.
    iApply ("He" $! (κ' ⊓ Λ) with "LFT HE Htl [HL Htk] HC HT").
    rewrite /llctx_interp /=. iFrame "HL".
    iExists Λ. iSplit; first by rewrite /= right_id. iFrame.
    rewrite /= -lft_tok_static.
    by iSplitL.
  Qed. *)

  Lemma lctx_equalize_lft qL κ1 κ2 `{!frac_borG Σ} :
    lft_ctx -∗ llctx_elt_interp (κ1 ⊑ₗ [κ2]%list) qL ={⊤}=∗
      elctx_elt_interp (κ1.1 ⊑ₑ κ2) ∗ (*elctx_elt_interp (κ2 ⊑ₑ κ1.1)*)κ2 ⊑ κ1.1.
  Proof.
    iIntros "#LFT". iDestruct 1 as (κ) "(% & Hκ & Hκ' & _)"; simplify_eq/=.
    rename (*H0*) H3 into Heq.
    iMod (lft_eternalize with "Hκ") as "#Hincl".
    iMod (lft_eternalize with "Hκ'") as "#Hincl'".
    rewrite /elctx_elt_interp.
    simpl.
    (*rewrite lft_incl_syntactic_static.*)
    iModIntro. iSplit.
    - iPureIntro.
      rewrite right_id -assoc in Heq.
      rewrite Heq.
      apply lft_intersect_incl_syntactic_l.
      (* eapply lft_incl_syntactic_trans; last apply lft_intersect_incl_syntactic_l.
      rewrite H0.
      apply lft_incl_syntactic_refl.
      congruence.
      iApply H0.
      done.
.
      eapply lft_incl_syntactic_trans.
      apply lft_intersect_incl_syntactic_l. *)
      (*eapply lft_incl_syntactic_trans; eapply lft_intersect_incl_l.*)
    - rewrite right_id -assoc in Heq.
      rewrite Heq.
      iApply lft_incl_glb; first iApply lft_incl_refl.
      iApply lft_incl_glb; by (iApply lft_incl_trans; first iApply lft_incl_static).
      (* iApply (lft_incl_glb); first iApply lft_incl_static.
      reflexivity.
      apply (lft_incl_glb); first apply (lft_incl_syntactic_glb).


      rewrite "Hincl".
      apply lft_
      rewrite /lft_incl_syntactic /=.
      rewrite {1}lft_intersect_assoc.
      rewrite lft_incl_syntactic_static.
      rewrite idemp.
      rewrite -(lft_intersect_right_id κ2).
      
      f_equal.
      
      rewrite lft_incl_syntactic_assoc.
    iModIntro.
    
    iRewrite -"Hincl".
    iAssert ().
    iRewrite "Hincl".
    setoid_rewrite -> (lft_incl_syntactic_semantic _ κ2).
    iModIntro. iSplit.
    
    - iPureIntro.
      eapply lft_incl_syntactic_trans; apply lft_intersect_incl_syntactic_l.
      (*eapply lft_incl_syntactic_trans; eapply lft_intersect_incl_l.*)
    - rewrite /elctx_elt_interp /=.
      rewrite lft_intersect_right_id.
      apply 
      rewrite /lft
      /lft_incl_syntactic.
      iPureIntro.
      apply (lft_incl_syntactic_glb); first apply (lft_incl_syntactic_glb).
      + apply lft_incl_syntactic_refl.
      + apply lft_incl_syntactic_static.
      + rewrite !/lft_incl_syntactic.
        simpl.
        eapply (lft_incl_syntactic_trans). rewrite  eauto.
        last apply lft_incl_syntactic_refl. apply lft_incl_syntactic_static.*)
  Qed.
  Lemma type_equivalize_lft' (*p*) E L C (T : (*type*)tctx) (*(κ : lft)*) κ1 κ2 κs qκs e :
    (κ2 ⊑ κ1 -∗ typed_body ((κ1 ⊑ₑ κ2) :: E) L C (*(&shr{κ} T)%T*)(*[p ◁ &uniq{κ2} T]*)T e) →
    typed_body E (((κ1,(qκs,κs)) ⊑ₗ [κ2]) :: L) C (*(&shr{κ} T)%T*)(*[p ◁ &uniq{κ2} T]*)T e.
  Proof.
    iIntros (He tid) "#LFT #HE Htl [Hκ HL] HC HT".
    iMod (lctx_equalize_lft with "LFT Hκ") as "[#Hκ1 #Hκ2]".
    rewrite /=.
    iApply (He with "Hκ2 LFT [Hκ1 HE] Htl HL HC HT").
    rewrite /elctx_interp /=. iFrame "∗#".
  Qed.
(* Lemma lft_incl_glb κ κ' κ'' : κ ⊑ κ' -∗ κ ⊑ κ'' -∗ κ ⊑ κ' ⊓ κ''.
Proof.
  iIntros "#H1 #H2".
  iApply lft_incl_intro.
  iDestruct (lft_incl_dead with "H1") as "H1†"; first done.
  iDestruct (lft_incl_dead with "H2") as "H2†"; first done.
  iAssert (□ (∀ q : Qp, (q).[κ] ={↑lftN}=∗
                     (*∃ q' : Qp, *)(q(*'*)).[κ'] ∗
                                ((q(*'*)).[κ'] ={↑lftN}=∗ (q).[κ])))%I
    with "[H1]" as "#H1a"; first by (iIntros "!# *"; admit(*iApply lft_incl_acc*)).
  iAssert (□ (∀ q : Qp, (q).[κ] ={↑lftN}=∗
                     (*∃ q' : Qp, *)(q(*'*)).[κ''] ∗
                                ((q(*'*)).[κ''] ={↑lftN}=∗ (q).[κ])))%I
    with "[H2]" as "#H2a"; first by (iIntros "!# *"; admit(*iApply lft_incl_acc*)).
  iClear "H1 H2".
  iRename "H1a" into "H1".
  iRename "H2a" into "H2".
  iIntros "!#". iSplitR.
  - iIntros (q) "[Hκ'1 Hκ'2]".
    iMod ("H1" with "Hκ'1") as (*(q') *)"[Hκ' Hclose']".
    iMod ("H2" with "Hκ'2") as (*(q'') *)"[Hκ'' Hclose'']".
    (* iDestruct (lft_intersect_acc with "Hκ' Hκ''") as (qq) "[Hqq Hclose]". *)
    iCombine "Hκ' Hκ''" as "Hqq".
    rewrite lft_tok_sep.
    (*iExists qq. *)iExists (q / 2)%Qp. iFrame. iIntros "!> Hqq".
    (* iDestruct ("Hclose" with "Hqq") as "[Hκ' Hκ'']". *)
    rewrite -lft_tok_sep.
    iDestruct "Hqq" as "[Hκ' Hκ'']".
    iMod ("Hclose'" with "Hκ'") as "$". by iApply "Hclose''".
  - rewrite -lft_dead_or. iIntros "[H†|H†]". by iApply "H1†". by iApply "H2†".
    Grab Existential Variables.
    iIntros "Hq". iMod (lft_incl_acc with "H1 Hq"); first done.
Qed. *)

(* Lemma lft_incl_dead E κ κ' : ↑lftN ⊆ E → κ ⊑ κ' -∗ [†κ'] ={E}=∗ [†κ].
Proof.
  iIntros (?) "#H Hq".
  iDestruct (lft_incl_acc with "H") as "?"; first done.
  "#[_ H] Hq". iApply fupd_mask_mono; first done. by iApply "H".
Qed. *)
Lemma lft_incl_syntactic_anti_symm : AntiSymm eq (λ x y, x ⊑₀ y)%I.
Proof.
  intros x y [y' H3] [x' H4].
  assert (x' ⊓ y' = static) as Hx'y'.
  { eapply (inj (Inj := lft_intersect_inj_1 x) _ _ _).
    rewrite assoc right_id.
    eapply (inj (Inj := lft_intersect_inj_2 y) _ _ _).
    rewrite -assoc (comm _ x x') (comm _ x y).
    congruence. }
  assert (x' = static) as Hx'; first by eapply lft_intersect_static_L.
  by rewrite Hx' left_id in H4.
Qed.

  (*Lemma step_fupd_mask_mono E1 E2 F1 F2 (P : iProp Σ) :
    F1 ⊆ F2 → E1 ⊆ E2 → (|={E1,F2}▷=> P) ⊢ |={E2,F1}▷=> P.
  Proof.
    intros ??. rewrite -(bi.emp_sep (|={E1,F2}▷=> P)%I).
    rewrite (fupd_intro_mask E2 E1 emp%I) //.
    rewrite fupd_frame_r -(fupd_trans E2 E1 F1). f_equiv.
    rewrite fupd_frame_l -(fupd_trans E1 F2 F1). f_equiv.
    rewrite (fupd_intro_mask F2 F1 (|={_,_}=> emp)%I) //.
    rewrite fupd_frame_r. f_equiv.
    rewrite [X in (X ∗ _)%I]bi.later_intro -bi.later_sep. f_equiv.
    rewrite fupd_frame_r -(fupd_trans F1 F2 E2). f_equiv.
    rewrite fupd_frame_l -(fupd_trans F2 E1 E2). f_equiv.
    by rewrite fupd_frame_r left_id.
  Qed.*)

  (*Lemma ghostset'_idx_neq' E α (γ1 γ2 : gname) :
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
    (* iMod (lft_incl_acc with "[Hα'2] Htok2" ) as (q') "[Hq Hclose]". solve_ndisj.
    { iApply lft_incl_trans. iApply "Hα'2". iApply "Hα1". } *)
    iAssert (∀ q', (q').[α1] ={↑lftN,∅}▷=∗ ■ False)%I with "[H†1]" as "Hcontra".
    { iIntros (q') "Hq".
      iMod "H†1".
      iIntros "!> !>".
      iMod "H†1".
      by iDestruct (lft_tok_dead with "Hq H†1") as "$". }
    (* iAssert (|={↑lftN,∅}▷=> ■ False)%I with "[Hq H†1]" as "Hcontra".
    { iMod "H†1".
      iIntros "!> !>".
      iMod "H†1".
      by iDestruct (lft_tok_dead with "Hq H†1") as "$". } *)
    setoid_rewrite -> (step_fupd_plain (↑lftN) ∅) at 2; last apply _.
    setoid_rewrite except_0_plainly.
    setoid_rewrite later_plainly.
    iAssert (∀ q' : Qp, (q').[α1] -∗ (q').[α1] ∗ ■ ▷ ◇ False)%I with "[Hcontra]" as "Hcontra'".
    { Print Instances Plain.
      iIntros (q') "Hq'".
      iSpecialize ("Hcontra" $! q').
      iCombine "Hq' Hcontra" as "Hcontra".
      rewrite fupd_plain_keep_r.
      |={↑lftN}=> 
      done.

    rewrite fupd_plain_keep_r.
    rewrite fupd_later_plainly.
    iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose'". solve_ndisj.
    iMod ("Hcontra") as "#Hcontra".
    iMod "Hclose'" as "_".
    iMod (fupd_intro_mask' _ (E ∖ ↑ghostcellN)) as "Hclose'". solve_ndisj.
    iIntros "!> !>".
    iMod "Hclose'".
    by iDestruct "Hcontra" as "> ?".
  Qed.*)

(* (q).[κ] -∗ (q').[κ'] -∗ ∃ q'' : Qp, (q'').[κ ⊓ κ'] ∗ ((q'').[κ ⊓ κ'] -∗ (q).[κ] ∗ (q').[κ']) *)
Definition lft_incl_strong κ κ' : iProp Σ := 
  (□ ((∃ κ'' : lft, (∀ q : Qp, (q.[κ ⊓ κ''] ={↑lftN}=∗ q.[κ'] ∗ (q.[κ'] ={↑lftN}=∗ q.[κ ⊓ κ'']))) ∗
                    (∀ q : Qp, (q).[κ''] ={↑lftN}=∗ q.[κ] ∗ ((q).[κ] ={↑lftN}=∗ (q).[κ''])) ∗ 
                    (∀ q : Qp, (*⌜(q %Qp ≤ 1%Qp)%Qc⌝ -∗ *)(q).[κ] ={↑lftN,∅}=∗ (▷?(bool_decide (κ'' = static)) |={∅,↑lftN}=> (*∃ κ'', (*⌜κ'' ⊓ κ' = κ⌝*)κ ⊓ κ'' = κ'  ∧*) (*∃ q' : Qp, *)(((*(q / 2)*)(* * (q/2)*)q)%Qp(*'*).[κ''] ∗ (▷?(bool_decide (κ = static)) (((q(*'*)(* / 2*))(* * (q / 2)*))%Qp.[κ''] (*={↑lftN,∅}▷=∗*)(*={∅,↑lftN}=∗*)={↑lftN}=∗ (q).[κ])))(* ∧
      (▷?(bool_decide (κ' = static)) |={∅,↑lftN}=> (*∃ q' : Qp, *)((*(q / 2)*)(* * (q/2)*)q)%Qp(*'*).[κ''] ∗ (▷?(bool_decide (κ = static)) (((q(*'*)(* / 2*))(* * (q / 2)*))%Qp.[κ''] (*={↑lftN,∅}▷=∗*)(*={∅,↑lftN}=∗*)={↑lftN}=∗ (q).[κ])))*))))
     ∗ ([†κ'] ={↑lftN}=∗ [†κ])))%I.

Global Instance lft_incl_strong_persistent κ κ' : Persistent (lft_incl_strong κ κ') := _.

(*Set Printing All.*)

Axiom lft_tok_valid : ∀ q κ, ((q).[κ] -∗ κ ≡ static ∨ ✓q)%I.

Lemma lft_incl_syntactic_strong κ κ' : (*□ ((1).[κ] ={↑lftN,∅}▷=∗ [†κ']) -∗ *)κ ⊑₀ κ' → lft_incl_strong κ κ'.
Proof.
  (* iIntros (*"#Hkill" *)"#[Hacc Hdead]". *)
  iIntros ([κ'' Hκ]). simplify_eq/=.
  iIntros "!>".
  iSplitL.
  - iExists (κ'' ⊓ κ'(* ⊓ κ'*)).
    iSplitL.
    { iIntros (q).
      rewrite (comm _ κ'') -assoc.
      rewrite -lft_tok_sep.
      by iIntros "[$ $] !> $".
      (* iFrame "$".
      rewrite right_id -lft_tok_sep.
      by iIntros "[$ $] $". *) }
    iSplitL.
    { by iIntros (q) "$ !> $". }
      (* iIntros "[$iFrame H]".
      iFrame.
      iIntros (q').
      u
      rewrite (comm _ κ'') -assoc.
      rewrite -lft_tok_sep.
      iIntros "[$ $] $".
      (* iFrame "$".
      rewrite right_id -lft_tok_sep.
      by iIntros "[$ $] $". *) } *)

    iIntros (q).
    case_bool_decide as Hq.
    + rewrite Hq.
      iIntros "$".
      (* iApply fupd_mono; last by (iApply (step_fupd_intro _ _ emp%I); first solve_ndisj).
      by iIntros "H !> $ {$H}". *)
      (* iIntros "[$ $]". *)
      iApply step_fupd_intro; first solve_ndisj; by iIntros "!> !> $".
    + (* iApply fupd_mono; last by (iApply (fupd_intro_mask _ _ emp%I); first solve_ndisj).
      by iIntros "H $ {$H}". *)
      iIntros "[$ $]".
      iApply fupd_intro_mask; first solve_ndisj; by iIntros "!> $".

    (* case_bool_decide.
    +
    case_bool_decide; first done.
    simpl.
    (* iIntros "[$ $]". *)
    clear H3.
    iIntros "[$ $]".
    iApply step_fupd_intro; first solve_ndisj.
    iSplitL; first by iApply lft_tok_static.
    by iIntros "!> !> _".
    (* by iIntros "!> $".
    iSplitL; first by i
    iIntros "!> $".
    by iIntros "!> $".
    case_bool_decide as Hq.
    + (* rewrite Hq.
      (* iApply fupd_mono; last by (iApply (step_fupd_intro _ _ emp%I); first solve_ndisj).
      by iIntros "H !> $ {$H}". *)
      iIntros "[$ $]".
      iApply step_fupd_intro; first solve_ndisj; *) by iIntros "!> !> $".
    + (* iApply fupd_mono; last by (iApply (fupd_intro_mask _ _ emp%I); first solve_ndisj).
      by iIntros "H $ {$H}". *)
      iIntros "[$ $]".
      iApply fupd_intro_mask; first solve_ndisj; by iIntros "!> $". *) *)
  - rewrite -lft_dead_or.
    by iIntros "$".
Qed.
From iris.base_logic.lib Require Import viewshifts.

Lemma lft_incl_strong_valid (*κ*) κ':
  (lft_incl_strong (*κ*)static κ' →
  □ ((*∀ q, q.[κ] → *)(*κ ≡ static ∧ *)(κ' ≡ static ∨ □ |={↑lftN}=> (*κ' ≡ static*)False)(*κ' ≡ static*)(* ∨ ((*κ ≡ static -∗ False*)✓q*)(*∨ ((κ ≡ static) -∗ False)*)))%I.
Proof.
  iIntros "#[Hacc _] !>". (* (q) "Hκ".*)
  iDestruct "Hacc" as (κ'') "[Hintersect [_ Hacc]]".
  (* iDestruct (lft_tok_valid with "Hκ") as "%".
  rename H3 into Hq.
  setoid_rewrite leibniz_equiv_iff in Hq.
  destruct Hq as [->|Hq]. *)
  (* destruct (bool_decide_reflect (κ = static)) as [->|?].
  + iLeft. *)
    (* iSplit; first done. *)
    destruct (bool_decide_reflect (κ' = static)) as [->|Hκ']; first by iLeft.
    rewrite left_id.
    destruct (bool_decide_reflect (static = static)) as [_|]; last done.
    iRight.
    iAlways.
    destruct (bool_decide_reflect (κ'' = static)) as [->|Hκ''].
    { iPoseProof (lft_tok_static (1 + 1)%Qp) as "Hκ'".
      iMod ("Hintersect" with "Hκ'") as "[Hcontra _]".
      iDestruct (lft_tok_valid with "Hcontra") as "[%|%]"; first done.
      rename H3 into Hq'.
      setoid_rewrite frac_valid' in Hq'.
      by apply Qp_not_plus_q_ge_1 in Hq'. }
    
      (* case_bool_decide; simplify_eq/=; last done. *)
      (* case_bool_decide; simplify_eq/=.
      case_bool_decide; last done.
      first by iLeft.*)
      (* iRight.
      iAlways. *)
    iPoseProof (lft_tok_static (1 + 1)%Qp) as "Hκ".
      (* iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose'"; first solve_ndisj. *)
    iMod ("Hacc" with "Hκ") as "> [Hκ' Hclose]".
      (* iMod "Hclose'" as "_". *)
    iDestruct (lft_tok_valid with "Hκ'") as "%".
    rename H3 into Hq'.
    setoid_rewrite leibniz_equiv_iff in Hq'.
    destruct Hq' as [->|Hq']; first done.
    setoid_rewrite frac_valid' in Hq'.
    by apply Qp_not_plus_q_ge_1 in Hq'.
    (* iAssert (κ' ≡ static ∨ □ (|={↑lftN(*⊤*)}=> False%I))%I as "#Hlft".
    { destruct (bool_decide_reflect (κ' = static)) as [->|Hκ']; first by iLeft.
      rewrite left_id.
      destruct (bool_decide_reflect (static = static)) as [_|]; last done.
      destruct (bool_decide_reflect (κ'' = static)) as [->|Hκ''].
      { 
        iPoseProof (lft_tok_static (1 + q)%Qp) as "Hκ'".
        iDestruct ("Hintersect" with "Hκ'") as "[Hcontra _]".
        iDestruct (lft_tok_valid with "Hcontra") as "[%|%]"; first done.
        rename H3 into Hq'.
        setoid_rewrite frac_valid' in Hq'.
        by apply Qp_not_plus_q_ge_1 in Hq'. }
      iRight.
      iAlways.
      (* case_bool_decide; simplify_eq/=; last done. *)
      (* case_bool_decide; simplify_eq/=.
      case_bool_decide; last done.
      first by iLeft.*)
      (* iRight.
      iAlways. *)
      iPoseProof (lft_tok_static (1 + q)%Qp) as "Hκ".
      (* iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose'"; first solve_ndisj. *)
      iMod ("Hacc" with "Hκ") as "> [Hκ' Hclose]".
      (* iMod "Hclose'" as "_". *)
      iDestruct (lft_tok_valid with "Hκ'") as "%".
      rename H3 into Hq'.
      setoid_rewrite leibniz_equiv_iff in Hq'.
      destruct Hq' as [->|Hq']; first done.
      setoid_rewrite frac_valid' in Hq'.
      by apply Qp_not_plus_q_ge_1 in Hq'. }
    by iSplit.
    (* iSplit; first done.
    done.
    iAlways.
    by iDestruct "Hlft" as "> $". *) *)
  (* + by iRight. *)
Qed.

Lemma lft_incl_strong_semantic κ κ' : (*□ ((1).[κ] ={↑lftN,∅}▷=∗ [†κ']) -∗ *)lft_incl_strong κ κ' -∗ κ ⊑ κ'.
Proof.
  (* iIntros "Hstrong".
  iPoseProof (lft_incl_strong_valid with "Hstrong") as "#?". *)
  iIntros "#Hstrong".
  (* iPoseProof (lft_incl_strong_valid with "Hstrong") as "#Hvalid". *)
  iPoseProof "Hstrong" as "#[Hacc Hdead]".
  (* iDestruct "Hstrong" as (κ'') "Hstrong". *)
  iDestruct "Hacc" as (κ'') "[Hint [_ Hacc]]".
  (* iPoseProof (lft_incl_strong_valid with "Hstrong") as "#Hvalid". *)
  (* iDestruct "Hstrong" as "#[Hacc Hdead]". *)
  iApply lft_incl_intro.
  iIntros "!>".
  iSplitL; last done.
  iIntros (q) "Hκ".
  destruct (decide (κ = static)) as [Hκ|Hκ]; simplify_eq/=.
  (* iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; rename H3 into Hκ; simplify_eq/=. *)
  - iDestruct (lft_incl_strong_valid with "Hstrong") as "#[%|#>%]"; last done; simplify_eq/=.
    iExists 1%Qp.
    iSplitR; first by iApply lft_tok_static.
    iIntros "!> _"; by iApply lft_tok_static.
  - case_bool_decide as Hκ'; first done; clear Hκ'.
    iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; first done; rename H3 into Hκv.
    case_bool_decide; rename H3 into Hκ'; first subst κ''.
    (* destruct (decide (κ' = static)) as [->|Hκeq']. *)
    { rewrite right_id.
      iExists (q).
      iMod ("Hint" with "Hκ") as "[$ H]".
      iIntros "!> ?"; by iApply "H". }
    (* iExists q%Qp.
      iFrame "Hκ'".
      iFrame "Hκ".
      iExists 1%Qp.
      iSplitR; first by iApply lft_tok_static.
      by iIntros "!> _". } *)
    destruct (decide (κ = static)) as [->|Hκeq].
    + iClear "Hκ".
      iPoseProof (lft_tok_static (1 + q)%Qp) as "Hκ".
      (* iMod ("Hacc" with "Hκ") as "> [Hκ' Hclose]". *)
      iExists q.
      (* iApply fupd_mono; last by (iApply (fupd_intro_mask (↑lftN) ∅ (q).[κ']%I); first solve_ndisj).
      iApply  *)
      (* rewrite -(fupd_intro_mask).
      iApply fupd_intro.*)
      iMod ("Hacc" with "Hκ") as "> [Hκ' Hclose]".
      iDestruct (lft_tok_valid with "Hκ'") as "%".
      rename H3 into Hq'.
      setoid_rewrite leibniz_equiv_iff in Hq'.
      destruct Hq' as [->|Hq']; first done.
      setoid_rewrite frac_valid' in Hq'.
      by apply Qp_not_plus_q_ge_1 in Hq'.
      (* iExists 1%Qp.
      iSplitR; first by iApply lft_tok_static.
      iIntros "!> _"; by iApply lft_tok_static. *)
    + destruct (bool_decide (κ = static)) eqn:Hq.
      { by apply (bool_decide_false (κ = static)) in Hκeq; congruence. }
      clear Hq.
      iDestruct "Hκ" as "[Hκ1 Hκ2]".
      iMod ("Hacc" with "Hκ1") as "> [Hκ'1 Hclose]".
      iCombine "Hκ2 Hκ'1" as "Hκ'".
      rewrite lft_tok_sep.
      iMod ("Hint" with "Hκ'") as "[Hκ' Hclose']".
      iExists (q / 2)%Qp.
      iIntros "!> {$Hκ'} Hκ'".
      rewrite -lft_tok_sep.
      iMod ("Hclose'" with "Hκ'") as "[$ Hκ'']".
      (* by iApply "Hclose".

      by iFrame.*)
      (* assert ((((q).[κ'] ={∅,↑lftN}=∗ (q).[κ]) → ((q).[κ'] ={↑lftN}=∗ (q).[κ])))%I as Hx.
      { iIntros "H".
        iIntros "Hκ".
        iMod (fupd_intro_mask' _ ∅) as "?". solve_ndisj.
        iMod ("H" with "Hκ").
        iFrame.
        done. }
      iAssert (□ (((q).[κ'] ={∅,↑lftN}=∗ (q).[κ]) → ((q).[κ'] ={↑lftN}=∗ (q).[κ])))%I as "#H".
      { iAlways.
        iIntros "H".
        iIntros "Hκ".
        iMod (fupd_intro_mask' _ ∅) as "?". solve_ndisj.
        iMod ("H" with "Hκ").
        iFrame.
        done. }
      iAssert ((|={↑lftN}=> (q).[κ'] ∗ ((q).[κ'] ={∅,↑lftN}=∗ (q).[κ])) -∗
               (|={↑lftN}=> (q).[κ'] ∗ ((q).[κ'] ={↑lftN}=∗ (q).[κ])))%I as "Hx".
      { iIntros "Hx".
        iMod "Hx" as "[Hκ' Hclose]".
        iIntros "!>".
        iFrame.
        by iApply "H". }
      iApply "Hx".
      iRevert "Hκ".
      iSpecialize ("Hacc" $! q).
      simpl.
      iIntros "Hκ".
      iMod ("Hacc" with "Hκ") as "$".
      iApply (fupd_mask_frame_acc _ _ ∅ (*(↑lftN)*)∅). done.
      iApply fupd_mask_same. set_solver.
      iApply fupd_
      iApply fupd_intro.
      iApply fupd_intro_mask. solve_ndisj.
      iApply (fupd_mask_frame_acc _ _ _ ∅ with "[Hκ]"). done. (* solve_ndisj. *)
      iMod ("Hacc" with "Hκ").


      iApply (fupd_plainly_mask_empty).
      iMod ("Hacc" with "Hκ") as "[H' Hclose]".
      (* iPoseProof ("Hacc" with "Hκ") as "?".
      simpl. *)
      iApply (fupd_plainly_mask_empty).
      simpl.
      iMod ("Hacc" with "Hκ") as "[H' Hclose]".
      iModIntro.
      iApply plainly_intro.
      iFrame "Hclose".
      iFrame.
      iApply (fupd_mask_frame (*(↑lftN)*)_ _ (↑lftN) ∅). solve_ndisj.
      iMod ("Hacc" with "Hκ") as "[$ Hclose]".
      iIntros "!>".
      iApply fupd_mask_mono'.
      iMod ("Hacc" with "Hκ") as "[$ Hclose]".
      simpl.
      iApply (fupd_elim _ (↑lftN) _ _ (|={∅,↑lftN}=> emp)%I).
      iIntros. *)
      (* iMod ("Hacc" with "Hκ") as "> [$ Hclose]". *)
      (* iApply fupd_plain_mask_empty.
      iApply fu
      iApply fupd_frame_r.
      iSplitL "H".
      iApply fupd_mono.
      rewrite -Hx.
      iDestruct "H" as "#".
      iAssert (|={↑lftN}=> (q).[κ'] ∗ ((q).[κ'] ={∅,↑lftN}=∗ (q).[κ]) -∗
              |={↑lftN}=> (q).[κ'] ∗ ((q).[κ'] ={∅,↑lftN}=∗ (q).[κ])).
      iRewrite "H".
      iApply (fupd_elim _ (*(↑lftN)*)∅); last first.
      iExact "Hvalid".
      iMod ("Hacc" with "Hκ") as "[Hκ Hclose]".
      iApply (fupd_elim _ (*(↑lftN)*)∅); last first.
      iMod ("Hclose" with "Hκ") as "Hκ".
      iApply fupd_mask_weaken; last by iExact "Hκ". apply _. solve_ndisj.
      done. first done.
      iExact "Hκ".
      iApply fupd_frame.
      iApply fupd_trans_frame.
      iMod ("Hacc" with "Hκ") as "[Hκ Hclose]".
      iMod ("Hclose" with "Hκ") as "Hκ".
      iIntros "!>".
      iExact "Hκ".
      iFrame "Hκ".
      simpl.
      iApply fupd_mono.
      iIntros "!> Hκ". *)
      by iApply "Hclose".


  (* iDestruct ("Hvalid" with "Hκ") as "[[% [%|#>%]]|%]"; rename H3 into Hκ; first rename H4 into Hκ'; try done.
  - setoid_rewrite leibniz_equiv_iff in Hκ.
    setoid_rewrite leibniz_equiv_iff in Hκ'.
    subst κ κ'.
    iExists 1%Qp.
    iSplitR; first by iApply lft_tok_static.
    iIntros "!> _"; by iApply lft_tok_static.
  - case_bool_decide; rename H3 into Hκ'; first subst κ'.
    (* destruct (decide (κ' = static)) as [->|Hκeq']. *)
    { iFrame "Hκ".
      iExists 1%Qp.
      iSplitR; first by iApply lft_tok_static.
      by iIntros "!> _". }
    destruct (decide (κ = static)) as [->|Hκeq].
    + iClear "Hκ".
      iPoseProof (lft_tok_static (1 + q)%Qp) as "Hκ".
      (* iMod ("Hacc" with "Hκ") as "> [Hκ' Hclose]". *)
      iExists q.
      (* iApply fupd_mono; last by (iApply (fupd_intro_mask (↑lftN) ∅ (q).[κ']%I); first solve_ndisj).
      iApply  *)
      (* rewrite -(fupd_intro_mask).
      iApply fupd_intro.*)
      iMod ("Hacc" with "Hκ") as "> [Hκ' Hclose]".
      iDestruct (lft_tok_valid with "Hκ'") as "%".
      rename H3 into Hq'.
      setoid_rewrite leibniz_equiv_iff in Hq'.
      destruct Hq' as [->|Hq']; first done.
      setoid_rewrite frac_valid' in Hq'.
      by apply Qp_not_plus_q_ge_1 in Hq'.
      (* iExists 1%Qp.
      iSplitR; first by iApply lft_tok_static.
      iIntros "!> _"; by iApply lft_tok_static. *)
    + destruct (bool_decide (κ = static)) eqn:Hq.
      { by apply (bool_decide_false (κ = static)) in Hκeq; congruence. }
      clear Hq.
      iExists q.
      (* assert ((((q).[κ'] ={∅,↑lftN}=∗ (q).[κ]) → ((q).[κ'] ={↑lftN}=∗ (q).[κ])))%I as Hx.
      { iIntros "H".
        iIntros "Hκ".
        iMod (fupd_intro_mask' _ ∅) as "?". solve_ndisj.
        iMod ("H" with "Hκ").
        iFrame.
        done. }
      iAssert (□ (((q).[κ'] ={∅,↑lftN}=∗ (q).[κ]) → ((q).[κ'] ={↑lftN}=∗ (q).[κ])))%I as "#H".
      { iAlways.
        iIntros "H".
        iIntros "Hκ".
        iMod (fupd_intro_mask' _ ∅) as "?". solve_ndisj.
        iMod ("H" with "Hκ").
        iFrame.
        done. }
      iAssert ((|={↑lftN}=> (q).[κ'] ∗ ((q).[κ'] ={∅,↑lftN}=∗ (q).[κ])) -∗
               (|={↑lftN}=> (q).[κ'] ∗ ((q).[κ'] ={↑lftN}=∗ (q).[κ])))%I as "Hx".
      { iIntros "Hx".
        iMod "Hx" as "[Hκ' Hclose]".
        iIntros "!>".
        iFrame.
        by iApply "H". }
      iApply "Hx".
      iRevert "Hκ".
      iSpecialize ("Hacc" $! q).
      simpl.
      iIntros "Hκ".
      iMod ("Hacc" with "Hκ") as "$".
      iApply (fupd_mask_frame_acc _ _ ∅ (*(↑lftN)*)∅). done.
      iApply fupd_mask_same. set_solver.
      iApply fupd_
      iApply fupd_intro.
      iApply fupd_intro_mask. solve_ndisj.
      iApply (fupd_mask_frame_acc _ _ _ ∅ with "[Hκ]"). done. (* solve_ndisj. *)
      iMod ("Hacc" with "Hκ").


      iApply (fupd_plainly_mask_empty).
      iMod ("Hacc" with "Hκ") as "[H' Hclose]".
      (* iPoseProof ("Hacc" with "Hκ") as "?".
      simpl. *)
      iApply (fupd_plainly_mask_empty).
      simpl.
      iMod ("Hacc" with "Hκ") as "[H' Hclose]".
      iModIntro.
      iApply plainly_intro.
      iFrame "Hclose".
      iFrame.
      iApply (fupd_mask_frame (*(↑lftN)*)_ _ (↑lftN) ∅). solve_ndisj.
      iMod ("Hacc" with "Hκ") as "[$ Hclose]".
      iIntros "!>".
      iApply fupd_mask_mono'.
      iMod ("Hacc" with "Hκ") as "[$ Hclose]".
      simpl.
      iApply (fupd_elim _ (↑lftN) _ _ (|={∅,↑lftN}=> emp)%I).
      iIntros. *)
      iMod ("Hacc" with "Hκ") as "> [$ Hclose]".
      (* iApply fupd_plain_mask_empty.
      iApply fu
      iApply fupd_frame_r.
      iSplitL "H".
      iApply fupd_mono.
      rewrite -Hx.
      iDestruct "H" as "#".
      iAssert (|={↑lftN}=> (q).[κ'] ∗ ((q).[κ'] ={∅,↑lftN}=∗ (q).[κ]) -∗
              |={↑lftN}=> (q).[κ'] ∗ ((q).[κ'] ={∅,↑lftN}=∗ (q).[κ])).
      iRewrite "H".
      iApply (fupd_elim _ (*(↑lftN)*)∅); last first.
      iExact "Hvalid".
      iMod ("Hacc" with "Hκ") as "[Hκ Hclose]".
      iApply (fupd_elim _ (*(↑lftN)*)∅); last first.
      iMod ("Hclose" with "Hκ") as "Hκ".
      iApply fupd_mask_weaken; last by iExact "Hκ". apply _. solve_ndisj.
      done. first done.
      iExact "Hκ".
      iApply fupd_frame.
      iApply fupd_trans_frame.
      iMod ("Hacc" with "Hκ") as "[Hκ Hclose]".
      iMod ("Hclose" with "Hκ") as "Hκ".
      iIntros "!>".
      iExact "Hκ".
      iFrame "Hκ".
      simpl.
      iApply fupd_mono.
      iIntros "!> Hκ". *)
      by iApply "Hclose". *)
Qed.
(* 
  iDestruct (lft_tok_valid with "Hκ") as "%".
  rename H3 into Hq.
  setoid_rewrite leibniz_equiv_iff in Hq.
  destruct Hq as [->|Hq].
  - iPoseProof (lft_tok_static 1%Qp) as "Hκ'".
    iCombine "Hκ' Hκ" as "Hκ".
    iMod ("Hacc" with "Hκ") as "[Hκ Hclose]".
    iDestruct (lft_tok_valid with "Hκ") as "%".
    rename H3 into Hq'.
    setoid_rewrite leibniz_equiv_iff in Hq'.
    destruct Hq' as [->|Hq']; last first.
    { setoid_rewrite frac_valid' in Hq'.
      by apply Qp_not_plus_q_ge_1 in Hq'. }
    iExists (1%Qp).
    iSplitR; first by iApply lft_tok_static.
    iIntros "!> _"; by iApply lft_tok_static.
  - 
    iFrame (lft_tok_static 1%Qp).
    i
    [static].

  - iSpecialize ("Hacc" $! q Hq with "Hκ").
    iExists (q / 2)%Qp.
    iMod "Hacc" as "[$ Hclose]".
    iIntros "!> H".
    by iMod ("Hclose" with "H") as "$".
  - apply Qcanon.Qcnot_le_lt, Qp_lt_sum in Hq.
    destruct Hq as [q' Hq']; subst q.
    destruct (Qp_lower_bound q' 1%Qp) as (qq & q0 & q'0 & -> & Hq'0).
    assert (Hle: ∃ z : Qp, 1%Qp = (qq + z)%Qp) by eauto.
    apply Qp_lt_sum in Hle.
    apply Qcanon.Qclt_le_weak in Hle.
    iDestruct "Hκ" as "(Hκ1 & Hκ2 & $)".
    iSpecialize ("Hacc" $! qq Hle with "Hκ2").
    iExists (qq / 2)%Qp.
    iMod "Hacc" as "[$ Hclose]".
    iIntros "!> H".
    iMod ("Hclose" with "H") as "$".
    by iFrame.

  iIntros ([κ'' Hκ]). simplify_eq/=.
  iIntros "!>".
  iSplitL.
  - iIntros (q Hq).
    rewrite -lft_tok_sep.
    by iIntros "[$ $] !> $".
  - rewrite -lft_dead_or.
    by iIntros "$".
Qed. *)
(*        i

  
  "[Hacc Hdead]".
  iApply lft_incl_intro.
  iIntros "!>".
  iSplitL; last done.
  iIntros (q) "Hκ".
  destruct (decide (q ≤ 1%Qp)%Qc) as [Hq|Hq].
  - iSpecialize ("Hacc" $! q Hq with "Hκ").
    iExists (q / 2)%Qp.
    iMod "Hacc" as "[$ Hclose]".
    iIntros "!> H".
    by iMod ("Hclose" with "H") as "$".
  - apply Qcanon.Qcnot_le_lt, Qp_lt_sum in Hq.
    destruct Hq as [q' Hq']; subst q.
    destruct (Qp_lower_bound q' 1%Qp) as (qq & q0 & q'0 & -> & Hq'0).
    assert (Hle: ∃ z : Qp, 1%Qp = (qq + z)%Qp) by eauto.
    apply Qp_lt_sum in Hle.
    apply Qcanon.Qclt_le_weak in Hle.
    iDestruct "Hκ" as "(Hκ1 & Hκ2 & $)".
    iSpecialize ("Hacc" $! qq Hle with "Hκ2").
    iExists (qq / 2)%Qp.
    iMod "Hacc" as "[$ Hclose]".
    iIntros "!> H".
    iMod ("Hclose" with "H") as "$".
    by iFrame.
  Qed.*)

  Definition elctx_elt_interp' (x : elctx_elt) : iProp Σ :=
    lft_incl_strong x.1 x.2.

  Lemma lft_intersect_incl_strong_l  κ κ' : (lft_incl_strong (κ ⊓ κ') κ)%I.
  Proof. iApply lft_incl_syntactic_strong. by apply lft_intersect_incl_syntactic_l. Qed.

  Lemma lft_intersect_incl_strong_r  κ κ' : (lft_incl_strong (κ' ⊓ κ) κ)%I.
  Proof. iApply lft_incl_syntactic_strong. by apply lft_intersect_incl_syntactic_r. Qed.

  Lemma lft_incl_strong_refl κ : (lft_incl_strong κ κ)%I.
  Proof. iApply lft_incl_syntactic_strong. by apply lft_incl_syntactic_refl. Qed.

Lemma lft_incl_syntactic_trans κ κ' κ'' : (κ ⊑₀ κ')%I → (κ' ⊑₀ κ'')%I → (κ ⊑₀ κ'')%I.
Proof.
  intros [κ'0 Ha] [κ''0 Hb].
  rewrite -Ha -Hb.
  rewrite assoc.
  by apply lft_intersect_incl_syntactic_r.
  (* rewrite /lft_incl_syntactic.
  intros H0 H1.
  setoid_rewrite <- H0.
  by rewrite -assoc; congruence. *)
Qed.

(*
  All external lifetime contexts share a fraction.
  Context insists: 
*)
(* Instance foo : EqDecision coPset := _. *)

(* Definition lft_incl_stronger (κ κ' : lft) : iProp Σ :=
  ((*if bool_decide (κ = static(* ∨ κ' = static*)) then*)
    (∀ (E : coPset) (_ : ↑(lftN(*.@static*)) ⊆ E),
        (□ (|={E, E ∖ (↑lftN .@ (*static*)(*κ*)static)}=> ∃ q, (1/2 + q)%Qp.[κ'] ∗ ((1/2)%Qp.[κ'] ={E ∖ (↑lftN .@ (*static*)(*κ*)static), E}=∗ q.[κ']))))%I
  (*else*)∨
    ((∃ κs : (list lft), ⌜(*κ ∈ κs ∧ *)κ' ∈ κs ∧ ¬(static ∈ κs)⌝ ∗ ∀ (E : coPset) q q' (*(b : Datatypes.bool) *)(_ : Forall (λ κ'', ↑lftN .@ κ'' ⊆ E) (κ::κs)) (*if b then κ else κ')*)(*κ*),
       (([∗ list] κ'' ∈ κs, □ ((q + q')%Qp.[κ] ={E(* ∪ (↑lftN .@ κ')*), E(* ∪ (↑lftN .@ κ')*) ∖ ((*↑lftN .@ (*(if b then κ else κ')*)κ*)↑lftN .@ κ'')}=∗
           (q + q').[κ'] ∗ ((q').[κ'] ={E(* ∪ (↑lftN .@ κ')*) ∖ (↑lftN .@ (*(if b then κ else κ')*)κ''), E(* ∪ (↑lftN .@ κ')*)}=∗
            q'.[κ] ∗ ((q).[κ''] ={E}=∗ q.[κ])))))) ∧
     (□ ([†κ'] ={↑lftN}=∗ [†κ]))))%I. *)


(*
  Lemma type_equivalize_lft E L C T κ1 κ2 e :
    typed_body ((κ1 ⊑ₑ κ2) :: (κ2 ⊑ₑ κ1) :: E) L C T e →
    typed_body E ((κ1 ⊑ₗ [κ2]) :: L) C T e.
  Proof.
*)
(*     lft_ctx -∗ llctx_elt_interp (κ1 ⊑ₗ [κ2]%list) qL ={⊤}=∗
      elctx_elt_interp (κ1.1 ⊑ₑ κ2) ∗ (*elctx_elt_interp (κ2 ⊑ₑ κ1.1)*)κ2 ⊑ κ1.1. *)

Lemma type_equivalize_lft_test (n : nat) E L C (T1 : lft → vec tctx_elt n) T2 e κ2 (*qκs κs*):
   (*(Closed [] e) →*)
   (*Proper (lft_incl' E L ==> tctx_incl E L) (*(tctx_incl E L)*)T1 →*)
   (∀ (κ κ' : lft) tid, (*lft_incl' E L κ κ'*)lft_incl κ κ' -∗ tctx_interp tid (T1 κ') -∗ tctx_interp tid (T1 κ))(*tctx_incl E L (T1 κ) (T1 κ')*)%I →
   typed_body E L C (T1 (κ2(* ⊓ κs*)) ++ T2) e -∗
   (∀ κ1, typed_body E (((lft_intersect_list [κ2] ⊓ κ1, (1%Qp(*qκs*), static(*κs*))) ⊑ₗ [κ2]) :: L) C (T1 (lft_intersect_list [κ2] ⊓ κ1) ++ T2) ((*Endlft;; *)e)).
Proof.
  iIntros ((*Hc*) HP) "Hbody".
  iIntros (κ).
  iIntros (tid) "#LFT #HE Htl [Hκ HL] HC HT".
  rewrite {1}/llctx_elt_interp /=.
  rewrite right_id Qp_mult_1_l.
  iDestruct "Hκ" as (κ1) "(% & Hκ & Hκs & #Hkill)".
  rewrite -assoc right_id in H3.
  eapply (inj (lft_intersect κ2)) in H3 as ->.
  (* pose (block := λ (κ1 : lft) (T : lft → tctx) (κ2 : lft),
                 (λ t, match t with
                       | TCtx_hasty p ty => p ◁{κ1} ty
                       | TCtx_blocked p κ' ty => p ◁{κ'} ty
                       end) <$> (T κ2)). *)
  rewrite tctx_interp_app.
  iDestruct "HT" as "[HT1 HT2]".
  iMod (lft_eternalize with "Hκ") as "#Hκ".
  iPoseProof (HP $! κ2 (κ2 ⊓ κ1) tid with "[Hκ] HT1") as "HT1".
  { iApply lft_incl_glb; first by iApply lft_incl_refl.
    iApply lft_incl_trans; last done.
    by iApply lft_incl_static. }
  (* pose (block := (λ tid (κ1 : lft) (T : lft → vec tctx_elt n) (κ2 : lft),
                  ([∗ list] t ∈ T κ2,
                   match t with
                   | TCtx_hasty p ty => tctx_elt_interp tid (p ◁{κ1} ty)
                   | TCtx_blocked p κ' ty => [†κ1] ={⊤}=∗ tctx_elt_interp tid (p ◁{κ'} ty)
                   end))%I).
  iAssert ((block tid (κ2 ⊓ κ1) T1 κ2))%I with "[HT1]" as "HT1".
  { rewrite /block.
    clear block.
    remember (T1 (κ2 ⊓ κ1)) as t1.
    remember (T1 κ2) as t2.
    iInduction n as [|n] "IH" forall (t1 t2 Heqt1 Heqt2) "HT1".
    - rewrite /vec_to_list /=.
      by refine (match t1,t2 with Vector.nil,Vector.nil => _ end).
      (* by refine (match (*t1,t2*)T1 (κ2 ⊓ κ1), T1 κ2 with Vector.nil,Vector.nil => _ end). *)
    - simpl in *.
      inv_vec t1=>t1 lt1.
      inv_vec t2=>t2 lt2.
      intros Heqt2 Heqt1.
      simpl_subst.
      rewrite tctx_interp_cons.
      iDestruct "HT1" as "[HT1 HT]".
      iDestruct ("IH" $! (λ κ, if (bool_decide (κ = κ2)) then lt2 else lt1) lt1 lt2
                     with "[%] [%] HT") as "$".
      { case_bool_decide as Hq; last done.
        rewrite Hq in Heqt1.
        rewrite -Heqt1 in Heqt2.
        by apply vcons_inj_2 in Heqt2. }
      { by case_bool_decide. }
      (*rewrite tctx_interp_singleton.*)
      destruct t1 as [p ty|p κ' ty].
      + rewrite /=. admit.
      + admit. }
  iAssert ([†(κ2 ⊓ κ1)] → (block tid (κ2 ⊓ κ1) T1 κ2) ={⊤}=∗ tctx_interp tid (T1 κ2))%I
           with "[]" as "Hunblock".
  {
    rewrite /block -fupd_big_sepL.
    iIntros "#Hdead Hblock".
    iPoseProof (big_sepL_forall (λ _ _, [†_]) (T1 κ2) with "[$Hdead//]")%I as "H".
    iCombine "Hblock" "H" as "Hblock".
    rewrite -big_sepL_sepL.
    (* rewrite big_sepL_forall.
    iRevert "Hdead".
    iApply big_sepL_impl.
    iApply big_sepL_mono'; last done.
    iIntros "#Hdead Hblock".
    (* remember (T1 κ2) as T1'. *)
    iRevert "Hdead".
    iApply (big_sepL_impl with "Hblock").
    iPose(big_sepL_id_mono' with "[Hblock]").
    iPoseProof (big_sepL_mono' with "[] Hblock") as "?".
    iApply (big_sepL_id_mono' with "[Hblock]").
    admit.
    done.*)
    iApply (big_sepL_mono with "Hblock").
    rewrite /=.
    iIntros (k t1 Hk%elem_of_list_lookup_2) "[Ht1' #Hdead]".
    clear k.
    (* iApply (big_sepL_mono with "Hblock").
    iIntros (
    last done.
    iIntros.
    iApply big_sepL_mono.
    iInduction T1' as [|t1 T1'] "IH" forall (κ2 T1 HeqT1') "Hdead Hblock"; first done.
    rewrite fmap_cons !tctx_interp_cons.
    iDestruct "Hblock" as "[H Hblock]".
    iMod ("IH" $! _ (λ _, T1') with "[//] Hdead Hblock") as "$". *)
    rewrite -tctx_interp_singleton.
    destruct t1 as [p ty|p κ' ty]; rewrite -tctx_interp_singleton.
    - by iApply unblock_tctx_cons_unblock.
    - by iApply "Ht1'". }
  iSpecialize ("Hkill" with "Hκ"). wp_bind Endlft.
  iApply (wp_mask_mono _ (↑lftN)); first done.
  iApply (wp_step_fupd with "Hkill"). done. set_solver. wp_seq.
  iIntros "#Hdead !>". wp_seq.
  rewrite -lft_dead_or.
  iMod ("Hunblock" with "[$Hdead] HT1") as "HT1".*)
  iApply ("Hbody" with "LFT HE Htl HL HC [HT1 HT2]").
  rewrite tctx_interp_app.
  iFrame.
  (* iDestruct "HT" as "[HT $]".
  pose (block := λ κ1 (T : lft → tctx) (κ2 : lft),
                 (λ t, match t with
                       | TCtx_hasty p ty => p ◁{κ1} ty
                       | TCtx_blocked p κ' ty => p ◁{κ'} ty
                       end) <$> (T κ2)).
  iAssert (tctx_interp tid (block (κ2 ⊓ κ1) T1 κ2) ={⊤}=∗ tctx_interp tid (T1 κ2))%I as "?".
  admit.
  assert (UnblockTctx (κ2) (block (κ2 ⊓ κ1) T1 κ2) (T1 κ2))%I.
  { rewrite /UnblockTctx.
    iStartProof.
    iIntros (tid') "#Hdead Hblock".
    rewrite /block.
    remember (T1 κ2) as T1'.
    iInduction T1' as [|[p ty|p κ' ty] T1'] "IH" forall (κ2 T1 HeqT1') "Hdead Hblock"; first done.
    - rewrite fmap_cons !tctx_interp_cons.
      iDestruct "Hblock" as "[H Hblock]".
      iMod ("IH" $! _ (λ _, T1') with "[//] Hdead Hblock") as "$".
    - 
    simpl.
    iIntros.
  set (lst := T1 (κ2 ⊓ κ1)).
  rewrite /elctx_interp /=.

    by iFrame.

  by iApply "Hbody". *)
Qed.

(* Definition Contravariant `{typeG Σ} (E : elctx) (L : llctx) (κ1 κ2 : lft) (ty1 ty2 : type) : Prop :=
  (κ1 ⊑ κ2 -∗ subtype ty1 ty2).
  ∀ qL, llctx_interp L qL -∗ □ (elctx_interp E -∗ type_incl ty1 ty2).
Instance: Params (@subtype) 4 := {}. *)

(* Variance:

Record TyWf (Σ : gFunctors) (H : typeG Σ) (ty : type) : Type := Build_TyWf
  { ty_wf_n : nat; ty_lfts : vec lft n;  ty_wf_E : elctx }

   ∀ (A : Type) (n : nat) (ty : A → fn_params) (`{TyWf n (ty α)}) (k : fin n) (κ1 : lft),
     
   ∀ (ty : lft → type) (κ1 : lft),
     (1).[κ1] -∗ ty κ1 ={⊤,∅}▷=∗ (1).[κ1] ∗ ty κ1 ∗
     □ (∀ κ2, κ1 ⊑₀ κ2 -∗ κ2 ⊑ κ1 -∗ ty κ1 ={⊤}=∗ ty κ2)


∀ (ty : lft → type),
     (1).[κ1] -∗ (*ty.fp_tys !!! k = κ1*) ={⊤,∅}▷=∗ (1).[κ1] ∗ ty κ1 ∗

  TyWf (ty α)

  ∀ κ1 tid x, (1).[κ] -∗ ty κ1 tid x ={⊤,∅}▷=∗ (1).[κ1] ∗ ∀ κ2, ¬¬(κ1 = κ2).

□ (κ1 ⊑₀ κ2 -∗ κ2 ⊑ κ1 -∗ ty_own (ty κ1) tid x ={⊤}=∗ ty_own ty κ2 tid x).

Definition ty_outlives_E `{typeG Σ} ty `{!TyWf ty} (κ : lft) : elctx :=
  (λ α, κ ⊑ₑ α) <$> ty.(ty_lfts).

Definition ty_outlives_E `{typeG Σ} ty `{!TyWf ty} (κ : lft) : elctx :=
  (λ α, κ ⊑ₑ α) <$> ty.(ty_lfts).

Lemma ty_outlives_E_elctx_sat `{typeG Σ} E L ty `{!TyWf ty} α β :
  ty.(ty_outlives_E) β ⊆+ E →
  lctx_lft_incl E L α β →
  elctx_sat E L (ty.(ty_outlives_E) α).
Proof.
  unfold ty_outlives_E. induction ty.(ty_lfts) as [|κ l IH]=>/= Hsub Hαβ.
  - solve_typing.
  - apply elctx_sat_lft_incl.
    + etrans; first done. eapply lctx_lft_incl_external, elem_of_submseteq, Hsub.
      set_solver.
    + apply IH, Hαβ. etrans; last done. by apply submseteq_cons.
Qed.


   TyWf 

   ∀ (A : Type) (n : nat) (ty : A → fn_params) (`{TyWf n (ty α)}) (k : fin n) (κ1 : lft),
     
     (1).[κ1] -∗ (*ty.fp_tys !!! k = κ1*) ={⊤,∅}▷=∗ (1).[κ1] ∗ ty κ1 ∗
     (∀ κ2, κ1 ⊑₀ κ2 -∗ κ2 ⊑ κ1 -∗ ty κ1 ={⊤}=∗ ty κ2)

   λ lft → lft → lft_incl κ2 κ1 -∗ type.
   If κ1 ∈ ty.[ty_lfts], and I send (1).[κ] and κ1 ⊑₀ κ2 :: 

 the token (1).[κ], you can send me a proof that
   you respect the lifetime inclusio
   κ1 ⊑ κ2 -∗ κ2 ⊑ κ1 -∗ ty1 
*)

Require Import QArith.Qpower.

Lemma boo κ κ' q' q:
  □ (∀ q, (q).[κ'] -∗ (q * (1 + q')).[κ]) -∗
  □ (∀ q, (q).[κ] -∗ (q).[κ'] ∗ (q.[κ'] -∗ q.[κ])) -∗
  (q).[κ] -∗
  κ ≡ static(* ∨ q ≡ 1%Qp*).
Proof.
  iIntros "#H1 #H2 Hκ".
  iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; first done; rename H3 into Hq.
  (* pose proof (pow_N_th 1%Qc Qcanon.Qcmult _) as Hpow.
  pose proof (PEpow_1_r (*Qcanon.Qc*)(Qcanon.Q2Qc {| QArith_base.Qnum := 0; QArith_base.Qden := 1 |}) Qcanon.Qcplus Qcanon.Qcminus Qcanon.Qcopp _ (Z.of_nat) (*(*(pow_N )*)(λ n, QArith_base.Qpower r (Z.of_N n)) Hpow). Qcanon.Qc*)Hpow).
  simpl in H3. *)
  (* (Qcanon.Q2Qc {| QArith_base.Qnum := 0; QArith_base.Qden := 1 |}) 1%Qc).
    field_theory (Qcanon.Q2Qc {| QArith_base.Qnum := 0; QArith_base.Qden := 1 |}) 1%Qc
    Qcanon.Qcplus Qcanon.Qcmult Qcanon.Qcminus Qcanon.Qcopp Qcanon.Qcdiv Qcanon.Qcinv eq

  id_phi_N). (pow_N_th)). *)
  assert (∀ (q : Qp) (n : nat), (Qcanon.Qclt 0 (Qcanon.Qcpower q n))%Qc) as Hltpow.
  { clear.
    intros q n.
    induction n as [|n IHn]; first done.
    simpl.
    intros.
    pose proof (Qcmult_lt_mono_pos_l (*(Qcanon.Q2Qc {| QArith_base.Qnum := 0; QArith_base.Qden := 1 |})*)0 (Qcanon.Qcpower q n) q (Qp_prf _)) as Hprf.
    rewrite Z2Qc_inj_0 Qcanon.Qcmult_0_r in Hprf.
    rewrite Z2Qc_inj_0.
    by apply Hprf. }
  iAssert (∀ n, (q * (mk_Qp _ (Hltpow (1%Qp + q')%Qp n))).[κ])%I with "[Hκ]" as "Hκ".
  { iIntros (n).
    iInduction (n) as [|n] "IH" (*forall (q Hq Hcontra) "Hκ"*).
    - simpl in *.
      assert ( {| Qp_car := 1; Qp_prf := Hltpow (1 + q')%Qp 0%nat |} = 1%Qp) as ->.
      { by apply Qp_eq. }
      by rewrite Qp_mult_1_r.
    - iDestruct ("IH" with "Hκ") as "Hκ".
      iDestruct ("H2" with "Hκ") as "[Hκ' _]".
      iDestruct ("H1" with "Hκ'") as "Hκ".
      rewrite -Qp_mult_assoc.
      rewrite (Qp_mult_comm _ (1 + q')%Qp).
      by assert (((1 + q') * (mk_Qp _ (Hltpow (1 + q')%Qp n)))%Qp =
                 (mk_Qp _ (Hltpow (1 + q')%Qp (S n)))%Qp) as ->;
        first apply Qp_eq. }
  setoid_rewrite frac_valid' in Hq.
  assert (∃ n : nat, Qcanon.Qclt (1%Qp) (q * (mk_Qp _ (Hltpow (1%Qp + q')%Qp n)))%Qp)%Qc as [n Hcontra].
  { apply Qcanon.Qcle_lt_or_eq in Hq.
    destruct Hq as [Hq|Hq%Qp_eq]; subst; last first.
    { exists 1%nat.
      rewrite Qp_mult_1_l.
      setoid_rewrite Qcanon.Qcmult_1_r.
      apply Qp_lt_sum.
      by exists q'. }
    apply Qp_lt_sum in Hq.
    destruct Hq as [q'' Hq%Qp_eq]. setoid_rewrite Hq at 1.
    simpl in Hq.
    pose proof (Qpower_decomp).
    admit. }
  clear Hq.
  iSpecialize ("Hκ" $! n).
  iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; first done; rename H3 into Hq.
  setoid_rewrite frac_valid' in Hq.
  by apply Qcanon.Qcle_not_lt in Hcontra.

  (* iApply frac_valid' in "Hκ".
    iInduction (n) as [|n] "IH" (*forall (q Hq Hcontra) "Hκ"*).
    - simpl in *.
      rewrite Qcanon.Qcmult_1_r in Hcontra.
      by apply Qcanon.Qcle_not_lt in Hcontra.
    - simpl in *.
      field_simplify in Hcontra.
      field_simplify in Hq.

    done.
    contradiction Hq.
    field_simplify.
    simpl in *.
    done.
  iAssert ((Qcanon.Qcpower (1 + q')).[n]).

    pose proof (Qpower_positive_comp).
Qpower_positive_comp
    rewrite -Qcanon.Qc_decomp.
    rewrite -(Qcanon.Qcmult_inv_l (Qcanon.Qcplus q q'')) in Hq.
    field_simplify in Hq.
    
    simplify_eq.
    apply Qp_eq in Hq.
    field_simplify in Hq.
    admit.
    by exists 0%nat.
    done.
    simpl.
    iExists n.
    simplify_eq.
    destruct (Qcanon.Qcle_lt_or_eq q 1%Qp) as [Hq'|Hq'%Qp_eq]; first done; last subst q; clear Hq.
    admit.
    admit.

    apply Qp_in Hq.
    assert (1 < Qcanon.Qcplus(1 q')).
    rewrite /Qcanon.Qcplus /=.
    setoid_rewrite Qp_eq.
    rewrite Qp_Qcle_trans.
    rewrite -Hq.
    
    field_simplify.*)
Abort.

(* κ2 ∧ κ2 ≤ κ2 ∧ κ1          κ2 ∧ κ1 ≤ κ2 ∧ κ2

  Suppose have: k^n ⇒ k^m.

  κ1 => (q1/p1) * κ2
  k2 => (q2/p2) * κ1

  If either is ≥ 1, just use that one.

  Otherwise, both are ≤ 1.  This *suggests* that we should be able to work in reverse as well--
  wlog assuming q1/p1 is lowest, then taking (q).κ2 we should be able to get (p1/q1 * q).κ1, which
  should be > q.

  Idea: not legal to have κ ≤{q} κ' → κ' ≤ {q'} κ → q ≠ 1 - q'.

  Can we gain a contradiction by showing that you *can't* have something with a lower q wherever
  you set q > 1?
      (q).[κ] ∗ (q).[κ] -∗ (q).[κ]
  

  To prove this:

  ∃ q1 n n'.
    (∀ q, (q).[κ] ={↑lftN}=∗ (q * q1).[κ'] ∗ (q).[κ''1] ∗
         ((q * q1).[κ'] ∗ (q).[κ''1] ={↑lftN}=∗ q.[κ])
    (∀ q, (q).[κ'] ={↑lftN}=∗ (q * q2).[κ] ∗ (q).[κ''2])

   

    (∀ q, (q * q1).[κ'] ={↑lftN}=∗ (q).[κ])
(q/(S n')).[κ'] ∗ (q * q1).[κ''] ∗ ((q).[κ'] ∗ (q^m).[κ] => (q).[κ^(S n)]))
    

    ((q).[κ] -∗ ∃ κ'', (q).[κ]^n -∗ (q).[κ'] ∗ (q).[κ''] (q/n).[κ'] ∗ (q1').[κ''] ∗ ((q * q1).[κ'] -∗ (q).[κ])) ∧
    (∀ (q).[κ'], (q * q1).[κ'] -∗ (q1).

  To make sense of this, I propose using a variant of the Nat.iter version.  We don't have an
  equality, but we basically specify that if (κ^m) ≤ (k'^n), you can go both ways if you can prove
  you have any of the first thing.
  (or, in such cases you just have to prove you have half of the thing).
  other always goes from right to left.

  Then one side has a higher 

  external: κ2 ∧ κ2 ≤ κ2 ∧ κ1
  local: κ2 ≤ κ2 ∧ κ1

  q.(κ2 ∧ κ2) => [q.(κ1) ∗ q.(κ2)] ∗ q.(κ2) ∗ (1-q).[κ1]
  q.(κ1) ∗ [q.(κ2) ∗ q.(κ2)] ∗ (Q-q).[κ2] ∗ (1-Q).[κ1] -∗ q.[κ2] ∗ q.[κ2]

  The only change is that we equivalize to ∧ κ2 on both sides.

  This reduces to requiring κ1 and κ2, but the reasoning might be more subtle / not work
  with just 1?

  q.(κ2) => q.(κ2) ∗ [q.(κ1)] ∗ (Q).[κ2] ∗ (1-Q-q).[κ1] -∗ q.[κ1]

  q.(κ1) => q.(κ1) ∗ [q.(κ2)] ∗ (Q-q).[κ2] ∗ (1-Q).[κ1] -∗ q.[κ2]


  Can we prove glb?

  Not for arbitrary κ2, while preserving token quantities.

  However, for most purposes this shouldn't matter at all.

  As for static...

  If something holds whenever κ is included in static it also holds in general, *except*
  that it may rely on the fact that κ can be killed.

  q.(κ1) => q.(κ1) ∗ q.(κ1)

  [q.(κ2)] ∗ (Q-q).[κ2] ∗ (1-Q).[κ1] -∗ q.[κ2]

  ^ Works when κ2 ≠ static.

  When κ2 = static, we do the 1/2 thing.
*)
(*Lemma my_foo:
pointwise_relation lft eq fp1.(fp_E) fp2.(fp_E).
(*∀ (ty : lft → type),
     (1).[κ1] -∗ (*ty.fp_tys !!! k = κ1*) ={⊤,∅}▷=∗ (1).[κ1] ∗ ty κ1 ∗

  TyWf (ty α)

  ∀ κ1 tid x, (1).[κ] -∗ ty κ1 tid x ={⊤,∅}▷=∗ (1).[κ1] ∗ ∀ κ2, ¬¬(κ1 = κ2).

□ (κ1 ⊑₀ κ2 -∗ κ2 ⊑ κ1 -∗ ty_own (ty κ1) tid x ={⊤}=∗ ty_own ty κ2 tid x).
□ (κ1 ⊑₀ κ2 -∗ κ2 ⊑ κ1 -∗ ty_own (ty κ1) tid x ={⊤}=∗ ty_own ty κ2 tid x).
*)
∀ `{TyWf ty} κ1 tid x,
  κ1 ∈ (ty).(ty_lfts) →
  (1).[κ1] -∗ ty_own (&shr{κ1} ty) tid x ={⊤,∅}▷=∗ (1).[κ1] ∗ ty_own (&shr{κ1} ty) tid x ∗ (∀ κ2, (ty_own (&shr{κ1} ty) tid x -∗ ty_own (&shr{κ1} ty) tid x ∗ ((κ1 ≡ κ2 -∗ False) -∗ False)))%I.
Proof.
  iIntros (ty κ1 tid x) "$ $".
  iApply step_fupd_intro; first done.
  iIntros "!>" (κ2) "Hcontra".
  destruct (decide (κ1 = κ2)) as [->|Heq].
  - iSplit; first done.
    iIntros "H"; by iApply "H".
  - 
  done.
  iApply "Hcontra".
  iPureIntro.
  apply leibniz_equiv_iff.
  
  intuition congruence.
  done.
  iApply "Hcontra".
  destruct (decide (κ1 = κ2)).
*)


Lemma type_equivalize_lft_test' `{typeG Σ} (E : elctx) L C T1 T2 T T' κ1 κ2 e qκs:
  (*(κ1 ⊑₀ κ2 → (lft_incl κ2 κ1 → tctx_incl ((κ1 ⊑ₑ κ2) :: E) L T1 T2)) →*)

  (κ1 ⊑₀ κ2 → (∀ (*`{typeG Σ} *)tid, lft_incl κ2 κ1 -∗ tctx_interp tid T1 -∗ tctx_interp tid T2)%I) →
   tctx_extract_ctx ((κ1 ⊑ₑ κ2) :: E) L T1 T T' →
   typed_body ((κ1 ⊑ₑ κ2)::E) L C (T2 ++ T') e -∗
   typed_body E (((κ1, (qκs, static)) ⊑ₗ [κ2]) :: L) C T e.
Proof.
  (* set x : lft -> elctx := (∀ '(α), (∅ : elctx))%EL.
  set y := (fn(∀ '(α), ∅; bool) → (ghostcell' α bool))%T.
  Set Printing All.
  fn(∀ '(α, β), ∅; &uniq{α} hashmap, &shr{β} K).*)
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
  (* eapply (inj (lft_intersect κ2)) in H4 as <-. *)
  (* pose (block := λ (κ1 : lft) (T : lft → tctx) (κ2 : lft),
                 (λ t, match t with
                       | TCtx_hasty p ty => p ◁{κ1} ty
                       | TCtx_blocked p κ' ty => p ◁{κ'} ty
                       end) <$> (T κ2)). *)
  iMod (He with "LFT HE HL HT") as "[HL HT]".
  rewrite tctx_interp_app.
  iDestruct "HT" as "[HT1 HT2]".
  iMod (lft_eternalize with "Hκ") as "#Hκ".
  iPoseProof (HP (lft_intersect_incl_syntactic_l _ _) with "[Hκ] HT1") as "HT1".
  { iApply lft_incl_glb; first by iApply lft_incl_refl.
    iApply lft_incl_trans; last done.
    by iApply lft_incl_static. }
  iApply ("Hbody" with "LFT HE Htl HL HC [HT1 HT2]").
  (* rewrite tctx_interp_app. *)
  iFrame.
Qed.

(* Lemma own_tctx_incl `{typeG Σ} κ1 κ2 ty1 ty2 :
  (lft_incl κ2 κ1 -∗ type_incl ty1 ty2) →
  lft_incl κ2 κ1 -∗ type_incl (&shr{κ1} ty1) (&shr{κ2} ty2).
Proof.
  clear.
  iIntros (Ht) "#Hincl".
  iApply shr_type_incl; first done.
  by iApply Ht.
Qed. *)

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
    (*(∀ E L, lft_incl κ2 κ1 → tctx_incl E L [p ◁ ty1] [p ◁ ty2]) : Prop.*)
    (∀ tid, lft_incl κ2 κ1 -∗ tctx_interp tid [p ◁ ty1] -∗ tctx_interp tid [p ◁ ty2])%I : Prop.
Proof.
  clear.
  iIntros (Ht(* E L*) tid) "#Hincl". (*(tid qL)*) (*"#LFT #HE HL Hty1"*)
  iIntros "Hty1".
  rewrite !tctx_interp_singleton.
  rewrite /tctx_elt_interp /=.
  iDestruct "Hty1" as (v) "[? Hty1]".
  (* iFrame "HL". *)
  iExists v; iFrame.
  iPoseProof (Ht (*$! *) with "Hincl") as "(_ & #Ht & _)".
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

(* Section non_lexical.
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
          iIntros (β)
            (* iIntros (β_); set (β := (lft_intersect_list [ϝ ⊓ lft_intersect_list ϝl] ⊓ β_))*). clear map0 key0.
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
            (*iIntros (γ_); set (γ := (lft_intersect_list [ϝ ⊓ lft_intersect_list ϝl] ⊓ γ_)).*)
          (*iIntros ([γ [? ?]]).*) clear map0 key0.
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

End non_lexical. *)
            
(*Lemma type_equivalize_lft_test' E L C T1 T2 T T' κ1 κ2 e:
   (∀ tid, lft_incl κ2 (κ2 ⊓ κ1) -∗ tctx_interp tid T1 -∗ tctx_interp tid T2)%I →
   tctx_extract_ctx E L T1 T T' →
   typed_body E L C (T2 ++ T') e -∗
   typed_body E (((lft_intersect_list [κ2] ⊓ κ1, (1%Qp, static)) ⊑ₗ [κ2]) :: L) C T e.
Proof.


Lemma type_equivalize_lft_test_type_incl κ κ' tid : 
  
  λ κ, &shr{κ} ty) lft → vec tctx_elt n) T2 e κ2 (*qκs κs*):
   (∀ (κ κ' : lft) tid, (*lft_incl' E L κ κ'*)lft_incl κ κ' -∗ tctx_interp tid (T1 κ') -∗ tctx_interp tid (T1 κ))(*tctx_incl E L (T1 κ) (T1 κ')*)%I →
   (*(Closed [] e) →*)
   (*Proper (lft_incl' E L ==> tctx_incl E L) (*(tctx_incl E L)*)T1 →*)
   (∀ (κ κ' : lft) tid, (*lft_incl' E L κ κ'*)lft_incl κ κ' -∗ tctx_interp tid (T1 κ') -∗ tctx_interp tid (T1 κ))(*tctx_incl E L (T1 κ) (T1 κ')*)%I →
   typed_body E L C (T1 (κ2(* ⊓ κs*)) ++ T2) e -∗
   (∀ κ1, typed_body E (((lft_intersect_list [κ2] ⊓ κ1, (1%Qp(*qκs*), static(*κs*))) ⊑ₗ [κ2]) :: L) C (T1 (lft_intersect_list [κ2] ⊓ κ1) ++ T2) ((*Endlft;; *)e)).

*)
(*Lemma type_equivalize_lft_test (n : nat) E L C (T1 : lft → vec tctx_elt n) T2 e κ2 (*qκs κs*):
*)

(* κ = ((κ2 ∧ static) ∧ κ0) ∧ static ∗
   (q).[κ0] ∗
   (1).[static] ∗
   □ ((1.[κ0] ={↑lftN,∅)▷=* [†κ0]))

   If κ0 = v, this works, but if κ0 = v ∨ static, the last part probably doesn't hold.

   (That is, 1.[static] can't kill either static or v).

Take 2...

κ = ((κ2 ∧ static) ∧ (κ0 ∨ static)) ∧ static ∗
   (q).[κ0] ∗
   (1).[static] ∗
   □ ((1.[κ0] ={↑lftN,∅)▷=* [†κ0]))

   If κ0 = v, this works, I *think.*

   κ = ((κ2 ∧ static) ∧ (κ0 ∨ static)) ∧ static
     = (κ2 ∧ (κ0 ∨ static))
     = (κ2 ∧ κ0) ∨ (κ2 ∧ static)
     = (k2 ∧ κ0) ∨ κ2

     Semantically, κ2 ∨ κ2 ≤ κ2.

     (κ2 ∧ κ0) ∨ κ2 = (κ2 ∨ κ2) ∧ (κ0 ∨ κ2) ≤ (κ2 ∨ κ2)
     (κ2 ∧ κ0) ∨ κ2 = (κ2 ∨ κ2) ∧ (κ0 ∨ κ2) ≤ (κ0 ∨ κ2)

     (κ2 ∧ κ0) ≤ (κ2 ∧ κ0) ∨ κ2
     κ2 ≤ (κ2 ∧ κ0) ∨ κ2

     κ2 ≤(union_incl_r) ≤(trans) (intersect_incl_l)(κ2 ∧ κ0) ∨ (refl)κ2 ≤(mono) κ2 ∨ κ2 ≤(lub) κ2

           
(intersect_incl_l) (κ2 ∧ κ0) ≤ κ2     (refl) κ2 ≤ κ2   (refl) κ2 ≤ κ2   (refl) κ2 ≤ κ2
----------------------------------------------------   -------------------------------
(mono)   (κ2 ∧ κ0) ∨ κ2 ≤ κ2 ∨ κ2                      (lub) κ2 ∨ κ2 ≤ κ2 
--------------------------------------------------------------------------------------
(trans)  (κ2 ∧ κ0) ∨ κ2 ≤ κ2

(absorb) κ2 ∨ (κ2 ∧ κ0) = κ2.

(absorb) κ0 ∨ (κ0 ∧ κ2) = κ0.

(absorb) a ∨ (a ∧ b) = a
(absorb) a ∧ (a ∨ b) = a

(modular) x ≤ b → (x ∨ a) ∧ b ≤ x ∨ (a ∧ b)

          v ≤ κ2 → (v ∨ static) ∧ κ2 ≤ v ∨ (static ∧ κ2)

v ≤ κ2 →
  (v ∨ static) ∧ κ2 = static ∧ κ2 = κ2 ≤ v ∨ (static ∧ κ2) = v ∨ κ2

v ≤ κ2 → κ2 ≤ v ∨ κ2
   &{v} ([?].κ2) gives us v ≤ κ2, so we can get this by killing v and creating a fake borrow.

          κ2 ≤ v → (κ2 ∨ static) ∧ v ≤ κ2 ∨ (static ∧ v)

κ2 ≤ v →
   (κ2 ∨ static) ∧ v = static ∧ v = v ≤ κ2 ∨ (static ∧ v) = κ2 ∨ v

κ2 ≤ v → v ≤ κ2 ∨ v
   &{κ2} ([?].v) gives us κ2 ≤ v, so we can get this by borrowing v.

But the real point is, if we can perform all prior steps of the proof without knowing what v is, we should be okay.

   (∀ κ, typed_body E (((lft_intersect_list κs ⊓ κ, (1%Qp, static)) ⊑ₗ κs) :: L) C T e) -∗
   typed_body E L C T (#☠;; e)

   typed_body E L C (T1 κ ++ T2) e -∗
   (∀ κ1, typed_body E (((lft_intersect_list [κ2] ⊓ κ1, (1%Qp, static)) ⊑ₗ [κ1]) :: L) C (T1 κ1 ++ T2) e)
A join-semilattice is distributive if for all a, b, and x with x ≤ a ∨ b there exist a' ≤ a and b' ≤ b such that x = a' ∨ b' .

  ∀ a b x,  a ∧ b ≤ x → ∃ a' b', a ≤ a' ∧ b ≤ b' ∧ x = a' ∧ b' 

(partial order):
  a ≤ b if a = a ∧ b, or
  a ≤ b if b = a ∨ b,

(absorb + partial order) a = (a ∧ b) ∨ a → a ∧ b ≤ a
(absorb + partial order) a = a ∧ (a ∨ b) → a ≤ a ∨ b

(κ2 ∨ κ0) ∧ κ0

(a ∧ c) ∨ (b ∧ c) = [(a ∧ c) ∨ b] ∧ c.

(κ2 ∨ κ0) ∨ (κ0 ∧ κ2) =
(κ2 ∨ (κ0 ∧ κ2)) ∨ (κ0 ∨ (κ0 ∧ κ2)) =
κ2 ∨ κ0

(a ∧ c) ∨ (b ∧ c) = [(a ∧ c) ∨ b] ∧ c.

(κ2 ∨ κ0) ∨ (κ0 ∧ κ2)

Semimodularity:
  a ∧ b  <:  a → b  <:  a ∨ b
  (where <: means "covers"; a < b and there is no c s.t. a < c < b).

Modular law:
  a ≤ b implies a ∨ (x ∧ b) = (a ∨ x) ∧ b,

Modular law (variant)
  x ≤ b implies x ∨ (a ∧ b) ≥ (x ∨ a) ∧ b.

Modular identity:

  (x ∧ b) ∨ (a ∧ b) = [(x ∧ b) ∨ a] ∧ b.

(κ2 ∧ κ2) ∨ (κ0 ∧ κ2) = [(κ2 ∧ κ2) ∨ κ0] ∧ κ2.


κ2 ∨ κ0

  Parameter idx_bor_nest : ∀ E κ κ' i P,
    ↑lftN ⊆ E → lft_ctx -∗ &{κ ∨ κ',i} P -∗ &{κ'}(idx_bor_own 1 i) ={E}=∗ &{κ} P.

((κ2 ∨ κ0) ∧ (κ2 ∨ κ2)) ∨ ((κ0 ∨ κ0) ∧ (κ0 ∨ κ2))

((κ2 ∨ κ0) ∧ κ2) ∨ (κ0 ∧ (κ0 ∨ κ2))
κ2 ∨ κ0

a(b + c) ≠ (a + b) * (a + c)

ab 

Is mono even needed?
Probably...

(intersect_incl_l) (κ2 ∧ κ0) ≤ κ2     (refl) κ2 ≤ κ2
---------------------------------------------------
(lub)              (κ2 ∧ κ0) ∨ κ2 ≤ κ2

(κ2 ∧ κ0) ∨ κ2 = (κ2 ∧ κ0) ∨ (κ2 ∧ κ2)

   κ1 ∨ κ2 ≤ (κ1' ∨ κ2) 
   -------------------
   κ1 ∨ κ2 ≤ κ1' ∨ κ2'

  Parameter idx_bor_unnest : ∀ E κ κ' i P,
    ↑lftN ⊆ E → lft_ctx -∗ &{κ,i} P -∗ &{κ'}(idx_bor_own 1 i) ={E}=∗ &{κ ⊓ κ'} P.

   (κ ∧ κ') ∨ (κ' ∧ κ')
   (κ ∨ κ') ∧ (κ' ∨ κ')

  Global Declare Instance lft_union_comm : Comm eq lft_union.
  Global Declare Instance lft_union_assoc : Assoc eq lft_union.
  (* Global Declare Instance lft_union_inj_1 κ : Inj eq eq (lft_union κ).
  Global Declare Instance lft_union_inj_2 κ : Inj eq eq (λ κ', lft_union κ' κ). *)
  Global Declare Instance lft_union_left_absorb : LeftAbsorb eq static lft_union.
  Global Declare Instance lft_union_right_absorb : RightAbsorb eq static lft_union. *)

(*  Parameter lft_tok_or : ∀ q κ1 κ2, q.[κ1] ∨ q.[κ2] ⊣⊢ q.[κ1 ∨ κ2].
  Parameter lft_dead_sep : ∀ κ1 κ2, [†κ1] ∗ [†κ2] ⊣⊢ [† κ1 ∨ κ2].

  Parameter idx_bor_nest : ∀ E κ κ' i P,
    ↑lftN ⊆ E → lft_ctx -∗ &{κ ∨ κ',i} P -∗ &{κ'}(idx_bor_own 1 i) ={E}=∗ &{κ} P.

  Parameter lft_union_incl_l : ∀ κ κ', (κ ⊑ κ ∨ κ')%I.
  Parameter lft_union_incl_r : ∀ κ κ', (κ' ⊑ κ ∨ κ')%I.
  Parameter lft_incl_lub : ∀ κ κ' κ'', κ ⊑ κ'' -∗ κ' ⊑ κ'' -∗ κ ∨ κ' ⊑ κ''.
  Parameter lft_union_mono : ∀ κ1 κ1' κ2 κ2',
    κ1 ⊑ κ1' -∗ κ2 ⊑ κ2' -∗ κ1 ∨ κ2 ⊑ κ1' ∨ κ2'.

∧  Anything we borrow at κ must work for both κ = κ2 and κ = κ2 ∧ v.∧
  &{κ,i} P -∗ &{κ'} (idx_bor_own  i) ={E}=∗ &{κ ∧ κ'} P
   (1).[κ0 \ v
*)
Lemma lft_intersect_incl_l κ κ': (κ ⊓ κ' ⊑ κ)%I.
Proof.
  iApply lft_incl_intro. iIntros "!#". iSplitR.
  - iIntros (q). rewrite <-lft_tok_sep. iIntros "[H Hf]". iExists q. iFrame.
    rewrite <-lft_tok_sep. by iIntros "!>{$Hf}$".
  - iIntros "? !>". iApply lft_dead_or. auto.
Qed.

Lemma lft_intersect_acc κ κ' q q' :
  q.[κ] -∗ q'.[κ'] -∗ ∃ q'', q''.[κ ⊓ κ'] ∗ (q''.[κ ⊓ κ'] -∗ q.[κ] ∗ q'.[κ']).
Proof.
  iIntros "Hκ Hκ'".
  destruct (Qp_lower_bound q q') as (qq & q0 & q'0 & -> & ->).
  iExists qq. rewrite -lft_tok_sep.
  iDestruct "Hκ" as "[$$]". iDestruct "Hκ'" as "[$$]". auto.
Qed.

(* Lemma lft_union_acc κ κ' q q' :
  (q(* + q'*)).[κ] ∨ ((*q + *)q').[κ'] -∗
  ∃ q'', (q''.[κ] ∨ q''.[κ']) ∗ ((q''.[κ] ∨ q''.[κ']) -∗ (q(* + q'*)).[κ] ∨ ((*q + *)q').[κ']).
(*                                      (q.[κ] -∗ q.[κ] ∨ q.[κ']) ∗ (q''.[κ] ∨ q''.[κ'] -∗ q.[κ]).*)
Proof.
  (* destruct (Qp_bounded_split q q') as (qq & q0 & -> & ->).
  destruct (Qp_lower_bound q q') as (qq & q0 & q'0 & -> & ->). *)
  iIntros "[Hκ|Hκ']".
  - destruct (Qp_bounded_split q q') as (qq & q0 & Hqq & ->).
    iExists qq.
    iDestruct "Hκ" as "[Hκ1 Hκ]".
    iSplitL "Hκ1". iFrame.
    iIntros.
    iLeft.
    iFrame.
    by iIntros
    iExists (q + q')%Qp.
    iFrame.
    by iIntros "[$|$]".
    (* destruct (Qp_lower_bound q q') as (qq & q0 & q'0 & -> & ->).
    (* iDestruct "Hκ" as "[Hκ1 Hκ2]".
    destruct (Qp_bounded_split q q') as (qq & q0 & -> & ->). *)
    iExists qq.
    iDestruct "Hκ" as "[$ Hκ0]".
    iIntros "[?|?]".
    + iLeft.
      by iFrame.
    + iRight.
      iFrame.
    iIntros "[$|$]". *)
  - iExists (q + q')%Qp.
    iFrame.
    by iIntros "[$|$]".
Qed.

Lemma lft_union_acc κ κ' q q' :
  q.[κ] ∨ q'.[κ'] -∗
    (*↑lftN ⊆ E → lft_ctx -∗ &{κ ∨ κ',i} P -∗ &{κ'}(idx_bor_own 1 i) ={E}=∗ &{κ} P.*)

                  
             
  ∃ q'', ((q''.[κ] ∗ q''.[κ] -∗ q.[κ] ∨ q'.[κ'])) ∨
         ((q''.[κ'] ∗ q''.[κ'] -∗ q.[κ] ∨ q'.[κ'])).
  (* ∃ q'', (q''.[κ] ∨ q''.[κ']) ∗ ((q''.[κ] ∨ q''.[κ']) -∗ q.[κ] ∨ q'.[κ']). *)
Proof.
  destruct (Qp_lower_bound q q') as (qq & q0 & q'0 & -> & ->).
  iIntros "[Hκ|Hκ']".
  - iExists q0.
    iFrame.
    iIntros "[H|H]". iFrame. iFrame.
    destruct (Qp_lower_bound q q') as (qq & q0 & q'0 & -> & ->).
    iExists q0. iDestruct "Hκ" as "[Hκ $]". iIntros "[H|H]".
    + iLeft. by iFrame.
    + 
    rewrite -lft_tok_sep.
  iDestruct "Hκ" as "[$$]". iDestruct "Hκ'" as "[$$]". auto.
Qed. *)

(* Lemma lft_intersect_acc κ κ' q q' :
  q.[κ] ∨ q'.[κ'] -∗ ∃ q'', q''.[κ ⊓ κ'] ∗ (q''.[κ ⊓ κ'] -∗ q.[κ] ∗ q'.[κ']). *)

Lemma lft_incl_glb κ κ' κ'' : κ ⊑ κ' -∗ κ ⊑ κ'' -∗ κ ⊑ κ' ⊓ κ''.
Proof.
  iIntros "#H1 #H2".
  iApply lft_incl_intro.
  iIntros "!#".
  iSplitR.
  - iIntros (q) "[Hκ'1 Hκ'2]".
    iMod (lft_incl_acc with "H1 Hκ'1") as (q') "[Hκ' Hclose']"; first done.
    iMod (lft_incl_acc with "H2 Hκ'2") as (q'') "[Hκ'' Hclose'']"; first done.
    iDestruct (lft_intersect_acc with "Hκ' Hκ''") as (qq) "[Hqq Hclose]".
    iExists qq. iFrame. iIntros "!> Hqq".
    iDestruct ("Hclose" with "Hqq") as "[Hκ' Hκ'']".
    iMod ("Hclose'" with "Hκ'") as "$". by iApply "Hclose''".
  - rewrite -lft_dead_or. iIntros "[H†|H†]".
    by iApply (lft_incl_dead with "H1").
    by iApply (lft_incl_dead with "H2").
Qed.


Lemma lft_incl_lub
      κ κ' κ'' : κ ⊑ κ'' -∗ κ' ⊑ κ'' -∗
      (□ ((∀ q : Qp, (q).[κ] ∨ (q).[κ'] ={↑lftN}=∗ ∃ q' : Qp, (q').[κ''] ∗ ((q').[κ''] ={↑lftN}=∗ (q).[κ] ∨ (q).[κ']))  ∗ ([†κ''] ={↑lftN}=∗ [†κ] ∗ [†κ'])))%I.
      (* κ ⊑ κ' ⊓ κ''. *)
Proof.
  iIntros "#H1 #H2".
  (* iApply lft_incl_intro. *)
  iIntros "!#".
  iSplitR.
  - iIntros (q) "[Hκ'1|Hκ'2]".
    + iMod (lft_incl_acc with "H1 Hκ'1") as (q') "[Hκ' Hclose']"; first done.
      iExists q'. iFrame. iIntros "!> Hqq".
      by iMod ("Hclose'" with "Hqq") as "$".
    + iMod (lft_incl_acc with "H2 Hκ'2") as (q') "[Hκ' Hclose']"; first done.
      iExists q'. iFrame. iIntros "!> Hqq".
      by iMod ("Hclose'" with "Hqq") as "$".
  -  iIntros "#H†".
     iSplitR.
     by iApply (lft_incl_dead with "H1").
     by iApply (lft_incl_dead with "H2").
Qed.
(* ************ FIND ME ************

   ************ OBSTACLES TO LFT_TOK_SEP disappearing *************
*)
  (* lctx_lft_alive_local, lctx_lft_alive_tok_list
     llctx_elt_interp_fractional
     lft_intersect_incl_l, lft_intersect_acc

     type_sum_memcpy_instr,
     type_memcpy_iris

     Can do first two without lft_tok_sep, just with weaker lft_tok_sep'
     (which is like lft_intersect_acc but keeps the fraction constant).  We
     actually *don't* need to go backwards (from (q).[κ1 ∧ κ2] to (q).[κ]) in
     either of those two.
   *)
  (*Lemma type_call_iris' E L (κs : list lft) {A} x (ps : list path) qκs qL tid
        p (k : expr) (fp : A → fn_params (length ps)) :
    (∀ ϝ, elctx_sat (((λ κ, ϝ ⊑ₑ κ) <$> κs) ++ E) L ((fp x).(fp_E) ϝ)) →
    AsVal k →
    lft_ctx -∗ elctx_interp E -∗ na_own tid ⊤ -∗ llctx_interp L qL -∗
    qκs.[lft_intersect_list κs] -∗
    tctx_elt_interp tid (p ◁ fn fp) -∗
    ([∗ list] y ∈ zip_with TCtx_hasty ps (box <$> vec_to_list (fp x).(fp_tys)),
                   tctx_elt_interp tid y) -∗
    (∀ ret, na_own tid top -∗ llctx_interp L qL -∗ qκs.[lft_intersect_list κs] -∗
             (box (fp x).(fp_ty)).(ty_own) tid [ret] -∗
             WP k [of_val ret] {{ _, cont_postcondition }}) -∗
    WP (call: p ps → k) {{ _, cont_postcondition }}.
  Proof.
    iIntros (HE [k' <-]) "#LFT #HE Htl HL Hκs Hf Hargs Hk".
    wp_apply (wp_hasty with "Hf"). iIntros (v) "% Hf".
    iApply (wp_app_vec _ _ (_::_) ((λ v, ⌜v = (λ: ["_r"], (#☠ ;; #☠) ;; k' ["_r"])%V⌝):::
               vmap (λ ty (v : val), tctx_elt_interp tid (v ◁ box ty)) (fp x).(fp_tys))%I
            with "[Hargs]").
    - rewrite /=. iSplitR "Hargs".
      { simpl. iApply wp_value. by unlock. }
      remember (fp_tys (fp x)) as tys. clear dependent k' p HE fp x.
      iInduction ps as [|p ps] "IH" forall (tys); first by simpl.
      simpl in tys. inv_vec tys=>ty tys. simpl.
      iDestruct "Hargs" as "[HT Hargs]". iSplitL "HT".
      + iApply (wp_hasty with "HT"). iIntros (?). rewrite tctx_hasty_val. iIntros "? $".
      + iApply "IH". done.
    - simpl. change (@length expr ps) with (length ps).
      iIntros (vl'). inv_vec vl'=>kv vl; csimpl.
      iIntros "[-> Hvl]". iDestruct "Hf" as (fb kb xb e ?) "[EQ [EQl Hf]]".
      iDestruct "EQ" as %[=->]. iDestruct "EQl" as %EQl.
      revert vl fp HE. rewrite /= -EQl=>vl fp HE. wp_rec.
      iMod (lft_create with "LFT") as (ϝ) "[Htk #Hinh]"; first done.
      iDestruct (HE (ϝ ⊓ lft_intersect_list κs) with "HL") as "#HE'".
      (* iMod (bor_create _ ϝ with "LFT Hκs") as "[Hκs HκsI]"; first done. *)
      (*iDestruct (frac_bor_lft_incl with "LFT [>Hκs]") as "#Hκs".
      { iApply (bor_fracture with "LFT"); first done. by rewrite Qp_mult_1_r. }*)
      (* iDestruct (frac_bor_lft_incl with "LFT [>Hκs]") as "#Hκs".
      { iApply (bor_fracture with "LFT"); first done. by rewrite Qp_mult_1_r. }*)
      (*iApply ("Hf" with "LFT [] Htl [Hκs Htk] [Hk HκsI HL]").*)
      (* iDestruct "Hκs" as "[Hκs1 Hκs2]". *)
      (*iMod (bor_create _ (ϝ ⊓ lft_intersect_list κs) with "LFT Hκs") as "[Hκs HκsI]"; first done.
      rewrite -lft_dead_or.*)
      (* iDestruct "HκsI" as "[HκsI HκsI']". *)
      iDestruct ("Hf" $! x ϝ κs (qκs(* / 2*))%Qp _ vl) as (*((*ϝl *)qκs')*) "#Hf".
      iApply ("Hf" with "LFT [] Htl [Hκs Htk] [Hk HL]").
      + 
        iApply "HE'".
        (* iApply HE.
        rewrite /= in HE.
        iApply HE. *)
        iFrame "HE". (*iIntros "{$# Hf Hinh HE' LFT HE}".*)
        iIntros "{$# Hf Hinh HE' LFT HE %}".
        iInduction κs as [|κ κs] "IH" forall (ϝ) => //=. iSplitL.
        { rewrite /elctx_elt_interp.
          rewrite /=.
          (*iSpecialize ("IH" $! ϝ).
          iApply ("IH" with "[]").*)
          iPureIntro.
          rewrite assoc (comm _ ϝ) -assoc.
          by apply lft_intersect_incl_syntactic_l.
          (* iApply lft_incl_syntactic_semantic.
          rewrite -{2}(lft_incl_syntactic_semantic.
          rewrite lft_incl_trans.
          rewrite lft_incl_syntactic_trans. first done. *)
          (*iApply lft_incl_trans; first done. iApply lft_intersect_incl_l.*) }
        
        (*iAlways. iApply lft_incl_trans; first done.
        iApply lft_intersect_incl_r. *)
        change (list_fmap lft (lft * lft)%type _ κs) with
            ((λ κ0 : lft, ϝ ⊓ (κ ⊓ lft_intersect_list κs) ⊑ₑ κ0) <$> κs).
        rewrite assoc.
        iApply "IH".
        (* rewrite /=.
        rewrite -/list_fmap.
        rewrite /=.
        iApply "IH".
        iSpecialize ("IH" $! ϝ).
        rewrite /=.
        
        iDestruct "IH" as "%".
        iPureIntro.
        rewrite /= in H1.
        apply H1.
        rewrite /=.
        iApply "IH". *)
      + iSplitL; last done.
        (*iExists (lft_intersect_list κs).*)
        rewrite /llctx_elt_interp.
        (* rewrite (left_id static). *)
        iExists ϝ.
        rewrite /=.
        rewrite left_id.
        (* iFrame. *)
        rewrite Qp_mult_1_l.
        iFrame "Hinh".
        iSplit; first done(*admit*).
        iFrame "#∗".
        (* done.
        rewrite /=.
        iExists ϝ.
        (*iExists (lft_intersect_list κs).*)
        iSplit; first by rewrite /= comm(*left_id*).
        iFrame "#∗". *)
        (*iFrame "#∗".
        (*iPoseProof (bor_acc with "LFT Hκs") as "Hbor"; first done.
        (bor_later_tok with "LFT [HE]") as "Hbor".
        iModIntro.
>   :
.
        rewrite bor_unfold_idx.
        iDestruct "Hκs" as (i) "[Hκs Hown]".
        iPoseProof (idx_bor_unnest with "LFT Hκs") as "Hbor"; first done.
        iPoseProof (bor_unnest with "LFT Hκs") as "Hbor"; first done.
        rewrite (bor_unnest _ ϝ).*)
        admit.*)
        (* admit. *)
      + iIntros (y) "IN". iDestruct "IN" as %->%elem_of_list_singleton. 
        iIntros (args) "Htl [Hϝ _] [Hret _]". inv_vec args=>r.
        iDestruct "Hϝ" as  (κ') "(EQ & Htk & Hκs & _)". iDestruct "EQ" as %EQ.
        rewrite /= left_id in EQ.
        (* rewrite /= (comm _ ϝ _)(*left_id*) in EQ. *)
        (*apply (inj (Inj := lft_intersect_inj_2 _) _) in EQ.
        subst κ'.*) rewrite /= Qp_mult_1_l. wp_rec. wp_bind Endlft.
        (* iSpecialize ("Hinh" with "Htk"). (*iClear "Hκs".*) *)
        iApply (wp_mask_mono _ (↑lftN)); first done.
        iApply (wp_step_fupd with "Hinh"); [solve_ndisj..|]. wp_seq.
        (* Idea: Either can kill, or is static.  But I actually don't think we need f at all.
           In general, then, we really have two cases:
             - (qL * 1).[Λ] with Λ atomic (or at least, not static),
               and κ1 = (lft_intersect κs) ⊓ Λ
             - (qL * qκs).(lft_intersect κs) with κ1 = (lft_intersect κs)

             Note that in neither case do you get κ1 being alive from its presence in the list.
             lctx_lft_alive_local requires you to determine that all the κs are alive separately
             before you can say that κ is alive.  We could put the
             "(lft_intersect κs) ⊓ Λ ⊑₀ lft_intersect κs" part in the *external* list and still
             get pretty much the same guarantees by keeping just the token information local.

             In any case, the larger point is that if you can show that your code works for both
             possibilities, you should be all set.  In particular, if you showed that

                (∃ κ1, typed_body E (((κ1, (κs, static)) ⊑ₗ[κ2])::L) ...)

             worked so far (is the goal), and it was arranged so that
             if κ1 = (lft_intersect [κ2] ⊓ static) ⊓ static then the lifetime is not atomic,
             then you should be okay, since you can satisfy κ1 by filling that in and instantly
             get typed_body (κ1 ⊑₀ κ2 :: κ2 ⊑₀ κ1 :: E) L ...

             The question is, can we move this existential into L and still save our typing rules?
             One option is to shove the binder further down; by considering κ1 as a binder we can
             do something like:

             typed_body E (((κ1, (κs, static)) ⊑ₗ[κ2])...) :=
             (∀ tid,
              lft_ctx -∗
              elctx_interp E -∗
              na_own tid ⊤ -∗
              ∃ κ1 ..., llctx_interp L 1 -∗
              cctx_interp tid C -∗
              tctx_interp tid T -∗
              WP e {{ _, cont_postcondition }})%I
              ((κ1, (κs, static)) ⊑ₗ[κ2]) -∗ na

              For *almost* all typing rules, these binders don't matter.
              Indeed what if L was just parameterized....

              All lifetimes are sent through an interpretation machine.
              So llctx_interp basically constructs a function that sends lifetimes to
              lifetimes such that the interpretations are satisfied.  Then the types will have to
              talk about "f κ" rather than κ (I guess).  In general the type should work for all
              interpretations f for which llctx_interp L f is satisfied.

              (∃ κ, elctx_interp E -∗ llctx_interp L qL -∗ tctx_interp tid T)
              (∀ κ', κ1 = lft_intersect [κ2] ⊓ κ' →
                     typed_body E (L κ') elctx_interp E -∗ llctx_interp (L κ) qL -∗ tctx_interp tid (T κ))
              that the 

              (κ1 = (qL * qκs).(lft_intersect κs) ∨ κ1 ≠ static ∧ κ1 = 
              (qL * 1).[Λ] with Λ atomic)

              ∃ κ'', (qL).[κ''] ∗ (qL * qκs).[κs] ∗
                     (κ'' = static ∨ □ ((1).[κ''] ={↑lftN,∅}▷=∗ [†κ''])) ∗
                     κ1 = (lft_intersect_list κ2 ⊓ κ'') ⊓ κs
                     ∃ κ1, 
                     ∀ κ1, κ1 = (qL).[κs] ∗ (κ'' = static ∨ (1).[κ''] ∧ killable κ'')

             Closed e →
             (
                (∀ κ1 : lft,` typed_body E (((κ1, (1%Qp, static)) ⊑ₗκ2)::L) C T e) →
                (∃ κ1 : lft,` typed_body E (((κ1, (1%Qp, static)) ⊑ₗκ2)::L) C T e)) →
             ∃ κ1 : lft,` typed_body E (((κ1, (1%Qp, static)) ⊑ₗκ2)::L) C T e) →
             ∀ κ1 : lft,` typed_body E (((κ1', (1%Qp, static)) ⊑ₗκ2)::L) C T e) →
             typed_body E L C T (NewLft;; e)
κ1' = κ1 ∨ κ1' = (lft_intersect_list κ2 ⊓ κ'') ⊓ κs
lft_intersect κ2  →>
 

            (∀ κ1 : lft,
             ∃ κ1' : lft`, (κ1' ≡ κ1 ∨ κ1' ≡ (lft_intersect_list κs ⊓ static) ⊓ static) ∧
                           typed_body E (((κ1', (1%Qp, static)) ⊑ₗκ2)::L) C T e) →
            typed_body E L C T (NewLft;; e)

            Suspended type: a type that is basically

            [p ◁{?α} ty α]

            i.e. α = static 

            (∀ (κ1 : lft),
             ∃ f : lft → lft,
             (f κ1 = κ1 ∨ f κ1 = (lft_intersect_list κs ⊓ static) ⊓ static) ∧
             typed_body E (((f κ1, (1%Qp, static)) ⊑ₗκ2)::L) C T e) →
            typed_body E L C T (NewLft;; e)

            
            (∃ f : lft → lft,
             (∀ κ1', f κ1' = κ1') ∨ (∀ κ1', f κ1' = (lft_intersect_list κs ⊓ static) ⊓ static) ∧
             typed_body E (((f, (1%Qp, static)) ⊑ₗκ2)::L) C T e) →
            typed_body E L C T (NewLft;; e)

             ∃ κ1' : lft`, (κ1' ≡ κ1 ∨ κ1' ≡ (lft_intersect_list κs ⊓ static) ⊓ static) ∧
                           typed_body E (((κ1', (1%Qp, static)) ⊑ₗκ2)::L) C T e) →

            Suppose we are guaranteed that
                    f κ1 = κ1 ∨
                    f κ1 = (lft_intersect_list κs ⊓ static) ⊓ static

            (∀ κ1 : lft,
             ∃ κ1' : lft`, (κ1' ≡ κ1 ∨ κ1' ≡ (lft_intersect_list κs ⊓ static) ⊓ static) ∧
                           typed_body E (((κ1', (1%Qp, static)) ⊑ₗκ2)::L) C T e) →
            typed_body E L C T (NewLft;; e)
                         
             (Consider switching on κ1... if it's static, 

             ∗ (∀ x', x ≠ x' -∗ False)
                   lft_ctx -* elctx_interp E -∗ na_own tid ⊤ -∗
                   llctx_interp (L x) 1 -∗
                   cctx_interp tid (C x) -∗ tctx_interp tid (T x) -∗
                   WP e {{ _, cont_postcondition }})%I
             (∃ κ, typed_body ...)

             (∀ tid,
              lft_ctx -∗
              elctx_interp E -∗
              na_own tid ⊤ -∗
              ∃ κs,
              
              llctx_interp (L κs) 1 -∗
              cctx_interp tid (C κs) -∗
              tctx_interp tid (T κs) -∗
              WP e {{ _, cont_postcondition }})%I



              (∃ κs, ...) → (∀ κs, ...)

              For newlft, we can argue that its goal should be something like
              (∃ κs, ...) -∗ (∃ κ1, ...)

             One option is to make κ1 
             
             typed_body (λ '(κ1, κ2, ..., κn), E (((κ1, (κs, static)) ⊑ₗ[κ2])::L) ...)

             typed_body E (κs, static) ⊑ₗ[κ2]

             and it was arranged that if κ1 = lft_intersect [κ2] then we get the
             second case and otherwise we get the first case (and qκs = 1 and κ1 ≠ static), we
             are in an interesting scenario.  It means that none of the code seriously relied on
             having access to the atomic part.  Equivalizing is then simply the process of turning
             this into (where κ2 is alive)
                typed_body E (((lft_intersect [κ2], qκ2) ⊑ₗ[κ2])::L) ...

                          typed_body E ((κ1, (qκs, κs)) ⊑ₗκ2)::L ...)

                (∀ κs qκs , lctx_lft_incl E (((κ1, (qκs, κs)) ⊑ₗκ2)::L) κ1 κ2 →
                          typed_body E ((κ1, (qκs, κs)) ⊑ₗκ2)::L ...)
             worked so far, and if κ1 ≠ lft_intersect_incl [κ2] means κ1 has an atomic component and κs ≠ static
             means κ2 = static and κ1 = lft_intersect_incl 
is then you should be able to collapse κs to some particular value.
             Since in *both* cases 
         *)
        (*iIntros "#Htok !>".*)iIntros "_ !>". wp_seq.
        (*iMod ("HκsI" with "[$Htok]") as ">Hκs".*)
        iApply ("Hk" with "Htl HL Hκs"). rewrite tctx_hasty_val. done.
      + rewrite /tctx_interp vec_to_list_map !zip_with_fmap_r
                (zip_with_zip (λ v ty, (v, _))) zip_with_zip !big_sepL_fmap.
        iApply (big_sepL_mono' with "Hvl"); last done. by iIntros (i [v ty']).
  Qed.*)

  (* Residuated boolean algebra:

     x ≤ y ↔ x ∧ ¬y = 0 := x # y
     
     y # x ▷ z ↔ x ⋅ y # z ↔ x # z ◁ y
     
     x ▷ y = ¬(x\¬y)
           = ¬(x → ¬y)
           = ¬(¬x ∨ y)
           = x ∧ ¬y
           = "x \ y"

     ¬x ∨ y = y ∩ ¬x = y \ x

     y ⊇ z \ x ↔ x ⋅ y ⊇ z ↔ x ⊇ z \ y

     *WORKS* if you take x ⋅ y to be the symmetric difference.
     (if x ⋅ y is not commutative you may have other options but we presumably do want it to be
      commutative).

     (x ∧ ¬z) ∧ y = 0
     ¬((x ∧ ¬z) ∧ y) = ¬0
     ¬(x ∧ ¬z) ∨ ¬y = 1
     (¬x ∨ z) ∨ ¬y = 1
     (¬x ∩ z) ∩ ¬y = ∅
     (z \ x) \ y = static
     (z \ x) \ y = static

     (x ⋅ y) ∧ z = 0
     ¬((x ⋅ y) ∧ z) = static
     ¬(x ⋅ y) ∨ ¬z = static

     ¬(x ⋅ y) ∩ ¬z = ∅
 
     ¬(x ⋅ y) ∩ ¬ = ∅
     
    
     (relative complement property)
     (x ⋅ y

     y # x ▷ z ↔ x ⋅ y # z ↔ x # z ◁ y

     y # x ▷ (x ∨ y) ↔ x ⋅ y # x ∨ y ↔ x # z ◁ y

     y # x \ z ↔ x ⋅ y # z

     y # x \ (x ∨ y) ↔ x ⋅ y # x ∨ y
     
     x ⋅ (x \ y) ≤ y ≤ x \ (x ⋅ y) and
     (y / x) ⋅ x ≤ y ≤ (y ⋅ x) / x
     
     and x ⋅ y monotone in x and y
         (x ⋅ y) ≤ (x ∨ z) ⋅ y etc.

     

     (x \ z) ∪ y = ∞ ↔ 
      

     Negation of residuation:

     x → y = ¬x ∧ y

     x ∨ y = 0 

     (x ◁ y) = ¬(x \ ¬y)
             = ¬(x → ¬y)
             =
     ¬(x \ ¬z) ↔ (
   *)
  (* ¬a ∨ b = *)
  Global Instance lft_intersect_idemp : IdemP eq lft_intersect.
  Proof. Admitted.


Definition lft_meet κ κ' κ'' :=
  κ ⊓ κ'' = κ ∧ κ' ⊓ κ'' = κ' ∧
  ∀ κ''0, κ ⊓ κ''0 = κ → κ' ⊓ κ''0 = κ' → κ'' ⊓ κ''0 = κ''.

Axiom lft_meet_ex :
  ∀ κ κ', (*∃ κ'', lft_meet κ κ' κ''*){ κ'' | lft_meet κ κ' κ'' }.

(* Axiom lft_distr_ex :
  ∀ κ κ' κ'',
    (κ ⊓ κ') ⊓ κ'' = κ ⊓ κ' →
    ∃ κ0 κ'0, κ ⊓ κ0 = κ ∧ κ' ⊓ κ'0 = κ' ∧ κ0 ⊓ κ'0 = κ''. *)
Axiom lft_intersect_modular_ex :
  ∀ κ κ' κ'',
    (κ ⊓ κ') ⊓ κ'' = κ ⊓ κ' →
    ∃ κ0 κ'0, κ ⊓ κ0 = κ ∧ κ' ⊓ κ'0 = κ' ∧ κ0 ⊓ κ'0 = κ0 ⊓ κ''.

Global Instance lft_syntactic'_PreOrder : PartialOrder (λ κ κ', κ ⊓ κ' = κ).
Proof.
  repeat split.
  - intros κ. apply idemp; apply _.
  - intros κ κ' κ'' <-.
    rewrite -assoc.
    by intros ->.
  - intros κ κ' <-.
    by rewrite (comm _ κ) assoc idemp.
Qed.

Global Instance lft_meet_dec κ κ' : ∀ κ'', Decision (lft_meet κ κ' κ'').
Proof.
  pose proof (lft_meet_ex κ κ') as (κ''1 & Heq_κ''1 & Heq'_κ''1 & Hmeet).
  (*rewrite /Decision.
  eapply Decidable.dec_functional_relation.
  pose proof (Decidable.dec_functional_relation).
  intros κ κ'.*)
  intros κ''.
  (* dec_inh_nat_subset_has_unique_least_element:
  ∀ P : nat → Prop, (∀ n : nat, P n ∨ ¬ P n) → (∃ n : nat, P n) → has_unique_least_element le P
 *)
  (* forall_exists_unique_domain_coincide:
  ∀ (A : Type) (P : A → Prop),
    (∃ y, unique (λ x : A, P x) y)
    → ∀ Q : A → Prop, (∀ x : A, P x → Q x) ↔ (∃ x : A, P x ∧ Q x)
 *)
  destruct (decide (κ'' = κ''1)) as [<- | Hcontra]; first by left.
  right.
  intros (Heq_κ''2 & Heq'_κ''2 & Hmeet').
  specialize (Hmeet κ'' Heq_κ''2 Heq'_κ''2).
  specialize (Hmeet' κ''1 Heq_κ''1 Heq'_κ''1).
  rewrite lft_intersect_comm in Hmeet'.
  congruence.
Qed.

Global Instance lft_union : Join lft :=
  (λ κ κ', let κ'' := lft_meet_ex κ κ' in (proj1_sig (dexist (`κ'') (proj2_sig κ'')))).

Global Instance lft_disjoint : Disjoint lft := (*(λ κ κ', lft_meet κ κ' static)*)
  (λ κ κ', κ ⊔ κ' = static).

Global Instance lft_union_comm : Comm (A := lft) eq (⊔).
Proof.
  intros x y.
  rewrite /join /lft_union.
  simpl.
  pose proof (proj2_sig (lft_meet_ex x y)) as (Heq_1 & Heq'_1 & Hmeet_1).
  pose proof (proj2_sig (lft_meet_ex y x)) as (Heq_2 & Heq'_2 & Hmeet_2).
  specialize (Hmeet_2 _ Heq'_1 Heq_1).
  specialize (Hmeet_1 _ Heq'_2 Heq_2).
  by rewrite -{1}Hmeet_1 -{2}Hmeet_2 {1}lft_intersect_comm.
Qed.

Lemma lft_union_assoc : Assoc (A := lft) eq (⊔).
Proof.
  clear.
  intros κ κ' κ''.
  set (s := (lft_meet_ex (κ ⊔ κ') κ'')).
  set (t := lft_meet_ex κ (κ' ⊔ κ'')).
  pose proof (proj2_sig s) as (Heq_4 & Hκ''s & Hmeet_4).
  pose proof (proj2_sig t) as (Hκt & Heq'_1 & Hmeet_1).
  assert (κ ⊓ `s = κ) as Hκs.
  { eapply (transitivity (R := λ κ κ', κ ⊓ κ' = κ)); last by apply Heq_4.
    by apply (proj2_sig (lft_meet_ex _ _)). }
  assert (κ' ⊓ `s = κ') as Hκ's.
  { eapply (transitivity (R := λ κ κ', κ ⊓ κ' = κ)); last by apply Heq_4.
    rewrite lft_union_comm.
    by apply (proj2_sig (lft_meet_ex _ _)). }
  assert (κ' ⊓ `t = κ') as Hκ't.
  { eapply (transitivity (R := λ κ κ', κ ⊓ κ' = κ)); last by apply Heq'_1.
    by apply (proj2_sig (lft_meet_ex _ _)). }
  assert (κ'' ⊓ `t = κ'') as Hκ''t.
  { eapply (transitivity (R := λ κ κ', κ ⊓ κ' = κ)); last by apply Heq'_1.
    rewrite lft_union_comm.
    by apply (proj2_sig (lft_meet_ex _ _)). }
  assert ((κ' ⊔ κ'') ⊓ `s = κ' ⊔ κ'') as Heq_1.
  { by apply (proj2_sig (lft_meet_ex κ' κ'')). }
  assert ((κ ⊔ κ') ⊓ `t = κ ⊔ κ') as Heq'_4.
  { by apply (proj2_sig (lft_meet_ex κ κ')). }
  by apply (anti_symm (λ κ κ', κ ⊓ κ' = κ)); auto.
Qed.

Global Instance lft_intersect_union_left_absorb x : LeftAbsorb eq x (λ x y, x ⊓ (x ⊔ y)).
Proof.
  intros y.
  rewrite /join /lft_union.
  by pose proof (proj2_sig (lft_meet_ex x y)) as (Heq_1 & _).
Qed.

(*Global Instance lft_intersect_union_right_absorb y : RightAbsorb eq y (flip (λ x y, x ⊓ (x ⊔ y))).
Proof.
  intros x.
  simpl.
  rewrite /join /lft_union.
  by pose proof (proj2_sig (lft_meet_ex x y)) as (Heq_1 & _).
Qed.

Global Instance lft_intersect_union_left_absorb_r x : LeftAbsorb eq x (λ x y, x ⊓ (y ⊔ x)).
Proof.
  intros y.
  rewrite /join /lft_union.
  by pose proof (proj2_sig (lft_meet_ex x y)) as (Heq_1 & _).
Qed.

Lemma lft_intersect_union_absorb_l x y : x = x ⊓ (x ⊔ y).
Proof.
  rewrite /join /lft_union.
  by pose proof (proj2_sig (lft_meet_ex x y)) as (Heq_1 & _).
Qed.

Lemma lft_union_intersect_left_absorb x : x ⊔ (x ⊓ y) = x.*)

Global Instance lft_union_intersect_left_absorb x : LeftAbsorb eq x (λ x y, x ⊔ (x ⊓ y)).
Proof.
  intros y.
  rewrite /join /lft_union.
  simpl.
  pose proof (proj2_sig (lft_meet_ex x (x ⊓ y))) as (Heq_1 & Heq'_1 & Hmeet_1).
  rewrite -{5}Heq_1.
  symmetry.
  rewrite lft_intersect_comm.
  apply Hmeet_1.
  { by rewrite idemp. }
  by rewrite lft_intersect_comm assoc idemp.
Qed.

(* Global Instance lft_intersect_union_right_absorb x : RightAbsorb eq x (λ x y, x ⊓ (y ⊔ x)).
Proof.
  intros y.
  rewrite /join /lft_union.
  simpl.
  pose proof (proj2_sig (lft_meet_ex y x)) as (Heq1 & Heq1' & _).
  simpl in *.
Qed. *)

Global Instance lft_union_idemp : IdemP (A := lft) eq (⊔).
Proof.
  clear.
  intros κ.
  pose proof (proj2_sig (lft_meet_ex κ κ)) as (Heq_1 & Heq'_1 & Hmeet_1).
  change (proj1_sig (lft_meet_ex κ κ)) with (κ ⊔ κ) in Heq_1, Heq'_1, Hmeet_1.
  symmetry.
  rewrite -{1}(lft_intersect_union_left_absorb κ κ).
  rewrite {1}(lft_intersect_comm κ).
  apply Hmeet_1; by rewrite idemp.
Qed.

Lemma lft_intersect_union_incl κ κ' : κ ⊓ κ' = κ ↔ κ' = κ' ⊔ κ.
Proof.
  clear.
  split.
  - intros <-.
    by rewrite lft_intersect_comm lft_union_intersect_left_absorb.
  - intros ->.
    by rewrite lft_union_comm lft_intersect_union_left_absorb.
Qed.

Global Instance lft_union_left_absorb : LeftAbsorb eq static (⊔).
Proof.
  clear.
  intros κ.
  symmetry.
  apply lft_intersect_union_incl.
  by rewrite right_id.
Qed.

Global Instance lft_union_right_absorb : RightAbsorb eq static (⊔).
Proof.
  clear.
  intros κ.
  rewrite lft_union_comm.
  by apply lft_union_left_absorb.
Qed.

Axiom lft_distr_ex :
  ∀ κ κ' κ'' : lft,
    (κ ⊓ κ') ⊔ κ'' = (κ ⊔ κ'') ⊓ (κ' ⊔ κ'').


(* From file:///Users/pythonesque/Downloads/Characterization_of_Modular_Join-Semilattices.pdf *)
Class msl A := {
  msl_eq_dec : EqDecision A;
  msl_meet : Meet A;
  msl_comm : Comm eq msl_meet;
  msl_assoc : Assoc eq msl_meet;
  msl_idemp : IdemP eq msl_meet;
}.

Instance msl_meet' `{msl} : Meet A := msl_meet.

Infix "⊓" := meet (at level 40) : stdpp_scope.
Notation "(⊓)" := meet (only parsing) : stdpp_scope.
Notation "( x ⊓)" := (meet x) (only parsing) : stdpp_scope.
Notation "(⊓ y )" := (λ x, meet x y) (only parsing) : stdpp_scope.

Instance msl_eq_dec' `{msl} : EqDecision A := msl_eq_dec.
Instance msl_comm' `{msl} : Comm (=@{A}) (⊓) := msl_comm.
Instance msl_assoc' `{msl} : Assoc (=@{A}) (⊓) := msl_assoc.
Instance msl_idemp' `{msl} : IdemP (=@{A}) (⊓) := msl_idemp.

Instance msl_incl `{msl} : SqSubsetEq A := λ x y, x ⊓ y = x.
Instance msl_incl_dec `{msl A} : ∀ x y : A, Decision (x ⊑ y).
Proof. rewrite /sqsubseteq /msl_incl. solve_decision. Qed.

Instance msl_partial_order `{msl} : PartialOrder (⊑@{A}).
Proof.
  repeat split; rewrite /sqsubseteq /msl_incl.
  - apply msl_idemp.
  - intros κ κ' κ'' <-.
    rewrite -assoc.
    by intros ->.
  - intros κ κ' <-.
    by rewrite (comm _ κ) assoc idemp.
Qed.

Definition msl_hom `{msl A} `{msl B} (ψ : A → B) :=
  ∀ a b,
  ψ (a ⊓ b) = ψ a ⊓ ψ b.

Definition order_preserving `{PartialOrder P RP, PartialOrder Q RQ} f :=
  ∀ a b,
  RP a b →
  RQ (f a) (f b).

Lemma msl_hom_order_preserving `{msl A} `{msl B} {f : A → B} :
  msl_hom f →
  order_preserving f.
Proof.
  congruence.
Qed.

Record msl_retract `(msl A) `(msl B) := {
  msl_retract_f : A → B;
  msl_retract_g : B → A;
  msl_retract_f_hom : msl_hom msl_retract_f;
  msl_retract_g_hom : msl_hom msl_retract_g;
  msl_retract_id : (∀ x, (msl_retract_f ∘ msl_retract_g) x = x)
}.

Definition msl_modular `(msl A) :=
  ∀ x y z : A,
    x ⊑ z →
    y ⊓ z ⊑ x →
    dsig (λ y1, y ⊑ y1 ∧ y1 ⊓ z = x).

Lemma msl_modular_retract_modular `(m_a : msl A) `(m_b : msl B) :
  msl_modular m_a →
  msl_retract m_a m_b →
  msl_modular m_b.
Proof.
  intros Hmodular [f g Hf Hg Hid] x y z
         Hx_z%(msl_hom_order_preserving Hg)
         Hyz_x%(msl_hom_order_preserving Hg).
  rewrite Hg /= in Hyz_x Hid.
  set (y1 := Hmodular _ _ _ Hx_z Hyz_x).
  destruct (proj2_dsig y1) as (Hy_y1 & Hy1_z_x).
  apply (dexist (f (`y1))).
  intuition congruence.
Qed.

Lemma msl_mono `{msl A} (a b c : A) : a ⊑ c → b ⊑ c → a ⊓ b ⊑ c.
Proof.
  rewrite /sqsubseteq /msl_incl -assoc.
  intuition congruence.
Qed.

Lemma msl_incl_glb `{msl A} (a b c : A) : a ⊑ b → a ⊑ c → a ⊑ b ⊓ c.
Proof.
  rewrite /sqsubseteq /msl_incl assoc.
  intuition congruence.
Qed.

Lemma msl_meet_incl_l `{msl A} (a b : A) : a ⊓ b ⊑ a.
Proof.
  by rewrite /sqsubseteq /msl_incl (comm _ _ a) assoc idemp.
Qed.

Lemma msl_meet_incl_r `{msl A} (a b : A) : a ⊓ b ⊑ b.
Proof.
  by rewrite /sqsubseteq /msl_incl -assoc idemp.
Qed.

Definition msl_in_interval `{msl A} (a b : A) := λ x : A, a ⊑ x ∧ x ⊑ b.

Instance msl_in_interval_dec `{msl A} : ∀ x : A, Decision (msl_in_interval a b x).
Proof.
  rewrite /msl_in_interval.
  apply _.
Qed.

(*Definition msl_interval_car `(msl A) (a b : A) := dsig *)

Program Definition msl_interval `(msl A) (a b : A) :
  msl (dsig (msl_in_interval a b)) := {|
  msl_meet := λ x y, ((`x ⊓ `y) ↾ _);
|}.
Next Obligation.
  (*rewrite /sqsubseteq /msl_incl.*)
  intros ?? a b x y.
  (*[x [Hax Hxb]] [y [Hay Hyb]].*)
  pose proof (proj2_dsig x) as [Hax Hxb].
  pose proof (proj2_dsig y) as [Hby Hyb].
  apply bool_decide_pack.
  split.
  - by apply msl_incl_glb.
  - by apply msl_mono.
Qed.
Next Obligation.
  intros ?? a b x y.
  (*
  intros ?? a b [x [Hax Hxb]] [y [Hay Hyb]].
  simpl.
  eapply sig_eq_pi; first by apply _.
  by apply msl_comm.
  econstructor.
*)
  apply dsig_eq.
  simpl.
  apply comm; apply _.
Qed.
Next Obligation.
  intros ?? a b x y z.
  apply dsig_eq.
  simpl.
  apply assoc; apply _.
Qed.
Next Obligation.
  intros ?? a b x.
  apply dsig_eq.
  simpl.
  apply idemp; apply _.
Qed.

Lemma msl_interval_retract `(m : msl A) (a b : A) :
  a ⊑ b →
  msl_retract m (msl_interval m a b).
Proof.
  intros Ha_b.
  set (f x := match (decide (a ⊑ x ⊓ b)) return dsig (msl_in_interval a b) with
              | left P => dexist (x ⊓ b) (conj P (msl_meet_incl_r x b))
              | right P => dexist a (conj (reflexivity a) Ha_b)
              end).
  apply (Build_msl_retract _ _ _ _ f proj1_sig)=>//.
  - intros x y.
    apply sig_eq_pi; try apply _.
    unfold f.
    destruct (decide (a ⊑ (x ⊓ y) ⊓ b)) as [Hxy|Hxy].
    { assert (a ⊑ x ⊓ b) as Hx.
      { transitivity ((x ⊓ y) ⊓ b); first done.
        rewrite -assoc.
        apply msl_incl_glb; first by apply msl_meet_incl_l.
        rewrite assoc.
        by apply msl_meet_incl_r. }
      assert (a ⊑ y ⊓ b) as Hy.
      { transitivity ((x ⊓ y) ⊓ b); first done.
        rewrite (comm _ x y) -assoc.
        apply msl_incl_glb; first by apply msl_meet_incl_l.
        rewrite assoc.
        by apply msl_meet_incl_r. }
      rewrite /= (decide_left Hx) (decide_left Hy).
      by rewrite /= -(assoc _ x b) (comm _ b) -(assoc _ y b b) idemp assoc. }
    destruct (decide (a ⊑ x ⊓ b)) as [Hx|Hx].
    { destruct (decide ((a ⊑ y ⊓ b))) as [Hy|Hy].
      { contradiction Hxy.
        transitivity ((x ⊓ b) ⊓ (y ⊓ b)); first by apply msl_incl_glb.
        by rewrite (comm _ y b) assoc -(assoc _ _ b b) idemp (comm _ _ y) assoc (comm _ x y). }
      simpl.
      rewrite /sqsubseteq /msl_incl in Hx.
      by rewrite -{1}Hx (comm _ a). }
    destruct (decide ((a ⊑ y ⊓ b))) as [Hy|Hy]; first done.
    by rewrite idemp.
  - intros x.
    pose proof (proj2_dsig x) as [Hax Hxb].
    unfold f.
    assert (a ⊑ `x ⊓ b) as Ha_xb.
    { by apply msl_incl_glb. }
    rewrite /= (decide_left Ha_xb).
    by apply dsig_eq.
Qed.

Corollary msl_modular_interval_modular `(m_a : msl) a b :
  a ⊑ b →  
  msl_modular m_a →
  msl_modular (msl_interval m_a a b).
Proof.
  intros Hab Hmodular.
  apply (msl_modular_retract_modular m_a); first done.
  by apply msl_interval_retract.
Qed.

Global Program Instance lft_msl : msl lft := {|
  msl_meet := lft_intersect;
|}.

(* Basic issue:
   want to somehow transfer subset of κ1 to subset of κ2.

   But this is not really feasible with no relationship between κ1 and κ2!

   Solution:

   Take (κ'' ∨ κ1) to (κ'' ∨ κ2)!

   Unlike with ∧, ∨ doesn't let you retain any piece of κ1 when κ1 ## κ2.

   It also has an easy way to get back the whole thing-- let κ'' = κ1 ∧ κ2.

   Finally, we just need to know if this suffices for the monotone proof.

   The answer is *probably* yes as long as we can split the two halves into appropriate
   components.
*)
(* https://www.ams.org/journals/tran/1975-201-00/S0002-9947-1975-0351935-X/S0002-9947-1975-0351935-X.pdf *)
(* file:///Users/pythonesque/Downloads/On_congruence_lattices_of_lattices.pdf *)
(*Lemma lft_intersect_union_modular κ κ' (*κ''*)x :
  x ⊓ κ = x →
  (κ ⊓ κ') ⊔ x = κ ⊓ (κ' ⊔ x)
  (*(κ ⊓ κ') ⊔ (κ ⊓ κ'') = κ ⊓ (κ' ⊔ (κ ⊓ κ'')).*).
Proof.
  intros Hx.
  (*remember (κ ⊓ κ'') as x eqn:Heqx.
  assert (x ⊓ κ = x) as Hx.
  { subst x. by rewrite (comm _ _ κ) assoc idemp. }
  clear κ'' Heqx.*)
  set (z1 := κ ⊓ κ').
  set (z2 := (κ ⊓ κ') ⊔ x).
  set (z3 := κ ⊓ (κ' ⊔ x)).
  set (z4 := κ' ⊔ x).
  set (z5 := κ').
  unfold z1, z3.
  destruct (decide (z1 =
      (* set (z1 := x ⊓ y).
      set (z2 := (x ⊓ y) ⊔ κ).
      set (z3 := x ⊓ (y ⊔ κ)).
      set (z4 := y ⊔ κ).
      set (z5 := y). *)

  apply lft_intersect_union_incl in Hx.
  rewrite {1 2}Hx.
  pose proof (lft_intersect_modular_ex (κ ⊔ x) (κ' ⊔ x) (κ ⊓ κ' ⊔ x)) as Hjoin_3.

  rewrite {1}Hx.
  pose proof (lft_intersect_modular_ex κ (κ' ⊔ x) (κ ⊓ κ' ⊔ x)) as Hjoin_3.
  rewrite -assoc in Hjoin_3.
  setoid_rewrite lft_intersect_union_incl at 1 in Hjoin_3.
  rewrite -{2}Hx in Hjoin_3.
  rewrite -assoc in Hjoin_3.
  rewrite -Hx.
  
  pose proof (lft_intersect_modular_ex x κ (κ ⊓ κ' ⊔ x)) as Hjoin_2.
  (*pose proof (lft_intersect_modular_ex x static (κ ⊓ κ' ⊔ x)) as Hjoin_2*)
  rewrite {1}(comm _ κ) in Hjoin_2.
  (*rewrite {1}right_id in Hjoin_2.*)
  rewrite Hx in Hjoin_2.
  (*rewrite -{1}(assoc _ κ'') {1}right_id in Hjoin_2.*)
  (*rewrite -(assoc _ κ'') idemp in Hjoin_2.*)
  (*rewrite {1}(comm _ κ'') in Hjoin_2.*)
  (*fold x in Hjoin_2.*)
  rewrite {1}(lft_union_comm _ x) in Hjoin_2.
  (*rewrite {1}(comm _ _ x) in Hjoin_2.*)
  rewrite {1}lft_intersect_union_left_absorb in Hjoin_2.
  (*rewrite {1}right_id in Hjoin_2.*)
  (* unfold x at 2 in Hjoin_2.
  rewrite {1}(comm _ κ) in Hjoin_2.
  rewrite assoc in Hjoin_2.
  rewrite -x in Hjoin_2.*)
  specialize (Hjoin_2 eq_refl) as (κ0_2 & κ0'_2 & Hκ0_2 & Hκ0'_2 & Hjoin_2).
  rewrite -{1}Hκ0_2.
  rewrite -{1}Hκ0'_2.
  rewrite (comm _ _ κ0_2).
  rewrite left_id in Hκ0'_2.
  subst κ0'_2.
  rewrite right_id in Hjoin_2.
  rewrite -{1}Hκ0_2.
  rewrite Hjoin_2.
  rewrite (comm _ κ0_2).
  rewrite (comm _ _ x).
  rewrite assoc.
  rewrite lft_intersect_union_left_absorb.
  rewrite 
  specialize (Hjoin_2 eq_refl) as (.
  destru

  pose proof (lft_intersect_modular_ex κ (κ' ⊔ x) (κ ⊓ κ' ⊔ x)) as Hjoin_2.
  rewrite {1}(comm _ κ) in Hjoin_2.
  rewrite {1}(comm _ κ) in Hjoin_2.
  unfold x at 1 2 3 in Hjoin_2.
  
  rewrite -lft_intersect_union_incl in Hjoin_2.

  pose proof (lft_intersect_modular_ex κ κ' (κ' ⊔ x)) as Hjoin_1.
  rewrite -assoc lft_intersect_union_left_absorb in Hjoin_1.
  specialize (Hjoin_1 eq_refl) as (κ0_1 & κ0'_1 & Hκ0_1 & Hκ0'_1 & Hjoin_1).
  rewrite -assoc lft_intersect_union_left_absorb in Hjoin_1.
  specialize (Hjoin_1 eq_refl) as (κ0_1 & κ0'_1 & Hκ0_1 & Hκ0'_1 & Hjoin_1).

  rewrite -{1}Hκ0_1.
  rewrite -{1}Hκ0'_1.
  rewrite -assoc.
  rewrite (comm _ κ0_1).
  rewrite -assoc.
  rewrite (comm _ κ0'_1).
  rewrite Hjoin_1.
  rewrite (assoc _ κ').
  rewrite (comm _ κ').
  rewrite -assoc.
  rewrite lft_intersect_union_left_absorb.
  rewrite -Hjoin_1.
  

  rewrite -{2}Hκ0_1.
  rewrite -assoc.
  rewrite -Hjoin_1.
  rewrite -{1}Hκ0_1.
  rewrite (comm _ κ κ0_1).
  rewrite -assoc.
  rewrite -assoc.
  rewrite -Hjoin_1.
  rewrite (comm _ κ0_1).
  rewrite Hκ0'_1.
  rewrite Hjoin_1.
  rewrite comm

  rewrite -Hjoin_1.
  rewrite (comm _ κ0_1).
  rewrite assoc.
  rewrite -Hκ0'_1.
  rewrite assoc.
  rewrite 
  rewrite 
  rewrite -{1}Hκ'0_1.
  rewrite -{1}Hκ0_1 -{1}Hκ'0_1.
  apply (proj2_sig (lft_meet_ex _ _)). 
  intros

(*
Lemma 60. The following inequalities hold in any lattice:
  (i) (x ∧ y) ∨ (x ∧ z) ≤ x ∧ (y ∨ z),
  (ii) x ∨ (y ∧ z) ≤ (x ∨ y) ∧ (x ∨ z),
  (iii) (x ∧ y) ∨ (y ∧ z) ∨ (z ∧ x) ≤ (x ∨ y) ∧ (y ∨ z) ∧ (z ∨ x),
  (iv) (x ∧ y) ∨ (x ∧ z) ≤ x ∧ (y ∨ (x ∧ z)).
*)*)
Lemma lft_disjoint_intersect_l (κ x y : lft) :
    (x ⊓ y ## κ) ↔
    (x ## κ) ∧ (y ## κ).
Proof.
  clear.
  (*rewrite /disjoint /lft_disjoint (*/lft_meet /=*).
  simpl in *.
  (*rewrite !right_id.
  setoid_rewrite (left_id static); try apply _. *)
  split.
  - (*intros (_ & _ & Hxy).*)
    intros Hxy.
    (*pose proof (proj2_sig (lft_meet_ex (x ⊓ y) κ)) as (_ & _ & Hxy').*)
    (*change (proj1_sig (lft_meet_ex (x ⊓ y) κ)) with ((x ⊓ y) ⊔ κ) in Hxy'.
    rewrite Hxy in Hxy'.
    setoid_rewrite (left_id static) in Hxy'; try apply _.*)
    split.
    + rewrite -(left_id _ _ (x ⊔ κ)) -Hxy.
      apply (proj2_sig (lft_meet_ex _ _)).
      { apply lft_intersect_union_incl.
        by rewrite (comm _ x) -lft_union_assoc lft_union_intersect_left_absorb. }
      rewrite lft_union_comm.
      by apply lft_intersect_union_left_absorb.
      (*repeat split; try rewrite right_id; auto.
      intros κ''0 Hx Hκ.
      by apply Hxy; first rewrite -{2}Hx !(comm _ _ y) lft_intersect_assoc.*)
    + rewrite -(left_id _ _ (y ⊔ κ)) -Hxy.
      apply (proj2_sig (lft_meet_ex _ _)).
      { apply lft_intersect_union_incl.
        by rewrite (comm _ x) (comm _ y) -lft_union_assoc lft_union_intersect_left_absorb. }
      rewrite lft_union_comm.
      by apply lft_intersect_union_left_absorb.
      (* repeat split; try rewrite right_id; auto.
      intros κ''0 Hy Hκ.
      by apply Hxy; first rewrite -{2}Hy assoc.*)
  - intros [Hx Hy].
    destruct (decide (((x ⊓ y) ⊔ κ) = x ⊓ (y ⊔ κ))) as [Hmodular|Hnon_modular].
    { rewrite Hy right_id in Hmodular.
      rewrite -Hmodular in Hx.
      by rewrite -lft_union_assoc idemp in Hx. }
      (* (a ∧ c) ∨ b ≠ a ∧ (c ∨ b) *)
      pose proof (lft_modular_ex).
  ∀ κ κ' κ'',
    (κ ⊓ κ') ⊓ κ'' = κ ⊓ κ' →
    ∃ κ0 κ'0, κ ⊓ κ0 = κ ∧ κ' ⊓ κ'0 = κ' ∧ κ0 ⊓ κ'0 = κ0 ⊓ κ''.

      set (z1 := x ⊓ y).
      set (z2 := (x ⊓ y) ⊔ κ).
      set (z3 := x ⊓ (y ⊔ κ)).
      set (z4 := y ⊔ κ).
      set (z5 := y).
      (* If any two of these are identified, so are (x ⊓ y) ⊔ κ and x ⊓ (y ⊔ κ). *)
      rewrite Hy right_id in z3.
      rewrite Hy in z4.
      subst z1.
      subst z5.
      subst z3.
      subst z4.
      subst z2.

      congruence. rewrite rewrite Hmodular.
      rewrite Hy.
    (*
      Modular id: (κ ∧ x) ∨ (κ ∧ y) = κ ∧ (x ∨ (κ ∧ y)).

is equivalent to the condition
   x ≥ z implies that
     (x ∧ y) ∨ z = x ∧ (y ∨ z).

a ∧ (a ∨ b) = a,
a ∧ (b ∨ c) = (c ∧ a) ∨ (b ∧ a)

characterize distributive lattices
    *)
    (* (x ⊓ y) ⊔ κ ≤ (x ⊔ y) ⊔ κ
       (x ⊓ y) ⊔ κ ≤ x ⊔ (y ⊔ κ)
       (x ⊓ y) ⊔ κ ≤ x

       (x ⊓ y) ⊔ κ ≤ (x ⊔ y) ⊔ κ
       (x ⊓ y) ⊔ κ ≤ y ⊔ (x ⊔ κ)
       (x ⊓ y) ⊔ κ ≤ y

       ((κ ∨ x) ∧ y ≤ κ ∨ (x ∧ y)) is equivalent to modularity.
       (κ ⊔ x) ⊓ y ≤ κ ⊔ (x ⊓ y)

       i.e.
         (κ ⊔ x) ⊓ y ≤ κ ⊔ (x ⊓ y).
         static ⊓ y ≤ κ ⊔ (x ⊓ y).
         y ≤ κ ⊔ (x ⊓ y).

         y ≤ κ ⊔ (x ⊓ y).

         y ⊓ (κ ⊔ (y ⊓ x)) = y (modular id⊓tity)

           y ≤ x ⊔ y, and
           x ⊔ y ≤ κ ⊔ y, so
           y ≤ κ ⊔ y, and
           y ⊓ y ≤ κ ⊔ x, so

           x ≤ κ, and
           y ≤ κ, so
           and x ⊓ y ≤ κ ⊔ (x ⊓ y),
           so

         y ≤ κ ⊔ (x ⊓ y).


         y ⊓ (κ ⊔ (x ⊓ y)) = y
    *)
    rewrite -{1}(right_absorb static _ (x ⊔ κ)).
    apply lft_intersect_union_incl.
    rewrite -{1}(right_absorb static _ (x ⊓ y ⊔ κ)).
    apply lft_intersect_union_incl.
    rewrite -{1}(left_absorb static _ κ).
    rewrite -{1}(left_absorb static _ κ).
    rewrite -{1}Hx.
    rewrite -lft_union_assoc.
    rewrite idemp.
    rewrite -{1}Hx.
    rewrite -{1}(right_id _ _ y).
    rewrite -{1}Hy.
    rewrite -.
    rewrite -{1}(left_absorb static _ y).
    rewrite -{1}Hx.
    rewrite -{1}Hy.
    rewrite -{1}(right_absorb static _ (x ⊓ y ⊔ κ)).
    apply lft_intersect_union_incl.

    pose proof (lft_distr_ex x y ((x ⊔ κ) ⊔ (y ⊓ κ))) as Hjoin.
    pose proof (proj2_sig (lft_meet_ex x y)) as (Heq_4 & Heq'_4 & Hmeet_4).
    change (proj1_sig (lft_meet_ex x y)) with (x ⊔ y) in Heq_4, Heq'_4, Hmeet_4.
    pose proof (proj2_sig (lft_meet_ex x κ)) as (Heq_3 & Heq'_3 & Hmeet_3).
    change (proj1_sig (lft_meet_ex x κ)) with (x ⊔ κ) in Heq_3, Heq'_3, Hmeet_3.
    pose proof (Hmeet_3 (x ⊔ y)) as Hz1.
    rewrite {1}(lft_union_comm κ) in Hz1.
    rewrite -lft_union_assoc in Hz1.
    rewrite lft_intersect_union_left_absorb in Hz1.
    rewrite lft_intersect_union_left_absorb in Hz1.

    pose proof (proj2_sig (lft_meet_ex (x ⊓ y) κ)) as (Heq_1 & Heq'_1 & Hmeet_1).
    change (proj1_sig (lft_meet_ex (x ⊓ y) κ)) with ((x ⊓ y) ⊔ κ) in Heq_1, Heq'_1, Hmeet_1.
    rewrite -assoc in Heq_1.
    pose proof (Hmeet_1 (x ⊔ κ)) as Hw1.
    rewrite {1 2}Hx !right_id in Hw1.
    specialize (Hw1 eq_refl eq_refl).
    pose proof (Hmeet_1 (y ⊔ κ)) as Hw2.
    rewrite {1 2}Hy !right_id in Hw2.
    specialize (Hw2 eq_refl eq_refl).

      
    
    rewrite -{1}(right_id _ _ x) in Heq_1.
    rewrite -Hx in Heq_1.
    rewrite (comm _ x) in Heq_1.
    rewrite -assoc in Heq_1.
    rewrite -assoc in Heq_1.

    
    assert ((x ⊔ κ) ⊓ (y ⊔ κ) = x ⊔ κ).
    { rewrite Hy.
      by rewrite right_id. }
    assert ((y ⊔ κ) ⊓ (x ⊔ κ) = y ⊔ κ).
    { rewrite Hx.
      by rewrite right_id. }
    congruence.

    x ⊓ y ⊔ κ = static.
    pose proof (proj2_sig (lft_meet_ex (x ⊓ κ) (y ⊓ κ))) as (Heq_1 & Heq'_1 & Hmeet_1).

    pose proof (lft_distr_ex (x ⊔ κ) (y ⊔ κ) ((x ⊔ κ) ⊔ (y ⊓ κ))) as Hjoin.
    rewrite {1 2 3}Hx {1 2}Hy in Hjoin.
    rewrite !left_id in Hjoin.
    rewrite left_absorb in Hjoin.
    specialize (Hjoin eq_refl) as (κ0 & κ'0 & Hjoin).
    rewrite !left_id in Hjoin.
    destruct Hjoin as (<- & <- & Hjoin).
    pose proof (proj2_sig (lft_meet_ex (x ⊓ κ) (y ⊓ κ))) as (Heq_1 & Heq'_1 & Hmeet_1).
    pose proof (proj2_sig (lft_meet_ex (x ⊓ y) κ)) as (Heq_1 & Heq'_1 & Hmeet_1).
    change (proj1_sig (lft_meet_ex (x ⊓ y) κ)) with ((x ⊓ y) ⊔ κ) in Heq_1, Heq'_1, Hmeet_1.
    rewrite -{1}(right_absorb static _ (x ⊓ y ⊔ κ)).
    specialize (Hmeet_1 ((x ⊓ κ) ⊔ (y ⊓ κ))).
    apply lft_intersect_union_incl.
    apply (proj2_sig (lft_meet_ex _ _)).
    apply 
    (x ⊓ y)).

    symmetry.
    rewrite -{1}(right_id static _ x).
    rewrite -{1}Hx.
    
    rewrite -(right_id static _ κ).
    rewrite -{1}Hx.
    rewrite -{1}(right_id static _ κ).
    rewrite -{1}Hy.
    rewrite lft_intersect_assoc.
    rewrite -{1}(right_absorb static _ (x ⊓ y)).
    apply lft_intersect_union_incl.
    
    rewrite -Hy.
    apply lft_intersect_union_incl.
    apply (proj2_sig (lft_meet_ex _ _)).
    apply lft_intersect_union_incl.
y ⊔ 
    symmetry
    apply (proj2_sig (lft_meet_ex _ _)).
    rewrite -(left_id _ _ static).
    apply (proj2_sig (lft_meet_ex _ _)).
    rewrite -{1}Hx.
    rewrite -{1}Hy.
    symmetry.
    rewrite -(right_id _ _ x).

    apply (proj2_sig (lft_meet_ex _ _)).
    pose proof (proj2_sig (lft_meet_ex x y)) as (_ & _ & Hxy).
    rewrite -Hy in Hx.
    apply (proj2_sig (lft_meet_ex _ _)).
    rewrite Hx.
    
    rewrite /syntactic' (comm _ κ1 κ2) -assoc (assoc _ κ1) (comm _ (lft_intersect κ1 _) κ2') assoc.

    rewrite /disjoint /lft_disjoint /lft_meet /=.
    rewrite !right_id.
    setoid_rewrite (left_id static); try apply _.
    intros [(_ & _ & Hx) (_ & _ & Hy)].
    repeat split; auto.
    intros κ''0 Hxy Hκ.
    destruct (decide (x ⊓ y = static)) as [Hxy_static|Hxy_static].
    { by rewrite Hxy_static left_id in Hxy. }
    destruct (decide (x = static)) as [->|Hx_static].
    { rewrite left_id in Hxy.
      by apply Hy. }
    destruct (decide (y = static)) as [->|Hy_static].
    { rewrite right_id in Hxy.
      by apply Hx. }
    (* assert (x ⊓ y ≠ static) as Hxy_static.
    { by intros Hcontra%lft_intersect_static_L. } *)
    destruct (decide (κ = static)) as [->|Hκ_static].
    { by rewrite left_id in Hκ. }
    pose proof (Hx κ''0).
    (* x ∨ κ = static
       y ∨ κ = static
       (x ∨ κ) ∧ (y ∨ κ) = static
       (x ∧ (y ∨ κ)) ∨ (κ ∧ (y ∨ κ)) = static
       (x ∧ (y ∨ κ)) ∨ (κ ∧ (y ∨ κ)) = static
       (x ∧ y) ∨ (x ∧ κ) ∨ (κ ∧ (y ∨ κ)) = static
       (x ∧ y) ∨ (x ∧ κ) ∨ κ = static
       (x ∧ y) ∨ ((x ∧ κ) ∨ κ) = static
       (x ∧ y) ∨ κ = static

       (x ∨ κ) ∧ (y ∨ κ) = static
       ((x ∨ κ) ∧ y) ∨ ((x ∨ κ) ∧ κ) = static
       ((x ∨ κ) ∧ y) ∨ κ = static
       ((x ∧ y) ∨ (κ ∧ y)) ∨ κ = static
       (x ∧ y) ∨ ((κ ∧ y) ∨ κ) = static
       (x ∧ y) ∨ κ = static

       ((x ∨ κ) ∨ κ) ∧ (y ∨ κ) = static
       (x ∨ κ) ∧ (y ∨ κ) = static
       
       (x ∨ y) ∨ κ ∨ (x ∨ κ) = static

       (x ∧ y) ∨ (x ∧ z) = x ∧ (y ∨ (x ∧ z))
       *)

(* https://en.wikipedia.org/wiki/Riesz_space *)
Lemma lft_intersect_union_distr_r κ κ' κ'' : κ ⊓ (κ' ⊔ κ'') = (κ ⊓ κ') ⊔ (κ ⊓ κ'').
Proof.
  clear.
  (* Modular: (x ∧ y) ∨ (x ∧ z) = x ∧ (y ∨ (x ∧ z)). *)
  
  (*pose proof (proj2_sig (lft_meet_ex κ κ')) as (Heq_7 & Heq'_7 & Hmeet_7).
  change (proj1_sig (lft_meet_ex κ κ')) with (κ ⊔ κ') in Heq_7, Heq'_7, Hmeet_7.*)
  (*pose proof (lft_distr_ex) as Hexample.*)
  pose proof (proj2_sig (lft_meet_ex κ (κ' ⊓ κ''))) as (Heq_6 & Heq'_6 & Hmeet_6).
  change (proj1_sig (lft_meet_ex κ (κ' ⊓ κ''))) with (κ ⊔ (κ' ⊓ κ'')) in Heq_6, Heq'_6, Hmeet_6.
  clear Heq_6 Heq'_6 (*Hexample*).
  (* κ ⊓ κ' ≤ κ'' → ∃ κ0 κ0', κ ≤ κ0 ∧ κ' ≤ κ'0 ∧ κ0 ⊓ κ'0 = κ'' *)
  (*pose proof (proj2_sig (lft_meet_ex κ' κ'')) as (Heq_1 & Heq'_1 & Hmeet_1).
  change (proj1_sig (lft_meet_ex κ' κ'')) with (κ' ⊔ κ'') in Heq_1, Heq'_1, Hmeet_1.*)
  pose proof (proj2_sig (lft_meet_ex (κ ⊓ κ') (κ ⊓ κ''))) as (Heq_2 & Heq'_2 & Hmeet_2).
  change (proj1_sig (lft_meet_ex (κ ⊓ κ') (κ ⊓ κ''))) with ((κ ⊓ κ') ⊔ (κ ⊓ κ''))
    in Heq_2, Heq'_2, Hmeet_2.
  pose proof (lft_distr_ex _ _ _ Heq_2) as (κ0_1 & κ0'_1 & Hκ0_1 & Hκ0'_1 & Hjoin_1).
  pose proof (lft_distr_ex _ _ _ Heq'_2) as (κ0_2 & κ0'_2 & Hκ0_2 & Hκ0'_2 & Hjoin_2).
  clear Heq_2 Heq'_2.
  (*rewrite -(idemp _ ((_ _ _) ⊔ (_ _ _))).
  rewrite -{1}Hjoin_1 -{1}Hjoin_2.
  pose proof (proj2_sig (lft_meet_ex (κ ⊓ κ') (κ ⊓ κ' ⊔ κ ⊓ κ''))) as (Heq_5 & Heq'_5 & Hmeet_5).
  change (proj1_sig (lft_meet_ex (κ ⊓ κ') (κ ⊓ κ' ⊔ κ ⊓ κ''))) with ((κ ⊓ κ') ⊔ (κ ⊓ κ' ⊔ κ ⊓ κ''))
    in Heq_5, Heq'_5, Hmeet_5.
  (*rewrite -{2}Hκ0_2 in Hκ0_1.*)
  rewrite -{1}Hκ0_2.
  rewrite -Hκ0_1.
  rewrite -(idemp _ ((_ _ _) ⊔ (_ _ _))).
  rewrite -{1}Hjoin_1 -{1}Hjoin_2.
  rewrite -Hκ0'_1 -Hκ0'_2.
  rewrite -{1}Hκ0_1 -{1}Hκ0_2.
  rewrite -assoc -assoc.

  r_1.

  rewrite -Hjoin_1.
  rewrite (comm _ κ) -assoc.
  rewrite -Hκ0_2.
  f_equal.

 ∀ κ κ' κ'',
    (κ ⊓ κ') ⊓ κ'' = κ ⊓ κ' →
    ∃ κ0 κ'0, κ ⊓ κ0 = κ ∧ κ' ⊓ κ'0 = κ' ∧ κ0 ⊓ κ'0 = κ''.
*)
  pose proof (Hmeet_2 (κ' ⊔ κ'')) as Hx.
  rewrite -assoc (*Heq_1*)lft_intersect_union_left_absorb in Hx.
  rewrite -assoc (comm _ κ' κ'') lft_intersect_union_left_absorb in Hx.
  specialize (Hx eq_refl eq_refl).
  pose proof (Hmeet_2 (κ ⊔ κ'')) as Hy1.
  rewrite {1 2}(lft_intersect_comm κ) -assoc (lft_intersect_union_left_absorb κ κ'') in Hy1.
  rewrite {1 2}(lft_intersect_comm κ) -assoc (lft_intersect_union_left_absorb κ κ'') in Hy1.
  specialize (Hy1 eq_refl eq_refl).
  pose proof (Hmeet_2 (κ ⊔ κ')) as Hy2.
  rewrite {1 2}(lft_intersect_comm κ) -assoc (lft_intersect_union_left_absorb κ κ') in Hy2.
  rewrite {1 2}(lft_intersect_comm κ) -assoc (lft_intersect_union_left_absorb κ κ') in Hy2.
  specialize (Hy2 eq_refl eq_refl).
  pose proof (Hmeet_2 κ) as Hz.
  rewrite {1 2}(lft_intersect_comm κ) -assoc idemp in Hz.
  rewrite {1 2}(lft_intersect_comm κ) -assoc idemp in Hz.
  specialize (Hz eq_refl eq_refl).
  pose proof (Hmeet_2 (κ ⊓ (κ' ⊔ κ''))) as Hw.
  rewrite assoc {1}(lft_intersect_comm _ κ) -assoc -assoc
          lft_intersect_union_left_absorb assoc idemp in Hw.
  rewrite assoc {1}(lft_intersect_comm _ κ) -assoc -assoc (comm _ κ' κ'')
          lft_intersect_union_left_absorb assoc idemp in Hw.
  specialize (Hw eq_refl eq_refl).
  (*rewrite -Hy1.
  rewrite -Hy2.
  rewrite -assoc.
  rewrite -{2}Heq_1.
  rewrite -{3}Heq'_1.
  rewrite -Hw.
  rewrite {2}(lft_intersect_comm κ) assoc {1}(lft_intersect_comm _ κ).
  rewrite Hx.
  Heq_1 assoc idemp in Hw.
  rewrite {1 2}(lft_intersect_comm κ) -assoc idemp in Hw.


  rewrite (lft_intersect_comm κ).
  apply Hmeet_1.
  rewrite -Hz (lft_intersect_comm _ κ).
  rewrite -Hx.
  
  rewrite -{2}Heq_1.
  rewrite -{2}Heq'_1.
  rewrite -(assoc _ κ') idemp.
  rewrite {1}(lft_intersect_comm κ') -assoc idemp in Hz.
  rewrite 
  rewrite -assoc in Hz.
  { 
  rewrite (lft_intersect_comm _ (κ ⊓ κ'')) in Hz.
  pose proof (Hmeet_2 (κ ⊔ κ'')) as Hy.

  lft_intersect_union_left_absorb in Hy.
  rewrite -Hy.
  rewrite Heq'_2 in Hy.
  Heq_1 in Hx.

  rewrite -Hx.
  f_equal.
  rewrite comm in Hx.
  rewrite -{1}Heq_2.
  specialize (Hmeet_2 κ).*)*)
(*Qed.*)
 Admitted.

(*Lemma lft_union_intersect_distr_r κ κ' κ'' : κ ⊔ (κ' ⊓ κ'') = (κ ⊔ κ') ⊓ (κ ⊔ κ'').
Proof.
  clear.
  rewrite -lft_intersect_comm.
  pose proof (proj2_sig (lft_meet_ex κ (κ' ⊓ κ''))) as (Heq_1 & Heq'_1 & Hmeet_1).
  change (proj1_sig (lft_meet_ex κ (κ' ⊓ κ''))) with (κ ⊔ (κ' ⊓ κ'')) in Heq_1, Heq'_1, Hmeet_1.
  pose proof (lft_distr_ex _ _ _ Heq'_1) as (κ0_1 & κ0'_1 & Hκ0_1 & Hκ0'_1 & Hjoin_1).
  (*pose proof (lft_distr_ex _ _ _ Heq'_2) as (κ0_2 & κ0'_2 & Hκ0_2 & Hκ0'_2 & Hjoin_2).*)
  rewrite -(lft_union_intersect_left_absorb κ0_1 κ') in Hjoin_1.
  rewrite (lft_intersect_comm κ0_1) in Hjoin_1.
  rewrite Hκ0_1 in Hjoin_1.
  rewrite -(lft_union_intersect_left_absorb κ0'_1 κ'') in Hjoin_1.
  rewrite (lft_intersect_comm κ0'_1) in Hjoin_1.
  rewrite Hκ0'_1 in Hjoin_1.
  clear Heq_1 Heq'_1.
  (*rewrite -{1}Heq'_1.
  rewrite -Hjoin_1.*)
  pose proof (proj2_sig (lft_meet_ex κ (κ' ⊓ κ''))) as (Heq_1 & Heq'_1 & Hmeet_1).
  change (proj1_sig (lft_meet_ex κ (κ' ⊓ κ''))) with (κ ⊔ (κ' ⊓ κ'')) in Heq_1, Heq'_1, Hmeet_1.
  clear -Hjoin_1.
  pose proof (Hmeet_1 ((κ ⊔ κ') ⊓ (κ' ⊔ κ''))) as Hx1.
  pose proof (Hmeet_1 ((κ ⊔ κ') ⊓ (κ' ⊔ κ''))) as Hx1.
  rewrite lft_intersect_union_left_absorb in Hx1.
(* pose proof (proj2_sig (lft_meet_ex κ κ')) as (Heq_2 & Heq'_2 & Hmeet_2).
  change (proj1_sig (lft_meet_ex κ κ')) with (κ ⊔ κ') in Heq_2, Heq'_2, Hmeet_2.
  pose proof (proj2_sig (lft_meet_ex κ κ'')) as (Heq_3 & Heq'_3 & Hmeet_3).
  change (proj1_sig (lft_meet_ex κ κ'')) with (κ ⊔ κ'') in Heq_3, Heq'_3, Hmeet_3.
  clear Heq_1 Heq'_1.
  clear Heq_2 Heq'_2.
  clear Heq_3 Heq'_3. *)
Qed.*)

(*Global Instance lft_union_assoc : Assoc (A := lft) eq (⊔).
Proof.
  intros x y z.
  pose proof (proj2_sig (lft_meet_ex x (y ⊔ z))) as (Heq_1 & Heq'_1 & Hmeet_1).
  change (proj1_sig (lft_meet_ex x (y ⊔ z))) with (x ⊔ (y ⊔ z)) in Heq_1, Heq'_1, Hmeet_1.
  pose proof (proj2_sig (lft_meet_ex (x ⊔ y) z)) as (Heq_2 & Heq'_2 & Hmeet_2).
  change (proj1_sig (lft_meet_ex (x ⊔ y) z)) with ((x ⊔ y) ⊔ z) in Heq_2, Heq'_2, Hmeet_2.
  pose proof (proj2_sig (lft_meet_ex x y)) as (Heq_3 & Heq'_3 & Hmeet_3).
  change (proj1_sig (lft_meet_ex x y)) with (x ⊔ y) in Heq_3, Heq'_3, Hmeet_3.
  pose proof (proj2_sig (lft_meet_ex y z)) as (Heq_4 & Heq'_4 & Hmeet_4).
  change (proj1_sig (lft_meet_ex y z)) with (y ⊔ z) in Heq_4, Heq'_4, Hmeet_4.
  clear Heq_1 Heq'_1.
  clear Heq_2 Heq'_2.
  clear Heq_3 Heq'_3.
  clear Heq_4 Heq'_4.
  specialize (Hmeet_1 ((x ⊔ y) ⊔ z)).
  specialize (Hmeet_2 (x ⊔ (y ⊔ z))).
  specialize (Hmeet_4 ((x ⊔ y) ⊔ z)).
  
  rewrite -{1}Heq_1.
  rewrite -{1}Heq_2.

  simpl in *.

  rewrite /join /lft_union.
  rewrite -{1}(lft_intersect_union_left_absorb x z).
  Set Printing All.
  rewrite -{3}(lft_intersect_union_left_absorb z x).
  rewrite (lft_intersect_comm _ z).
  rewrite (comm _ x _).
  f_equal.
  rewrite -{3}(lft_intersect_union_left_absorb z x).
  rewrite -{2}(lft_union_intersect_left_absorb z y).
  rewrite -lft_intersect_assoc.
  rewrite lft_union_comm.
  rewrite /join /lft_union.
  simpl.
  (*pose proof (proj2_sig (lft_meet_ex y z)) as (Heq_1 & Heq'_1 & Hmeet_1).*)
  pose proof (proj2_sig (lft_meet_ex x (proj1_sig (lft_meet_ex y z))))
    as (Heq_1 & Heq'_1 & Hmeet_1).
  pose proof (proj2_sig (lft_meet_ex (proj1_sig (lft_meet_ex x y)) z))
    as (Heq_2 & Heq'_2 & Hmeet_2).
  simpl in *.
  specialize (Hmeet_2 (proj1_sig (lft_meet_ex x (proj1_sig (lft_meet_ex y z))))).
  specialize (Hmeet_2 Heq_2).
  specialize (Hmeet_1 _ Heq'_2 Heq_2).

  pose proof (proj2_sig (lft_meet_ex y x)) as (Heq_2 & Heq'_2 & Hmeet_2).
  specialize (Hmeet_2 (proj1_sig (lft_meet_ex x y)) Heq'_1 Heq_1).
  specialize (Hmeet_1 (proj1_sig (lft_meet_ex y x)) Heq'_2 Heq_2).
  by rewrite -{1}Hmeet_1 -{2}Hmeet_2 {1}lft_intersect_comm.
Qed.


rewrite /LeftAbsorb.
intros y.
simpl.
= x. → LeftAbsorb eq z lft_intersect.
 intros Hx.
 intros ?.
  x ∨ (x ∧ y) = 

Lemma lft_disjoint_intersect_l κ x y :
    (x ⊓ y ## κ) ↔
    (x ## κ) ∧ (y ## κ).
Proof.
  clear.
  (* rewrite /disjoint /lft_disjoint /lft_meet /=.
  rewrite !right_id.
  setoid_rewrite (left_id static); try apply _. *)
  split.
  - intros (_ & _ & Hxy).
    split.
    + repeat split; try rewrite right_id; auto.
      intros κ''0 Hx Hκ.
      by apply Hxy; first rewrite -{2}Hx !(comm _ _ y) lft_intersect_assoc.
    + repeat split; try rewrite right_id; auto.
      intros κ''0 Hy Hκ.
      by apply Hxy; first rewrite -{2}Hy assoc.
  - rewrite /disjoint /lft_disjoint /lft_meet /=.
    rewrite !right_id.
    setoid_rewrite (left_id static); try apply _.
    intros [(_ & _ & Hx) (_ & _ & Hy)].
    repeat split; auto.
    intros κ''0 Hxy Hκ.
    destruct (decide (x ⊓ y = static)) as [Hxy_static|Hxy_static].
    { by rewrite Hxy_static left_id in Hxy. }
    destruct (decide (x = static)) as [->|Hx_static].
    { rewrite left_id in Hxy.
      by apply Hy. }
    destruct (decide (y = static)) as [->|Hy_static].
    { rewrite right_id in Hxy.
      by apply Hx. }
    (* assert (x ⊓ y ≠ static) as Hxy_static.
    { by intros Hcontra%lft_intersect_static_L. } *)
    destruct (decide (κ = static)) as [->|Hκ_static].
    { by rewrite left_id in Hκ. }
    pose proof (Hx κ''0).
    (* x ∨ κ = static
       y ∨ κ = static
       (x ∨ κ) ∧ (y ∨ κ) = static
       (x ∧ (y ∨ κ)) ∨ (κ ∧ (y ∨ κ)) = static
       (x ∧ (y ∨ κ)) ∨ (κ ∧ (y ∨ κ)) = static
       (x ∧ y) ∨ (x ∧ κ) ∨ (κ ∧ (y ∨ κ)) = static
       (x ∧ y) ∨ (x ∧ κ) ∨ κ = static
       (x ∧ y) ∨ ((x ∧ κ) ∨ κ) = static
       (x ∧ y) ∨ κ = static

       (x ∨ κ) ∧ (y ∨ κ) = static
       ((x ∨ κ) ∧ y) ∨ ((x ∨ κ) ∧ κ) = static
       ((x ∨ κ) ∧ y) ∨ κ = static
       ((x ∧ y) ∨ (κ ∧ y)) ∨ κ = static
       (x ∧ y) ∨ ((κ ∧ y) ∨ κ) = static
       (x ∧ y) ∨ κ = static

       ((x ∨ κ) ∨ κ) ∧ (y ∨ κ) = static
       (x ∨ κ) ∧ (y ∨ κ) = static
       
       (x ∨ y) ∨ κ ∨ (x ∨ κ) = static

       (x ∧ y) ∨ (x ∧ z) = x ∧ (y ∨ (x ∧ z))
       *)
    apply H.
    done.
    contradiction Hκ_static.
    apply Hx.
    rewrite -Hκ in Hx.
    pose proof (lft_union (x ⊓ y) κ) as (κ''1 & Heq_κ''1 & Heq'_κ''1 & Hmeet).
    pose proof (Hx κ''1) as Ha.

    pose proof (Hx κ''0) as Ha.
    pose proof (Hy κ''0) as Hb.
    rewrite Hκ in Ha Hb.
    pose proof (lft_union (x ⊓ y) κ) as (κ''1 & Heq_κ''1 & Heq'_κ''1 & Hmeet).
    pose proof (Hx _ Hxy).
    pose proof (Hx _ Heq_κ''1).

    pose proof (Hy κ''0) as Hb.
    rewrite Hκ in Ha Hb.
    rewrite -(idemp _ κ''0).
    rewrite {1}(Hx κ''0).
    rewrite {1}(Hy κ''0).
    by rewrite left_id.
    
    pose proof (Hx κ''0).
    rewrite -H; first done.
    rewrite -Hy
    by apply Hxy; first rewrite -{2}Hx !(comm _ _ y) lft_intersect_assoc.
      
    
    intros (_ & _ & ?).
  set_solver+ by (rewrite right_id; eauto using lft_intersect_static_L).
Qed.*)

Lemma lft_intersect_inj_1' (κ x y : lft) :
    (κ ## x) →
    (κ ## y) →
    (κ ⊓ x) = (κ ⊓ y) →
    x = y.
Proof.
  clear.
  rewrite /disjoint /lft_disjoint /=. (*/lft_meet /= !right_id.
  setoid_rewrite (left_id static); try apply _.*)
  (*intros (_&_&Hκx) (_&_&Hκy) Heq.*)
  intros Hκx Hκy Heq.
  (*rewrite -(lft_intersect_union_left_absorb κ x) in Heq.
  rewrite Heq in Hκx.
  pose proof (lft_union κ (x ⊓ y)) as (κ'' & Heq_κ'' & Heq'_κ'' & Hmeet).
  rewrite -Heq in Heq'_κ''.
  
  set_solver by (rewrite right_id).*)
(*Qed.*)
Admitted.


(*Lemma lft_disjoint_intersect_l κ x y :
    (x ⊓ y ## κ) ↔
    (x ## κ) ∧ (y ## κ).
Proof.
  clear.
  rewrite /disjoint /lft_disjoint /lft_meet /=.
  rewrite !right_id.
  setoid_rewrite (left_id static); try apply _.
  split.
  - intros (_ & _ & Hxy).
    split.
    + repeat split; auto.
      intros κ''0 Hx Hκ.
      by apply Hxy; first rewrite -{2}Hx !(comm _ _ y) lft_intersect_assoc.
    + repeat split; auto.
      intros κ''0 Hy Hκ.
      by apply Hxy; first rewrite -{2}Hy assoc.
  - intros [(_ & _ & Hx) (_ & _ & Hy)].
    repeat split; auto.
    intros κ''0 Hxy Hκ.
    pose proof (Hx κ''0) as Ha.
    pose proof (Hy κ''0) as Hb.
    rewrite Hκ in Ha Hb.

    pose proof (Hy κ''0) as Hb.
    rewrite Hκ in Ha Hb.
    rewrite -(idemp _ κ''0).
    rewrite {1}(Hx κ''0).
    rewrite {1}(Hy κ''0).
    by rewrite left_id.
    
    pose proof (Hx κ''0).
    rewrite -H; first done.
    rewrite -Hy
    by apply Hxy; first rewrite -{2}Hx !(comm _ _ y) lft_intersect_assoc.
      
    
    intros (_ & _ & ?).
  set_solver+ by (rewrite right_id; eauto using lft_intersect_static_L).
Qed.*)

(*Lemma lft_intersect_inj_1' κ x y :
    (κ ## x) →
    (κ ## y) →
    (κ ⊓ x) = (κ ⊓ y) →
    x = y.
Proof.
  rewrite /disjoint /lft_disjoint /lft_meet /= !right_id.
  setoid_rewrite (right_id static); try apply _.
  intros Hκx Hκy Heq.
  
  set_solver by (rewrite right_id).
Qed.
  naive_solver. Qed.*)

(*  Axiom lft_disjoint_intro :
    ∀ κ κ',
    (∀ κ'', κ ⊑₀ κ'' → κ' ⊑₀ κ'' → static ⊑₀ κ'') →
    κ ## κ'.  
(1).[κ] -∗ ⌜∀ n n' κ', κ' ≠ static → (Pos.iter_op lft_intersect n κ ⊑₀ Pos.iter_op lft_intersect n' κ' → (n' ≤ n)%positive)
    *)
  
Axiom lft_create_strong' :
  ∀ {Σ : gFunctors} {H : invG Σ} {lftG : lftG Σ} (G : lft) (E : coPset),
  ↑lftN ⊆ E →
  lft_ctx ={E}=∗ ∃ κ : lft, ⌜G ## κ⌝ ∧ (1).[κ] ∗ □ ((1).[κ] ={↑lftN,∅}▷=∗ [†κ]).

(*Axiom lft_tok_disj κ1 κ2 :
  ∃ κcomp κmeet, κcomp ⊓ κmeet = κ1 ∧ κmeet ⊓ κ1 = κ1 ∧ kmeet ⊓ κ2 = κ2 ⊓ κmeet ∧ κcomp ## kmeet*)

  Lemma lft_tok_sep'_2 `{lftG Σ} κ1 κ2 :
    ∃ κ2', κ1 ⊓ κ2' = κ1 ⊓ κ2 ∧ κ2 ⊓ κ2' = κ2 ∧ κ1 ## κ2' ∧
    (∀ q, ((q).[κ1 ⊓ κ2])%I ≡ ((q).[κ1] ∗ (q).[κ2'])%I).
  Proof.
    exists κ2.
    split; first (*by rewrite idemp*)done.
    split; first by rewrite idemp.
    split; first admit.
    intros q.
    by rewrite -lft_tok_sep.
  Admitted.

  Lemma lft_tok_sep' `{lftG Σ} q κ1 κ2 :
    (q).[κ1] -∗
    (q).[κ2] -∗
    (q).[κ1 ⊓ κ2] ∗
    ((q).[κ1 ⊓ κ2] -∗ (q).[κ1] ∗ (q).[κ2]).
  Proof.
    (*destruct (lft_tok_sep'_2 κ1 κ2) as [κ2' [Heq2_ [Heq2'_ Hequiv2_]]].
    destruct (lft_tok_sep'_2 κ2 κ1) as [κ2'' [Heq2_' [Heq2'_' Hequiv2_']]].
    iIntros "Hκ1 Hκ2".
    rewrite {1}Hequiv2_.
    rewrite lft_intersect_comm.
    rewrite {1}Hequiv2_'.
    
    rewrite Heq2_.
    rewrite -{1}Heq2_.
    destruct (lft_tok_sep'_2 κ2 κ1) as [κ2'' [Heq2_' [Heq2'_' Hequiv2_']]].
    rewrite -{2}Heq2_.
    rewrite Hequiv2_'.
    destruct (lft_tok_sep'_2 κ2 κ1) as [κ1' [Heq1 [Heq1' Hequiv1]]].
    (*rewrite (lft_intersect_comm κ1 κ2).*)
    destruct (lft_tok_sep'_2 κ1 κ2') as [κ2'' [Heq2 [Heq2' Hequiv2]]].
    pose proof (lft_intersect_inj_1' _ _ _ Heq' Heq2').
    pose proof (lft_disjoint_intersect_l κ1 κ2' κ2'').
    rewrite Heq2 in H4.
    rewrite -{1}Heq.
    rewrite Hequiv2.
    iCombine 
    rewrite Hequiv.

    rewrite (lft_intersect_comm κ2 κ2').
    rewrite -{1}Heq.
    rewrite (lft_intersect_comm κ2 κ2').
    rewrite Hequiv2.
    rewrite -Heq2.
    rewrite -lft_intersect_assoc.
    rewrite -
    rewrite (lft_intersect_comm κ2 κ2'').

    rewrite -Hequiv.
    iFrame "Hκ2".
    rewrite -{1}Heq.
    rewrite (lft_intersect_comm κ2 κ2').
    rewrite Hequiv2.
    pose proof (lft_intersect_inj_1' _ _ _ Heq' Heq2').
    rewrite -Heq.
    eapply (lft_disjoint_intersect_l _ _ _) in Heq'.
    assert (κ1 ⊓ (κ2 ⊓ κ2') = κ1 ⊓ κ2).
    rewrite -Heq in Hequiv.
    rewrite -{1}Heq.
    destruct (
      in "Hκ2".
    rewrite -lft_tok_sep.
    by iIntros "[$ $] $ $".*)
  Admitted.

(*Global Instance lft_incl_syntactic_semantic : subrelation (λ κ κ', κ = κ ⊓ κ')%I (λ κ κ', κ ⊑ κ')%I.
Proof.
  intros x y Hxy.
  rewrite Hxy.
  by apply lft_intersect_incl_r.
  (*intros x y [z Hxy].
  rewrite -Hxy.
  by apply lft_intersect_incl_r.*)
Qed.*)

Lemma lft_disjoint_static_l (*`{lftG Σ}*) κ : static ## κ.
Proof using H Σ.
  (*clear -lftG0.*)
  destruct (lft_tok_sep'_2 static κ) as (κ0&Heq&_&Hdiff&_).
  rewrite !left_id in Heq.
  congruence.
Qed.
(*Global Arguments lft_disjoint_static_l {_} _.*)

Lemma lft_disjoint_static_r (*`{lftG Σ}*) κ : κ ## static.
Proof using H Σ.
  (*clear -lftG0.*)
  rewrite /disjoint /lft_disjoint lft_union_comm.
  by apply lft_disjoint_static_l.
Qed.
(*Global Arguments lft_disjoint_static_l {_} _.*)

Lemma lft_tok_sep_disjoint κ1 κ2 : κ1 ## κ2 → ∀ q, ((q).[κ1] ∗ (q).[κ2])%I ≡ (q).[κ1 ⊓ κ2]%I.
Proof.
  intros Hdisj.
  destruct (lft_tok_sep'_2 κ1 κ2) as (κ0_ & Heq_ & _ & Heq'_ & Hequiv_).
  symmetry in Heq_.
  by pose proof (lft_intersect_inj_1' _ _ _ Hdisj Heq'_ Heq_) as <-.
Qed.

Definition syntactic' (κ κ' : lft) :=
  κ ⊑ κ'.

Lemma lft_intersect_incl_syntactic'_l κ κ' : syntactic' (κ ⊓ κ') κ.
Proof.
  by apply msl_meet_incl_l.
Qed.

Lemma lft_intersect_incl_syntactic'_r κ κ' : syntactic' (κ ⊓ κ') κ'.
Proof.
  by apply msl_meet_incl_r.
Qed.

Lemma lft_incl_syntactic'_refl κ : syntactic' κ κ.
Proof.
  reflexivity.
Qed.

Lemma lft_incl_syntactic'_trans κ κ' κ'' :
  syntactic' κ κ' → syntactic' κ' κ'' → syntactic' κ κ''.
Proof.
  by transitivity κ'.
Qed.

Lemma lft_syntactic'_intersect_mono κ1 κ1' κ2 κ2' :
  syntactic' κ1 κ1' → syntactic' κ2 κ2' → syntactic' (κ1 ⊓ κ2) (κ1' ⊓ κ2').
Proof.
  intros Hx Hy.
  apply msl_incl_glb.
  - by transitivity κ1; first by apply lft_intersect_incl_syntactic'_l.
  - by transitivity κ2; first by apply lft_intersect_incl_syntactic'_r.
Qed.

Lemma lft_incl_syntactic'_glb κ κ' κ'' :
  syntactic' κ κ' → syntactic' κ κ'' → syntactic' κ (κ' ⊓ κ'').
Proof.
  by apply msl_incl_glb.
Qed.

Lemma lft_incl_syntactic'_static κ : syntactic' κ static.
Proof.
  by rewrite /syntactic' /sqsubseteq /msl_incl /meet /msl_meet /= lft_intersect_right_id.
Qed.

Lemma lft_incl_syntactic'_anti_symm κ κ' : syntactic' κ κ' → syntactic' κ' κ → κ = κ'.
Proof.
  apply anti_symm; try apply _.
Qed.

Lemma lft_union_incl_syntactic'_l κ κ' : syntactic' κ (κ ⊔ κ').
Proof.
  apply lft_intersect_union_incl.
  by rewrite (comm _ _ κ') -lft_union_assoc idemp.
Qed.

Lemma lft_union_incl_syntactic'_r κ κ' : syntactic' κ' (κ ⊔ κ').
Proof.
  apply lft_intersect_union_incl.
  by rewrite  -lft_union_assoc idemp.
Qed.

Lemma lft_incl_syntactic'_lub κ κ' κ'' :
  syntactic' κ κ'' → syntactic' κ' κ'' → syntactic' (κ ⊔ κ') κ''.
Proof.
  rewrite /syntactic' /sqsubseteq /msl_incl !lft_intersect_union_incl lft_union_assoc.
  intuition congruence.
Qed.

Lemma lft_syntactic'_union_mono κ1 κ1' κ2 κ2' :
  syntactic' κ1 κ1' → syntactic' κ2 κ2' → syntactic' (κ1 ⊔ κ2) (κ1' ⊔ κ2').
Proof.
  intros Hx Hy.
  apply lft_incl_syntactic'_lub.
  - by transitivity κ1'; last by apply lft_union_incl_syntactic'_l.
  - by transitivity κ2'; last by apply lft_union_incl_syntactic'_r.
Qed.

Axiom lft_union_tok :
  ∀ `{lftG Σ} q (κ κ' : lft),
  ((q).[κ] -∗ (q).[κ ⊔ κ'] ∗ ((q).[κ ⊔ κ'] -∗ (q).[κ]))%I.


Lemma lft_incl_syntactic'_acc q κ κ' :
  syntactic' κ κ' →
  (q).[κ] -∗ (q).[κ'] ∗ ((q).[κ'] -∗ (q).[κ]).
Proof.
  iIntros (Hκ') "Hκ".
    (*rewrite -(lft_incl_syntactic'_glb
                (κ ⊓ κ'') κ' κ''
                (lft_incl_syntactic'_trans _ _ _ (lft_intersect_incl_syntactic'_l _ _) Hκ')
                (lft_intersect_incl_syntactic'_r _ _)).*)
    unfold syntactic' in Hκ'.
    unfold sqsubseteq, msl_incl in Hκ'.
    apply lft_intersect_union_incl in Hκ'.
    rewrite Hκ'.
    rewrite (lft_union_comm κ').
    iDestruct (lft_union_tok _ _ κ' with "Hκ") as "[$ Hclose]".
    iIntros "Hκ".
    by iApply "Hclose".
Qed.

(*Definition stronger0 κ κ' :=
 (□ ((∀ q, (q).[κ] ={↑lftN}=∗ (q).[κ'] ∗ (q.[κ'] ={↑lftN}=∗ q.[κ])) ∗ ([†κ'] ={↑lftN}=∗ [†κ])))%I. *)
(* Definition stronger0 κ κ' :=
  (□ ((∀ κ'' (*(_ : κ = static ∨ κ'' ≠ static) *)(*(_ : syntactic' κ κ'')*) q,
                (q).[κ ⊓ κ''] ={↑lftN}=∗ (q).[κ' ⊓ κ''] ∗ (q.[κ' ⊓ κ''] ={↑lftN}=∗ q.[κ ⊓ κ''])) ∗
     ([†κ'] ={↑lftN}=∗ [†κ])))%I.  *)
Definition stronger0 (*`{lftG Σ, invG Σ}*) κ κ' :=
  (□ ((∀ κ'' (*(_ : κ' ## κ'')*) q q',
          (q + q').[κ (*⊓*)⊔ κ''] ={↑lftN}=∗ (q).[κ' (*⊓*)⊔ κ''] ∗
          (q.[κ' (*⊓*)⊔ κ''] ={↑lftN}=∗ (q + q').[κ (*⊓*)⊔ κ''])) ∗
     ([†κ'] ={↑lftN}=∗ [†κ])) : iProp Σ)%I. 
(*Global Arguments stronger0 _ _ _.*)

(*Lemma lft_incl_syntactic_stronger0 κ κ' : κ ⊓ κ' = κ → stronger0 κ κ'.
Proof.
  iIntros (<-) "!#".
  iSplitL.
  - iIntros (q) "Hκ !>".
    rewrite lft_intersect_comm.
    iDestruct (lft_tok_sep'_2 with "Hκ") as "[$ Hclose]".
    iIntros "Hκ' !>".
    by iApply "Hclose".
  - rewrite -lft_dead_or.
    auto.
Qed.*)

Lemma lft_incl_stronger0_semantic (*`{lftG Σ, invG Σ}*) κ κ' :
  stronger0 κ κ' -∗ κ ⊑ κ'.
Proof.
  clear.
  rewrite -lft_incl_intro.
  iIntros "[#Hincl #$] !#".
  iIntros (q) "Hκ".
  iExists (q / 2)%Qp.
  iSpecialize ("Hincl" $! (lft_intersect κ κ') (q / 2)%Qp (q / 2)%Qp).
  (*iSpecialize ("Hincl" $! static (*(lft_disjoint_static_r κ')*) (*(lft_incl_syntactic'_static _)*) (q / 2)%Qp (q/2)%Qp).
  rewrite !right_id Qp_div_2.*)
  rewrite {2 3}(comm _ κ κ') !lft_union_intersect_left_absorb Qp_div_2.
  by iApply "Hincl".
  (*destruct (decide (κ = static)) as [->|Hκ_static].
  { iSpecialize ("Hincl" $! static (or_introl (eq_refl _)) (lft_incl_syntactic'_refl _)).
    rewrite right_id.
    by iApply "Hincl". }
  iSpecialize ("Hincl" $! κ with "[%]"); first auto.
  iMod ("Hincl" $! (lft_incl_syntactic'_refl _) with "Hκ") as "[Hκ Hclose]".
  destruct (lft_tok_sep'_2 κ' κ) as (κ0_ & _ & _ & ->).
  iDestruct "Hκ" as "[$ Hκ]".
  iIntros "!> Hκ'".
  iApply "Hclose".
  iFrame.*)
Qed.

Lemma lft_incl_syntactic'_stronger0 κ κ' : syntactic' κ κ' → stronger0 κ κ'.
Proof.
  iIntros (Hκ') "!#".
  iSplitL.
  - iIntros (κ'' (*Hκ''*) q q').
    (*rewrite -(lft_incl_syntactic'_glb
                (κ ⊓ κ'') κ' κ''
                (lft_incl_syntactic'_trans _ _ _ (lft_intersect_incl_syntactic'_l _ _) Hκ')
                (lft_intersect_incl_syntactic'_r _ _)).*)
    unfold syntactic' in Hκ'.
    unfold sqsubseteq, msl_incl in Hκ'.
    apply lft_intersect_union_incl in Hκ'.
    rewrite Hκ'.
    rewrite -lft_union_assoc.
    rewrite (lft_union_comm κ').
    iIntros "[Hκ $]".
    iDestruct (lft_union_tok _ _ κ' with "Hκ") as "[$ Hclose]".
    iIntros "!> Hκ".
    by iApply "Hclose".
    (*auto.
    pose proof (lft_intersect_modular_ex).
    apply lft_intersect_union_incl in Hκ'.
    rewrite -Hκ'.
/modu
    rewrite -((lft_syntactic'_intersect_mono κ κ' κ'' κ'' Hκ' (lft_incl_syntactic'_refl _))).
    rewrite -assoc (comm _ κ' κ'') (assoc _ κ'' κ'') idemp (comm _ κ).
    destruct (lft_tok_sep'_2 (κ'' ⊓ κ') κ) as (κ0_ & _ & _ & _ & ->).
    iIntros "[[$ $] $] !>".
    auto.*)
    (*rewrite -H3.
    pose proof (lft_incl_syntactic'_glb (κ ⊓ κ'') _ Hκ').
    rewrite -(idemp _ κ'').
    rewrite -((lft_syntactic'_intersect_mono κ κ' κ'' κ'' Hκ' (lft_incl_syntactic'_refl _))).
    rewrite (lft_syntactic'_intersect_mono κ κ' κ'' κ'' Hκ' (lft_incl_syntactic'_refl _)) comm.
    rewrite -(lft_incl_syntactic'_glb κ κ' κ'' Hκ' Hκ'') comm.
    destruct (lft_tok_sep'_2 (κ' ⊓ κ'') κ) as (κ0_ & _ & _ & ->).
    iIntros "[$ $] !>".
    auto.*)
    (*iIntros "Hκ'".
    by iApply H
      as <-.
    rewrite /syntactic' in H3.
    iIntros (κ'' [->|Hκ''_static] Hκ'' q) "Hκ !>".
  (*iIntros (<-) "!#".*)
  iSplitL.
  - rewrite /syntactic'.
    iIntros (κ'' Hincl q) "Hκ !>".
    rewrite lft_intersect_comm.
    (*iDestruct (lft_tok_sep'_2 with "Hκ") as "[$ Hclose]".
    iIntros "Hκ' !>".
    by iApply "Hclose". *) *)
  - rewrite -Hκ' -lft_dead_or.
    auto.
Qed.

Lemma lft_incl_syntactic'_semantic κ κ' : syntactic' κ κ' → (κ ⊑ κ')%I.
Proof.
  iIntros (Hincl).
  iApply lft_incl_stronger0_semantic.
  by iApply lft_incl_syntactic'_stronger0.
Qed.

Lemma lft_intersect_incl_stronger0_l κ κ' : stronger0 (κ ⊓ κ') κ.
Proof.
  iApply lft_incl_syntactic'_stronger0.
  by apply lft_intersect_incl_syntactic'_l.
Qed.

Lemma lft_intersect_incl_stronger0_r κ κ' : stronger0 (κ ⊓ κ') κ'.
Proof.
  iApply lft_incl_syntactic'_stronger0.
  by apply lft_intersect_incl_syntactic'_r.
Qed.

Lemma lft_incl_stronger0_refl κ : stronger0 κ κ.
Proof.
  iApply lft_incl_syntactic'_stronger0.
  by apply lft_incl_syntactic'_refl.
Qed.

Lemma lft_intersect_acc' κ κ' q q' :
  q.[κ] -∗ q'.[κ'] -∗ ∃ q'', q''.[κ ⊓ κ'] ∗ (q''.[κ ⊓ κ'] -∗ q.[κ] ∗ q'.[κ']).
Proof.
  destruct (Qp_lower_bound q q') as (qq & q0 & q'0 & -> & ->).
  iIntros "[Hκ Hκ0] [Hκ' Hκ'0]".
  iExists qq.
  iIntros "{$Hκ0 $Hκ'0}".
  by iApply (lft_tok_sep' with "Hκ Hκ'").
  (*iDestruct (lft_tok_sep' with "Hκ Hκ'").
  destruct (lft_tok_sep'_2 κ κ') as (κ0 & Heq0 & _ & Heq).
  destruct (lft_tok_sep'_2 κ' κ0) as (κ0' & _ & _ & Heq').
  rewrite -{1}Heq0.
  rewrite Heq.
  rewrite Heq'.
  rewrite H3
  iExists qq. rewrite -lft_tok_sep.
  iDestruct "Hκ" as "[$$]". iDestruct "Hκ'" as "[$$]". auto.*)
Qed.

Require Import QArith Qcanon.
Require Import Lqa Psatz RingMicromega QMicromega QArith QArith.Qround.

(*Lemma lft_stronger0_intersect_mono κ1 κ1' κ2 κ2' :
  stronger0 κ1 κ1' -∗ stronger0 κ2 κ2' -∗ stronger0 (κ1 ⊓ κ2) (κ1' ⊓ κ2').
Proof.
  iIntros "#[H1 H1dead] #[H2 H2dead] !#".
  iSplitL.
  - iIntros (κ0 Hdisj q q') "Hκ".
    rewrite -assoc.
    replace (q + q')%Qp with ((q + (q' / 2)%Qp) + (q' / 2)%Qp)%Qp; last first.
    { by rewrite -Qp_plus_assoc Qp_div_2. }
    rewrite -(lft_tok_sep_disjoint _ _ Hdisj).
    apply lft_disjoint_intersect_l in Hdisj as [Hdisj1 Hdisj2].
    destruct (lft_tok_sep'_2 κ1 κ2) as (κ2_0 & Heq_ & Heq'_ & Hequiv_).

    destruct (lft_tok_sep'_2).
    iMod ("H1" $! _ Hdisj1 with "Hκ") as "[Hκ' Hclose]".
    rewrite (comm _ κ2) assoc (comm _ _ κ2).
    iMod ("H2" with "Hκ'") as "[Hκ'' Hclose']".
    rewrite (assoc _ κ2') (comm _ κ2' κ1').
    iFrame "Hκ''".
    iIntros "!> Hκ''".
    iMod ("Hclose'" with "Hκ''").
    by iApply "Hclose".
    (*destruct (lft_tok_sep'_2 κ1 κ2) as (κ2_0 & Heq_ & Heq'_ & Hequiv_).
    rewrite {1}Hequiv_.
    destruct (lft_tok_sep'_2 κ1 κ2_0) as (κ1_0 & Heq_' & Heq'_' & Hequiv_').
    rewrite -{4}Heq_'.
    iDestruct (lft_intersect_s
    iMod ("H1" with "Hκ") as "[Hκ' Hclose]".
    iMod ("H2" with "Hκ'") as "[$ Hclose']".
    iIntros "!> Hκ''".
    iMod ("Hclose'" with "Hκ''").
    by iApply "Hclose".*)
  - iIntros "Hκ'".
    rewrite -!lft_dead_or.
    iDestruct "Hκ'" as "[Hκ'|Hκ']".
    { iLeft. by iApply "H1dead". }
    iRight. by iApply "H2dead".
Qed.*)

Lemma lft_incl_stronger0_trans κ κ' κ'' : stronger0 κ κ' -∗ stronger0 κ' κ'' -∗ stronger0 κ κ''.
Proof.
  iIntros "#[H1 H1dead] #[H2 H2dead] !#".
  iSplitL.
  - iIntros (κ0 (*Hincl*)(*Hdisj*) q q') "Hκ".
    replace (q + q')%Qp with ((q + (q' / 2)%Qp) + (q' / 2)%Qp)%Qp; last first.
    { by rewrite -Qp_plus_assoc Qp_div_2. }
    (*destruct (lft_tok_sep'_2 κ κ0) as (κ0_ & Heq_ & Hev_ & Heq'_ & Hequiv_).
    rewrite -Hev_ in Hdisj.
    rewrite comm in Hdisj.
    apply lft_disjoint_intersect_l in Hdisj as [Hdisj1 Hdisj2].
    destruct (lft_tok_sep'_2 κ'' κ0) as (κ0_2 & Heq_2 & Hev_2 & Heq'_2 & Hequiv_2).
    rewrite Hequiv_.

    rewrite comm in Hdisj.
    rewrite !(assoc _ κ).
    apply lft_disjoint_intersect_l in Hdisj as [Hdisj1 Hdisj2].
    rewrite -(lft_tok_sep_disjoint _ _ Hdisj).

    rewrite {1}Hequiv_.*)
    (*iMod ("H1" $! _ (*Hincl*) with "Hκ") as "[Hκ' Hclose]".
    iMod ("H1" $! _ Heq'_ (*Hincl*) with "Hκ") as "[Hκ' Hclose]".
    destruct (lft_tok_sep'_2 κ' κ0_) as (κ0_2 & Heq_2 & Heq'_2 & Hequiv_2).
    rewrite -{1}Heq_.
    destruct (lft_tok_sep'_2 κ κ0) as (κ0_ & Heq_ & Heq'_ & ?).
    (* (κ'' \ (κ1 ∧ κ2)) ⋅ (κ'' ∨ κ1) ⋅ κ2 *)
    (*destruct (lft_tok_sep'_2 κ' (κ ⊓ κ0)) as (κ0_ & ? & ? & ?).
    destruct (lft_tok_sep'_2 (κ ⊓ κ0) κ'') as (κ0_ & ? & ? & ?).*)*)
    iMod ("H1" $! _ (*Heq'_*) (*Hincl*) with "Hκ") as "[Hκ' Hclose]".
    iMod ("H2" $! _ (*Hincl*) with "Hκ'") as "[$ Hclose']".
    iIntros "!> Hκ''".
    iMod ("Hclose'" with "Hκ''").
    by iApply "Hclose".
    (*destruct (lft_tok_sep'_2 κ' κ0) as (κ0_ & ? & ? & ->).
    iDestruct "Hκ'" as "[Hκ' Hκ0]".
    iMod ("H2" $! (κ' ⊓ κ0) with "[%] Hκ'") as "[Hκ'' Hclose']".
    iMod ("H2" $! _ static with "Hκ'") as "[Hκ'' Hclose']".
    iMod ("H2" $! κ0 (lft_intersect_incl_syntactic'_l _ _ _) with "Hκ'") as "[$ Hclose']".
    iIntros "!> Hκ''".
    iMod ("Hclose'" with "Hκ''").
    by iApply "Hclose".*)
  - iIntros "Hκ''".
    iMod ("H2dead" with "Hκ''").
    by iApply "H1dead".
Qed.

Lemma lft_stronger0_intersect_mono κ1 κ1' κ2 κ2' :
  stronger0 κ1 κ1' -∗ stronger0 κ2 κ2' -∗ stronger0 (κ1 ⊓ κ2) (κ1' ⊓ κ2').
Proof.
  iIntros "#[H1 H1dead] #[H2 H2dead] !#".
  iSplitL.
  - iIntros (κ0 q q') "Hκ".
    (*destruct (decide (κ1 = static)) as [->|Hκ1_static].
    { rewrite left_id.
      setoid_rewrite (left_absorb static lft_union).*)
    (*   (ii) x ∨ (y ∧ z) ≤ (x ∨ y) ∧ (x ∨ z) *)
    (*   (iv) (x ∧ y) ∨ (x ∧ z) ≤ x ∧ (y ∨ (x ∧ z)). *)
    destruct (lft_tok_sep'_2 (κ1 ⊔ κ0) (κ2 ⊔ (*κ2*)κ0)) as
        (κ2_7 & Hv_7 & Heq_7 & Heq'_7 & Hequiv_7).
    rewrite lft_distr_ex.
    rewrite /meet /msl_meet' /msl_meet /=.
    rewrite /meet /msl_meet' /msl_meet /= in Hv_7.
    rewrite -Hv_7.
    (* (κ1 ∨ κ0) ⋅ v = (κ1 ∧ κ2 ∨ κ0) →
       v = (κ1 ∧ κ2 ∨ κ0) \ (κ1 ∨ κ0)
         = (κ1 ∧ κ2 ∨ κ0) \ κ1 ∧ (κ1 ∧ κ2 ∨ κ0) \ κ0
         = (κ1 \ κ1 ∧ κ2 \ κ1 ∨ κ0 \ κ1) ∧ (κ1 ∧ κ2 \ κ0 ∨ κ0 \ κ0)
         = (κ0 \ κ1) ∧ (κ1 ∧ κ2 \ κ0)
         = (κ0 \ κ1) ∧ (κ1 \ κ0) ∧ (κ2 \ κ0) *)
    (* κ2_7 should be all the stuff that's in κ1 ∨ κ2 but not (κ1 ∧ κ2) ∨ κ0.
       *)

    assert (κ1 ⊓ κ2 ⊔ κ0 ⊑ κ1 ⊔ (κ2 ⊔ κ0)) as Hincl_6.
    { apply lft_syntactic'_union_mono; first apply lft_intersect_incl_syntactic'_l.
      apply lft_union_incl_syntactic'_r. }
    rewrite /sqsubseteq /msl_incl in Hincl_6.
    replace (q + q')%Qp with ((q + (q' / 2)%Qp) + (q' / 2)%Qp)%Qp; last first.
    { by rewrite -Qp_plus_assoc Qp_div_2. }
    iPoseProof (lft_incl_syntactic'_acc _ _ _ Hincl_6 with "Hκ") as "[Hκ Hclose0]".
    iMod ("H1" with "Hκ") as "[Hκ' Hclose]".
    rewrite (lft_union_assoc κ1') (comm _ κ1') -lft_union_assoc.
    iMod ("H2" with "Hκ'") as "[Hκ'' Hclose']".
    rewrite (lft_union_assoc κ2') (comm _ κ1'). -lft_union_assoc.
    rewrite (cmm


      rewrite lft_distr_ex.
      apply lft_syntactic'_intersect_mono; last done.
    destruct (lft_tok_sep'_2 ((κ1 ⊔ κ1') ⊔ κ0) (κ2 ⊔ κ0)) as
        (κ2_5 & Hv_5 & Heq_5 & Heq'_5 & Hequiv_5).
    assert (κ1 ⊓ κ2 ⊔ κ0 ⊑ ((κ1 ⊔ κ1') ⊔ κ0) ⊓ (κ2 ⊔ κ0)) as Hincl_5.
    { rewrite lft_distr_ex.
      apply lft_syntactic'_intersect_mono; last done.
      apply lft_syntactic'_union_mono; last done.
      by apply lft_union_incl_syntactic'_l. }
    rewrite /sqsubseteq /msl_incl in Hincl_5.
    iPoseProof (lft_incl_syntactic'_acc _ _ _ Hincl_5 with "Hκ") as "[Hκ Hclose0]".
    rewrite Hequiv_5.
    rewrite -lft_union_assoc.
    iDestruct "Hκ" as "[Hκ Hy]".
    iMod ("H1" with "Hκ") as "[Hκ' Hclose]".
    rewrite (lft_union_assoc κ1') idemp.
    apply lft_intersect_union_incl in Heq_5.
    rewrite Heq_5.
    rewrite lft_union_assoc (comm _ κ2_5 κ2) -lft_union_assoc.
    iMod ("H2" with "Hy") as "[Hκ'' Hclose']".
    apply lft_intersect_union_incl in Heq_5.

    rewrite -{1}Hincl_5.

    destruct (lft_tok_sep'_2 (κ1 ⊔ κ0) (κ2 ⊔ κ0)) as (κ2_0 & Hv_ & Heq_ & Heq'_ & Hequiv_).
    (*destruct (lft_tok_sep'_2 (κ1 ⊔ κ0) (κ2 ⊔ κ0)) as (κ2_3 & Hv_3 & Heq_3 & Heq'_3 & Hequiv_3).*)
    rewrite lft_distr_ex.
    rewrite Hequiv_.
    iDestruct "Hκ" as "[Hκ Hy]".
    iMod ("H1" with "Hκ") as "[Hκ' Hclose]".
    (*destruct (lft_tok_sep'_2 κ2_0 (κ1' ⊔ κ0)) as (κ2_4 & Hv_4 & Heq_4 & Heq'_4 & Hequiv_4).
    rewrite {1}Heq_ in Hv_4.*)
    apply lft_intersect_union_incl in Heq_.
    rewrite Heq_.
    rewrite lft_union_assoc (comm _ κ2_0 κ2) -lft_union_assoc.
    iMod ("H2" with "Hy") as "[Hκ'' Hclose']".
    apply lft_intersect_union_incl in Heq_.
    iDestruct (lft_tok_sep' with "Hκ' Hκ''") as "[Hκ'' Hclose'']".
    rewrite /meet /msl_meet' /msl_meet /=.
    rewrite lft_union_assoc.
    rewrite -lft_distr_ex.
    rewrite (lft_union_comm κ2_0 κ0) lft_union_assoc.
    rewrite -{1}(lft_intersect_assoc (κ1' ⊔ κ0) (κ2' ⊔ κ0) κ2_0).
    apply (lft_disjoint_intersect_l _ _ _) in Heq'_ as [Hdisj1 Hdisj2].


    iDestruct (lft_union_tok _ _ κ0 with "Hy") as "[Hy Hyclose]".
    iMod (
    replace (q + q')%Qp with ((q + (q' / 2)%Qp) + (q' / 2)%Qp)%Qp; last first.
    { by rewrite -Qp_plus_assoc Qp_div_2. }
    iDestruct "Hκ" as "[[Hκ Hκ0] Hy]".
    iMod ("H1" with "Hκ") as "[Hκ' Hclose]".
    iDestruct (lft_union_tok ) as "?".

    iMod (
    pose proof (lft_intersect_modular_ex (κ1 ⊔ κ0) (κ2 ⊔ κ0) (κ1 ⊓ κ2 ⊔ κ0)) as Hjoin_1.

    assert (κ1 ⊓ κ2 ⊔ κ0 ⊑ (κ1 ⊔ κ0) ⊓ (κ2 ⊔ κ0)) as Hprf.
    { (* (x ∧ y) ∨ (x ∧ z) ≤ x ∧ (y ∨ (x ∧ z)) *)
      (* x ∨ (y ∧ z) ≤ (x ∨ y) ∧ (x ∨ z) *)
      (* Can do without this, but... *)
      by rewrite lft_distr_ex.
      (*apply msl_incl_glb.
      - unfold sqsubseteq, msl_incl.
        apply lft_intersect_union_incl.
        
        

         apply msl_incl_mono.
      set_solver.
      apply lft_incl_glb.
      rewrite lft_distr_ex.
      reflexivity.*) }
    rewrite /sqsubseteq /msl_incl /= in Hprf.
    clear Hprf.
    rewrite {1}lft_distr_ex idemp in Hjoin_1.
    specialize (Hjoin_1 eq_refl) as (κ0_1 & κ0'_1 & Hκ0_1 & Hκ0'_1 & Hjoin_1).
    specialize c
      reflexivity.
    { unfold meet, msl_meet', msl_meet.
      simpl.
      rewrite lft_distr_ex.
      rewrite (comm _ (_ κ1 κ2)).
      rewrite -assoc.
      rewrite (comm _ (_ κ1 κ0)).
      rewrite (comm _ κ2 κ0).
      simpl.
      rewrite -(lft_distr_ex κ0 κ1 κ2).
      rewrite -lft_union_assoc.
      rewrite assoc.
      rewrite (comm )_
      rewrite lft_distr_ex.
      rewrite lft_distr_ex.
      
      rewrite -lft_union_assoc.
      rewrite (comm _ κ2).
      rewrite (lft_distr_ex).
      rewrite (lft_distr_ex).
      rewrite (comm _ κ2) -(lft_union_assoc _ κ2 κ2) idemp.


    rewrite lft_distr_ex.
    pose proof (lft_intersect_modular_ex (κ1 ⊔ κ0) (κ2 ⊔ κ0) (κ1 ⊔ κ2)) as Hjoin_1.
    rewrite -lft_distr_ex in Hjoin_1.
    assert ((κ1 ⊓ κ2 ⊔ κ0) ⊓ (κ1 ⊔ κ2) = κ1 ⊓ κ2 ⊔ κ0).
    { apply lft_intersect_union_incl.
      rewrite -lft_union_assoc.
      rewrite (comm _ κ2).
      rewrite (lft_distr_ex).
      rewrite (lft_distr_ex).
      rewrite (comm _ κ2) -(lft_union_assoc _ κ2 κ2) idemp.
      rewrite -lft_union_assoc.
      rewrite (lft_intersect_comm _ (_ κ0 κ2)).
      rewrite (lft_union_comm κ1 (_ κ0 κ2)).
      rewrite lft_intersect_union_left_absorb. rewrite -(lft_union_assoc κ1 _).
      rewrite (comm _ κ1) -(lft_union_assoc _ κ2 κ2) idemp.
      rewrite -idemp.

      rewrite (lft_distr_ex _ κ2).
      rewrite (lft_union_comm (_ _ _) κ2).
      
      rewrite lft_distr_ex.
      rewrite (lft_union_assoc κ2 κ1).
      rewrite lft_
      rewrite lft_distr_ex.
      rewrite {1}(comm _ (_ κ1 κ0)).
      rewrite {1}(comm _ (_ κ2 κ0)).
      rewrite -lft_distr_ex.
      rewrite (lft_union_assoc (lft_union κ1 κ2)).
      rewrite (comm _ (_ κ1 κ0)).
      rewrite lft_distr_ex.
 
    pose proof (lft_intersect_union_incl (κ1 ⊓ κ2 ⊔ κ0) (κ1 ⊔ κ2)).
    unfold meet, msl_meet', msl_meet in H3.
    simpl in H3.
    Set Printing All.
    setoid_rewrite Hjoin_1 in H3.
    apply lft_intersect_union_incl in Hjoin_1.
    rewrite lft_intersect_comm in Hjoin_1.
    rewrite lft_distr_ex in Hjoin_1.
    specialize (Hjoin_1 (msl_meet_incl_r (κ1 ⊔ κ2) (κ1 ⊓ κ2 ⊔ κ0))).
    rewrite -lft_distr_ex in Hjoin_1.
    rewrite (comm _ κ1 κ2) in Hjoin_1.
    rewrite -(assoc _ _ _ (_ κ2 κ1)) in Hjoin_1.
    rewrite -(assoc _ _ κ2 κ1) in Hjoin_1.

    assoc in Hjoin_1.
    rewrite (comm _ _ (_ κ1 κ2)) in Hjoin_1.
    rewrite lft_intersect_union_left_absorb in Hjoin_1.
    (*rewrite right_id in Hjoin_1.
    specialize (Hjoin_1 eq_refl) as (κ0_1 & κ0'_1 & Hκ0_1 & Hκ0'_1 & Hjoin_1).*)
    destruct (lft_tok_sep'_2 (κ1 ⊔ κ0) (κ2 ⊔ κ0)) as (κ2_0 & Heq_ & Heq'_ & Hequiv_).
    rewrite -assoc.
    replace (q + q')%Qp with ((q + (q' / 2)%Qp) + (q' / 2)%Qp)%Qp; last first.
    { by rewrite -Qp_plus_assoc Qp_div_2. }
    iMod ("H1" with "Hκ") as "[Hκ' Hclose]".
    rewrite (comm _ κ2) assoc (comm _ _ κ2).
    iMod ("H2" with "Hκ'") as "[Hκ'' Hclose']".
    rewrite (assoc _ κ2') (comm _ κ2' κ1').
    iFrame "Hκ''".
    iIntros "!> Hκ''".
    iMod ("Hclose'" with "Hκ''").
    by iApply "Hclose".
    (*destruct (lft_tok_sep'_2 κ1 κ2) as (κ2_0 & Heq_ & Heq'_ & Hequiv_).
    rewrite {1}Hequiv_.
    destruct (lft_tok_sep'_2 κ1 κ2_0) as (κ1_0 & Heq_' & Heq'_' & Hequiv_').
    rewrite -{4}Heq_'.
    iDestruct (lft_intersect_s
    iMod ("H1" with "Hκ") as "[Hκ' Hclose]".
    iMod ("H2" with "Hκ'") as "[$ Hclose']".
    iIntros "!> Hκ''".
    iMod ("Hclose'" with "Hκ''").
    by iApply "Hclose".*)
  - iIntros "Hκ'".
    rewrite -!lft_dead_or.
    iDestruct "Hκ'" as "[Hκ'|Hκ']".
    { iLeft. by iApply "H1dead". }
    iRight. by iApply "H2dead".
Qed.

Lemma lft_incl_stronger0_glb κ κ' κ'' :
  stronger0 κ κ' -∗ stronger0 κ κ'' -∗ stronger0 κ (κ' ⊓ κ'').
Proof.
  rewrite -{3}(idemp _ κ).
  iIntros "Hκ' Hκ''".
  iApply (lft_stronger0_intersect_mono with "Hκ' Hκ''").
  (*iIntros "#[H1 H1dead] #[H2 H2dead] !#".
  iSplitL.
  - iIntros (κ0 q) "Hκ".
    destruct (lft_tok_sep'_2 (κ' ⊓ κ'') κ0) as (κ0_ & Heq_ & Heq'_ & Hequiv_).
    apply lft_disjoint_intersect_l in Heq'_ as [Heq'1_ Heq'2_].
    rewrite Hequiv_.
    destruct (lft_tok_sep'_2 (κ' ⊓ κ'') (κ ⊓ κ0)) as (κ0_ & Heq_ & Heq'_ & Hequiv_).
    apply lft_disjoint_intersect_l in Heq'_ as [Heq'1_ Heq'2_].

    destruct (lft_tok_sep'_2 (κ' ⊓ κ'') κ) as (κ0_ & Heq_ & Heq'_ & Hequiv_).
    apply lft_disjoint_intersect_l in Heq'_ as [Heq'1_ Heq'2_].
    rewrite -{7}Heq_.
    pose proof (lft_intersect_inj_1').
    _ _ _ Heq'1_ Heq'2_).

    pose proof (lft_disjoint_intersect_l _ _ _ Heq'_).
    destruct (lft_tok_sep'_2 κ'' κ) as (κ0_' & Heq_' & Heq'_' & Hequiv_').
    destruct (lft_tok_sep'_2 κ (κ'' ## κ) as (κ0_' & Heq_' & Heq'_' & Hequiv_').
    rewrite -Heq_.
    iMod ("H1" with "Hκ") as "[Hκ' Hclose]".
    destruct (lft_tok_sep'_2 κ' κ'') as (κ0_' & Heq_' & Heq'_' & Hequiv_').
    rewrite Hequiv_.
    rewrite -{1}Heq_.
    rewrite lft_intersect_comm.
  
  intros.

  rewrite assoc.
  by intros ->.*)
Qed.

(*Lemma lft_stronger0_intersect_mono κ1 κ1' κ2 κ2' :
  stronger0 κ1 κ1' -∗ stronger0 κ2 κ2' -∗ stronger0 (κ1 ⊓ κ2) (κ1' ⊓ κ2').
Proof.
  iIntros "#[H1 H1dead] #[H2 H2dead] !#".
  iSplitL.
  - iIntros (q) "Hκ".
    destruct (lft_tok_sep'_2 κ1 κ2) as (κ2_0 & Heq_ & Heq'_ & Hequiv_).
    rewrite {1}Hequiv_.
    destruct (lft_tok_sep'_2 κ1 κ2_0) as (κ1_0 & Heq_' & Heq'_' & Hequiv_').
    rewrite -{4}Heq_'.
    iDestruct (lft_intersect_s
    iMod ("H1" with "Hκ") as "[Hκ' Hclose]".
    iMod ("H2" with "Hκ'") as "[$ Hclose']".
    iIntros "!> Hκ''".
    iMod ("Hclose'" with "Hκ''").
    by iApply "Hclose".
  - iIntros "Hκ''".
    iMod ("H2dead" with "Hκ''").
    by iApply "H1dead".
Qed.*)

Lemma lft_incl_stronger0_static κ : stronger0 κ static.
Proof.
  iApply lft_incl_syntactic'_stronger0.
  by apply lft_incl_syntactic'_static.
Qed.

(*Lemma lft_incl_stronger0_anti_symm κ κ' : stronger0 κ κ' → stronger0 κ' κ → κ = κ'.
Proof.
  intros ??.
  intros <-.
  by rewrite /syntactic' (comm _ κ) assoc idemp.
Qed.*)

Lemma lft_intersect_incl_semantic_l κ κ' : (κ ⊓ κ' ⊑ κ)%I.
Proof.
  iApply lft_incl_stronger0_semantic.
  by iApply lft_intersect_incl_stronger0_l.
Qed.

Lemma lft_intersect_incl_semantic_r κ κ' : (κ ⊓ κ' ⊑ κ')%I.
Proof.
  iApply lft_incl_stronger0_semantic.
  by iApply lft_intersect_incl_stronger0_r.
Qed.

Lemma lft_incl_semantic_refl κ : (κ ⊑ κ)%I.
Proof.
  iApply lft_incl_stronger0_semantic.
  by iApply lft_incl_stronger0_refl.
Qed.

Lemma lft_incl_semantic_trans κ κ' κ'' : κ ⊑ κ' -∗ κ' ⊑ κ'' -∗ κ ⊑ κ''.
Proof.
  iIntros "#H1 #H2".
  iApply lft_incl_intro.
  iAlways; iSplitL.
  - iIntros (q) "Hκ".
    iMod (lft_incl_acc with "H1 Hκ") as (q') "[Hκ' Hclose]"; first done.
    iMod (lft_incl_acc with "H2 Hκ'") as (q'') "[Hκ'' Hclose']"; first done.
    iExists q''.
    iIntros "{$Hκ''} !> Hκ''".
    iMod ("Hclose'" with "Hκ''").
    by iApply "Hclose".
  - iIntros "Hκ''".
    iMod (lft_incl_dead with "H2 Hκ''"); first done.
    by iApply lft_incl_dead.
Qed.

Lemma lft_semantic_intersect_mono κ1 κ1' κ2 κ2' :
  κ1 ⊑ κ1' -∗ κ2 ⊑ κ2' -∗ (κ1 ⊓ κ2) ⊑ (κ1' ⊓ κ2').
Proof.
  iIntros "#H1 #H2".
  iApply lft_incl_intro.
  iAlways; iSplitL.
  - iIntros (q).
    rewrite -(Qp_div_2 q).
    iIntros "[Hκ1 Hκ2]".
    destruct (lft_tok_sep'_2 κ1 κ2) as (κ1_0 & _ & _ & _ & Heq1).
    rewrite {1}Heq1.
    destruct (lft_tok_sep'_2 κ2 κ1) as (κ2_0 & _ & _ & _ & Heq2).
    rewrite (comm _ κ1 κ2) {1}Heq2.
    iDestruct "Hκ1" as "[Hκ1 Hκ1']".
    iDestruct "Hκ2" as "[Hκ2 Hκ2']".
    iMod (lft_incl_acc with "H1 Hκ1") as (q1) "[Hκ1 Hclose1]"; first done.
    iMod (lft_incl_acc with "H2 Hκ2") as (q2) "[Hκ2 Hclose2]"; first done.
    iDestruct (lft_intersect_acc' with "Hκ1 Hκ2") as (q') "[Hκ' Hclose]".
    iExists q'.
    iIntros "{$Hκ'} !> Hκ'".
    iDestruct ("Hclose" with "Hκ'") as "[Hκ1 Hκ2]".
    iMod ("Hclose1" with "Hκ1") as "Hκ1".
    iMod ("Hclose2" with "Hκ2") as "Hκ2".
    iCombine "Hκ2 Hκ2'" as "Hκ2".
    iCombine "Hκ1 Hκ1'" as "Hκ1".
    rewrite -Heq2 -Heq1 (comm _ κ1 κ2).
    by iFrame.
  - iIntros "Hκ'".
    rewrite -!lft_dead_or.
    iDestruct "Hκ'" as "[Hκ'|Hκ']".
    { iLeft. by iApply lft_incl_dead. }
    iRight. by iApply lft_incl_dead.
Qed.

Lemma lft_incl_semantic_glb κ κ' κ'' :
  κ ⊑ κ' -∗ κ ⊑ κ'' -∗ κ ⊑ (κ' ⊓ κ'').
Proof.
  rewrite -{3}(idemp _ κ).
  iIntros "Hκ' Hκ''".
  iApply (lft_semantic_intersect_mono with "Hκ' Hκ''").
Qed.

Lemma lft_incl_semantic_static κ : (κ ⊑ static)%I.
Proof.
  iApply lft_incl_stronger0_semantic.
  by iApply lft_incl_stronger0_static.
Qed.

  Definition llctx_elt_interp' `{lftG Σ, invG Σ} x q :=
    let κ' := lft_intersect_list x.2 in
    (∃ κ0,
      ⌜x.1.1 = (κ' ⊓ κ0) ⊓ x.1.2.2 ∧ (κ' ⊓ x.1.2.2) ## κ0⌝
      ∗ (q).[κ0] ∗ (q * x.1.2.1).[x.1.2.2] ∗ □ ((1).[κ0] ={↑lftN,∅}▷=∗ [†κ0]))%I.

  Global Instance llctx_elt_interp_fractional `{lftG Σ, invG Σ} x :
    Fractional (llctx_elt_interp' x).
  Proof.
    destruct x as [κ κs]. iIntros (q q'). iSplit; iIntros "H".
    - iDestruct "H" as (κ0) "(% & [Hq Hq'] & Hq0 & #?)".
      rewrite /=. 
      rewrite Qp_mult_plus_distr_l.
      iDestruct "Hq0" as "[Hq0 Hq0']".
      iSplitL "Hq Hq0"; iExists _; by iFrame "∗%".
      (*iSplitL "Hq Hq0"; by iFrame "∗%".*)
    - iDestruct "H" as "[Hq Hq']".
      iDestruct "Hq" as (κ0) "([% %] & Hq & Hq0 & #?)".
      iDestruct "Hq'" as (κ0') "([% %] & Hq' & Hq0' & #?)". simpl in *.
      rewrite (lft_intersect_inj_1' (κ.2.2 ⊓ foldr lft_intersect static κs) κ0' κ0).
      iExists κ0. rewrite /= Qp_mult_plus_distr_l; iFrame "∗%"; by auto.
      by rewrite lft_intersect_comm.
      by rewrite lft_intersect_comm.
      rewrite -!assoc !(comm _ κ.2.2); congruence.
      (*rewrite /llctx_elt_interp'.
      rewrite /= Qp_mult_plus_distr_l; by iFrame "∗%".*)
  Qed.
  (* rewrite (inj (lft_intersect (κ.2.2 ⊓ foldr lft_intersect static κs)) κ0 κ0).
      iExists κ0. rewrite /= Qp_mult_plus_distr_l; by iFrame "∗%".
      rewrite -!assoc !(comm _ κ.2.2); congruence.
      (* pose ((lft_intersect (foldr lft_intersect static κs)) κ0').
      pose ((lft_intersect (foldr lft_intersect static κs)) κ0).
      pose proof (lft_intersect_list_elem_of_incl κs κ0').
      pose (Inj eq eq (lft_intersect (lft_intersect_list κs))).
      unfold Inj in P.
      pose (lft_intersect_list κs ⊓ κ0' = lft_intersect_list κs ⊓ κ0 → κ0' = κ0).
      unfold llctx_elt_interp.
      simpl.
      simpl in P.
      (* Admitted. *)
      (* assert ((@inj _ _ eq eq (lft_intersect (foldr lft_intersect static κs)) κ0' κ0)).
      assert (inj (with "Hq")).
      unfold llctx_elt_interp.
      simpl.
      pose proof (lft_intersect_acc).
      SearchAbout lft_tok.
      pose proof (lft_tok_sep).
      iPoseProof (lft_intersect_acc κ0 κ0' q q' with "Hq Hq'") as "Hqz".
      iExists (κ0 ⊓ κ0')%I.
      
      
      iExists κ0.
      simpl.
      

      iFrame.
      iSplitR; first done.
      iAssert (κ0 ⊑ κ0')%I as "Hqz".
      {  }
        with "Hq'" as "Hqz".
      iSplitL; first iFrame.
      iFrame "%".
      (*rewrite (inj (lft_intersect (foldr lft_intersect static κs)) κ0' κ0); last congruence.*)*)*)
      (* iExists κ0. by iFrame "∗%". *) *)
  Definition llctx_interp' `{invG Σ, lftG Σ} (L : llctx) (q : Qp) : iProp Σ :=
    ([∗ list] x ∈ L, llctx_elt_interp' x q)%I.
  Global Arguments llctx_interp' _ _%Qp.
  Global Instance llctx_interp'_fractional `{lftG Σ, invG Σ} L :
    Fractional (llctx_interp' L).
  Proof. intros ??. rewrite -big_sepL_sepL. by setoid_rewrite <-fractional. Qed.
  Global Instance llctx_interp'_as_fractional `{lftG Σ, invG Σ} L q :
    AsFractional (llctx_interp' L q) (llctx_interp' L) q.
  Proof. split. done. apply _. Qed.
  Global Instance llctx_interp'_permut `{lftG Σ, invG Σ} :
    Proper ((≡ₚ) ==> eq ==> (⊣⊢)) llctx_interp'.
  Proof. intros ????? ->. by apply big_opL_permutation. Qed.
  
  (*Lemma llctx_elt_interp'_fractional' x (*q' *)q :
    llctx_elt_interp x q -∗
    (*(q').[lft_intersect_list x.2] -∗*)
∃ κ0 : lft,
     ⌜x.1.1 = (κ' ⊓ κ0) ⊓ x.1.2.2⌝
     ∗ (q).[κ0] ∗ (q * x.1.2.1).[x.1.2.2] ∗ □ ((1).[κ0] ={↑lftN,∅}▷=∗ [†κ0]))%I

    ∃ P, (P -∗ 
    ∃ q1 q2, llctx_elt_interp x q1 ∗ llctx_elt_interp x q2 ∗
             (llctx_elt_interp x q1 -∗ llctx_elt_interp x q2 -∗ llctx_elt_interp x q).
  Proof.
    destruct x as [κ κs].
    iIntros "H H2".
    iDestruct "H" as (κ0) "(% & [Hq Hq'] & Hq0 & #?)".
    rewrite /=.

    rewrite -{1}(Qp_div_2 q').
    destruct (Qp_lower_bound (q'/2) (κ.2.1)) as (qq_ & q0_ & q'0_ & Hq_ & ->). rewrite Hq_.
    rewrite Qp_mult_plus_distr_r.
    iDestruct "Hq0" as "[Hq0 Hq0_1]".
    iDestruct "H2" as "[[H2 H2_1] [H2' H2_2]]".

    rewrite -{3}(Qp_div_2 q).
    rewrite Qp_mult_plus_distr_l.
    destruct (Qp_lower_bound (q/2) qq_) as (qq & q0 & q'0 & Hq & ->). rewrite Hq.
    rewrite Qp_mult_plus_distr_l Qp_mult_plus_distr_r.
    iDestruct "Hq0" as "[[[Hq0 Hq0_2] Hq0_3] [[Hq0' Hq0_4] Hq0_5]]".
    iDestruct "Hq" as "[H1 Hq_1]".
    iDestruct "Hq'" as "[H1' Hq_2]".
    iDestruct "H2" as "[H2 H2_3]".
    iDestruct "H2'" as "[H2' H2_4]".
    iExists qq, qq.
    iSplitL "H1 H2 Hq0".
    iExists _.
    iSplit; first done.
    simpl.
    iSplitL "Hq Hq0"; first (iExists _; by iFrame "∗%").
    iSplitL "Hq' Hq0'"; first (iExists _; by iFrame "∗%").

    iSplit; 
    iSplitL "Hq Hq0"; first (iExists _; by iFrame "∗%").

    Qp_plus_assoc.


    destruct (Qp_lower_bound (q/2) (κ.2.1)) as (qq & q0 & q'0 & Hq & ->). rewrite Hq.
    destruct (Qp_lower_bound (q/2) (κ.2.1)) as (qq & q0 & q'0 & Hq & ->). rewrite Hq.
    destruct (Qp_lower_bound q' (qq + q0)) as (qq_ & q0_ & q'0_ & Hq_ & ->). rewrite Hq_.
    rewrite Qp_mult_plus_distr_l Qp_plus_assoc.
    iDestruct "Hq0" as "[[[Hq0' Hq0] Hq0'_1] Hq0_1]".
    iDestruct "Hq" as "[Hq Hq_1]".
    iDestruct "Hq'" as "[Hq' Hq'_1]".
    iDestruct "H2" as "[H2 H2_1]".
    iExists (q/2)%Qp, (q/2)%Qp.

    rewrite -{3}(Qp_div_2 q).
    rewrite Qp_mult_plus_distr_l.
    iDestruct "Hq0" as "[Hq0 Hq0']".
    iSplitL "Hq Hq0"; first (iExists _; by iFrame "∗%").
    iSplitL "Hq' Hq0'"; first (iExists _; by iFrame "∗%").
    iIntros "Hq Hq'".
    iDestruct "Hq" as (κ0_) "(% & Hq & Hq0 & #?)".
      iDestruct "Hq'" as (κ0') "(% & Hq' & Hq0' & #?)". simpl in *.
    iExists κ0_.
    simpl in *.
    iSplit; first done.
    rewrite /= -{6}(Qp_div_2 q) Qp_mult_plus_distr_l.
    (* ∀ q', κ ≤ q' → κ' ≤ q' → *)
    rewrite (inj (lft_intersect (κ.2.2 ⊓ foldr lft_intersect static κs)) κ0' κ0_).
    iSplitL "Hq Hq'"; by iFrame "∗%".
    rewrite -!assoc !(comm _ κ.2.2); congruence.

    iIntros (q'). 
    iIntros (q q'). iSplit; iIntros "H".
    - iDestruct "H" as (κ0) "(% & [Hq Hq'] & Hq0 & #?)".
      rewrite /=. 
      rewrite Qp_mult_plus_distr_l.
      iDestruct "Hq0" as "[Hq0 Hq0']".
      iSplitL "Hq Hq0"; iExists _; by iFrame "∗%".
    - iDestruct "H" as "[Hq Hq']".
      iDestruct "Hq" as (κ0) "(% & Hq & Hq0 & #?)".
      iDestruct "Hq'" as (κ0') "(% & Hq' & Hq0' & #?)". simpl in *.
      rewrite (inj (lft_intersect (κ.2.2 ⊓ foldr lft_intersect static κs)) κ0' κ0).
      iExists κ0. rewrite /= Qp_mult_plus_distr_l; by iFrame "∗%".
      rewrite -!assoc !(comm _ κ.2.2); congruence.
      (* pose ((lft_intersect (foldr lft_intersect static κs)) κ0').
      pose ((lft_intersect (foldr lft_intersect static κs)) κ0).
      pose proof (lft_intersect_list_elem_of_incl κs κ0').
      pose (Inj eq eq (lft_intersect (lft_intersect_list κs))).
      unfold Inj in P.
      pose (lft_intersect_list κs ⊓ κ0' = lft_intersect_list κs ⊓ κ0 → κ0' = κ0).
      unfold llctx_elt_interp.
      simpl.
      simpl in P.
      (* Admitted. *)
      (* assert ((@inj _ _ eq eq (lft_intersect (foldr lft_intersect static κs)) κ0' κ0)).
      assert (inj (with "Hq")).
      unfold llctx_elt_interp.
      simpl.
      pose proof (lft_intersect_acc).
      SearchAbout lft_tok.
      pose proof (lft_tok_sep).
      iPoseProof (lft_intersect_acc κ0 κ0' q q' with "Hq Hq'") as "Hqz".
      iExists (κ0 ⊓ κ0')%I.
      
      
      iExists κ0.
      simpl.
      

      iFrame.
      iSplitR; first done.
      iAssert (κ0 ⊑ κ0')%I as "Hqz".
      {  }
        with "Hq'" as "Hqz".
      iSplitL; first iFrame.
      iFrame "%".
      (*rewrite (inj (lft_intersect (foldr lft_intersect static κs)) κ0' κ0); last congruence.*)*)*)
      (* iExists κ0. by iFrame "∗%". *)
  Qed.*)

  (*Lemma lctx_lft_incl_incl E L κ κ' : lctx_lft_incl E L κ κ' → lctx_lft_incl E L κ κ'.
  Proof. done. Qed.

  Lemma lctx_lft_incl_relf E L κ : lctx_lft_incl E L κ κ.
  Proof. iIntros (qL) "_ !# _".
         iPureIntro. apply lft_incl_syntactic_refl. Qed.

  Global Instance lctx_lft_incl_preorder : PreOrder (lctx_lft_incl E L).
  Proof.
    split; first by intros ?; apply lctx_lft_incl_relf.
    iIntros (??? Hxy Hyz ?) "HL".
    iDestruct (Hxy with "HL") as "#H1".
    iDestruct (Hyz with "HL") as "#H2".
    iClear "∗". iIntros "!# #HE".
    iDestruct ("H1" with "HE") as "%". iDestruct ("H2" with "HE") as "%".
    iPureIntro.
    by eapply lft_incl_syntactic_trans.
  Qed.*)
  Definition lctx_lft_alive' `{lftG Σ, invG Σ} E L (κ : lft) : Prop :=
    ∀ F qL, ↑lftN ⊆ F → elctx_interp E -∗ llctx_interp' L qL ={F}=∗
          ∃ q', q'.[κ] ∗ (q'.[κ] ={F}=∗ llctx_interp' L qL).

  (*Lemma type_memcpy_iris E L qL tid ty ty1 ty1' ty2 ty2' (n : Z) p1 p2 :
    Z.of_nat (ty.(ty_size)) = n →
    typed_write E L ty1 ty ty1' -∗ typed_read E L ty2 ty ty2' -∗
    {{{ lft_ctx ∗ elctx_interp E ∗ na_own tid ⊤ ∗ llctx_interp L qL ∗
        tctx_elt_interp tid (p1 ◁ ty1) ∗ tctx_elt_interp tid (p2 ◁ ty2) }}}
      (p1 <-{n} !p2)
    {{{ RET #☠; na_own tid ⊤ ∗ llctx_interp L qL ∗
                 tctx_elt_interp tid (p1 ◁ ty1') ∗ tctx_elt_interp tid (p2 ◁ ty2') }}}.
  Proof.
    iIntros (<-) "#Hwrt #Hread !#".
    iIntros (Φ) "(#LFT & #HE & Htl & HL & [Hp1 Hp2]) HΦ".
    (*iDestruct "HL" as "[HL1 HL2]".*)
    wp_bind p1. iApply (wp_hasty with "Hp1"). iIntros (v1) "% Hown1".
    wp_bind p2. iApply (wp_hasty with "Hp2"). iIntros (v2) "% Hown2".
    iMod ("Hwrt" with "[] LFT HE HL Hown1")
      as (l1 vl1) "([% %] & Hl1 & Hcl1)"; first done.
    iMod ("Hread" with "[] LFT HE Htl HL2 Hown2")
      as (l2 vl2 q2) "(% & Hl2 & Hown2 & Hcl2)"; first done.
    iDestruct (ty_size_eq with "Hown2") as "#>%". subst v1 v2. iApply wp_fupd.
    iApply (wp_memcpy with "[$Hl1 $Hl2]"); try congruence; [].
    iNext. iIntros "[Hl1 Hl2]". iApply ("HΦ" with "[> -]"). rewrite !tctx_hasty_val' //.
    iMod ("Hcl1" with "[Hl1 Hown2]") as "($ & $)".
    { iExists _. iFrame. }
    iMod ("Hcl2" with "Hl2") as "($ & $ & $)". done.
  Qed.
  Lemma type_sum_memcpy_instr {E L} (i : nat) tyl ty1 ty1' ty2 ty2' ty p1 p2 :
    tyl !! i = Some ty →
    typed_write E L ty1 (sum tyl) ty1' →
    typed_read E L ty2 ty ty2' →
    typed_instruction E L [p1 ◁ ty1; p2 ◁ ty2]
               (p1 <-{ty.(ty_size),Σ i} !p2) (λ _, [p1 ◁ ty1'; p2 ◁ ty2']).
  Proof.
    iIntros (Hty Hw Hr tid) "#LFT #HE Htl [HL1 HL2] Hp".
    rewrite tctx_interp_cons tctx_interp_singleton.
    iDestruct "Hp" as "[Hp1 Hp2]". iDestruct (closed_hasty with "Hp1") as "%".
    iDestruct (closed_hasty with "Hp2") as "%". wp_bind p1.
    iApply (wp_hasty with "Hp1"). iIntros (v1 Hv1) "Hty1".
    iMod (Hw with "[] LFT HE HL1 Hty1") as (l1 vl1) "(H & H↦ & Hw)"=>//=.
    destruct vl1 as [|? vl1]; iDestruct "H" as %[[= Hlen] ->].
    rewrite heap_mapsto_vec_cons -wp_fupd. iDestruct "H↦" as "[H↦0 H↦vl1]". wp_write.
    wp_bind p1. iApply (wp_wand with "[]"); first by iApply (wp_eval_path). iIntros (? ->).
    wp_op. wp_bind p2. iApply (wp_hasty with "Hp2"). iIntros (v2 Hv2) "Hty2".
    iMod (Hr with "[] LFT HE Htl HL2 Hty2") as (l2 vl2 q) "(% & H↦2 & Hty & Hr)"=>//=.
    subst. assert (ty.(ty_size) ≤ length vl1).
    { revert i Hty. rewrite Hlen. clear. induction tyl=>//= -[|i] /=.
      - intros [= ->]. lia.
      - specialize (IHtyl i). intuition lia. }
    rewrite -(take_drop (ty.(ty_size)) vl1) heap_mapsto_vec_app.
    iDestruct "H↦vl1" as "[H↦vl1 H↦pad]".
    iDestruct (ty_size_eq with "Hty") as "#>%".
    iApply (wp_memcpy with "[$H↦vl1 $H↦2]"); [|lia|].
    { rewrite take_length. lia. }
    iNext; iIntros "[H↦vl1 H↦2]".
    rewrite tctx_interp_cons tctx_interp_singleton !tctx_hasty_val' //.
    iMod ("Hr" with "H↦2") as "($ & $ & $)". iApply "Hw". iNext.
    rewrite split_sum_mt /is_pad. iExists i. rewrite nth_lookup Hty. iFrame.
    iSplitL "H↦pad".
    - rewrite (shift_loc_assoc_nat _ 1) take_length Nat.min_l; last lia.
      iExists _. iFrame. rewrite /= drop_length. iPureIntro. lia.
    - iExists _. iFrame.
  Qed.*)

  Lemma lctx_lft_alive_tok' `{lftG Σ, invG Σ} E L κ F q :
    ↑lftN ⊆ F →
    lctx_lft_alive' E L κ → elctx_interp E -∗ llctx_interp' L q ={F}=∗
      ∃ q', q'.[κ] ∗ llctx_interp' L q' ∗
                   (q'.[κ] -∗ llctx_interp' L q' ={F}=∗ llctx_interp' L q).
  Proof.
    clear.
    iIntros (? Hal) "#HE [HL1 HL2]".
    (*iMod (Hal with "HE HL1") as (q') "[Htok Hclose]"; first done.
    destruct (Qp_lower_bound (q/2) q') as (qq & q0  & q'0 & Hq & ->).
    iExists qq.
    rewrite Hq.*)
    iMod (Hal with "HE HL1") as (q') "[Htok Hclose]"; first done.
    destruct (Qp_lower_bound (q/2) q') as (qq & q0  & q'0 & Hq & ->). rewrite Hq.
    iExists qq. iDestruct "HL2" as "[$ HL]". iDestruct "Htok" as "[$ Htok]".
    iIntros "!> Htok' HL'". iCombine "HL'" "HL" as "HL". rewrite -Hq. iFrame.
    iApply "Hclose". iFrame.
  Qed.

  (*Lemma lctx_lft_incl_local' E L κ q0 κ0 κ' κ'' κs :
    (κ,(q0,κ0)) ⊑ₗ κs ∈ L → κ' ∈ κs → lctx_lft_incl E L κ' κ'' → lctx_lft_incl E L κ κ''.
  Proof.
    etrans; last done.
    unfold lctx_lft_incl in *.
    eapply lctx_lft_incl_local. Qed.*)
  Lemma lctx_lft_alive_tok_list `{lftG Σ, invG Σ} E L κs F q :
    ↑lftN ⊆ F → Forall (lctx_lft_alive' E L) κs →
      elctx_interp E -∗ llctx_interp' L q ={F}=∗
         ∃ q', q'.[lft_intersect_list κs] ∗ llctx_interp' L q' ∗
                   (q'.[lft_intersect_list κs] -∗ llctx_interp' L q' ={F}=∗ llctx_interp' L q).
  Proof.
    iIntros (? Hκs) "#HE". iInduction κs as [|κ κs] "IH" forall (q Hκs).
    { iIntros "HL !>". iExists _. iFrame "HL". iSplitL; first iApply lft_tok_static.
      iIntros "_ $". done. }
    inversion_clear Hκs.
    iIntros "HL". iMod (lctx_lft_alive_tok' E L κ with "HE HL") as (q') "(Hκ & HL & Hclose1)"; [solve_typing..|].
    iMod ("IH" with "[//] HL") as (q'') "(Hκs & HL & Hclose2)".
    (* (q).[κ] ∗ (q).[κ'] -∗ (q).[κ ∧ κ'] ∗ ((q).[κ ∧ κ'] =∗ ) *)
    destruct (Qp_lower_bound q' q'') as (qq & q0  & q'0 & -> & ->).
    (* lft_intersect_acc : (q).[κ] ∗ (q).[κ'] -∗ *)
    iExists qq. iDestruct "HL" as "[$ HL2]". iDestruct "Hκ" as "[Hκ1 Hκ2]".
    iDestruct "Hκs" as "[Hκs1 Hκs2]". iModIntro. simpl.
    (* Suppose you only have (q0 + qq).[κ \ lft_intersect_list κs]; then we are still okay. *)
    iDestruct (lft_tok_sep' with "Hκ1 Hκs1") as "[$ Hclose3]".
    (* rewrite -lft_tok_sep. iSplitL "Hκ1 Hκs1".
    { by iFrame. } *)
    iIntros "Hκκs".
    iDestruct ("Hclose3" with "Hκκs") as "[Hκ1 Hκs1]".
    (*iIntros "[Hκ1 Hκs1] HL1".*)iIntros "HL1". iMod ("Hclose2" with "[$Hκs1 $Hκs2] [$HL1 $HL2]") as "HL".
    iMod ("Hclose1" with "[$Hκ1 $Hκ2] HL") as "HL". done.
  Qed.

  Lemma lctx_lft_alive_local' `{lftG Σ, invG Σ} E L κ q0 κ0 κs:
    (κ,(q0,κ0)) ⊑ₗ κs ∈ L → Forall (lctx_lft_alive' E L) κs → (lctx_lft_alive' E L) κ.
  Proof.
    iIntros ([i HL]%elem_of_list_lookup_1 Hκs F qL ?) "#HE HL".
    iDestruct "HL" as "[HL1 HL2]". rewrite {2}/llctx_interp' /llctx_elt_interp'.
    iDestruct (big_sepL_lookup_acc with "HL2") as "[Hκ Hclose]". done.
    iDestruct "Hκ" as (κ1) "(EQ & Htok & [Htok'1 Htok'2] & #Hend)". simpl. iDestruct "EQ" as %[-> EQ].
    iAssert (∃ q', q'.[(foldr lft_intersect static κs) ⊓ κ0] ∗
      (q'.[(foldr lft_intersect static κs) ⊓ κ0] ={F}=∗ (qL / 2 * q0 / 2).[κ0] ∗ llctx_interp' L (qL / 2)%Qp))%I
      with "[> HE HL1 Htok'1]" as "H".
    { move:(qL/2)%Qp=>qL'. clear HL. iClear "Hend".
      iInduction Hκs as [|κ κs Hκ ?] "IH" forall (qL').
      - iDestruct "Htok'1" as "[Htok'1 Htok'2]".
        iExists (*1*)(qL' * q0 / 2 / 2)%Qp.
        iFrame "Htok'2".
        iSplitL "Htok'1"; last auto.
        iModIntro.
        rewrite /=.
        by rewrite left_id.
        iModIntro.
        iIntros.
        rewrite /= left_id.
        by iFrame.
        (* iApply lft_tok_static. *)
      - iDestruct "HL1" as "[HL1 HL2]".
        rewrite -{3}(Qp_div_1 (qL')).
        rewrite -(Qp_div_S qL' 1).
        rewrite Qp_mult_plus_distr_l.
        rewrite Pos.mul_1_r.
        rewrite -Qp_mult_plus_distr_r.
        rewrite -{3 4}(Qp_mult_1_r q0).
        rewrite -Qp_mult_plus_distr_r.
        rewrite (assoc Qp_mult).
        (*                    (Qcanon.Qcmult (Qp_car (Qp_mult (Qp_div qL' (xO xH)) q0))
                      (Qp_car (Qp_plus Qp_one Qp_one)))
                   (numbers.Qp_mult_obligation_1 (Qp_mult (Qp_div qL' (xO xH)) q0)
                      (Qp_plus Qp_one Qp_one))) (xO xH)) κ0)) (xO (xI (xO xH)))) *)
        (* Qcanon.Qc eq *)
        assert (@eq Qcanon.Qc (Qcanon.Qcplus Qp_one Qp_one) (Qc_of_Z 2%Z)) as Hq1.
        { change 2%Z with (1 + 1)%Z.
          by rewrite Z2Qc_inj_add. }
        (*rewrite -H1.
          rewrite /Qcanon.Qcplus /=.
          rewrite /=.
        assert ().*)
        (* rewrite {2}/Qp_mult.
        rewrite {4}/Qp_div. *)
        (*rewrite (comm Qp_mult _ 2%Qp).*)
        (*assert (∀ k rk c r (*: Qcanon.Qc*), (mk_Qp k rk * 2 / 2)%Qp = mk_Qp c r →
               (∃ r', mk_Qp (k * 2 / 2)%Qp r' = mk_Qp k r'))%Qp.*)

        assert (∀ k : Qp, ∀ r, (k * ((*Qp_of_Qc*) (*(Qcanon.Q2Qc Qc_of_positive 2%positive)*)(mk_Qp ((*Qcanon.Q2Qc*) (Qc_of_Z (Zpos (xO xH)))) r))) / 2%positive = k)%Qp as Hqq.
        { clear.
          intros.
          apply Qp_eq.
          rewrite /=.
          change 2%Qp with (Qc_of_Z (Zpos (xO xH))).
          by eapply Qcanon.Qcdiv_mult_l. }
        (*change 2%Qp with (Qc_of_Z (Zpos (xO xH))).*)
        (* rewrite {2}/Qp_mult. 
        rewrite /Qp_plus. *)
        rewrite -Hq1 in Hqq.
        rewrite Hqq.
        iDestruct "Htok'1" as "[Htok'1 Htok'2]".
        (*rewrite H2.
        rew
        Set Printing All.
        rewrite (Qp_eq _ _) in H1.
        rewrite H1.

        Set Printing All.
        assert (2c).
        rewrite (H1 (qL' / 2 * q0)%Qp).
        rewrite {4}/Qp_div.
          assert (Qcanon.Qcplus (Qcanon.Q2Qc (QArith_base.Qmake (Zpos xH) xH)) (Qcanon.Q2Qc (QArith_base.Qmake (Zpos xH) xH))= (Qc_of_Z 2)).
          { Set Printing All.
            rewrite /Qcanon.Qcplus /=.
            rewrite /Qreduction.Qred.
            rewrite /=.
            admit. }
          rewrite H.
          by apply Qcanon.Qcdiv_mult_l.
          done. *)
          (*apply 
            rewrite /Qcanon.Q2Qc /=.
            rewrite /Qc_of_Z.
            rewrite /=.
            rewrite /QArith_base.inject_Z.
            rewrite /=.
            rewrite /Qcanon.Qcplus.
            rewrite /=.
            rewrite /Qreduction.Qred.
            rewrite /=.
            rewrite /Qcanon.Q2Qc.
            rewrite /Qreduction.Qred.
            rewrite /=.
            rewrite /QArith_base.Qplus.
            rewrite /=.
            
            rewrite /inject_Z_Qred.
            reflexivity.
            rewrite /Qcanon.Qred_involutive.
            rewrite /QArith_base.Qmake.
            
            f_equal.
            rewrite Qp_eq.
          Set Printing All.
          eapply Qcanon.Qcdiv_mult_l.
          pose proof (Qcanon.Qcmult_div_r).
          pose proof (Qcanon.Qcdiv_mult_l).
          
          rewrite /Qc_of_Z /=.
          rewrite Qcanon.Qcmult_div_r.
          
          rewrite -Qp_eq.
          rewrite Qcanon.Qcmult_div_r. }
          rewrite /Qp_div /Qp_mult /=.
          rewrite (Qcanon.Qcdiv_mult_l k 2).

          rewrite Qcanon.Qcmult_div_r.

          (*destruct k.*)
          pose (Qp_prf) as Qp_prf'.
          rewrite /=.
          rewrite Qcanon.Qcmult_div_r.

            in Qp_prf'.
          
          split.
          f_equal.
          
          f_equal.
          
          rewrite /Qp.
          f_equiv.
          f_equal.
        rewrite {5}/Qp_div.
        rewrite {2}/Qp_mult.
        
        rewrite Qcanon.Qcmult_div_r.

        rewrite Qp_mult_plus_distr_l.
        
        rewrite {4}/Qp_div.
        rewrite -Qcanon.Qcdiv_mult_l.

        rewrite Qp_mult_plus_distr_l.
        rewrite /Qp_div.
        rewrite -Qcanon.Qcdiv_mult_l.
        rewrite 
        
O        
        
        rewrite Qp_div_S.
        rewrite -(Qp_div_S (qL' * q0) 2).
        rewrite /=.
        
        rewrite -(Qp_div_S (qL * q0) 2).
*)
        (*rewrite -{3}(Qp_div_1 (qL')).
        iDestruct "Htok'1" as "[Htok'1 Htok'2']".
        rewrite -{3}(Qp_div_1 (qL')).
        rewrite -(Qp_div_S qL' 1).
        rewrite Pos.mul_1_r.
        rewrite Qp_mult_plus_distr_l.
        rewrite -Qp_mult_assoc.*)
        (* change (2 * 2)%positive with 4%positive.
        rewrite Pos.mul_1_r.
        rewrite Qp_mult_plus_distr_l.
        rewrite -{3}(Qp_div_1 (qL')) -(Qp_div_S _ 1) Pos.mul_1_r Qp_mult_plus_distr_l.*)
        (*iDestruct "Htok'1" as "[Htok'1 Htok'2]".*)
        (* rewrite Pos.mul_1_r.
        rewrite (comm _ 2 1)%Qp.
        rewrite _mul_1_r.
        rewrite (Qp_mult_1_r 2).
        rewrite Qp_mult_comm.
        iDestruct "Htok'" as "[Htok'1 Htok'2]". *)
        iMod (Hκ with "HE HL1") as (q') "[Htok Hclose]". done.
        (* rewrite -frac.is_op_frac.
        rewrite Qp_div_S.
        rewrite Qp_div_comm. *)
        iMod ("IH" with "[%] HL2 Htok'1") as (q'') "[Htok' Hclose']".
        { simpl in EQ.
          rewrite -assoc lft_intersect_comm in EQ.
          by eapply lft_disjoint_intersect_l in EQ as [? _]. }
        (*rewrite -lft_tok_sep.
        iDestruct "Htok'" as "[Htok' Htok'1]".*)
        destruct (Qp_lower_bound q' q'') as (q1 & q'2 & q''2 & -> & ->).
        iExists q1. (*rewrite -lft_tok_sep. (*iDestruct "Htok'" as "[$ Hr']".*)
        rewrite /=.
        rewrite -lft_tok_sep.*)
        iDestruct "Htok" as "[Htok Hr''']".
        iDestruct "Htok'" as "[Htok' Hr']".
        rewrite /= -assoc.
        iDestruct (lft_tok_sep' with "Htok Htok'") as "[$ Hclose'']".
        (*simpl.*)
        (*iDestruct "Htok" as "[$ Hr''']".
        iDestruct "Htok'" as "[$ Hr']".
        iDestruct "Htok'1" as "[$ Hr'']".*)
        (*iIntros "!>[[Hκ Hκ'] Hfold]".*)
        iIntros "!>Htok".
        iDestruct ("Hclose''" with "Htok") as "[Hκ Hfold]".
        iMod ("Hclose" with "[$Hκ $Hr''']") as "$".
        replace (qL' / 2 * q0 / 2)%Qp with (qL' * q0 / 2 / 2)%Qp; last first.
        {
          clear.
          f_equal.
          apply Qp_eq.
          rewrite (comm _ (qL' / 2)%Qp q0).
          rewrite (comm _ qL').
          rewrite /Qp_div /=.
          (* Field_theory.field_theory *)
          pose proof (Field_theory.Fdiv_def Qcanon.Qcft qL' 2%Z).
          rewrite H.
          by rewrite (Qcanon.Qcmult_assoc q0 qL' _). }
        iFrame "Htok'2".
        iApply ("Hclose'"). iFrame.
    }
    iDestruct "H" as (q') "[Htok' Hclose']". (*rewrite -{5}(Qp_div_2 qL).*)
(*    setoid_rewrite -Qp_div_2.
    replace (qL)%Qp with (qL /2 + qL/2)%Qp at 4; last by apply Qp_div_2.*)
    replace (llctx_interp' L qL) with (llctx_interp' L (qL / 2 + qL/2))%Qp; last first.
    { f_equal.
      by apply Qp_div_2. }
    (* assert (qL = qL/2 + qL/2). *)
    (* qL / 2 * q0).[κ0] *)
    destruct (Qp_lower_bound q' (qL/2)) as (q1 & q'2 & q''2 & -> & ->) eqn:Hql'.
    (* ((q1 + q''2) * q0).[κ0] *)
    (*   |={F}=> ((q1 + q''2) * q0 / 2).[κ0] *)
    iExists q1. rewrite -(assoc _ _ κ1 κ0) (comm _ κ1 κ0) (assoc _ _ κ0 κ1).
    (*rewrite -(lft_tok_sep q1). (*-(lft_tok_sep q1).*)
    iDestruct "Htok" as "[$ Htok]".
    iDestruct "Htok'" as "[$ Htok']".*)
    iDestruct "Htok" as "[Hκ1 Htok]".
    iDestruct "Htok'" as "[Hκs1 Htok']".
    iDestruct (lft_tok_sep' with "Hκs1 Hκ1") as "[$ Hclose'']".
    (*rewrite Qp_mult_plus_distr_l.*)
    (*rewrite -!lft_tok_sep.
    (* iDestruct "Htok'" as "[$ Htok']". *)
    iIntros "!>[Hfold Hκ0]".*)
    iIntros "!>Hκ".
    iDestruct ("Hclose''" with "Hκ") as "[Hfold Hκ0]".
    iMod ("Hclose'" with "[Hfold Htok']") as "[H1 Hclose']".
    { iDestruct "Hfold" as "[$ $]".
      iDestruct "Htok'" as "[$ $]". }
    (* rewrite /= in Hql'.
    iDestruct  *)
    iFrame.
    rewrite /llctx_interp' /llctx_elt_interp'. iApply "Hclose". iExists κ1.
    rewrite -(assoc _ _ κ0 κ1).
    rewrite (comm _ κ0 κ1).
    rewrite -assoc.
    iSplitR; first done.
    by iFrame.
  Qed.


  Lemma lctx_lft_alive_incl `{lftG Σ, invG Σ} E L κ κ':
    lctx_lft_alive E L κ → lctx_lft_incl E L κ κ' → lctx_lft_alive E L κ'.
  Proof.
    iIntros (Hal Hinc F qL ?) "#HE HL".
    iAssert (κ ⊑ κ')%I with "[#]" as "#Hincl". rewrite Hinc.
    iDestruct ("HL" with "HE") as "%".
    by iApply lft_incl_syntactic_semantic.
    (*iDestruct "#HL" as "HL".*)
    (* iApply (Hinc with "HL HE"). *)
    iMod (Hal with "HE HL") as (q') "[Htok Hclose]". done.
    iMod (lft_incl_acc with "Hincl Htok") as (q'') "[Htok Hclose']". done.
    iExists q''. iIntros "{$Htok}!>Htok". iApply ("Hclose" with "[> -]").
    by iApply "Hclose'".
  Qed.

  Definition typed_body' `{typeG Σ} (E : elctx) (L : llctx) (C : cctx) (T : tctx) (e : expr) :=
  (∀ tid : na_inv_pool_name,
     lft_ctx
     -∗ elctx_interp E
        -∗ na_own tid ⊤
           -∗ llctx_interp' L 1%Qp
              -∗ cctx_interp tid C -∗ tctx_interp tid T -∗ WP e {{ _, cont_postcondition }})%I.
  Global Arguments typed_body _ _ _ _ _%E.

  (*Lemma type_newlft0 `{typeG Σ} {E L C T} κs e :
    Closed [] e →
    (∀ κ, typed_body' E (((lft_intersect_list κs ⊓ κ, (1%Qp, static)) ⊑ₗ κs) :: L) C T e) -∗
    typed_body' E L C T (Newlft ;; e)%E.
  Proof.
    clear.
    iIntros (Hc) "He". iIntros (tid) "#LFT #HE Htl HL HC HT".
    iMod (lft_create with "LFT") as (Λ) "[Htk #Hinh]"; first done.
    set (κ' := lft_intersect_list κs). wp_seq.
    iApply ("He" $! (((*κ' ⊓ *)Λ)(*,(1%Qp,static)*)) with "LFT HE Htl [HL Htk] HC HT").
    rewrite /llctx_interp /=. iFrame "HL".
    iExists Λ. iSplit; first by rewrite /= right_id. iFrame.
    rewrite /= -lft_tok_static.
    by iSplitL.
  Qed.*)
  Lemma type_newlft0 `{Htyp : typeG Σ} {E L C T} κs e :
    Closed [] e →
    ((∀ κ, @typed_body' Htyp E (((κ,(1%Qp,static)) ⊑ₗ κs) :: L) C T e) -∗
    @typed_body' Htyp E L C T (Newlft ;; e)%E).
  Proof.
    clear.
    simpl.
    iIntros (Hc) "He". iIntros (tid) "#LFT #HE Htl HL HC HT".
    iMod (lft_create_strong' (lft_intersect_list κs) with "LFT")
      as (Λ Hdisjoint) "[Htk #Hinh]"; first done.
    revert Hdisjoint.
    set (κ' := lft_intersect_list κs). intros Hdisjoint.
    wp_seq.
    iApply ("He" $! ((κ' ⊓ Λ)) with "LFT HE Htl [HL Htk] HC HT").
    rewrite /llctx_interp /=. iFrame "HL".
    iExists Λ. iSplit; first by rewrite /= !right_id. iFrame.
    rewrite /= -lft_tok_static.
    by iSplitL.
  Qed.

  Definition elctx_elt_interp'' (x : elctx_elt) : iProp Σ :=
    stronger0 x.1 x.2.

  Lemma lctx_equalize_lft'' (*qL*) κ1 κ2 `{!frac_borG Σ} :
    lft_ctx -∗ llctx_elt_interp' ((κ1,(1%Qp,static)) ⊑ₗ [κ2]%list) (*qL*)1%Qp
    (*-∗ (□ ((1).[κ2] ={↑lftN,∅}▷=∗ [†κ2]))*)
    ={(*↑lftN*)⊤(*⊤ ∖ ↑lftN, ⊤*)}▷=∗
      elctx_elt_interp'' (κ2 ⊓ κ1 ⊑ₑ κ2) ∗ elctx_elt_interp'' (κ2(* ⊓ κ2*) ⊑ₑ κ2 ⊓ κ1).
  Proof.
    iIntros "#LFT". iDestruct 1%Z as (κ) "([% %] & Hκ & Hq & #Hdead)"; simplify_eq/=. (*iDestruct 1 as (κ) "(% & Hκ & ?)"; simplify_eq/=.*)
    rename (*H3 into Hincl, *)H4 into Hdisj.
    (* iIntros "#Hdead2". *)
    rewrite !right_id in (*Hincl *)Hdisj.
    rewrite !right_id.
    rename κ into κ1.
    iSplitR; first by iApply lft_intersect_incl_stronger0_l.
    iApply lft_incl_stronger0_glb; first by iApply lft_incl_stronger0_refl.
    simpl.
    iApply lft_incl_stronger0_glb; first by iApply lft_incl_stronger0_refl.
    destruct (decide (κ1 = static)) as [->|Hκ1_static].
    { iIntros "!> !> !>".
      by iApply lft_incl_stronger0_static. }
    destruct (decide (κ2 = static)) as [->|Hκ2_static].
    { admit. }
    iIntros "!> !>".
    iAssert (1.[κ1] (*∨ 1.[κ2]*) ∨
             (∃ q q' : Qp, ⌜(q + q' = 1)%Qp⌝ ∗ (q).[κ1] ∗ (q').[κ2]))%I with "[Hκ]" as "H".
    { by iLeft. }
    iMod (inv_alloc lftN with "H") as "#Hinv".
    iIntros "!>".
    iAlways; iSplitL.
    - iIntros (κ'' q q') "Hκ".
      (*destruct (lft_tok_sep'_2 κ2 κ1) as (κ0_ & Heq_ & Heq'_ & Hequiv_).
      symmetry in Heq_.
      pose proof (lft_intersect_inj_1' _ _ _ Hdisj Heq'_ Heq_) as <-. clear Heq_ Heq'_.*)
      (*destruct (lft_tok_sep'_2 (κ1 ⊓ κ'') (κ2 ⊓ κ'')) as (κ0_ & Heq_ & Heq'_ & Hequiv_').*)
      (*destruct (lft_tok_sep'_2 (κ1 ⊓ κ'') κ2) as (κ0_ & Heq_ & Heq'_ & Hequiv_').
      destruct (decide (κ0_ = static)) as [->|Hκ0__static].
      destruct (lft_tok_sep'_2 κ'' (κ1 ⊓ κ2)) as (κ0_ & Heq_ & Heq'_ & Hequiv_').
      destruct (decide (κ0_ = static)) as [->|Hκ0__static].
      { rewrite right_id in Heq_.
        rewrite Heq_.
        rewrite (comm _ κ2) {2 3}(comm _ κ1 κ2).
        rewrite (comm _ κ1 (lft_intersect κ'' _)).
        rewrite -!assoc !idemp.
        rewrite (comm _ κ2).
        iFrame "Hκ".
        auto. }*)
      (*destruct (lft_tok_sep'_2 (κ1 ⊓ κ'') κ2) as (κ0_ & Heq_ & Heq'_ & Hequiv_').
      destruct (decide (κ0_ = static)) as [->|Hκ0__static].

      destruct (lft_tok_sep'_2 κ'' (κ1 ⊓ κ2)) as (κ0_ & Heq_ & Heq'_ & Hequiv_').
      destruct (decide (κ0_ = static)) as [->|Hκ0__static].
      { rewrite right_id in Heq_.
        rewrite Heq_.
        rewrite (comm _ κ2) {2 3}(comm _ κ1 κ2).
        rewrite (comm _ κ1 (lft_intersect κ'' _)).
        rewrite -!assoc !idemp.
        rewrite (comm _ κ2).
        iFrame "Hκ".
        auto. }*)
      iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; rename H3 into Hq'.
      { by apply leibniz_equiv, lft_intersect_static_L in Hq' as ->. }
      setoid_rewrite frac_valid' in Hq'.
      iDestruct "Hκ" as "[Hκ Hκ_]".
      iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; rename H3 into Hq.
      { by apply leibniz_equiv, lft_intersect_static_L in Hq as ->. }
      apply (Qcanon.Qcle_lt_or_eq q Qp_one) in Hq as [Hq| ->%(Qp_eq _ Qp_one)];
        last first.
      { by apply Qp_not_plus_q_ge_1 in Hq'. }
      rename q' into q_.
      clear (*q' *)Hq'.
      destruct (decide (κ'' = static)) as [->|Hκ''_static].
      { rewrite !right_id.
        iInv lftN as "> H" "Hclose".
        iDestruct "H" as "[H|H]".
        { iFrame "Hκ_".
          apply (Qp_lt_sum _ Qp_one) in Hq as [q' Hq].
          rewrite {4}Hq.
          iDestruct "H" as "[Hκ1 Hκ1']".
          iMod ("Hclose" with "[Hκ Hκ1']") as "_".
          { iRight.
            iExists q', q.
            iFrame.
            iPureIntro; apply Qp_eq; apply Qp_eq in Hq as ->; simpl; field. }
          iIntros "{$Hκ1} !> Hκ1".
          iInv lftN as "> H" "Hclose".
          iDestruct "H" as "[H|H]".
          { iCombine "H Hκ1" as "Hκ".
            iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; rename H3 into Hq0; first done.
            setoid_rewrite frac_valid' in Hq0.
            by apply Qp_not_plus_q_ge_1 in Hq0. }
          iDestruct "H" as (q0 q0') "(% & H1 & H2)"; rename H3 into Hq0.
          iCombine "Hκ1 H1" as "Hκ".
          iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; rename H3 into Hq'; first done.
          setoid_rewrite frac_valid' in Hq'.
          assert (q <= q0')%Qc as Hqlt.
          { rewrite -Hq0 in Hq'.
            unfold Qcle in *.
            setoid_rewrite Qred_le in Hq'.
            nra. }
          clear Hq' q' Hq.
          rename q0 into q', q0' into q0, Hq0 into Hq.
          apply Qcanon.Qcle_lt_or_eq in Hqlt as [[q0' ->]%Qp_lt_sum| <-%Qp_eq]; last first.
          { rewrite Qp_plus_comm Hq.
            by iMod ("Hclose" with "[$Hκ]") as "_". }
          rewrite Qp_plus_assoc in Hq.
          iDestruct "H2" as "[Hκ2 H2]".
          iMod ("Hclose" with "[Hκ H2]") as "_"; last done.
          iRight.
          iExists _, _.
          iFrame.
          iPureIntro; apply Qp_eq; apply Qp_eq in Hq as <-; simpl; field.
          (*pose proof (lft_intersect_inj_1' _ _ _ Hdisj Heq').

          rewrite right_id in Heq.
          rewrite -Heq in Heq'.
          apply lft_disjoint_intersect_l in Heq' as [Heq'1 Heq'2].
          pose proof (lft_intersect_inj_1').
          pose proof (lft_intersect_inj_1' _ _ _ Heq' Hdisj' Heq) as ->. clear Heq_ Heq'_.*)
          (*assert (κ2 ## static) as Hdisj'.
          { rewrite comm.
            eapply lft_disjoint_intersect_l.
            rewrite right_id.
            by rewrite comm. }
          pose proof (lft_intersect_inj_1' _ _ _ Heq' Hdisj' Heq) as ->. *) }
        iDestruct "H" as (q0 q0') "(% & H1 & H2)"; rename H3 into Hq0.
        iCombine "Hκ_ Hκ H2" as "Hκ".
        iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; rename H3 into Hq'; first done.
        setoid_rewrite frac_valid' in Hq'.
        assert (q < q0)%Qc as Hqlt.
        { rewrite -Hq0 in Hq' Hq.
          setoid_rewrite Qred_le in Hq'.
          setoid_rewrite Qred_correct in Hq'.
          pose proof (Qp_prf q_) as Hd.
          unfold Qclt in *.
          rewrite -(canon q_) in Hd.
          setoid_rewrite Qred_lt in Hd.
          (*apply Q2Qc_eq_iff in Hq0.*)
          nra. }
        iDestruct "Hκ" as "[$ Hκ]".
        clear q_ Hq' Hq.
        rename q0 into q', q0' into q0, Hq0 into Hq.
        (* apply Qcanon.Qcle_lt_or_eq in Hqlt as [[q0' ->]%Qp_lt_sum| <-%Qp_eq]; last first.
        { rewrite Qp_plus_comm Hq.
          by iMod ("Hclose" with "[$Hκ]") as "_". } *)
        apply Qp_lt_sum in Hqlt as [q0' ->].
        iDestruct "H1" as "[Hκ1 H1]".
        iMod ("Hclose" with "[Hκ H1]") as "_".
        { iRight.
          iExists _, _.
          iFrame.
          iPureIntro; apply Qp_eq; apply Qp_eq in Hq as <-; simpl; field. }
        iIntros "{$Hκ1} !> Hκ1".
        iInv lftN as "> H" "Hclose".
        iDestruct "H" as "[H|H]".
        { iCombine "H Hκ1" as "Hκ".
          iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; rename H3 into Hq0; first done.
          setoid_rewrite frac_valid' in Hq0.
          by apply Qp_not_plus_q_ge_1 in Hq0. }
        rewrite -Qp_plus_assoc in Hq.
        remember (q0' + q0)%Qp as q0'_ eqn:Hfoo_ in Hq; clear q0' q0 Hfoo_;
          rename q0'_ into q'.
        iDestruct "H" as (q0 q0') "(% & H1 & H2)"; rename H3 into Hq0.
        iCombine "Hκ1 H1" as "Hκ".
        iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; rename H3 into Hq'; first done.
        setoid_rewrite frac_valid' in Hq'.
        assert (q <= q0')%Qc as Hqlt.
        { rewrite -Hq0 in Hq'.
          unfold Qcle in *.
          setoid_rewrite Qred_le in Hq'.
          nra. }
        clear Hq' q' Hq.
        rename q0 into q', q0' into q0, Hq0 into Hq.
        apply Qcanon.Qcle_lt_or_eq in Hqlt as [[q0' ->]%Qp_lt_sum| <-%Qp_eq]; last first.
        { rewrite Qp_plus_comm Hq.
          by iMod ("Hclose" with "[$Hκ]") as "_". }
        rewrite Qp_plus_assoc in Hq.
        iDestruct "H2" as "[Hκ2 H2]".
        iMod ("Hclose" with "[Hκ H2]") as "_"; last done.
        iRight.
        iExists _, _.
        iFrame.
        iPureIntro; apply Qp_eq; apply Qp_eq in Hq as <-; simpl; field.
        (*

            iPureIntro.
            rewrite -Hq.

          rewrite Qp_plus_assoc in Hq.
          iDestruct "H2" as "[Hκ2 H2]".
          iMod ("Hclose" with "[Hκ H2]") as "_"; last done.
          iRight.
          iExists _, _.
          iFrame.
          iPureIntro; apply Qp_eq; apply Qp_eq in Hq as <-; simpl; field.


          pose proof (Qp_bounded_split 1%Qp q0).
          destruct (Qp_lower_bound q q0).
          iCombine "Hκ1 H1" as "Hκ".
          iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; rename H3 into Hq'; first done.
          setoid_rewrite frac_valid' in Hq'.
          assert (q <= q0')%Qc as Hqlt.
          { rewrite -Hq0 in Hq'.
            unfold Qcle in *.
            setoid_rewrite Qred_le in Hq'.
            nra. }
          clear Hq' q' Hq.
          rename q0 into q', q0' into q0, Hq0 into Hq.
          apply Qcanon.Qcle_lt_or_eq in Hqlt as [?| <-%Qp_eq]; last first.
          { clear q' Hq.
            rename q0 into q', Hq0 into Hq. *) }
      (* apply (Qp_lt_sum _ Qp_one) in Hq as [q0 Hq]. *)
      (* κ'' can be divided into three disjoint parts:
         κ'' \ (κ1 ∧ κ2), κ'' ∨ κ1, and κ'' ∨ κ2.

         ((κ'' \ κ1) ∨ (κ'' \ κ2)), κ'' ∨ κ1, κ'' ∨ Κ2.

         So taking the first part out leaves (κ'' ∨ κ1) ⋅ (κ'' ∨ κ2).
         Taking it out does *not* touch κ2 at all since the first part is disjoint from κ2,
         so we have left from κ'' ∧ κ2

         ((κ'' ∨ κ1) ⋅ (κ'' ∨ κ2)) ∧ κ2
         -∗
         ((κ'' ∨ κ1) ∧ (κ'' ∨ κ2)) ∧ κ2


         ((κ'' ∨ κ1) ∧ κ'' ∨ (κ'' ∨ κ1) ∧ κ2) ∧ κ2
         ((κ'' ∧ κ'' ∨ κ1 ∧ κ'') ∨ (κ'' ∧ κ2 ∨ κ1 ∧ κ2)) ∧ κ2
         ((κ'' ∨ κ1 ∧ κ'') ∨ (κ'' ∧ κ2 ∨ κ1 ∧ κ2)) ∧ κ2
         (κ'' ∨ κ1 ∧ κ'') ∧ κ2 ∨ (κ'' ∧ κ2 ∨ κ1 ∧ κ2) ∧ κ2
         (κ'' ∧ κ2) ∨ (κ1 ∧ κ'' ∧ κ2) ∨ (κ'' ∧ κ2 ∧ κ2) ∨ (κ1 ∧ κ2 ∧ κ2)
         (κ'' ∧ κ2) ∨ (κ1 ∧ κ'' ∧ κ2) ∨ (κ'' ∧ κ2) ∨ (κ1 ∧ κ2)
         (κ'' ∧ κ2) ∨ (κ1 ∧ κ'' ∧ κ2) ∨ (κ1 ∧ κ2)
         (κ'' ∨ (κ1 ∧ κ'') ∨ κ1) ∧ κ2
         (κ'' ∨ κ1) ∧ κ2


         THIS ONE:
           (κ'' \ (κ1 ∧ κ2)) ⋅ ((κ'' ∨ κ1) ∧ κ2)

           (κ'' \ (κ1 ∧ κ2)) ⋅ ((κ'' ∨ κ1) ⋅ (κ2 \ (κ'' ∨ κ1)))

           (κ'' \ (κ1 ∧ κ2)) ⋅ ((κ'' ∨ κ1) ⋅ (κ2 \ κ'' ∧ κ2 \ κ1))
           (κ'' \ (κ1 ∧ κ2)) ⋅ ((κ'' ∨ κ1) ⋅ (κ2 \ κ'' ∧ κ2))

         THIS ONE (part 2):
           (κ'' \ (κ1 ∧ κ2)) ⋅ (κ'' ∨ κ1) ⋅ κ2

         In other words...
         we have the part of κ'' not in either (exclusive), the part
         of κ'' shared by κ1 (exclusive), and κ2 (exclusive).

         What we want:
           (κ'' \ (κ1 ∧ κ2)) ⋅ (κ'' ∨ κ2) ⋅ κ1

         Now, if κ'' ∨ κ1 is non-static, then we can get it out from (q).[κ1], so we can still
         put bounds on κ2 with it.  In fact, we will have two invariants:

           Have: (κ'' \ (κ1 ∧ κ2)) ⋅ (κ'' ∨ κ1) ⋅ (κ'' ∨ κ2) ⋅ (κ2 \ κ'')
                 (κ1 behind invariant, but only need κ1 \ κ'')
           Want: (κ'' \ (κ1 ∧ κ2)) ⋅ (κ'' ∨ κ2) ⋅ (κ'' ∨ κ1) ⋅ (κ1 \ κ'')
                 ((κ2 \ κ'') ⋅ (κ1 ∨ κ'') behind invariant, but only need κ2 \ κ'')
         Idea: pluck out (κ1 \ κ'') rather than κ1, leaving behind (κ1 ∨ κ'').
         Replace (κ1 \ κ'') with (κ2 \ κ''), so you always have:

         Note: if κ'' overlaps κ1 you may have issues, but you might ask that κ1 not be on the
         lhs (in κ''\κ2) to prevent cycles.

                 (κ2 \ κ'') ⋅ (κ1 ∨ κ'').

         We can limit this to κ1 ⋅ κ2 ≤ κ'' if needed since any part of κ'' that doesn't satisfy
         that equation is just disjoint from the whole thing.

         Start with (q).[κ2 \ κ''].

         Looking for (q).[κ1 \ κ''], leave behind (q).[κ1 ∨ (κ'' ∨ ...)] ⋅ (q).[κ2 \ κ''].
         Key idea: if already has (1-q).[κ2 \ κ''], and it is not static, die.
         So can't have that much, hence must have at least (q).[κ1 \ κ''].
 or (1-q).[κ'' ∨ κ1]

         Idea is: if we have (q).(κ1 ∨ κ'') and (1 - q).[κ2 \ κ'']

         Among other 

         If κ'' ∨ κ2 = static, want...
           κ'' \ (κ1 ∧ κ2) ⋅ κ1
           (κ'' \ κ1 ∨ κ'' \ κ2) ⋅ κ1
           (κ'' \ κ1 ∨ κ'') ⋅ κ1
           (κ'' \ κ1) ⋅ κ1

         and have...
           (κ'' \ κ1) ⋅ (κ'' ∨ κ1) ⋅ κ2

         It follows that in this situation, we can easily exchange the κ2 for a κ1
         and satisfy expectations.

         If κ'' ∨ κ1 = static, have...
           (κ'' \ κ2) ⋅ κ2
           (κ'' \ κ2) ⋅ (κ2 \ κ'') ⋅ (κ2 ∨ κ'')
         and want...
           (κ'' \ κ2) ⋅ (κ'' ∨ κ2) ⋅ κ1

        κ'' \ (κ1 ∧ κ2) ⋅ κ1
         (κ'' \ κ1 ∨ κ'' \ κ2) ⋅ κ1
         (κ'' \ κ1 ∨ κ'') ⋅ κ1
         (κ'' \ κ1) ⋅ κ1

         and have...
         (κ'' \ κ1) ⋅ (κ'' ∨ κ1) ⋅ κ2


         (κ'' ∨ κ'' ∧ κ2) \ (κ1 ∧ κ2) ⋅ κ1
         (κ'' \ (κ1 ∧ κ2)) ∨ ((κ'' ∧ κ2) \ (κ1 ∧ κ2))
         (κ'' \ (κ1 ∧ κ2)) ∨ (κ'' \ (κ1 ∧ κ2) ∧ )

         - Invariant 1: a mapping from lifetimes to tokens.

         Then for every "extra" part of κ'' overlapping κ1 (κ'' ∨ κ1), we need
         to take the corresponding chunk out of κ2, but in turn we 

         If κ'' ≥ κ2 and κ'' ≥ κ1, we can get this by modularity:
           (κ'' \ (κ1 ∧ κ2)) ⋅ (κ'' ∨ κ1) ⋅ κ2
           (κ'' \ (κ1 ∧ κ2)) ⋅ κ'' ∧ (κ1 ⋅ κ2)
           (κ'' \ (κ1 ∧ κ2)) ⋅ κ'' ∧ (κ2 ⋅ κ1)
           (κ'' \ (κ1 ∧ κ2)) ⋅ (κ'' ∨ κ2) ⋅ κ1

         Otherwise, ¬((κ1 ⋅ κ2) ≤ κ'').
         That is, ¬((κ1 ∪ κ2) ⊆ κ'')
         That is, (κ1 ⋅ κ2) \ κ'' ≠ static.

         Observation: if κ'' ∨ κ1 

         If κ'' ≥ κ2, we can get this by modularity:
           (κ'' \ (κ1 ∧ κ2)) ⋅ (κ'' ∨ κ1) ⋅ κ2
           (κ'' \ (κ1 ∧ κ2)) ⋅ κ'' ∧ (κ1 ⋅ κ2)
           (κ'' \ (κ1 ∧ κ2)) ⋅ κ'' ⋅ (κ1 ⋅ κ2) \ κ''
           (κ'' \ (κ1 ∧ κ2)) ⋅ κ'' ⋅ κ1 \ κ'' ⋅ κ2 \ κ''

           (κ'' \ (κ1 ∧ κ2)) ⋅ κ'' ⋅ κ1 \ κ'' ⋅ κ2 \ κ''
         
           (κ'' \ (κ1 ∧ κ2)) ⋅ κ1 \ κ'' ⋅ κ2 \ κ''


           (κ'' \ (κ1 ∧ κ2)) ⋅ ((κ'' ∧ κ2) ∨ (κ1 ∧ κ2))
           (κ'' \ (κ1 ∧ κ2)) ⋅ ((κ'' ∧ κ2) ∨ (κ1 ⋅ κ2))
           (κ'' \ (κ1 ∧ κ2)) ⋅ ((κ'' ⋅ (κ2 \ κ'')) ∨ (κ1 ⋅ κ2))

           κ'' ≥ κ2 → (κ'' \ (κ1 ∧ κ2)) ⋅ (κ'' ∨ (κ1 ∧ κ2))


         ((κ'' ∨ κ1) ∧ κ'' ∨ (κ'' ∨ κ2) ∧ κ2) ∧ κ2
         ((κ'' ∧ κ'' ∨ κ1 ∧ κ'') ∨ (κ'' ∧ κ2 ∨ κ2 ∧ κ2)) ∧ κ2
         ((κ'' ∨ κ1 ∧ κ'') ∨ (κ'' ∧ κ2 ∨ κ2)) ∧ κ2
         (κ'' ∨ κ1 ∧ κ'') ∧ κ2 ∨ (κ'' ∧ κ2 ∨ κ2) ∧ κ2
         (κ'' ∧ κ2) ∨ (κ1 ∧ κ'' ∧ κ2) ∨ (κ'' ∧ κ2 ∧ κ2) ∨ (κ2 ∧ κ2)
         (κ'' ∧ κ2) ∨ (κ1 ∧ κ'' ∧ κ2) ∨ (κ'' ∧ κ2) ∨ κ2
         (κ'' ∧ κ2) ∨ (κ1 ∧ κ'' ∧ κ2) ∨ κ2
         (κ'' ∨ (κ1 ∧ κ'') ∨ static) ∧ κ2
         static ∧ κ2
         κ2


         ((κ'' ∧ κ'' ∨ κ1 ∧ κ'') ∨ (κ'' ∧ κ2 ∨ κ2 ∧ κ2)) ∧ κ2
         ((κ'' ∨ κ1 ∧ κ'') ∨ (κ'' ∧ κ2 ∨ κ2)) ∧ κ2
         ((κ'' ∨ κ1 ∧ κ'') ∨ (κ'' ∧ κ2 ∨ κ2)) ∧ κ2
         (κ'' ∨ κ1 ∧ κ'') ∧ κ2 ∨ (κ'' ∧ κ2 ∨ κ2) ∧ κ2
         (κ'' ∧ κ2) ∨ (κ1 ∧ κ'' ∧ κ2) ∨ (κ'' ∧ κ2 ∧ κ2) ∨ (κ2 ∧ κ2)
         (κ'' ∧ κ2) ∨ (κ1 ∧ κ'' ∧ κ2) ∨ (κ'' ∧ κ2) ∨ κ2
         (κ'' ∧ κ2) ∨ (κ1 ∧ κ'' ∧ κ2) ∨ κ2
         (κ'' ∨ (κ1 ∧ κ'') ∨ static) ∧ κ2
         static ∧ κ2
         κ2

         ((κ'' ∨ κ1) ⋅ (κ'' ∨ κ2)) ⋅ (κ2 \ ((κ'' ∨ κ1) ⋅ (κ'' ∨ κ2)))

         ((κ'' ∨ κ1) ∧ (κ'' ∨ κ2)) ⋅ (κ2 \ ((κ'' ∨ κ1) ⋅ (κ'' ∨ κ2)))

         -∗
         ((κ'' ∨ κ1) ⋅ (κ'' ∨ κ2)) ⋅ (κ2 \ ((κ'' ∨ κ1) ∧ (κ'' ∨ κ2)))
         ((κ'' ∨ κ1) ⋅ (κ'' ∨ κ2)) ⋅ (κ2 \ ((κ'' ∨ κ1) ∧ (κ'' ∨ κ2)))


         ((κ'' ∨ κ1) ⋅ (κ'' ∨ κ2)) ⋅ (κ2 \ (κ'' ∨ κ1) ∨ (κ2 \ (κ'' ∨ κ2)))

         ((κ'' ∨ κ1) ⋅ (κ'' ∨ κ2)) ⋅ (κ2 \ ((κ'' ∨ κ1) ⋅ κ''))


         ((κ'' ∨ κ1) ⋅ (κ'' ∨ κ2))

         ((κ'' ∨ κ1) ⋅ κ'' ∨ (κ'' ∨ κ1) ⋅ κ2) ∧ κ2
         ((κ'' ∨ κ1) ⋅ κ'') ∧ κ2 ∨ ((κ'' ∨ κ1) ⋅ κ2) ∧ κ2

         (κ'' ⋅ κ'' ∨ κ1 ⋅ κ'') ∧ κ2 ∨ (κ'' ⋅ κ2 ∨ κ1 ⋅ κ2) ∧ κ2

         (κ'' ⋅ κ'' ∨ κ1 ⋅ κ'') ∧ κ2 ∨ (κ'' ⋅ κ2 ∨ κ1 ⋅ κ2) ∧ κ2

         (⊥ ∨ κ1 ⋅ κ'') ∧ κ2 ∨ (κ'' ⋅ κ2 ∨ κ1 ⋅ κ2) ∧ κ2
         (κ1 ⋅ κ'') ∧ κ2 ∨ (κ'' ⋅ κ2 ∨ κ1 ⋅ κ2) ∧ κ2

         Since we also have κ2, 

         The first part can be taken out without looking into the invariant and still leaves
         κ'' * κ2 / ((κ1 * κ2))
         us with (q).[κ2] ∗ (q).(κ'' ] 
         
       *)
      (* If κ'' fits fully into κ2, then *)
      (* 8 axioms vs.
         ??? *)
      (*
           Have: (κ'' \ (κ1 ∧ κ2)) ⋅ (κ'' ∨ κ1) ⋅ (κ'' ∨ κ2) ⋅ (κ2 \ κ'')
                 (κ1 behind invariant, but only need κ1 \ κ'')
           Want: (κ'' \ (κ1 ∧ κ2)) ⋅ (κ'' ∨ κ2) ⋅ (κ'' ∨ κ1) ⋅ (κ1 \ κ'')
                 ((κ2 \ κ'') ⋅ (κ1 ∨ κ'') behind invariant, but only need κ2 \ κ'')
      *)
      iInv lftN as "> H" "Hclose".
      iDestruct "H" as "[H|H]".
      { apply (Qp_lt_sum _ Qp_one) in Hq as [q' Hq].
        rewrite {4}Hq.
        iDestruct "H" as "[Hκ1 Hκ1_]".
        destruct (lft_tok_sep'_2 κ'' (κ1 ⊓ κ2)) as (κ0_1 & Heq_1 & Heqv_1 & Heq'_1 & Hequiv_1).
        (*rewrite lft_intersect_comm.*)
        destruct (lft_tok_sep'_2 κ2 κ'') as (κ0_2 & Heq_2 & Heqv_2 & Heq'_2 & Hequiv_2).
        rewrite {1}Hequiv_2.
        (*iDestruct "Hκ" as "[Hκ2 Hκ0]".
        iDestruct "H" as "[Hκ1 Hκ1']".*)
        (*destruct (decide (κ'' = static)) as [->|Hκ''_static].
        {
          (*pose proof (lft_intersect_inj_1' _ _ _ Hdisj Heq').

          rewrite right_id in Heq.
          rewrite -Heq in Heq'.
          apply lft_disjoint_intersect_l in Heq' as [Heq'1 Heq'2].
          pose proof (lft_intersect_inj_1').
          pose proof (lft_intersect_inj_1' _ _ _ Heq' Hdisj' Heq) as ->. clear Heq_ Heq'_.*)
          assert (κ2 ## static) as Hdisj'.
          { rewrite comm.
            eapply lft_disjoint_intersect_l.
            rewrite right_id.
            by rewrite comm. }
          pose proof (lft_intersect_inj_1' _ _ _ Heq' Hdisj' Heq) as ->.
          clear Heq_ Heq'_.

        pose proof (lft_intersect_inj_1').

          apply (lft_disjoint_intersect_l static κ'' κ2) in Heq' as [Hd1 Hd2].

          rewrite !right_id.
          iMod ("Hclose" with "[Hκ2 Hκ1']") as "_".
          { iRight.
            iExists q', q.
            iFrame.
            iPureIntro; apply Qp_eq; apply Qp_eq in Hq as ->; simpl; field. }
          iIntros "{$Hκ1} !> Hκ1".
          iInv lftN as "> H" "Hclose".
          iDestruct "H" as "[H|H]".
          { iCombine "H Hκ1" as "Hκ".
            iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; rename H3 into Hq0; first done.
            setoid_rewrite frac_valid' in Hq0.
            by apply Qp_not_plus_q_ge_1 in Hq0. }
          iDestruct "H" as (q0 q0') "(% & H1 & H2)"; rename H3 into Hq0.
          iCombine "Hκ1 H1" as "Hκ".
          iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; rename H3 into Hq'; first done.
          setoid_rewrite frac_valid' in Hq'.
          assert (q <= q0')%Qc as Hqlt.
          { rewrite -Hq0 in Hq'.
            unfold Qcle in *.
            setoid_rewrite Qred_le in Hq'.
            nra. }
          clear Hq' q' Hq.
          rename q0 into q', q0' into q0, Hq0 into Hq.
          apply Qcanon.Qcle_lt_or_eq in Hqlt as [?| <-%Qp_eq]; last first.
          { clear q' Hq.
            rename q0 into q', Hq0 into Hq.
      (*by field_simplify.*)
      try nra. 
      try lra.
      field_simplify; try done.
      psatz Q 1.
            
            psatz Q .
            lra. lqa. lra.

            by apply Qp_not_plus_q_ge_1 in Hq. }*)
        destruct (decide (κ0 = static))as [->|Hκ0_static].
        { 

        destruct (decide (κ0 = s
        iMod ("Hclose" with "[Hκ2 Hκ1']") as "_".
        { iRight.
          iExists q', q.
          iFrame.
          iPureIntro; apply Qp_eq; simpl; by field. }
        




      iDestruct "H" as "[H|H]"; last first.
      { 
         apply (Qp_eq q (Qp_one)) in H3. in H3.
        Qp_eq in H3.      apply Qcanon.Qcle_lt_or_eq in Hq as [?| ->%Qp_eq]; last first.
      { 

->%Qp_eq]; last first.*)
      { iInv lftN as "> H" "Hclose".
        iDestruct "H" as "[H|H]"; last first.
        { (*iDestruct "H" as "[H|H]".
          { destruct (lft_tok_sep'_2 κ2 κ'') as (κ0 & _ & _ & Hequiv).
            rewrite Hequiv.
            iDestruct "Hκ" as "[H' ?]".
            iCombine "H H'" as "Hκ".
            iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; rename H3 into Hq; first done.
            by setoid_rewrite frac_valid' in Hq. }*)
          iDestruct "H" as (q q') "(_ & _ & H2)".
          destruct (lft_tok_sep'_2 κ2 κ'') as (κ0 & _ & _ & Hequiv).
          rewrite Hequiv.
          iDestruct "Hκ" as "[H' _]".
          iCombine "H' H2" as "Hκ".
          iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; rename H3 into Hq; first done.
          setoid_rewrite frac_valid' in Hq.
          by apply Qp_not_plus_q_ge_1 in Hq. }
        destruct (decide (κ'' = static)) as [->|Hκ''_static].
        { rewrite !right_id.
          iMod ("Hclose" with "[$Hκ]") as "_".
          iIntros "{$H} !> Hκ1".
          iInv lftN as "> H" "Hclose".
          iDestruct "H" as "[H|H]"; last first.
          { iDestruct "H" as "[H|H]".
            { by iMod ("Hclose" with "[$Hκ1]") as "_". }
            iDestruct "H" as (q q') "(_ & H1 & _)".
            iCombine "Hκ1 H1" as "Hκ".
            iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; rename H3 into Hq; first done.
            setoid_rewrite frac_valid' in Hq.
            by apply Qp_not_plus_q_ge_1 in Hq. }
          iCombine "H Hκ1" as "Hκ".
          iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; rename H3 into Hq; first done.
          by setoid_rewrite frac_valid' in Hq. }
        
        (*destruct (lft_tok_sep'_2 κ'' κ2) as (κ0 & Heq & Heq' & Hequiv).*)
          rewrite Heq in Heq'.
          apply (lft_disjoint_intersect_l static κ'' κ2) in Heq' as [Hd1 Hd2].
          


        iDestruct (lft_tok_sep' with "H Hκ") as "[H Hclose']".
        rewrite (assoc _ κ1) (lft_intersect_comm _ κ'') (assoc _ κ'').
        destruct (lft_tok_sep'_2 (κ'' ⊓ κ1) κ2) as (κ0 & Heq & Heq' & Hequiv).
        Destruct (decide (κ0 = static)) as [->|Hκ0_static].
        { rewrite right_id in Heq.
          rewrite Heq in Heq'.
        rewrite Hequiv.
          
          pose proof (lft_intersect_inj_1').
        rewrite Hequiv.
        { 
        destruct (lft_tok_sep'_2 κ1 κ'') as (κ0_ & Heq_ & Heq'_ & Hequiv_).
        destruct (lft_tok_sep'_2 κ2 κ'') as (κ0_' & Heq_' & Heq'_' & Hequiv_').
        pose proof (lft_intersect_inj_1').



          iFrame "H".
        rewrite lft_intersect_comm.
        destruct (lft_tok_sep'_2 κ'' κ2) as (κ0 & Heq & Heq' & Hequiv).
        rewrite -Heq in Hdisj.
        eapply lft_disjoint_intersect_l in Hdisj as [Hdisj Hdisj'].
        pose proof (lft_intersect_inj_1').
        rewrite {1}Hequiv.
        iDestruct "Hκ" as "[H' H0]".
        iDestruct (lft_tok_sep' with "H H'") as "[$ Hclose']".

        replace (↑lftN ∖ ↑lftN) with (∅ : coPset); last by set_solver.
        iFrame "H0".
        iApply (fupd_mono _ _ (|={↑lftN,∅}=> True)%I).
        { destruct (lft_tok_sep'_2 κ'' κ1) as (κ0' & _ & _ & Hequiv').
          rewrite comm.
          rewrite Hequiv'.
          by iIntros "_ [$ _]". }
        
        iApply fupd_mask_.
        iApply fupd_mask_same.
        iIntros "!>".
        iApply (fupd_mono _ _ (|={↑lftN,↑lftN ∖ ↑lftN}=> True)%I).
        { destruct (lft_tok_sep'_2 κ'' κ1) as (κ0' & _ & _ & Hequiv').
          rewrite comm.
          rewrite Hequiv'.
          by iIntros "_ [$ _]". }
        rewrite fupd_plain_mask.
        
        rewrite fupd_plain_mask.
        iApply fupd_mask.
        iMod "Hclose'".

        iAssert ((1).[κ1 ⊓ κ''] ={↑lftN}=∗ (1).[κ''] ∗ (1).[κ0])%I as "?".
        iIntros "!> Hκ".
        

        


            done.

            iDestruct (lft_tok_valid $! "Hκ") as [->|
      iInv lftN as "> H" "Hclose".
      iDestruct "H" as "[H|[H|H]]".
      { iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; rename H3 into Hq.
        { by apply leibniz_equiv, lft_intersect_static_L in Hq as ->. }
        setoid_rewrite frac_valid' in Hq.
        apply Qcanon.Qcle_lt_or_eq in Hq as [?| ->%Qp_eq]; last first.
        { }


        first done.
      dest
    iSplitL.
    iSplitL "Hκ".
    
    simpl.
    eapply (inj (lft_intersect κ2)) in H3.
    iIntros "LFT HL".


(* Lemma lft_union_incl_l κ κ':
  (□ ((∀ q : Qp, (q).[κ] ={↑lftN}=∗ ∃ q' : Qp, ((q').[κ] ∨ (q').[κ']) ∗ ((q').[κ] ∨ (q').[κ'] ={↑lftN}=∗ (q).[κ]))  ∗ ([†κ] ∗ [†κ'] ={↑lftN}=∗ [†κ])))%I.
Proof.
  iIntros "!#". iSplitR; last first.
  - iIntros "[$ _] !>". auto.
  - iIntros (q). (* rewrite <-lft_tok_sep. *)iIntros "H". iExists (q / 2)%Qp. iFrame.
    iIntros "!>".
    (* rewrite <-lft_tok_sep. by iIntros "!>{$Hf}$". *)
  - iIntros "? !>". iApply lft_dead_or. auto.
Qed. *)

(* 
  □ (∀ q, (q * q').[κ'] -∗ (q).[κ] ∗ ((q).[κ] -∗ (q * q').[κ'])) ∗
  □ (∀ q, (q).[κ] ={↑lftN}=∗ (q).[κ'] ∗ ((q).[κ'] -∗ (q).[κ]))%I.
*)

  (*   Definition lft_incl_syntactic' κ κ' := ∃ κ'' n, Nat.iter n (lft_intersect κ) κ = κ' ⊓ κ''. *)
  (*

Purely syntactic?  Or... fractional.

Maybe a rule should be: whatever κ' is, if you have more than / q' of it, κ' is static.

So for instance, if we have (1 / 

   *)
  
Require Import QArith Qcanon.
Require Import Lqa Psatz RingMicromega QMicromega QArith QArith.Qround.
(* Require Import ZArith.BinInt(* ZArith.BinIntDef.Z*). *)
(* Require Import ZArith.Zlogarithm. *)

Definition pos_to_Qp (x : positive) : Qp.
Proof.
  apply (mk_Qp (Zpos x)).
  setoid_rewrite <- Z2Qc_inj_lt.
  apply Pos2Z.pos_is_pos.
Defined.

Coercion pos_to_Qp : positive >-> Qp.

Lemma Qp_one_pos : 1%Qp = 1%positive.
Proof.
  by apply Qp_eq, Qc_decomp.
Qed.

Definition lft_incl_stronger_once (κ κ' : lft) (*(n n' : positive)*) : iProp Σ :=
  (∀ q : Qp, (q(* * n*))%Qp.[κ] ={↑lftN ∖ ↑lftN.@static}=∗ (q(* * n'*))%Qp.[κ'])%I.

Definition lft_incl_equiv κ κ' :=
  (∀ q, (|={↑lftN}=> (q).[κ]) ∗-∗ (|={↑lftN}=> (q).[κ']))%I.

Require Import iris.bi.lib.fixpoint.

(* Definition stronger_type :=
  ∀ (p1 p2 : lft * lft) (H1 : p1.1 = p1.1 ⊓ p2.1) (H2 : p.2 = p1.2 ⊓ p2.2),
  iProp Σ.
  
  (lft_equiv p1.1 p2.1 ∗
   lft_equiv p1.2 p2.2 ∗
  )%I.
*)
(*Program Definition go_lft_incl_stronger' (p : lft * lft)
        (stronger : (∀ p1 p2 : lft * lft,
                        lft_equiv p1.1 p1.2 ∧ lft_equiv p1.2 p2.1))*)

Definition lft_incl_syntactic_solid κ κ' :=
  ∃ κ'', κ'' ≠ static ∧ κ = κ'' ⊓ κ'.

Definition solid κ κ' κ1 κ1' :=
  lft_incl_syntactic_solid κ (*⊑₀*) (*p'.1*)κ1 ∧ (*p.2*)lft_incl_syntactic_solid κ' (*⊑₀ *)(*p'.2*)κ1'.

Program Definition go_lft_incl_stronger' (*(p : lft * lft)*)(*κ κ'*)
        (stronger : (∀ κ1 κ1' (*p'*) : lft(* * lft*), (*lft_incl_equiv p'.1 p.1 ∨ lft_incl_equiv p'.1 p.2*)
                        (*solid κ κ' κ1 κ1'
                        → *)iProp Σ)) κ κ' : iProp Σ :=
  ((*□ *)lft_incl_equiv (*(p.1) (p.2)*)κ κ' ∗
  (*(□ ∀ κ, stronger κ κ) ∗*)
  (∀ p1 p2 (_ : p1.1 ≠ static) (_ : p1.2 ≠ static) (H1 : p1.1 ⊓ p1.2 = (*p.1*)κ) (_ : p2.1 ≠ static) (_ : p2.2 ≠ static) (H2 : p1.1 ⊓ p2.2 = (*p.2*)κ'),
      (*stronger (*p*)(*(κ,κ') (p1.1, p2.1) _*)(p1.1) (p2.1) (*_*) -∗*)
      stronger (*p*)(*(κ,κ') (p1.2, p2.2) _)*)(p1.2) (p2.2) (*_*)) ∗
(*  (∀ κ'' (Hκ'' : κ'' ≠ static) (Hκ : κ0 κ'0,p.1 = κ0 ⊓ κ'' → p.2 = κ1 ⊓ κ'' -∗
                                           
  )
  ((∀ κ'' κ0 κ'0, (*((|={↑lftN}=> (q).[κ]) ∗-∗ (|={↑lftN}=> (q).[κ'' ⊓ κ0])) -∗
                    ((|={↑lftN}=> (q).[κ']) ∗-∗ (|={↑lftN}=> (q).[κ'' ⊓ κ'0])) -∗*)
                    @stronger (p.1, (κ'' ⊓ κ0)) _ -∗
                    @stronger (p.2, (κ'' ⊓ κ'0)) _ -∗
                    lft_incl_equiv κ0 κ'0)))*)
   ((|={↑lftN}=> [†(*p.2*)κ']) ∗-∗ (|={↑lftN}=> [†(*p.1*)κ]))
  )%I.
(*Next Obligation.
  split; rewrite /lft_incl_syntactic_solid; setoid_rewrite lft_intersect_comm; eauto.
Defined.
Next Obligation.
  split; rewrite /lft_incl_syntactic_solid; eauto.
Defined.*)

(*
  ∀ κ κ' : lft,
    Acc
      (λ p p' : lft * lft,
         lft_incl_syntactic_solid p'.1 p.1 ∧ lft_incl_syntactic_solid p'.2 p.2) 
      (κ ⊑ₑ κ')
*)
(*Definition solidC := sigO (curry4 solid) (prodO (prodO lftC lftC) (prodO lftC lftC)).*)

Program Definition lft_incl_stronger'_pre' :
  (prodO lftC lftC → iProp Σ) →
  prodO lftC lftC → iProp Σ := curry ∘ go_lft_incl_stronger' ∘ uncurry.
(* Next Obligation.
  intros Hκκ' κ κ'. apply (go_lft_incl_stronger' κ κ' Hκκ').
(*  app
  curry ∘ go_lft_incl_stronger' ∘ uncurry.
  (solidC → iProp Σ) →
  solidC → iProp Σ.
  intros.
  apply (go_lft_incl_stronger' κ κ').
  intros.
  set (x := `X0).
  apply X.
  apply X0.*)
Defined. *)
(*  ((*sigO (curry (solid κ κ')) *)(prodO lftC lftC) → iProp Σ) →
  (*sigO (curry (solid κ κ')) (prodO lftC lftC)*)
  (prodO lftC lftC) → iProp Σ :=
  _.
  go_lft_incl_stronger'.
  curry ∘ go_lft_incl_stronger' ∘ uncurry
  _.
  curry4 ∘ go_lft_incl_stronger' ∘ uncurry2.
  (λ H, (λ f : ∀ κ κ', ) let H' := go_lft_incl_stronger' (`H).1 (`H).2 _ in
    (λ H : (curry lft_incl_syntactic_solid) (prodO lftC lftC), H' (H.1) (H.2) )).
  (λ (H : sigO (curry lft_incl_syntactic_solid) (prodO lftC lftC)),
   go_lft_incl_stronger' (projT1 (ofe_car H)).1 (projT1 (ofe_car H)).2 (projT2 (ofe_car H))).
  curry ∘ (λ (κ κ' : lft) H, go_lft_incl_stronger' κ κ') ∘ uncurry.*)

(*
One way to see it:

if κ ≡ κ',

(*there is some canonical κ'' s.t.

κ ∗-∗ κ'', κ'' ∗-∗ κ', and

∀ x κ0 κ'0 κ''0, κ = x ⊓ κ0 → κ' = x ⊓ κ'0 → κ'' = x ⊓ κ''0 → κ0 ≡ κ'.*)

∀ x κ0 κ'0, κ = x ⊓ κ0 → κ' = x ⊓ κ'0 → κ0 ≡ κ'.

*)

Local Instance lft_incL_stronger'_mono' : BiMonoPred lft_incl_stronger'_pre'.
Proof.
  constructor.
  - iIntros (stronger1 stronger2) "#H".
    iIntros ([κ κ']).
    rewrite /lft_incl_stronger'_pre' /= /go_lft_incl_stronger' /=.
    (*iIntros "[H1 [H0  [H' $]]]".*)
    iIntros "[$ [H' $]]".
    iFrame.
    (*iSplit; first done.*)
    (*iSplit.
    { iIntros "!#" (κ0). by iApply "H". }*)
    iIntros ([κ0 κ1] [κ0' κ1']).
    rewrite /=.
    iIntros (Hκ0 Hκ1 H0_incl Hκ0' Hκ1' H1_incl) (*"Hstrong"*).
    iApply "H".
    iApply ("H'" $! (κ0,κ1) (κ0',κ1')); done.
    (*iAssert ().
    iApply "H".
    iApply ("H'" $! (κ0,κ1) (κ0',κ1')); try done.
    simpl.
    
    iApply ("H'" with "[Hstrong]").
    rewrite /uncurry /=.
    iSplit.
    iSplit; first done.
    simpl.

    cbn.
    iIntros ([[E e1] Φ]); iRevert (E e1 Φ).
    iApply twp_pre_mono. iIntros "!#" (E e Φ). iApply ("H" $! (E,e,Φ)).*)
  -rewrite /lft_incl_stronger'_pre' /go_lft_incl_stronger' /curry /uncurry /=.
   intros.
   intros [κ κ0] [κ' κ'0]
          [Hp1%(discrete_iff _ _)%leibniz_equiv Hp2%(discrete_iff _ _)%leibniz_equiv];
     simpl in *;
   solve_proper.
Qed.

(* Definition lft_incl_stronger'_def `{!irisG Λ Σ} (s : stuckness) (E : coPset)
    (e : expr Λ) (Φ : val Λ → iProp Σ) :
  iProp Σ := bi_least_fixpoint (twp_pre' s) (E,e,Φ).
Definition twp_aux `{!irisG Λ Σ} : seal (@twp_def Λ Σ _). by eexists. Qed.
Instance twp' `{!irisG Λ Σ} : Twp Λ (iProp Σ) stuckness := twp_aux.(unseal).
Definition twp_eq `{!irisG Λ Σ} : twp = @twp_def Λ Σ _ := twp_aux.(seal_eq). *)
Definition lft_incl_stronger' κ κ' : iProp Σ :=
  bi_greatest_fixpoint (lft_incl_stronger'_pre') (κ,κ').

(* Definition lft_incl_stronger' :=
  Definition twp_def `{!irisG Λ Σ} (s : stuckness) (E : coPset)
    (e : expr Λ) (Φ : val Λ → iProp Σ) :
  iProp Σ := bi_least_fixpoint (twp_pre' s) (E,e,Φ).


Local Instance atomic_update_pre_mono : BiMonoPred atomic_update_pre.
Proof.
  constructor.
  - iIntros (P1 P2) "#HP12". iIntros ([]) "AU".
    iApply (make_laterable_wand with "[] AU").
    iIntros "!# AA". iApply (atomic_acc_wand with "[HP12] AA").
    iSplit; last by eauto. iApply "HP12".
  - intros ??. solve_proper.
Qed.

Program Definition lft_inv_stronger' (κ : lft) (κ' : lft) : iProp Σ :=
  Fix_F_2 (A := lft) (B := lft) (R := (λ p p', lft_incl_syntactic_solid p'.1 (*⊑₀ *)p.1 ∧ lft_incl_syntactic_solid p'.2 (*⊑₀ *)p.2)) _ (x := κ) (x' := κ') go_lft_incl_stronger' _.
  (*Fix_F (A := lft * lft) (go_lft_incl_stronger') (*(λ p, _ ) (κ, κ')*)_(*(gmultiset_wf(*set_wf*) κ)*)(*(x := (κ, κ')) (*(x' := κ' * κ)*) _*)(x := (κ, κ')).*)
Next Obligation.
  intros.
  constructor.
  intros.
  assert (Acc (λ p p', lft_incl_syntactic_solid p'.1 (*⊑₀ *)p.1 ∧ lft_incl_syntactic_solid p'.2(* ⊑₀*) p.2) (static, static)) as Hstatic.
  { apply Acc_intro.
    intros ?[[?[??Hfoo]][?[??]]].
    symmetry in Hfoo.
    by apply lft_intersect_static_L in Hfoo. }
  eapply (Acc_inv (x := y)).
  { 
  eapply (Acc_inv (x := (static, static))); first done.

    subst.
    rewrite left_id in H5.
    contradict
    simpl.
  eapply Acc_ind.
  eapply (Acc_inv (x := (static, static))); last first.
  simpl.
  done.

  _dep.
  eapply (Acc_ind (R := (λ p p', p'.1 ⊑₀ p.1 ∧ p'.2 ⊑₀ p.2))).
  intros.
  change (κ) with (κ, κ').1.
  change (κ') with (κ, κ').2 at 2.
  remember (κ, κ') as p eqn:Heqp; clear κ κ' Heqp.
  simpl.
  eapply (Acc_ind (R := λ p p', p.1 ⊑₀ p'.1 ∧ p.2 ⊑₀ p'.2)).
  intros.
  eapply (Acc_ind (R := λ p p', p.1 ⊑₀ p'.1 ∧ p.2 ⊑₀ p'.2)).
  intros.
  apply Acc_intro.
  constructor.
  intros Hacc.
  revert p.
  constructor
  eapply Acc_ind; last first.
  
  Next Goal.
  Next Obligation.
  intros.
  simpl.
  
  constructor.
  intros.
  induction.

Proof.
*)

(* If I trade in (1).[κ] in exchange for knowing static ≤ κ, it's not that useful.
   But let's say each time I take out part of κ, we only leave half of it in the invariant.
   Then the first time I extract from κ, I can only get (1/2).[κ].
   The second time, (1/4).[κ].  And so on.

   As a result, *if* we can make the extraction conditional on promising that any more than
   (q).[κ/n] must be hidden behind the lftN mask, we should be okay.

   So:
   - Initially, (1^0).[κ], with promise that (1/2).[κ] are usable.
   - If someone takes out κ for token purposes, only (1/4).[κ], then (1/8).[κ], etc.,
     may be taken out.  So we have (1/2 + 1/2^m).[κ], m ≥ 1.
   - Now, suppose someone comes to you with (q).[κ'] and asks to *trade* it for (q).[κ]
     (rather than the usual case where you can just take it out).  In this case, we can be
     more sensible, but there's a catch: while we can certainly trade in (q).[κ'] for (q).[κ],
     we need to make sure we can't get confused and trade back some unrelated (q).[κ] for it.
     So in this case we only have the usual accessor (i.e. you need to start with (q).[κ']
     to get (q / 2).[κ] and the permission to move back, rather than always having the permission
     to move back for any q).  However, we should have this for *every* κ, provided we get to
     choose the n "dynamically".  In fact we should be able to reserve such an n when we start
     the transfer process.  

   Idea: provide information that each call to lft_incl_stronger' provides a higher and higher n.

   What is the point of that?  I think such a thing would've come in handy at one point...
   come to think of it, we should enforce that ¬(κ' ⊑₀ κ) for this branch.  We can do that because
   we initially have (1).[κ'] and we have to have (q).[κ] in our environment for equivalize to be
   useful (alternately we can wait until someone actually tries to access for the first time
   before enforcing this, since they have to provide (q).[κ] to do so).

   If we have both, it's easy to show that if anything non-static is shared between the two
   tokens, you get more than 1 of a non-static lifetime which leads to a contradiction.

   Suppose we can show lub for κ', κ'' disjoint.
   (is_lub κ κ' x := ∀ κ'', κ ⊑₀ κ'' → κ' ⊑₀ κ'' → x ⊑₀ κ'')

   lub should actually be definable in the model (as a function).

   lub κ κ' can be represented as κ ∨ κ'.

   Now we automatically get κ ≤ κ ∨ κ' and κ' ≤ κ ∨ κ'.

   Now, the trick is: κ ∨ κ' is the shared part of the token.

   https://en.wikipedia.org/wiki/Complemented_lattice

   if a ≤ c, then a ∨ (b ∧ c) = (a ∨ b) ∧ c

   "A join-semilattice is distributive if for all a, b, and x with x ≤ a ∨ b there exist a' ≤ a and b' ≤ b such that x = a' ∨ b' ."

   https://en.wikipedia.org/wiki/Distributivity_(order_theory)

   If x ≤ a ∨ b then there exist a' and b' such that a' ≤ a, b' ≤ b and x = a' ∨ b' .

   For meet:

   If a ∧ b ≤ x then there exist a' and b' such that a ≤ a' , b ≤ b' and x = a' ∧ b' .

   (* a ≤ c implies a ∨ (b ∧ c) = (a ∨ b) ∧ c. *)

   r(x) + r(y) ≥ r(x ∧ y) + r(x ∨ y).

   κ2 ≤ κ2 ∧ κ1

   (is_lub κ κ' x := ∀ κ'', κ ⊑₀ κ'' → κ' ⊑₀ κ'' → x ⊑₀ κ'')

   a ≤ b if: (a = a ∧ b)
     ∃ κ, a = κ ∧ b
   a ≤ b if: (b = a ∨ b)
     ∃ κ, a ∨ κ = b

   https://en.wikipedia.org/wiki/Ideal_(ring_theory)

   Ideal operations
   
   https://en.wikipedia.org/wiki/Ideal_(ring_theory)#Ideal_operations

   Product is what is currently defined as intersection.
   Sum is not yet defined.
   You only get a lattice with *actual* intersection, not product.

   "(More generally, the difference between a product and an intersection of ideals is measured by the Tor functor: {\displaystyle \operatorname {Tor} _{1}^{R}(R/{\mathfrak {a}},R/{\mathfrak {b}})=({\mathfrak {a}}\cap {\mathfrak {b}})/{\mathfrak {a}}{\mathfrak {b}}.} {\displaystyle \operatorname {Tor} _{1}^{R}(R/{\mathfrak {a}},R/{\mathfrak {b}})=({\mathfrak {a}}\cap {\mathfrak {b}})/{\mathfrak {a}}{\mathfrak {b}}.}[6])"

   https://en.wikipedia.org/wiki/Tor_functor

   https://en.wikipedia.org/wiki/Quantale

   https://en.wikipedia.org/wiki/Residuated_lattice#Residuated_semilattice

   (i) (L, ≤) is a lattice.
   (ii) (L, •, I) is a monoid.
   (iii)' for all x, y, z in L,   y ≤ x\z   ⇔   x•y ≤ z   ⇔   x ≤ z/y.


   https://en.wikipedia.org/wiki/Action_algebra

   1 ∨ a*•a* ∨ a   ≤   a*

   a* ≤ (a ∨ b)*

   (a → a)*   ≤   a → a

   Idea: use a ∨ b = b and product as ⋅.  

   Modularity: the two expressions are equal.

   (x ⋅ y) ∨ z = z ↔ (y ∨ (x\z) = (x\z)) ↔ x ∨ (z/y) = z/y)


   ([Commutative] residuated semilattice)
     (Semilattice)
       a ∨ b = b ∨ a
       a ∨ (b ∨ c) = (a ∨ b) ∨ c
       a ∨ a = a
     ([Commutative] monoid)
       (a ⋅ b) ⋅ c = a ⋅ (b ⋅ c)
       static ⋅ a = a ⋅ static = a
       [a ⋅ b = b ⋅ a] 
     (Residuated)
       (x ⋅ y) ∨ z = z ↔ (y ∨ (x\z) = (x\z)) ↔ x ∨ (z/y) = z/y)

   (Letting x ≤ y stand for x ∨ y = y, and \ and / be the same, residuated is:
       x ⋅ y ≤ z ↔ y ≤ x \ z ↔ x ≤ z \ y
   )

   Derived:
     (Distributivity) x•(y ∨ z) = (x•y) ∨ (x•z)

     *NOT* necessarily the other way (I think).
               (i.e. not necessarily x∨(y•z) = (x∨y) • (x∨z))
               (x ∩ (y ∗ z) = (x ∩ y) ∗ (x ∩ z))
               actually that *might* be necessarily true... but really it's the join that isn't
               necessarily distributive, but we don't have join anyway.

     Observe
       x ⋅ y ≤ x ↔ y ≤ x \ x ↔ x ≤ x \ y

       x ⋅ y ∨ x = x ↔ y ∨ (x \ x) = x \ x ↔ x ∨ (x \ y) = x \ y

       x ⋅ y ∨ x = x so x ⋅ y ∩ x = x...
         y ∨ (x \ x) = x \ x → y ∩ static = static (true)
         x ∨ (x \ y) = x \ y → x ∩ (x \ y) = x \ y (true)
         x ⋅ y ∨ x = x ↔ (x ⋅ y) ∩ x = x (true for minimum interpretation, but not maximum...)
         
       

     Observe:
        x ⋅ x ≤ x ↔ x ≤ x ∧ x.

        x ⋅ static ≤ x ⋅ x ↔ static ≤ x \ (x ⋅ x) ↔ x ≤ (x ⋅ x) \ static
        x ⋅ static ∨ x ⋅ x = x ⋅ x ↔ static ∨ (x \ (x ⋅ x)) = x \ (x ⋅ x) ↔
                                  x ∨ ((x ⋅ x) \ static) = (x ⋅ x) \ static

        x ∩ (x ∗ x) = x ∗ x ↔ static ∩ .. = (x \ (x ∗ x)) ↔ x ∩ ((x ∗ x) \ static) = (x ∗ x\static)
        x ∩ (x ∗ x) = x ∗ x ↔ static = (x \ (x ∗ x)) ↔ x ∩ ((x ∗ x)) = (x ∗ x)

        What if ∩ takes the *maximum* multiplicity?  Or, multiplies them?  I assume everything
        still works, and then these equations would be satisfied (I think).  Actually I think
        multiplication doesn't work.

        So do *NOT* have idempotence for above.  However, if we take maximum or multiplication
        interpretation and insist that y and x are disjoint, we might do much better.
        Specifically if ∗ multiplies we do better.

        Followup: when do we actually care about preserving fractions of intersections?

        A: it's really about injectivity.  We also use injectivity for antisymmetry.  But inj
        *does* hold when the sides don't share anything, which is actually (and provably!) the
        case in the context of local lifetime contexts.

        κ ∧ κ' ≤ κ is otherwise still true.  Just need to change the lattice definition to
        something more sensible.

        Meanwhile, if a = a ∧ b and b = b ∧ a, a = b.  Still have antisymm.

        Moreover: if we can get (q).[κ ∧ κ] from (q).[κ] we have idempotence, so
        we just need to focus on this:
           κ ∧ κ' = κ ∧ (κ ∧ κ') = (κ ∧ κ) ∧ κ' = κ ∧ κ' -- true.  But can we get (q).[κ] from it?
           A: of course, it's just set union!

        How about glb where a ∨ b = static?

        Well, do 

        r(x) + r(y) ≥ r(x ∧ y) + r(x ∨ y).        

        Proof that (x ∨ y) = static in these cases...

        Suppose we can exchange (1).(x) for [1].(x) ∗ [1].(y).

        We have (1).[x].  If we can kill x, we get x dead.  Since x ∧ y ≤ x, we also get
        x ∧ y dead.  

           It yields (q).[κ]
        (q).[κ] -∗ (q).[κ'] and (q).[κ']
        we just need assoc (q).[κ ∧ (κ' ∧ κ'')] ≡ (q).[

        x ⋅ static ≤ x ⋅ x ↔ static ≤ x \ (x ⋅ x) ↔ x ≤ (x ⋅ x) \ static

        x ≤ x ⋅ x ↔ x
        x ⋅ x ∨ x = x ↔ x ∨ (x \ x) = x \ x ↔ x ∨ (x \ x) = x \ y

         x ∨ (x \ x) = x \ x → y ∩ static = static (true)

     (From ideal operations entry):
     a ∧ (b ∨ c) ⊇ a ∧ b ∨ a ∧ c

   When defining a + b as mentioned above,
   we 

   [κ + κ'] = { q + q' | q ∈ κ ∧ q' ∈ κ' }
   [κ ⋅ κ'] = { ... }
 
   a u b ⊆ [κ + κ']

   [κ ⋅ κ'] ⊆ a ∩ b

   Can split (q).[κ + κ'] into (q1).[κ] + (q2).[κ'] where q1 + q2 = q?

   Can split (q).[κ ⋅ κ'] into (q1).[κ] ⋅ (q2).[κ'] where
   q1 * q2 = q?

     x ≤ 
     x ∨ (x ⋅ x) = x ⋅ x ↔ (
      
   Let multiplicity be Z.

   So you have 

      a ∧ (b ∨ c) = (a ∧ b) ∨ (a ∧ c)

   https://en.wikipedia.org/wiki/Semimodular_lattice

   (q).[κ ∧ κ'] ∗ (q).[κ ∨ κ'] ≡ (q).[κ] ∗ (q).[κ']

   If you can show that (q).[κ ∨ κ'] is static, you are all set.

   https://en.wikipedia.org/wiki/Atom_(order_theory)

   "Every element is the least uppper bound of a set of atoms"--true.

   So we are atomistic.

   If   a ∧ b  <:  a  and  a ∧ b  <:  b,
   then   a  <:  a ∨ b  and  b  <:  a ∨ b.

lft_intersect_incl_l κ κ': (κ ⊓ κ' ⊑ κ)%I.

Is this still true with the new inclusion?

A:

(Semimodularity in graded lattice)

"for each x and y in L, if x and y both cover x ∧ y, then x ∨ y covers both x and y."

Suppose κ ∨ κ = (κ/2) rather than κ.

https://en.wikipedia.org/wiki/Graded_poset




κ ⊓ κ' ≤ κ ⊓ κ by monotonicity.

   So if you have
   (κ ∧ κ') you also have
   ((κ ∧ (κ ∨ κ')) ∧ (κ' ∧ (κ ∨ κ')) =

   lft_tok_sep should hold if and only if 

  a ≤ b if a = a ∧ b, or
  a ≤ b if b = a ∨ b,


   

   Now we can say κ ≤ κ ∨ 

   Now rather than x  ≤ κ ∧ κ', we will say κ ∨ κ' ≤ κ' ∧ κ'.

   any κ' in which 

   Either (1).[κ'] or ((∀ κ'' (_ : κ'' ≠ static), κ' ⊑₀ κ'' ↔ ¬(κ ⊑₀ κ'')) ∧
                       ∃ q, q.[κ'] ∗ (1 - q).[κ])

   This should be enough to prove the injectivity condition for lft_incl_stronger'
   (proof outline: it's a contradiction to even *have* κ shared between κ' and κ'', so
    either you're only sharing static, or any such sharing must occur in the other thing
    you intersected).


   Key case we need is this:

   LHS has n1 * κ ≡ κ' + κ''

   RHS has static ≤ κ'.

   Need to come up with a solution that preserves one of these two and:
        k'' ≤ κ -∗
        (1/2 + q).[κ] + (1/2 + q).[κ''] -∗ False.

   New idea: if you have (q).[κ] 

   But if I can make sure I only ever give out up to (1/2).[κ] afterwards we at least can do
   the majority thing.  After that, anyone who wants can set up a correspondence between
   κ/n (for some n that is extracted from the remaining half) and 
   and *)
Definition lft_incl_stronger (κ κ' : lft) : iProp Σ :=
  (□ (
       κ' ≡ static ∨
       (|={↑lftN}=> ∃ (n : positive), (*static ⊑ κ' ∧*)
          (*lft_incl_stronger' (Pos.iter_op lft_intersect n κ)  (κ')*)
          (∀ q, (q).[Pos.iter_op lft_intersect n κ] ={↑lftN}=∗ (q).[κ'] ∗
                ((q).[κ'] ={↑lftN}=∗ (q).[Pos.iter_op lft_intersect n κ])) ∗
           (([†(*p.2*)κ']) -∗ (|={↑lftN}=> [†(*p.1*)κ])) ∗
           (∀ κ'0 n', lft_incl_stronger' (Pos.iter_op lft_intersect n' κ')  (κ ⊓ κ'0) -∗
                      ∀ q, (q).[κ] ∗ (q).[κ'] ={↑lftN}=∗ ✓(q + n * q)%Qp(*(q).[κ]*))) ∨
       ∃ (κ0 : lft) (n : positive),
         lft_incl_stronger' (Pos.iter_op lft_intersect n κ)  (κ' ⊓ κ0) ∗
         (∀ κ'0 n', lft_incl_stronger' (Pos.iter_op lft_intersect n' κ')  (κ ⊓ κ'0) -∗
                    ∀ q, (q).[κ] ∗ (q).[κ'] ={↑lftN}=∗ ✓(q + n * q)%Qp)
     )
  )%I.

Lemma lft_incl_syntactic_stronger κ κ' : κ ⊑₀ κ' → lft_incl_stronger κ κ'.
Proof.
  iIntros ([κ'' Hκ]). simplify_eq/=.
  rewrite /lft_incl_stronger /=.
  (* case_bool_decide as Hq. *)
  iAlways.
  destruct (decide (κ' = static)) as [->|Hκ']; first by iLeft.
  iRight.
  iRight.
  iExists κ'', 1%positive.
  simpl.
  iSplitL.
  - rewrite lft_intersect_comm.
    rewrite {1}/lft_incl_stronger'.
    iPoseProof (@greatest_fixpoint_coind _ _ _ _ (λ p : prodO lftC lftC, sbi_internal_eq (A := lftC) (p.1) (p.2))) as "H".
    { solve_proper. }
    iApply "H"; last done.
    iAlways.
    iIntros.
    rewrite /lft_incl_stronger'_pre' /go_lft_incl_stronger' /curry /uncurry /=.
    destruct y as [κ1 κ1'].
    simpl in *.
    iSplitL. rewrite /lft_incl_equiv. iIntros (q). iSplit; iIntros; by simplify_eq.
    iSplitL; last iSplit; iIntros; by simplify_eq.
  - iIntros (κ'0 n') "Hstrong".
    iIntros (q).
    rewrite -lft_tok_sep.
    iIntros "[[_ Hκ1] Hκ2]".
    iCombine "Hκ1 Hκ2" as "Hκ".
    iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; first done.
    by rewrite -Qp_one_pos Qp_mult_1_l.
    (*simpl.
    iIntros ([??] [??]).
    simpl.
    
    
    simpl.
      done. simpl.
    (A := prodO lftC lftC) _ (λ p : prodO lftC lftC, sbi_internal_eq (A := lftC) (p.1) (p.2))) as "?".
    ; last first.
    iApply (bi.internal_eq_refl (A := lftC) _ (κ' ⊓ κ'')).
    _ (λ p, (p.1 ≡ p.2 : (iProp Σ))%I)).
    _ (curry (sbi_internal_eq (A := lftC)))).
    simpl.
    iSplitL; last by (rewrite -lft_dead_or; auto).
    iIntros (q κx κx0 κx'0).
    iIntros "Hx Hy".
    rewrite -lft_tok_sep.
    iSplit.
    + iIntros "> Hκ".
    rewrite /bi_wand_iff.
    rewrite /bi.bi_wand.
rewrite -bi.wand_curry.
  - iIntros (q). iApply bi.equiv_wand_iff. by rewrite Qp_div_1.
    iDestruct "Hx" as "[Hxl Hxr]".
    [Hxl Hxr] [Hyl Hyr]". Hy".
    
    Hb.

  iExists (*(κ'' ⊓ κ')*)κ', 1%positive.
  iInt
  (* iExists κ'.*)
  iSplit; first by (iPureIntro; apply lft_intersect_incl_syntactic_r).
  rewrite /lft_incl_stronger_once.
  (*setoid_rewrite <- lft_tok_sep.*)
  iSplit.
  { rewrite -Qp_one_pos.
    setoid_rewrite Qp_mult_1_r.
    destruct (decide (κ' = static)) as [->|Hκ']; first by iLeft.
    iRight.
    (* iDestruct (lft_tok_valid with "Hκ'") as "[->|$]"; first done. *)
    setoid_rewrite <- lft_tok_sep.
    iIntros "!>" (q') "[_ Hκ'1] Hκ'2".
    by iDestruct (lft_tok_valid (q' + q')%Qp κ' with "[$Hκ'1 $Hκ'2]") as "[%|$]".
    (* iSplit; first done. iIntros "!>" (q') "Hκ'". rewrite -Qp_one_pos Qp_mult_1_r.
    iDestruct (lft_tok_valid with "Hκ''") as "[->|%]"; last by iRight.
    by rewrite left_id; iLeft.*) }
  (*rewrite -Qp_one_pos.*)
  iIntros (q) "$"; auto.*)
  Qed.

Global Instance lft_incl_stronger_persistent κ κ' : Persistent (lft_incl_stronger κ κ') := _.

  
(*Definition lft_incl_stronger (κ κ' : lft) : iProp Σ :=
  (□ ((
           ((*(|={↑lftN,↑lftN ∖ ↑lftN.@static}=> ∃ q', (1/2 + q')%Qp.[κ'] ∗
             ((1/2)%Qp.[κ'] ={↑lftN ∖ ↑lftN.@static, ↑lftN}=∗ (*(q).[κ] ∗ *)True)) ∨*)
            (∃ κ'' (n : positive), ⌜(*κ'' ⊑₀ κ'*)Pos.iter_op lft_intersect n κ ⊑₀ κ''⌝ ∗ (*∀ q : Qp, (q).[κ(*''*)] ={↑lftN ∖ ↑lftN.@static}=∗
              ∃ n : positive,*)
               ((*κ'*)κ'' ≡ static ∨ (*✓ q ∗ *)□ (∀ q', (q'(* * n*)).[κ] -∗ q'.[κ'] ={↑lftN ∖ ↑lftN.@static}=∗ ✓ (q' + q' * n)%Qp)) ∗

               (∀ q, q.[κ''] ={↑lftN ∖ ↑lftN.@static}=∗ q.[κ'] ∗
                     (q.[κ'] ={↑lftN ∖ ↑lftN.@static}=∗q.[κ'']))
               (*(lft_incl_stronger_once κ'' κ' (*n 1*) ∗ lft_incl_stronger_once κ' κ'' (*1 n*))*)
               (*((q / n).[κ'] ∗ ((q / n).[κ'] ={↑lftN ∖ ↑lftN.@static}=∗ (q).[κ(*''*)]))*))))
       ∗ ([†κ'] ={↑lftN}=∗ [†κ])))%I.

(* Definition lft_incl_stronger (κ κ' : lft) : iProp Σ :=
  ((*if bool_decide (κ = static(* ∨ κ' = static*)) then*)
    (□ (|={↑lftN}=> ∃ q, q.[κ']) ∧
     (*if bool_decide (κ = static(* ∨ κ' = static*)) then*)
       ∀ (E : coPset) (HE : (*↑lftN.@κ' ∪ ↑lftN.@static.@κ'(*.@static*)(*.@κ'*)*)↑lftN ⊆ E),
         □ (|={E,E ∖ ↑lftN.@static(*.@κ'*)}=> (1/2)%Qp.[κ'] ∗
            ((1/2)%Qp.[κ'] ={E ∖ ↑lftN.@static(*.@κ'*), E}=∗ True))
     (*else
       ∀ (E : coPset) (HE : ↑lftN (*∪ ↑lftN.@κ.@κ' ∖ *)↑lftN.@static(*.@(*static*)(*κ*)static ∖ ↑lftN.@static.@κ*) ⊆ E),
         □ ((1/2)%Qp.[κ] ={E}=∗ (1/2)%Qp.[κ'] ∗
            ((1/2)%Qp.[κ'] ={E}=∗ (1/2)%Qp.[κ]))*)
       (*∃ κ'',
         □ (|={↑lftN}=> ∃ q, q.[κ'']) ∧
         □ (|={E,E ∖ ↑lftN.@static}=> (1/2)%Qp.[κ'])
       ∀ κ'',
         □ (|={E,E ∖ ↑lftN.@static}=> (1/2)%Qp.[κ'] ∗
            ((1/2)%Qp.[κ'] ={E ∖ ↑lftN.@static, E}=∗ True))
       ∀ (E : coPset) (HE : ↑lftN.@static ⊆ E),
         □ (|={E,E ∖ ↑lftN.@static}=> (1/2)%Qp.[κ'] ∗
            ((1/2)%Qp.[κ'] ={E ∖ ↑lftN.@static, E}=∗ True))

     (κ ≡ static ∨
      inv (↑lftN ∖ ↑lftN) (1.[κ])
      ∀ (E : coPset) (H : (HE : ↑lftN.@static ∖ ↑lftN.@static.@κ ∖ ↑lftN.@static.@κ'(*.@κ*)(* ∖ ↑lftN.@κ'.@κ(* ∖ ↑lftN.@κ'*)(* ∖ ↑lftN.@κ'*)*) ⊆ E), □
        ((1/2)%Qp.[κ] ={E ∪ ↑lftN.@static.@κ', E (*(*∖ ↑lftN.@static*)(*∖ ↑lftN.@κ'*)∖ (*↑lftN*)(*.@κ'*)(* ∪*) ↑lftN(*.@κ'*).@static*)}=∗ (1/2)%Qp.[κ'] ∗ ((1/2)%Qp.[κ'] ={E(* ∖ ↑lftN(* ∪ ↑lftN.@κ'(*.@static ∖ ↑lftN*)*)(*.@κ'*).@static*), E ∪ ↑lftN.@static.@κ'}=∗ (1/2).[κ]))))*))%I
  (*else*)∨
    ((((*∃ κ'',*)∃ (*(κs : list (Qp * lft))*)(*κ'' κ'' κ2 κ''2 q''*)κ'' (*κ''1*) (*κ''2*) q'', (*□ (∀ q, (q).[κ'] ={↑lftN ∖ ↑lftN.@static}=∗ (*(q).[κ1] ∗ *)(q * q'').[κ''1]) ∗ *)(*□ (∀ q, (q * q'').[κ''1] ={↑lftN ∖ ↑lftN.@static}=∗ (q).[κ'](* ∗ (q).[κ''] *)) ∗ *)(*□ (∀ q, (q(* * q''*)).[κ'] ≡ (q * q'').[κ''2] ∗ (q).[κ''](* ∗ (q).[κ'']*)) ∗*)(*(∀ q, (q).[κ'] ≡ (q).[κ''2] ∗ (q).[κ''])*)
          (*⌜κ = κ''1 ⊓ κ''(*2) ⊓ (*κ''*)lft_intersect_list κs.*2*)(* ∧ κ' ⊓ κ'' = κ''2*)(* = κ''2 ⊓ κ'*)(*κ' = κ''2 ⊓ κ'*)(* ∧ κ''1 ⊓ κ''2 = *)(*κ' = κ''2 ⊓ κ'' ∧ κ''2 = κ''1 ⊓ κ'*) ∧ κ''1 ≠ static(* ∧ κ''2 ≠ static*)⌝ ∧*)
     (∀ (E : coPset) q (HE : ↑lftN ∖ ↑lftN.@static ⊆ E),
         □ ((q * q'').[κ(*''1*)] (*∗ (*([∗ list] qκ'' ∈ κs, (q * qκ''.1).[qκ''.2])*)(q).[κ'']*) ={E}=∗ (q).[κ'] ∗ (q * q'').[κ'']) ∗
           (□ ((q).[κ'] ∗ (q * q'').[κ''] ={E}=∗ (q * q'').[κ(*''1*)](* ∗ (*(q * q'').[κ'']*)(*([∗ list] qκ'' ∈ κs, (q * qκ''.1).[qκ''.2])*)(q'').[κ'']*)))
         (*□ (q.[κ ⊓ κ''] ={E}=∗ q.[κ'] ∗ (q.[κ'] ={E}=∗ q.[κ ⊓ κ'']))*))
     (*(∀ (E : coPset) q q' (HE : ↑lftN ∖ ↑lftN.@static(*↑lftN.@κ'.@κ*) ⊆ E),
      □ ((q + q')%Qp.[κ] ={E(*, E ∖ ↑lftN.@κ'.@κ*)}=∗ (*q.[κ'] ∗ *)((*q.[κ'] ={E ∖ ↑lftN.@κ'.@κ, E}=∗ *)((q).[κ''] ∗ ((q).[κ''] ={E}=∗ (q + q')%Qp.[κ]))))*))) ∧
     (□ ([†κ'] ={↑lftN}=∗ [†κ]))))%I.

(* (κ ≤ κ') :=
   if bool_decide (κ = static) then
     †[κ'] -∗ False
   else
     □ (∀ q, q.(κ) ={↑lftN}=∗ q.(κ') ∗ q.(κ') ={↑lftN)=∗ q.(κ))
   end

∀ q, ∃ α, qα.(α) ∗ -∗ q.(a) ⊓ (q).κ' = κ-∗ *) *)
Global Instance lft_incl_stronger_persistent κ κ' : Persistent (lft_incl_stronger κ κ') := _.
(*Proof.
  rewrite /lft_incl_stronger /=.
  case_bool_decide; apply _.
  (* apply bi.or_persistent; last apply _.
  apply bi.and_persistent; first apply _.
  apply _.
  apply bi.and_persistent; last by apply _.
  apply bi.exist_persistent.
  iIntros (κs).
  apply bi.sep_persistent; first by apply _.
  apply bi.forall_persistent; iIntros (E).
  apply bi.forall_persistent; iIntros (q).
  apply bi.forall_persistent; iIntros (q').
  apply bi.forall_persistent; iIntros (HE).
  apply big_sepL_persistent.
  iIntros (_ κ'').
  
  apply _.
  apply big_sepL_persistent_id.
  iIntros (
  apply _.
  apply _.
  apply _.
  
  rewrite /Persistent.
  iIntros.
  
  iApply bi.and_persistent.
  erewrite bi.and_persistent.
  iStartProof.
  apply bi.persistent_and_sep_1.
  eapply bi.and_persistent.
  apply _.
  case_bool_decide; by apply _. *)
Qed.*)

Lemma lft_incl_syntactic_stronger κ κ' : (*□ ((1).[κ] ={↑lftN,∅}▷=∗ [†κ']) -∗ *)κ ⊑₀ κ' → lft_incl_stronger κ κ'.
Proof.
  iIntros ([κ'' Hκ]). simplify_eq/=.
  rewrite /lft_incl_stronger /=.
  (* case_bool_decide as Hq. *)
  iAlways.
  iSplitL; last by (rewrite -lft_dead_or; auto).
  iExists (*(κ'' ⊓ κ')*)κ', 1%positive.
  (* iExists κ'.*)
  iSplit; first by (iPureIntro; apply lft_intersect_incl_syntactic_r).
  rewrite /lft_incl_stronger_once.
  (*setoid_rewrite <- lft_tok_sep.*)
  iSplit.
  { rewrite -Qp_one_pos.
    setoid_rewrite Qp_mult_1_r.
    destruct (decide (κ' = static)) as [->|Hκ']; first by iLeft.
    iRight.
    (* iDestruct (lft_tok_valid with "Hκ'") as "[->|$]"; first done. *)
    setoid_rewrite <- lft_tok_sep.
    iIntros "!>" (q') "[_ Hκ'1] Hκ'2".
    by iDestruct (lft_tok_valid (q' + q')%Qp κ' with "[$Hκ'1 $Hκ'2]") as "[%|$]".
    (* iSplit; first done. iIntros "!>" (q') "Hκ'". rewrite -Qp_one_pos Qp_mult_1_r.
    iDestruct (lft_tok_valid with "Hκ''") as "[->|%]"; last by iRight.
    by rewrite left_id; iLeft.*) }
  (*rewrite -Qp_one_pos.*)
  iIntros (q) "$"; auto.
  (* iSplitL; iIntros (q) "Hκ"; (*rewrite Qp_mult_1_r; *)auto. *)


  (*(* destruct (decide (κ' = static)) as [->|].
  { iLeft.
    iApply (fupd_mono _ _ (|={↑lftN ∖ ↑lftN.@static,↑lftN}=> True)%I).
    { iIntros "H".
      iExists (1/2)%Qp.
      iSplitR; first by iApply lft_tok_static.
      iIntros "_".
      by iMod "H" as "_". }
    by iApply fupd_intro_mask; first solve_ndisj. }
  iRight.*)
  iIntros (q) "[Hκ'' Hκ'] !>".
  (* iIntros (q) "Hκ' !>". *)
  iExists 1%positive.
  iSplit.
  { rewrite -Qp_one_pos.
    setoid_rewrite Qp_mult_1_r.
    destruct (decide (κ' = static)) as [->|Hκ']; first by iLeft.
    iRight.
    (* iDestruct (lft_tok_valid with "Hκ'") as "[->|$]"; first done. *)
    iIntros "!>" (q') "Hκ'".
    by iDestruct (lft_tok_valid with "Hκ'") as "[%|$]".
    (* iSplit; first done. iIntros "!>" (q') "Hκ'". rewrite -Qp_one_pos Qp_mult_1_r.
    iDestruct (lft_tok_valid with "Hκ''") as "[->|%]"; last by iRight.
    by rewrite left_id; iLeft.*) }
  (* iDestruct (lft_tok_valid with "Hκ'") as "[%|%]"; (*first done; rename H3 into Hκ'.*)
    [apply leibniz_equiv in H3 as ->|rename H3 into Hκ'].
  { (*iLeft.*)
    iFrame "Hκ''".
    iApply (fupd_mono _ _ (|={↑lftN ∖ ↑lftN.@static,↑lftN}=> True)%I).
    { iIntros "H".
      iSplitR; first by iApply lft_tok_static.
      iIntros "?".
      iMod "H" as "_".
      iExists (1/2)%Qp. iSplitR; last done. by iApply lft_tok_static. }
    by iApply fupd_intro_mask; first solve_ndisj. } *)
  (*{*) (*iRight.
    iExists 1%positive.
    iIntros "!>".
    iSplit; first done. (*first (apply frac_valid' in Hκ'; by rewrite -Qp_one_pos Qp_mult_1_r).*)*)
    rewrite Qp_div_1.
    iFrame; auto. (* } *)
  (*

    iIntros "!>".
    iDestruct (lft_tok_valid with "Hκ''") as "[%|%]";
      [apply leibniz_equiv in H3 as ->|rename H3 into Hκ''].
    { iLeft.  by rewrite right_id. iRight. iExists 1%positive.
      iSplitR. apply frac_valid' in Hκ''; by rewrite -Qp_one_pos Qp_mult_1_r. }
  iExists 1%positive.
  iIntros "!>".
  iSplit.
  { iDestruct (lft_tok_valid with "Hκ'") as "[->|%]"; last rename H3 into Hκ'.
    { iDestruct (lft_tok_valid with "Hκ''") as "[->|%]"; last rename H3 into Hκ''.
      { iLeft; by rewrite right_id. }
      iRight; apply frac_valid' in Hκ''; by rewrite -Qp_one_pos Qp_mult_1_r. }
    iRight; apply frac_valid' in Hκ'; by rewrite -Qp_one_pos Qp_mult_1_r. }
  rewrite Qp_div_1.
  iFrame; auto.
  (* destruct ((*decide*)bool_decide_reflect  ((κ'' ⊓ κ') = static)) as [Hq|Hq].
  { assert (κ'' = static) as -> by eauto using lft_intersect_static_L.
    rewrite left_id in Hq; subst κ'.
    rewrite left_id.
    iAlways.
    iSplitL; last by auto.
    iIntros (q) "$".
    iLeft.
    iSplit; first by (iExists 1%Qp; iApply lft_tok_static).
    iIntros (E HE) "!>".
    (*iSplit; first by (iExists 1%Qp; iApply lft_tok_static).*)
    (* iExists (1/2)%Qp.
    iDestruct (lft_tok_static (1/2 + 1/2)%Qp) as "$". *)
    (* rewrite !right_id. *)
    iApply (fupd_mono _ _ (|={E ∖ ↑lftN.@static(*.@static*)(*.@static*)(* ∖ ↑lftN.@static*),E(* ∪ ↑lftN.@static.@static*)}=> True)%I).
    { iIntros "$". iSplitL; by [iApply lft_tok_static|iIntros "_"].
      (* first by iIntros "H $ {$H}". *) }
    by iApply fupd_intro_mask; first set_solver(*solve_ndisj*). }
  destruct (decide (κ' = static)) as [->|Hκ'].
  { iLeft.
    iSplit; first by (iExists 1%Qp; iApply lft_tok_static).
    iIntros (E HE) "!>".
    (* iExists (1/2)%Qp.
    iDestruct (lft_tok_static (1/2 + 1/2)%Qp) as "$". *)
    (* rewrite !right_id. *)
    (* iIntros "$".
    iIntros "!>".
    iSplitL; by [iApply lft_tok_static|iIntros "_"]. *)
    iApply (fupd_mono _ _ (|={E ∖ ↑lftN(* ∪ ↑lftN.@κ*)(*.@static*).@static(*static*)(*.@static ∖ ↑lftN.@static*),E(* ∪ ↑lftN.@static*)}=> True)%I).
    { (*by iIntros "H $ {$H}".*)
      iIntros "$". iSplitR; first by iApply lft_tok_static. by iIntros "_". }
    (* iApply (fupd_mono _ _ (|={E ∖ ↑lftN(* ∪ ↑lftN.@κ*)(*.@static*).@static(*static*)(*.@static ∖ ↑lftN.@static*),E}=> True)%I); first by iIntros "H $ {$H}". *)
    by iApply fupd_intro_mask; first set_solver(*solve_ndisj*). }
  (* destruct (decide (κ'' = static)) as [->|Hκ''].
  { iRight.
    iSplit.
    - iExists [(κ''], κ'. (κ' . static, κ', κ', 1%Qp.
      rewrite left_id right_id.
      iSplit; first done.
      by iIntros (E q HE) "!> [$ $] !> $".
    - rewrite -lft_dead_or. by iIntros "!# $". } *)
  iRight.
  iSplit.
  - iExists κ'', 1%Qp.
    (*iExists κ'', κ', 1%Qp.*)
    (* static, (κ'' ⊓ κ'), (*κ', *)1%Qp. *)
    (*iExists [(*(1%Qp, κ'')*)], κ', κ''.*)
    (*iSplit; first by rewrite lft_intersect_comm.*)
    (* iSplit.
    rewrite right_id.
    { iIntros "!>" (q).
      rewrite (*-lft_tok_static right_id *)Qp_mult_1_r.
      (* rewrite -!lft_tok_sep. *)
      by iIntros "$"; auto. }
    (*rewrite /= right_id.
    (* iSplit; first done. *)
    iSplit; first by rewrite lft_intersect_comm.*)
    iSplit; first done.*)
  (* iSplit; first (iExists (κ'' ⊓ κ'); iSplit). *)
    iIntros (E q HE).
    rewrite Qp_mult_1_r. 
    rewrite lft_tok_sep lft_intersect_comm.
    iSplit; auto.
    (* iIntros "!> $"; auto. *)
    (* iIntros "$".
    rewrite assoc -lft_tok_sep. *)
    (* rewrite -lft_tok_sep Qp_mult_1_r.
    by iIntros "[$ $] !> $". *)
    (* by iIntros "[[$ $] $] !> $". *)
    (* by iIntros "[$ $] !> $". *)
  (* - iIntros (E q q' HE) "!>".
    rewrite -!lft_tok_sep.
    (* iIntros "[[$ $] [$ $]]".
    iApply (fupd_mono _ _ (|={E ∖ ↑lftN.@κ'.@(κ'' ⊓ κ'),E}=> True)%I); first by iIntros ">_ $ !> $".
    by iApply fupd_intro_mask; first solve_ndisj. *)
    by iIntros "[[$ $] [$ $]] !> $". *)
  - rewrite -lft_dead_or.
    by iIntros "!> $". *)*)*)
Qed.*)

Lemma lft_incl_syntactic_acc κ κ' q :
  κ ⊑₀ κ' → q.[κ] -∗ q.[κ'] ∗ (q.[κ'] -∗ q.[κ]).
Proof.
  intros [κ'' <-].
  rewrite -lft_tok_sep.
  iIntros "[$ $]"; auto.
Qed.

(*From stdpp Require Import numbers.*)

(*⊣⊢*)
Definition Qp_inv (q : Qp) := mk_Qp (/ q)%Qc
                                    (proj2 (Qred_lt _ _)
                                           (Qinv_lt_0_compat (Qp_car _) (Qp_prf _))).

(* Add Field Qp_field : *)

Ltac solve_Qp_field :=
  apply Qp_eq; simpl; by field.
(*  repeat match goal with
         | [ H : Qp |- _ = _ :> Qp ] => apply Qp_eq in P ; try rewrite H; simpl in H
         | [ H : Qp |- _ ] => apply Qp_eq in P ; try rewrite H; simpl in H
         | |- _ 
                                                                           simpl in P ](apply Qp_eq; rewrite /=; by field).*)
Definition Qp_mult_div_r (x : Qp) (y : positive) : (y * (x / y))%Qp = x.
Proof. solve_Qp_field. Qed.

Definition Qp_div_mult_l (x : Qp) (y : positive) : (x * y / y)%Qp = x.
Proof. solve_Qp_field. Qed.

Lemma Pos_iter_op_ind_2 (A : Type) (P : positive → A → Prop) (f : A → A → A)
      (x : A) (k : positive) :
  (∀ x y z : A, f x (f y z) = f (f x y) z) →
  P 1%positive x →
  (∀ (n : positive), P n (Pos.iter_op f n x) → P (Pos.succ n) (f x (Pos.iter_op f n x))) →
  P k (Pos.iter_op f k x).
Proof.
  intros Hassoc Hx Hy.
  revert k.
  apply Pos.peano_ind.
  done.
  intros p IH.
  rewrite Pos.iter_op_succ; last done.
  by apply Hy.
Qed.

Lemma Pos_iter_op_ind (A : Type) (P : A → Prop) (f : A → A → A) (x : A) (k : positive) :
  (∀ x y z : A, f x (f y z) = f (f x y) z) →
  P x →
  (∀ y : A, P y → P (f x y)) →
  P (Pos.iter_op f k x).
Proof.
  intros Hassoc Hx Hy.
  apply Pos_iter_op_ind_2; auto.
Qed.

Lemma Pos_iter_op_iter (A : Type) (op : A → A → A) :
  (∀ x y z : A, op x (op y z) = op (op x y) z) →
  ∀ (p : positive) (a : A),
    (Pos.iter_op op p a)%nat = Nat.iter (Nat.pred (Pos.to_nat p)) (op a) a.
Proof.
  clear.
  intros Hassoc p a.
  revert p.
  apply Pos.peano_ind.
  done.
  intros p IH.
  destruct (Pos2Nat.is_succ p) as [n Hn].
  rewrite Pos2Nat.inj_succ.
  simpl.
  rewrite Hn.
  simpl.
  rewrite Pos.iter_op_succ; last done.
  f_equal.
  by rewrite Hn in IH.
Qed.

Lemma Pos_iter_op_iter' (A : Type) (op : A → A → A) (b : A) :
  (∀ x y z : A, op x (op y z) = op (op x y) z) →
  (RightId eq b op) →
  ∀ (p : positive) (a : A),
    (Pos.iter_op op p a)%nat = Nat.iter (Pos.to_nat p) (op a) b.
Proof.
  clear.
  intros Hassoc Hid p a.
  revert p.
  apply Pos.peano_ind.
  { simpl; done. }
  intros p IH.
  destruct (Pos2Nat.is_succ p) as [n Hn].
  rewrite Pos2Nat.inj_succ.
  simpl.
  rewrite Hn.
  simpl.
  rewrite Pos.iter_op_succ; last done.
  f_equal.
  by rewrite Hn in IH.
Qed.

Lemma Pos_iter_op_add p q (A : Type) (op : A → A → A) (x : A) :
  (∀ x y z : A, op x (op y z) = op (op x y) z) →
  Pos.iter_op op (p + q) x = op (Pos.iter_op op p x) (Pos.iter_op op q x).
Proof.
  clear.
  intros Hassoc.
  destruct (Pos2Nat.is_succ p) as [m Hm].
  destruct (Pos2Nat.is_succ q) as [n Hn].
  do 2 (rewrite Pos_iter_op_iter; last done).
  rewrite Pos2Nat.inj_add Hm Hn Nat_iter_add.
  rewrite Pos_iter_op_iter; last done.
  by rewrite Hn -(Nat_iter_assoc _ _ _ _ _ _ eq_equivalence _).
Qed.

Lemma Pos_iter_op_mul p q (A : Type) (op : A → A → A) (x : A) :
  (∀ x y z : A, op x (op y z) = op (op x y) z) →
  Pos.iter_op op (p * q) x = Pos.iter_op op p (Pos.iter_op op q x).
Proof.
  clear.
  intros Hassoc.
  revert p.
  apply Pos.peano_ind.
  - by rewrite Pos.mul_1_l.
  - intros p IH.
    rewrite Pos.iter_op_succ; last done.
    rewrite Pos.mul_succ_l.
    rewrite Pos_iter_op_add; last done.
    by rewrite IH.
Qed.

(* Pos.iter_op lft_intersect n (Pos.iter_op lft_intersect n' κ)
  ⊑₀ Pos.iter_op lft_intersect n κ0 *)

Global Instance Pos_iter_op_Proper {A : Type} (R : relation A) (op : A → A → A) (n : positive) :
  (*Proper ((pointwise_relation A (R ==> S)) ==> eq ==> R ==> S) Pos.iter_op.*)
  (*(∀ x y z : A, op x (op y z) = op (op x y) z)*)Assoc eq op →
  Proper (R ==> R ==> R) op →
  Proper (R ==> R) (Pos.iter_op op n).
Proof.
  intros Hassoc Hop x y Hxy.
  revert n.
  apply Pos.peano_ind. simpl. 
  - done.
  - intros n IH.
    do 2 (rewrite Pos.iter_op_succ; last done).
    by apply Hop.
Qed.

Global Instance lft_intersect_mono :
  Proper (lft_incl_syntactic ==> lft_incl_syntactic ==> lft_incl_syntactic) lft_intersect.
Proof.
  intros κ1 κ1' Hκ1 κ2 κ2' Hκ2.
  by apply lft_syntactic_intersect_mono.
Qed.

Lemma lft_intersect_iter_ind_2 (P : positive → lft → Prop) (κ : lft) (k : positive) :
  P 1%positive κ → (∀ n κ', P n κ' → P (Pos.succ n) (κ ⊓ κ')) →
  P k (Pos.iter_op lft_intersect k κ).
Proof.
  intros Hx Hy.
  apply Pos_iter_op_ind_2; auto.
  apply lft_intersect_assoc.
 Qed.

Lemma lft_dead_intersect_iter `{!lftG Σ} (n : positive) (κ : lft) :
  ([†κ])%I ⊣⊢ ([†Pos.iter_op lft_intersect n κ])%I.
Proof.
  clear.
  apply lft_intersect_iter_ind_2.
  - done.
  - clear n. iIntros (n κ' IH).
    rewrite -lft_dead_or.
    iSplit; first auto.
    iIntros "[$|H]".
    by iApply IH.
Qed.

Lemma lft_tok_div_intersect_iter `{!lftG Σ} (n : positive) (κ : lft) (q : Qp) :
  (((q)%Qp.[κ])%I ⊣⊢ ((q / n).[Pos.iter_op lft_intersect n κ]))%I.
Proof.
  clear.
  revert q.
  apply lft_intersect_iter_ind_2.
  - iIntros (q). iApply bi.equiv_wand_iff. by rewrite Qp_div_1.
  - clear n. iIntros (n κ' IH q).
    rewrite -lft_tok_sep -Pos.add_1_l.
    specialize (IH (q * n / (1 + n))%Qp).
    assert (q * n / (1 + n) / n = (q / (1 + n)))%Qp as Hq by solve_Qp_field.
    rewrite Hq in IH.
    rewrite -IH -lft_tok_fractional.
    enough (q / (1 + n) + q * n / (1 + n) = q)%Qp as ->; first done.
    apply Qp_eq.
    rewrite /Qp_plus {1}/Qp_car {1}/Qp_div {1}/Qp_car (Fdiv_def Qcft) -Qcmult_plus_distr_l.
    rewrite -{1}(Qcmult_1_r q) -Qcmult_plus_distr_r -Z2Qc_inj_1 -Z2Qc_inj_add Pos2Z.inj_add.
    by field.
  (* revert n q.
  refine (Pos.peano_ind _ _ _).
  - iIntros (q). iApply bi.equiv_wand_iff. by rewrite Qp_div_1.
  - iIntros (n IH q).
    rewrite (Pos.iter_op_succ _ _ lft_intersect_assoc) -lft_tok_sep -Pos.add_1_l.
    specialize (IH (q * n / (1 + n))%Qp).
    assert (q * n / (1 + n) / n = (q / (1 + n)))%Qp as Hq by solve_Qp_field.
    rewrite Hq in IH.
    rewrite -IH -lft_tok_fractional.
    enough (q / (1 + n) + q * n / (1 + n) = q)%Qp as ->; first done.
    apply Qp_eq.
    rewrite /Qp_plus {1}/Qp_car {1}/Qp_div {1}/Qp_car (Fdiv_def Qcft) -Qcmult_plus_distr_l.
    rewrite -{1}(Qcmult_1_r q) -Qcmult_plus_distr_r -Z2Qc_inj_1 -Z2Qc_inj_add Pos2Z.inj_add.
    by field. *)
Qed.

Lemma lft_tok_mul_intersect_iter `{!lftG Σ} (n : positive) (κ : lft) (q : Qp) :
  (((q * n)%Qp.[κ])%I ⊣⊢ ((q).[Pos.iter_op lft_intersect n κ]))%I.
Proof.
  by rewrite (lft_tok_div_intersect_iter n) Qp_div_mult_l.
Qed.

Lemma lft_intersect_iter_static n : Pos.iter_op lft_intersect n static = static.
Proof.
  apply lft_intersect_iter_ind_2; first done.
  intros _ ? ->.
  by rewrite left_id.
Qed.

Lemma lft_incl_stronger_semantic κ κ' : (*□ ((1).[κ] ={↑lftN,∅}▷=∗ [†κ']) -∗ *)lft_incl_stronger κ κ' -∗ κ ⊑ κ'.
Proof.
  iIntros "[->|[#Hstrong|#Hstrong]]".
  { by iApply lft_incl_static. }
  { iApply lft_incl_intro.
    iAlways; iSplitL;
      iMod "Hstrong" as (n) "(Hacc & Hdead & _)";
      (*rewrite -lft_dead_intersect_iter;*)
      last by (iIntros; iApply "Hdead"; auto).
      (* iMod "Hstrong" as (n) "[Hstrong _]";
      rewrite {1}/lft_incl_stronger' greatest_fixpoint_unfold;
      iDestruct "Hstrong" as "(Hacc & _ & [Hdead _])";
      rewrite -lft_dead_intersect_iter;
      last by (iIntros; iApply "Hdead"; auto). *)
    (* iSplitL.
    iDestruct "Hstrong" as (n) "[Hstrong _]".
    rewrite /lft_incl_stronger' greatest_fixpoint_unfold.
    iDestruct "Hstrong" as "(Hacc & _ & [Hdead _])".
    rewrite -lft_dead_intersect_iter.
    iApply lft_incl_intro.
    iAlways; iSplitL; last by (iIntros; iApply "Hdead"; auto).*)
    iIntros (q) "Hκ".
    iExists (q / n)%Qp.
    rewrite /lft_incl_equiv.
    iDestruct ("Hacc" $! (q / n)%Qp) as "H".
    (* iDestruct ("Hacc" $! (q / n)%Qp) as "[H Hclose]". *)
    rewrite -lft_tok_div_intersect_iter.
    iMod ("H" with "Hκ") as "$".
    (* iIntros "!> Hκ".
    by iApply ("Hclose" with "[$Hκ]").*)
    (*
    iDestruct "Hstrong" as (n) "[#Hκ' _]".
    (*iSplit; first done.*)
    iApply lft_incl_trans; last done.
    by iApply lft_incl_static.*) done. }
  iDestruct "Hstrong" as (κ'' n) "[Hstrong _]".
  rewrite /lft_incl_stronger' greatest_fixpoint_unfold.
  iDestruct "Hstrong" as "(Hacc & _ & [Hdead _])".
  rewrite -lft_dead_intersect_iter -lft_dead_or.
  iApply lft_incl_intro.
  iAlways; iSplitL; last by (iIntros; iApply "Hdead"; auto).
  iIntros (q) "Hκ".
  iExists (q / n)%Qp.
  iDestruct ("Hacc" $! (q / n)%Qp) as "[H Hclose]".
  rewrite -lft_tok_div_intersect_iter -lft_tok_sep.
  iMod ("H" with "Hκ") as "[$ Hκ'']".
  iIntros "!> Hκ".
  by iApply ("Hclose" with "[$Hκ Hκ'']").
Qed.

(* Lemma lft_incl_stronger_semantic κ κ' : (*□ ((1).[κ] ={↑lftN,∅}▷=∗ [†κ']) -∗ *)lft_incl_stronger κ κ' -∗ κ ⊑ κ'.
Proof.
  iIntros "#[Hstrong Hdead]".
  iApply lft_incl_intro.
  iSplitL; last done.
  iIntros "!>" (q) "Hκ".
  (* iDestruct ("Hstrong") as "[> Hstrong|Hstrong]".
  { iDestruct "Hstrong" as (q') "[[Hκ' Hκ'2] Hclose]".
    iExists q'.
    iFrame "Hκ'2".
    iMod ("Hclose" with "Hκ'") as "Hκ'".
    auto. }*)
  iDestruct "Hstrong" as (κ'' n) "(% & _ & Hstrong)"; rename H3 into Hκ_κ''.
  (* iDestruct "Hstrong" as (κ'' n) "(% & _ & Hstrong & Hclose)"; rename H3 into Hκ_κ''. *)
  rewrite {1}(lft_tok_div_intersect_iter n).
  iDestruct (lft_incl_syntactic_acc _ _ _ Hκ_κ'' with "Hκ") as "[Hκ Hclose'']".
  rewrite /lft_incl_stronger_once.
  iApply (fupd_mask_mono (↑lftN ∖ ↑lftN.@static)); first solve_ndisj.
  (*setoid_rewrite Qp_mult_1_r.*)
  assert (0 < (q / n))%Qc as Hq'''0.
  { apply Qred_lt.
    rewrite -(Qmult_0_r q) !(Qmult_comm q).
    by apply (Qmult_lt_compat_r _ _ _ (Qp_prf _)). }
(*    simpl.
    rewrite Qred_correct.
    apply Qinv_lt_0_compat.
    done.
    rewrite /inject_Z.
    
    
    rewrite /=.
    apply Zlt_Qlt.
    simpl.
    simpl.
    rewrite -canon.
    apply Qinv_lt_0_compat.
    apply (Qlt_shift_inv_r _ _ _ (Qp_prf _)). simpl. rewrite -canon. apply Qinv_lt_0_compat. Qp_prf.*)
  iExists (q / n)%Qp.
  (*set (q''' := mk_Qp _ Hq'''0).
  iExists (q''' * 1%positive)%Qp.
  iMod ("Hstrong" $! (q''')%Qp with "[Hκ]") as (*"Hκ''"*)"$".
  { assert (q''' * n = q)%Qp as ->.
    { rewrite -(Qp_mult_1_r q).
      apply Qp_eq. simpl; by field.
      (*subst q'''. simpl.
      by field.
      rewrite -Qcmult_assoc.
      Set Printing All.
      rewrite Qcmult_div_r. rewrite Qcdiv_mult_l. rewrite Qp_div_2*) }
    done. }*)
  (* iMod ("Hstrong" with "Hκ") as "$". *)
  iMod ("Hstrong" with "Hκ") as "[$ Hclose]".

  (*iDestruct (lft_incl_syntactic_acc _ _ _ Hκ_κ'' with "Hκ''") as "[$ Hclose'']".*)
  iIntros "!> Hκ'".
  (*iDestruct ("Hclose''" with "Hκ'") as "Hκ''".*)
  iApply (fupd_mask_mono (↑lftN ∖ ↑lftN.@static)); first solve_ndisj.
  (*iMod ("Hclose" $! (q''') with (*"Hκ''"*)"Hκ'") as "Hκ''".
  assert (q''' * n = q)%Qp as ->.
  { rewrite -(Qp_mult_1_r q).
    apply Qp_eq. simpl; by field.
    (*subst q'''. simpl.
    by field.
    rewrite -Qcmult_assoc.
    Set Printing All.
    rewrite Qcmult_div_r. rewrite Qcdiv_mult_l. rewrite Qp_div_2*) }*)
  iMod ("Hclose" with "Hκ'") as "Hκ''".
  iDestruct ("Hclose''" with "Hκ''") as "Hκ''".
  rewrite -lft_tok_div_intersect_iter.
  done.
  (*iMod ("Hstrong" $! (q''')%Qp with "[Hκ]").
  assert (q''' * n = q)%Qp as .
    { rewrite -(Qp_mult_1_r q).
      apply Qp_eq. simpl; by field.
      (*subst q'''. simpl.
      by field.
      rewrite -Qcmult_assoc.
      Set Printing All.
      rewrite Qcmult_div_r. rewrite Qcdiv_mult_l. rewrite Qp_div_2*) }
    done. }
  assert (q''' < 1%Qp)%Qc as Hq'''.
  { apply Qred_lt, (Qlt_shift_inv_r _ _ (Qp_prf _)). by rewrite Qmult_1_l. }
  rewrite -(*{1 3}*)(Qp_mult_1_r q).
  iSpecialize ("Hstrong" $! (↑lftN ∖ ↑lftN.@static) (q * q''')%Qp with "[%]"); first solve_ndisj.

  iMod ("Hstrong" with "Hκ") as "[Hκ'' Hclose]".
  iMod ("Hstrong" with "Hκ") as (n) "(_ & Hκ' & Hclose)".
  iDestruct (lft_incl_syntactic_acc _ _ _ Hκ_κ'' with "Hκ") as "[Hκ'' Hclose'']".
  iExists (q / n)%Qp.
  iFrame "Hκ'".
  iIntros "!> Hκ'".
  iApply (fupd_mask_mono (↑lftN ∖ ↑lftN.@static)); first solve_ndisj.
  (* iMod ("Hclose" with "Hκ'").
  by iApply "Hclose''". *)
  by iApply "Hclose".
  (*auto.*)
  (*
(* iIntros "Hstrong".
  iPoseProof (lft_incl_strong_valid with "Hstrong") as "#?". *)
  iIntros "#Hstrong".
  (* iPoseProof (lft_incl_strong_valid with "Hstrong") as "#Hvalid". *)
  iApply lft_incl_intro.
  iIntros "!>".
  rewrite /lft_incl_stronger.
  iDestruct "Hstrong" as "[#Hstrong|#Hstrong]".
  (* case_bool_decide as Hq. *)
  { (* subst κ. *)
    iDestruct "Hstrong" as "[#Hstrong _]".
    (* iSpecialize ("Hstrong" $! (↑lftN) with "[]"); first solve_ndisj. *)
    iSplitL.
    - iIntros (q) "$".
      iMod "Hstrong" as (q') "Hκ'2".
      (* iMod "Hstrong" as (q') "[[Hκ'1 Hκ'2] Hclose]". *)
      iExists q'.
      (* iMod ("Hclose" with "Hκ'1") as "_". *)
      by iIntros "!> {$Hκ'2} _ !>".
    - iIntros "Hκ'†".
      iMod "Hstrong" as (q') "[Hκ' _]".
      by iDestruct (lft_tok_dead with "Hκ' Hκ'†") as "[]". }
  iDestruct "Hstrong" as "[Hstrong #$]".
  destruct (decide (κ' = static)) as [->|Hκ'].
  { iIntros (q) " $ !>". iExists (1)%Qp. by iSplitR; [iApply lft_tok_static|iIntros "_"]. }
  iIntros (q) "Hκ".
  (* iIntros (q) "[[Hκ1 Hκ2] Hκ3]". *)
  iDestruct "Hstrong" as (κ'' q'') "Hstrong".
  (* iDestruct "Hstrong" as (κ'' κ''1 q'') "[[-> %] Hstrong]"(*"[Hstrongi Hstrong]"*). *)
  (*iDestruct "Hstrong" as (κ''1 q'') "[#Hstrongi [% Hstrong]]"(*"[Hstrongi Hstrong]"*).*)
  (*iDestruct "Hstrong" as ((*κ'' *)κs κ''1 κ''2(* q''*)) "[% Hstrong]"(*"[Hstrongi Hstrong]"*).*)
  (* destruct H3 as [-> Hκ''1]. *)
  (* rename H3 into Hκ''1. *)
  (* setoid_rewrite <- lft_tok_sep. *)
  (* setoid_rewrite <- lft_tok_sep.
  iDestruct "Hκ" as "[Hκ $]". *)
  (* iDestruct "Hκ" as "[[Hκ''1 $] Hκs]". *)
  (* Basic idea: For every q ≤ 1, ignore it.  For every q > 1, take its inverse, and take the
     lower bound of all these q's. *)
  (* iAssert (). *)
  destruct (decide (Qcanon.Qcle q'' 1%Qp)) as [Hq''|Hq''%Qcanon.Qcnot_le_lt].
  { (*rewrite -{2 4}(Qp_mult_1_r q).*)
    rewrite -(Qp_mult_1_r q).
    (*rewrite -(Qp_mult_1_r q).*)
    iSpecialize ("Hstrong" $! (↑lftN ∖ ↑lftN.@static) q with "[%]"); first solve_ndisj.
    iDestruct "Hstrong" as "[#Hstrong #Hclose]".
    iApply (fupd_mask_mono (↑lftN ∖ ↑lftN.@static)); first solve_ndisj.
    iExists q.
    apply (Qcanon.Qcle_lt_or_eq q'' 1%Qp) in Hq'' as [Hq| ->%Qp_eq].
    { apply Qp_lt_sum in Hq as [q0 ->].
      rewrite Qp_mult_plus_distr_r.
      (* iDestruct "Hκ" as "[Hκ $]". *)
      iDestruct "Hκ" as "[Hκ''1 $]".
      (* iDestruct "Hκ" as "[Hκ''1 [Hκ $]]". *)
      iMod ("Hstrong" with "[$Hκ''1]") as "[$ Hκ'']".
      (* iMod ("Hstrong" with "[$Hκ''1]") as "$". *)
      (* iMod ("Hstrong" with "[$Hκ''1]") as "[$ Hclose]". *)
      (*iFrame.
      done.*)
      (* iMod ("Hstrong" with "[$Hκ]") as "[$ Hclose]". *)
      (*iMod ("Hstrong" with "[$Hκ $Hκ''1]") as "[$ Hclose]".*)
      iIntros "!> H".
      iApply (fupd_mask_mono (↑lftN ∖ ↑lftN.@static)); first solve_ndisj.
      by iApply ("Hclose" with "[$H $Hκ'']").
      (* by iApply "Hclose".*) }
    { (* iMod ("Hstrong" with "Hκ") as "[$ Hclose]". *)
      iMod ("Hstrong" with "Hκ") as "[$ Hκ'']".
      (* iMod ("Hstrong" with "Hκ") as "$". *)
      iIntros "!> H".
      iApply (fupd_mask_mono (↑lftN ∖ ↑lftN.@static)); first solve_ndisj.
      by iApply ("Hclose" with "[$H $Hκ'']").
      (* by iApply "Hclose". *) } }
  assert (0 < (Qcinv q''))%Qc as Hq'''0 by apply Qred_lt, Qinv_lt_0_compat, Qp_prf.
  set (q''' := mk_Qp _ Hq'''0).
  assert (q''' < 1%Qp)%Qc as Hq'''.
  { apply Qred_lt, (Qlt_shift_inv_r _ _ (Qp_prf _)). by rewrite Qmult_1_l. }
  rewrite -(*{1 3}*)(Qp_mult_1_r q).
  iSpecialize ("Hstrong" $! (↑lftN ∖ ↑lftN.@static) (q * q''')%Qp with "[%]"); first solve_ndisj.
  iDestruct "Hstrong" as "[#Hstrong #Hclose]".
  iApply (fupd_mask_mono (↑lftN ∖ ↑lftN.@static)); first solve_ndisj.
  (*iExists q''.*)
  iExists (q * q''')%Qp.
  (* apply Qp_lt_sum in Hq''' as [q0 ->].
  rewrite Qp_mult_plus_distr_r. *)
  (*iDestruct "Hκ" as "[[Hκ''1 $] Hκ]".*)
  (* iDestruct "Hκ" as "[Hκ $]". *)
  (* iSpecialize ("Hstrongi" $! (q * q''')%Qp).*)
  rewrite -(assoc _ q q''' q'').
  assert (q''' * q'' = 1%Qp)%Qp as ->.
  { apply Qp_eq, Qcmult_inv_l. by pose proof (Qcanon.Qclt_not_eq _ _ (Qp_prf q'')). }
  (*iMod ("Hstrong" with "[$Hκ $Hκ''1]") as "[$ Hclose]".*)
  (* iSpecialize ("Hstrongi" $! (q * q''')%Qp). *)
  rewrite Qp_mult_1_r.
  (* rewrite -(assoc _ q q''' q'').
  assert (q''' * q'' = 1%Qp)%Qp as ->.
  { apply Qp_eq, Qcmult_inv_l. by pose proof (Qcanon.Qclt_not_eq _ _ (Qp_prf q'')). } *)
  (* iMod ("Hstrong" with "[$Hκ]") as "$". *)
  (*iMod ("Hstrong" with "[$Hκ]") as "[$ Hclose]".*)
  iMod ("Hstrong" with "[$Hκ]") as "[$ Hκ'']".
  (* iRewrite "Hstrongi" in "Hκ'".
  rewrite -(assoc _ q q''' q'').
  assert (q''' * q'' = 1%Qp)%Qp as ->.
  { apply Qp_eq, Qcmult_inv_l. by pose proof (Qcanon.Qclt_not_eq _ _ (Qp_prf q'')). }
  rewrite Qp_mult_1_r.
  apply Qp_lt_sum in Hq''' as [q0 ->].
  rewrite Qp_mult_plus_distr_r.
  rewrite Qp_mult_1_r.
  (*iDestruct "Hκ" as "[[Hκ''1 $] Hκ]".*)
  *)
  iIntros "!> H".
  iApply (fupd_mask_mono (↑lftN ∖ ↑lftN.@static)); first solve_ndisj.
  by iApply ("Hclose" with "[$]").
  (*by iApply "Hclose".*)
  (* iSpecialize ("Hstrong" $! (↑lftN ∖ ↑lftN.@static) (*(q/2)%Qp*)((qq + q'0)/2)%Qp (*(q/2/2)%Qp*) with "[%]"); first solve_ndisj.
  (* assert ((↑(lftN : namespace) ∪ ↑((lftN.@κ') : namespace)) = (↑(lftN : namespace))) as ->.
  { apply leibniz_equiv.
    rewrite (comm _ (↑lftN) (↑(lftN.@κ'))).
    apply leibniz_equiv_iff.
    apply subseteq_union_1_L.
    solve_ndisj. } *)
  iApply (fupd_mask_mono (↑lftN ∖ ↑lftN.@static)); first solve_ndisj.
  (*iSpecialize ("Hstrongi" $! (↑lftN ∖ ↑lftN.@static) (q/2/2)%Qp with "[%]"); first solve_ndisj.*)
  (*iMod ("Hstrong" with "[$Hκ3 $Hκ1]") as "[Hκ' Hclose]".*)
  subst q.
  iMod ("Hstrong" with "[Hκ1]") as "[Hκ' Hclose]".
  { iDestruct "Hκ1" as "[? ?]".
    iFrame.
    rewrite -Hq0.
  (* iMod ("Hclose" with "Hκ'") as "[[Hκ''1 Hκ''2] Hclose]". *)
  iDestruct "Hκ'" as "[Hκ''1 Hκ''2]".
  rewrite -lft_tok_sep.
  iMod ("Hstrongi" with "[$Hκ2 $Hκ''2]") as "[$ Hclose']".
  iIntros "!> Hκ'".
  iApply (fupd_mask_mono (↑lftN ∖ ↑lftN.@static)); first solve_ndisj.
  iMod ("Hclose'" with "Hκ'") as "[Hκ Hκ'']".
  by iMod ("Hclose" with "[$Hκ'' $Hκ''1]") as "[$ $]".
  (* by iMod ("Hclose" with "Hκ'")as "[$ $]". *) *) *)*)
Qed. *)

Lemma lft_intersect_incl_stronger_l  κ κ' : (lft_incl_stronger (κ ⊓ κ') κ)%I.
Proof. iApply lft_incl_syntactic_stronger. by apply lft_intersect_incl_syntactic_l. Qed.

Lemma lft_intersect_incl_stronger_r  κ κ' : (lft_incl_stronger (κ' ⊓ κ) κ)%I.
Proof. iApply lft_incl_syntactic_stronger. by apply lft_intersect_incl_syntactic_r. Qed.

Lemma lft_incl_stronger_refl κ : (lft_incl_stronger κ κ)%I.
Proof. iApply lft_incl_syntactic_stronger. by apply lft_incl_syntactic_refl. Qed.

(* Derived *)
Lemma lft_incl_stronger_static κ : (lft_incl_stronger κ static)%I.
Proof. iApply lft_incl_syntactic_stronger. by apply lft_incl_syntactic_static. Qed.

(* Lemma lft_incl_stronger_antisymm q κ κ' :
  lft_incl_stronger κ κ' -∗
  lft_incl_stronger κ' κ -∗
  (q).[κ] -∗ (q).[κ'] ={↑lftN ∖ ↑lftN.@static}=∗ κ ≡ static ∨ κ' ≡ static ∨ ✓ (q + q)%Qp(*.[κ] ∨ (q + q).[κ']*).
Proof.
  iIntros "#[H1 _] #[H2 _] Hκ Hκ'".
  iDestruct "H1" as (κ0 n) "(% & #Hs & H)"; rename H3 into Hκ_κ0.
  iDestruct "H2" as (κ'0 n') "(% & #Hs' & H')"; rename H3 into Hκ'_κ'0.
  destruct (decide (κ = static)) as [->|Hκ]; first auto.
  destruct (decide (κ' = static)) as [->|Hκ']; first auto.
  destruct (decide (κ0 = static)) as [->|Hκ0].
  { iMod ("H" $! (1 + q)%Qp with "[]") as "[Hcontra _]"; first by iApply lft_tok_static.
    iDestruct (lft_tok_valid with "Hcontra") as "[%|%]"; first done; rename H3 into Hcontra.
    setoid_rewrite frac_valid' in Hcontra.
    by apply Qp_not_plus_q_ge_1 in Hcontra. }
  destruct (decide (κ'0 = static)) as [->|Hκ'0].
  { iMod ("H'" $! (1 + q)%Qp with "[]") as "[Hcontra _]"; first by iApply lft_tok_static.
    iDestruct (lft_tok_valid with "Hcontra") as "[%|%]"; first done; rename H3 into Hcontra.
    setoid_rewrite frac_valid' in Hcontra.
    by apply Qp_not_plus_q_ge_1 in Hcontra. }
  iDestruct "Hs" as "[%|#Hs]"; first done.
  iDestruct "Hs'" as "[%|#Hs']"; first done.
  do 2 iRight.
  (* iDestruct "H1" as (κ0 n) "(% & #? & H1 & Hclose)"; rename H3 into Hκ_κ0.
  iDestruct "H2" as (κ'0 n') "(% & #? & H' & Hclose')"; rename H3 into Hκ'_κ'0. *)
  (*rewrite /lft_incl_stronger_once.
  iInduction n as [|n] "IH" using Pos.peano_ind.
  { *)
  destruct ((*(proj1 (Pos.le_lteq _ _)) (Pos.le_1_l n)*)Pos.succ_pred_or n) as [->| Hneq].
  { (* iRight. *)
    iDestruct (lft_incl_syntactic_acc _ _ _ Hκ_κ0 with "Hκ") as "[Hκ0_1 Hclose'']".
    iMod ("H" with "Hκ0_1") as "[Hκ'2 Hclose]".
    iCombine "Hκ' Hκ'2" as "Hκ'".
    rewrite -Qp_one_pos. setoid_rewrite Qp_mult_1_r.
    iDestruct (lft_tok_static with "Hκ'").
    by iMod ("Hs" with "Hκ0_1") as "$".
    by iMod ("Hs" with "Hκ0_1") as "$".
  }
  destruct ((*(proj1 (Pos.le_lteq _ _)) (Pos.le_1_l n')*)Pos.succ_pred_or n') as [->| Hn'eq].
  { iLeft.
    iDestruct (lft_incl_syntactic_acc _ _ _ Hκ'_κ'0 with "Hκ'") as "[Hκ0_1 Hclose'']".
    by iMod ("H'" with "Hκ0_1") as "$".
    (* iDestruct (lft_incl_syntactic_acc _ _ _ Hκ_κ0 with "Hκ") as "[Hκ0_1 Hclose'']".
    iMod ("H1" with "Hκ0_1") as "$".
    done. *)
  }
  destruct (decide (n ≤ n')%positive) as [[Hn| <-]%Pos.le_lteq|Hn].
  { admit. }
  { iInduction n as [|n'] "IH" using Pos.peano_ind; first lia.
    { 
    { lia.
    rewrite (lft_tok_div_intersect_iter n κ).
    (* rewrite -(lft_tok_mul_intersect_iter n κ).
    rewrite (lft_tok_div_intersect_iter n κ).*)
    rewrite (lft_tok_div_intersect_iter n κ').
    rewrite -(lft_tok_mul_intersect_iter n κ').
    assert (n = (1%positive + (Pos.pred n))%Qp :> Qp) as Hn''; last rewrite {3}Hn''.
    { apply Qp_eq.
      by rewrite /= -{1}Hneq Pos2Z.inj_succ -Z.add_1_l Z2Qc_inj_add. }
    rewrite Qp_mult_plus_distr_r -Qp_one_pos Qp_mult_1_r.
    iDestruct (lft_incl_syntactic_acc _ _ _ Hκ_κ0 with "Hκ") as "[Hκ0_1 Hclose'']".
    iMod ("H1" with "Hκ0_1") as "Hκ'1".
    iDestruct "Hκ'" as "[Hκ'2 Hκ']".
    iMod ("Hclose" with "Hκ'1") as "Hκ0".
    iDestruct ("Hclose''" with "Hκ0") as "Hκ2".
    rewrite -lft_tok_div_intersect_iter.
    rewrite lft_tok_sep.
    rewrite -{4}Hneq.
    
    rewrite Pos.succ_pred_or.
    assert (q / n * n = (q / n * ))%Qp.
    rewrite -(Z.pred_succ (Z.pos n)).
    rewrite Pos2Nat.inj_pred_max.
    assert (n%positive = (n + 1) 
    assert (q * (n + 1 - 1) / n = (q / (1 + n)))%Qp as Hq by solve_Qp_field.
    assert (q / n * n = ).
    assert (Z.pos n = (Z.pos n - 1))%Z as ->.
    rewrite Zred_factor3.
    rewrite Pos2Nat.inj_pred_max.
    
    
    iMod ("Hclose" with "Hκ'").

    iMod ("Hclose'" with "Hκ'").
    rewrite (lft_tok_div_intersect_iter n κ').
    iDestruct (lft_incl_syntactic_acc _ _ _ Hκ'_κ'0 with "Hκ'") as "[Hκ'0_2 Hclose''_2]".
    iMod ("H'" with "Hκ'0_2").
    iMod ("H'" with "Hκ").
    rewrite (lft_tok_div_intersect_iter n κ').
  rewrite Pos.le_lteq in l.
  { rewrite (lft_tok_div_intersect_iter n' κ).
    iDestruct (lft_incl_syntactic_acc _ _ _ Hκ_κ0 with "Hκ") as "[Hκ0_1 Hclose'']".
    rewrite -lft_tok_div_intersect_iter.
    rewrite (lft_tok_div_intersect_iter n' κ').
    rewrite -(lft_tok_mul_intersect_iter n' κ').
    

    
    iMod ("H1" with "Hκ0_1") as "Hκ'1".
    iMod ("Hclose" with "Hκ'") as "Hκ0_2".
  iMod ("H1" with "Hκ0_1") as "Hκ'2".
  iDestruct (lft_incl_syntactic_acc _ _ _ Hκ_κ'0 with "Hκ'2") as "[Hκ0_2 Hclose'']".
  rewrite (lft_tok_div_intersect_iter n κ).
  iMod (lft_incl_stronger with "H1"). *)

Lemma QcNpower : forall (r : Qc) (n : N), r ^ (N.to_nat n) = pow_N 1 Qcmult r n.
Proof.
  intros.
  destruct n as [|n]; first done.
  simpl.
  rewrite -{2}(Pos2Nat.id n).
  remember (Pos.to_nat n) as x.
  (* clear n Heqx. *)
  revert n Heqx.
  induction x.
  { intros. pose proof (Pos2Nat.is_pos n). omega. }
  intros.
  simpl.
  symmetry in Heqx.
  apply SuccNat2Pos.inv in Heqx.
  destruct x.
  { by rewrite Qcmult_1_r. }
  rewrite Nat2Pos.inj_succ; last done.
  rewrite (pow_pos_succ eq_equivalence _ Qcmult_assoc r).
  rewrite (IHx (Pos.of_nat (S x))); first done.
  symmetry; apply Nat2Pos.id; done.
  (* rewrite Pos.of_nat_succ in Heqx.
  destruct x.
  destruct n.
  simpl in Heqx. omega.
  rewrite -(Pos2Nat.id n).

  rewrite
  rewrite 
  simpl in Heqx.
 rewrite SuccNat2Pos.id_succ.
 rewrite -Pos.of_nat_succ.
  simpl in *. omega. in Heqx.

  done.
  destruct x.
  simpl.
  by rewrite Qcmult_1_r.
  rewrite Nat2Pos.inj_succ.
  rewrite (pow_pos_succ eq_equivalence _ Qcmult_assoc r).
  rewrite IHx.
  done.
  subst.
  rewrite SuccNat2Pos.id_succ.
  simpl.
  apply 
  simpl.
  
  rewrite -{2}(N2Nat.id n).
  remember (N.to_nat n) as x.

  rewrite IH.
  rewrite -Pos.of_nat_succ.
  (* rewrite Pos.of_succ_nat. *)
  simpl.
  rewrite (pow_pos_succ eq_equivalence _ _ r).
  done. simpl in *. omega. in Heqx.
  inversion Heqx.
  done.
  simpl in Heqx.
  first done.
  revert n Heqx.
  rewrite -{2}(N2Nat.id n).
  remember (N.to_nat n) as x.
  revert n Heqx.
  (* clear Heqx n. *)
  induction x; first done.
  intros.
  simpl.
  rewrite positive_N_nat in Heqx.
  rewrite Heqx.
  rewrite N2Nat.id.
  destruct n; first done.
  rewrite positive_N_nat in Heqx.
  symmetry in Heqx.
  apply SuccNat2Pos.inv in Heqx.
  simpl.
  apply IHx.
  rewrite pow_pos_succ.
  subst.
  simpl.
  simpl.
  rewrite SuccNat2Pos.inj_succ.
  apply
  simpl.
  inversion Heqx.
  rewrite -N.succ_pos_spec in Heqx.
  rewrite N2Nat.inj_succ in Heqx.
  rewrite -N2Nat.inj_succ in Heqx.
  simpl.
  subst.
  rewrite Nat2N.inj_succ.
  simpl.
  simpl.
  destruct x.
  rewrite /N.succ.
  simpl.
  simpl.
  rewrite N2
  rewrite Pos.of_nat_succ.
  simpl.
  rewrite Nat2N.inj_succ.
  simpl.
  rewrite N.succ_
  rewrite -Pos.succ_of_nat.
  simpl.
  rewrite -Pos.succ_of_nat.
  rewrite (inj (Inj := pos_of_Snat_inj) _ _).
  rewrite Nat2N.inj_succ.
  rewrite -N.succ_pos_pred.
  simpl.
  rewrite positive_nat_N.
  
  rewrite Nat2N.inj_succ.
  simpl.
  rewrite -pow_N_pow_N.
  simpl.
  
  simpl.
  rewrite -(nat_of_N_inj n).
  rewrite 
  simpl.
  induction n; first done.
  induction
  simpl.
  done.
  field_simplify.
  field.
  ria.
  micromega.
  omega.
  lia.
  field. *)
Qed.

Lemma boo κ κ' q' q:
  □ (∀ q, (q).[κ'] -∗ (q * (1 + q')).[κ]) -∗
  □ (∀ q, (q).[κ] -∗ (q).[κ'] ∗ (q.[κ'] -∗ q.[κ])) -∗
  (q).[κ] -∗
  κ ≡ static(* ∨ q ≡ 1%Qp*).
Proof.
  iIntros "#H1 #H2 Hκ".
  iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; first done; rename H3 into Hq.
  (* pose proof (pow_N_th 1%Qc Qcanon.Qcmult _) as Hpow.
  pose proof (PEpow_1_r (*Qcanon.Qc*)(Qcanon.Q2Qc {| QArith_base.Qnum := 0; QArith_base.Qden := 1 |}) Qcanon.Qcplus Qcanon.Qcminus Qcanon.Qcopp _ (Z.of_nat) (*(*(pow_N )*)(λ n, QArith_base.Qpower r (Z.of_N n)) Hpow). Qcanon.Qc*)Hpow).
  simpl in H3. *)
  (* (Qcanon.Q2Qc {| QArith_base.Qnum := 0; QArith_base.Qden := 1 |}) 1%Qc).
    field_theory (Qcanon.Q2Qc {| QArith_base.Qnum := 0; QArith_base.Qden := 1 |}) 1%Qc
    Qcanon.Qcplus Qcanon.Qcmult Qcanon.Qcminus Qcanon.Qcopp Qcanon.Qcdiv Qcanon.Qcinv eq

  id_phi_N). (pow_N_th)). *)
  assert (∀ (q : Qp) (n : nat), (Qcanon.Qclt 0 (q^n))%Qc) as Hltpow.
  { clear.
    intros q n.
    induction n as [|n IHn]; first done.
    simpl.
    intros.
    pose proof (Qcmult_lt_mono_pos_l (*(Qcanon.Q2Qc {| QArith_base.Qnum := 0; QArith_base.Qden := 1 |})*)0 (Qcanon.Qcpower q n) q (Qp_prf _)) as Hprf.
    rewrite (*Z2Qc_inj_0*) Qcanon.Qcmult_0_r in Hprf.
    (* rewrite Z2Qc_inj_0. *)
    by apply Hprf. }
  iAssert (∀ n, (q * (mk_Qp _ (Hltpow (1%Qp + q')%Qp n))).[κ])%I with "[Hκ]" as "Hκ".
  { iIntros (n).
    iInduction (n) as [|n] "IH" (*forall (q Hq Hcontra) "Hκ"*).
    - simpl in *.
      assert ( {| Qp_car := 1; Qp_prf := Hltpow (1 + q')%Qp 0%nat |} = 1%Qp) as ->.
      { by apply Qp_eq. }
      by rewrite Qp_mult_1_r.
    - iDestruct ("IH" with "Hκ") as "Hκ".
      iDestruct ("H2" with "Hκ") as "[Hκ' _]".
      iDestruct ("H1" with "Hκ'") as "Hκ".
      rewrite -Qp_mult_assoc.
      rewrite (Qp_mult_comm _ (1 + q')%Qp).
      by assert (((1 + q') * (mk_Qp _ (Hltpow (1 + q')%Qp n)))%Qp =
                 (mk_Qp _ (Hltpow (1 + q')%Qp (S n)))%Qp) as ->;
        first apply Qp_eq. }
  setoid_rewrite frac_valid' in Hq.
  assert (∃ n : nat, Qcanon.Qclt (1%Qp) (q * (mk_Qp _ (Hltpow (1%Qp + q')%Qp n)))%Qp)%Qc as [n Hcontra].
  {  apply Qcanon.Qcle_lt_or_eq in Hq.
    destruct Hq as [Hq|Hq%Qp_eq]; subst; last first.
    { exists 1%nat.
      rewrite Qp_mult_1_l.
      setoid_rewrite Qcanon.Qcmult_1_r.
      apply Qp_lt_sum.
      by exists q'. }
    (* assert (0 < (Qcinv q))%Qc as Hq'''0 by apply Qred_lt, Qinv_lt_0_compat, Qp_prf.
    assert (1 < (Qcinv q)%Qp)%Qc as Hq'''.
    { apply Qred_lt, (Qlt_shift_inv_l _ _ (Qp_prf _)). by rewrite Qmult_1_l. } *)
    setoid_rewrite (Qcmult_comm q _)%Qp.
    (* apply Qp_lt_sum in Hq.
    destruct Hq as [q'' Hq%Qp_eq]. (* setoid_rewrite Hq at 1. *)
    simpl in Hq.
    pose proof (Qpower_decomp). *)
    simpl.
    assert ((Qcinv q) * q = 1) as Hqinv.
    { apply Qcmult_inv_l. by pose proof (Qcanon.Qclt_not_eq _ _ (Qp_prf q)). }
    rewrite -{1}Hqinv.
    (* rewrite (Qcmult_comm q _).
    rewrite (Qcmult_comm q (1 + q')).
    setoid_rewrite (Qcmult_comm(1 + q') q).
    rewrite -(Qcmult_lt_mono_pos_r q). *)
    (*rewrite Qmult_lt_compat_r.*)
    enough (∃ n, (/ q < (1 + q') ^ n)%Qc) as [n Hn].
    { exists n.
      by apply Qcmult_lt_compat_r; first by pose proof (Qcanon.Qclt_not_eq _ _ (Qp_prf q)). }
    assert (1 < (Qcinv q)%Qp)%Qc as Hq'''.
    { apply Qred_lt, (Qlt_shift_inv_l _ _ (Qp_prf _)). (*setoid_rewrite Qp_eq in Hq. simpl in Hq. rewrite Hq.*) by rewrite Qmult_1_l. }
    enough (∃ n : nat, (/ q) * (QDen (/q)) * ((QDen (1 + q')) ^ n)%Qc < (1 + q')%Qc ^ n * (QDen (/q))%Qc * ((QDen (1 + q')) ^ n)%Qc)%Qc as [n Hn].
    { exists n.
      eapply (Qmult_lt_r _ _ ((QDen (/q)) * ((QDen (1 + q')) ^ n))%Qc); last first.
      eapply Qred_lt.
      change ((Qred ((/ q)%Qc * (QDen (/ q) * QDen (1 + q') ^ n)%Qc) <
   Qred (((1 + q') ^ n)%Qc * (QDen (/ q) * QDen (1 + q') ^ n)%Qc))%Q
) with ((((/ q)%Qc * (QDen (/ q) * QDen (1 + q') ^ n)%Qc) <
   (((1 + q') ^ n)%Qc * (QDen (/ q) * QDen (1 + q') ^ n)%Qc))%Qc
).
      rewrite Qcmult_assoc.
      rewrite Qcmult_assoc.
      apply Hn.
      change (0%Q) with (Qred (0%Qc)).
      eapply Qcmult_pos_pos; first done.
      rewrite /= Pos.mul_1_l.
      apply Z2Qc_inj_lt.
      simpl.
      rewrite Z.mul_0_l Z.mul_1_r.
      (* Must be true because num is Z and denom is positive, so must preserve sign of num,
         and therefore sign of whole thing is sign of num; and our sign is positive. *)
      admit.
      (*omega.
      destruct (Qnum Den q' ^ 
      rewrite /Qnum /=.
      rewrite /this.
      simpl.
      rewrite -canon.
      change (0%Q) with (Qred (0%Qc)).
      rewrite positive. mul_1_l.
      rewrite Z.mul_1_r.
      setoid_rewrite Qred_correct.
      rewrite canon.
      simpl.
      rewrite Qred_involutive.
      apply Z2Qc_inj_lt.
      rewrite /Qc_of_Z.
      rewr

      
      apply Z2Qc_inj_lt.
      rewrite Z.mul_0_l Z.mul_1_r.
      rewrite /= Pos.mul_1_l.
      rewrite /Q2Qc.
      rewrite canon.
      rewrite /Qnum /=.
      eapply Zle_0_pos.
      rewrite /QDen.
      rewrite Qmult_1_l.
      rewrite -canon.
      rewrite /Qnum.
      simpl.
      done.
      
      done.
      rewrite -(Qmult_0_r (Z.pos (1 * Qden q') ^ n)%Qc).
      eapply Qmult_lt_compat_r.
      split.
      rewrite /QDen.
      rewrite inject_Z_Qred.
      omega.
      done.
      
      simpl in Hn.
      simpl.
      eapply Qred_lt_iff.
      rewrite Qred_correct in Hn.
      setoid_rewrite Qred_correct in Hn.
      apply Hn.
      
      eapply Hn.
      rewrite -canon.
      apply Qred_lt.
      rewrite 


      simpl.
      apply Qred_lt.
      
      apply Hn.

        by apply Hn.
      eapply (Qmult_lt_l ((QDen (/q)) * ((QDen (1 + q')) ^ (Pos.of_nat n))))%Q).
      eapply Q
      eapply Qcmult_lt_compat_r.
      eapply Qcmult_pos_pos.
      rewrite Hn.
      field.
    pose (Qnum (/ q)).
    pose (Qden (/ q)).
    
    assert ().
    pose proof (Qpower_decomp (Qnum (/ q))).
    destruct q.
    simpl.
    destruct Qp_car.
    destruct this
    simpl.
    

    destruct (1 + q')%Qp.
    pose proof (Qpower_decomp).*) }
    enough (∃ (n : nat), Qnum (/q) * QDen (1 + q') ^ n < Qnum ((1 + q') ^ n) * QDen (1 + q')) as [n Hn].
    { exists n.
      admit. }
    rewrite /= Pos.mul_1_l.
    rewrite /Qnum /=.
    admit. }
    
    (* simpl.
    enough (∃ (n : nat), Z.lt (Qceiling (Qcinv q)) ((Qfloor (1 + q')) ^ n)) as [n Hn].
    { exists n.
      (* pose proof (Qle_floor_ceiling ((1 + q')^n)%Qc). *)
      eapply (Qclt_le_trans _ ((Qfloor (1 + q')) ^ n))%Qc; last first.
      { (* QcNpower *)
      eapply (Qle_trans _ (inject_Z ((Qfloor (1 + q')) ^ n))); last first.
      eapply Qle_trans; last 
      apply Qfloor_le.
      rewrite -Zle_Qle.
      admit.
      (* apply Qfloor_le.
      apply inject_Z
      rewrite 
      pose proof (QcNpower (1 + q') (N.of_nat n)).
      rewrite Nat2N.id in H3.
      rewrite H3.
      pose proof (QNpower ((inject_Z (Qfloor (1 + q')))) (N.of_nat n)).
      rewrite nat_N_Z in H4.
      Set Printing All.
      apply inject_Z_injective.
      rewrite Qred_iff.
      rewrite -inject_Z_Qred.
      rewrite (Qred (inject_Z 
      change 
      rewrite /inject_Z.
      pose proof (QcNpower (1 + q') (N.of_nat n)).
      rewrite Nat2N.id in H3.
      (* pose proof (QNpower ((inject_Z (Qfloor (1 + q')))) (N.of_nat n)).
      rewrite nat_N_Z in H4. *)
      rewrite H3.
      rewrite Zpower_Qpower; last omega.
      (* rewrite H4. *)
      rewrite -canon.
      simpl.
      simpl.
      change (1%positive) with ( 1%Q).
      rewrite -canon.
      eapply (Qle_comp (inject_Z (po)).
      rewrite Zle_Qle.
      rewrite /Qle.
      apply (Z2Qc_inj_le (Qfloor (1 + q') ^ n)).

      apply QcNpower.
      simpl.
      field.
      ring_simplify.
      pose proof (pow_ext eq_equivalence (Eq_ext Qcplus Qcmult Qcopp)).
      apply (pow_N_ext Q_Setoid (ring_eq_ext /ext)).
      f_equiv.
      lia.
      ria.
      power_simplify.
      ring.
      simplify.
      field_simplify.
      apply Qpower_comp.
Oapply Qpower_comp      rewrite
      rewrite -pow_N_pow_N.
      rewrite -pow_N_pow_N.
      rewrite rpow_rpow_N.*)
      admit.

      (*rewrite Zpower_Qpower; last omega.
      pose proof (QcNpower (1 + q') (N.of_nat n)).
      rewrite Nat2N.id in H3.
      rewrite H3.
      rewrite /this.
      cbn beta zeta iota.
      simpl.
      rewrite this.
      rewrite -canon.
      change (pow_N 1%Qc Qcmult) with (pow_pos Qcmult).
      rewrite /pow_N.
      destruct n; first done.
      simpl.
      rewrite /Qcmult.
      rewrite 
      rewrite -pow_N_pow_N.
      simpl.
      change (1%Qc) with (1%Q).
      rewrite -QNpower.
      destruct n; first done.
      
      simpl.
      simpl.
      rewrite N.to_nat in H3.
      pose proof (pow_ext eq_equivalence (Eq_ext Qcplus Qcmult Qcopp)).
      destruct n; first done.
      change (Qpower _ _) with (pow_pos Qcmult (1 + q') n).
      rewrite /=.
      simpl.
      simpl.
      done.
      Zqe).
      pose proof (pow_ext Q_Setoid (Eq_ext Qplus Qmult Qopp)). Zqe).
      apply Qpower_comp.
      pose proof (Qfloor_le (1 + q')).
      pose proof (pow_ext Q_Setoid (Eq_ext Qplus Qmult Qopp)). Zqe).
      pose proof (SORcleb_morph QSORaddon (inject_Z (Qfloor (1 + q'))) (((1 + q'))%Qc)).
      apply Qle_bool_iff.
      simpl.
      (0%Q)).
      eapply QSORaddon.
      apply cleb_sound.
      eapply Qle_trans; first apply Qfloor_le.
      eapply Qfloor_le.
      apply Qfloor_le.
      apply 
      setoid_rewrite <- (Z2Qc_inj_le (Qfloor (1 + q') ^ n)).
      apply Z2Qc_inj_le.
      apply Qfloor_le.
      pose proof (Qfloor_le (1 + q')).
      
      setoid_rewrite <- (Z2Qc_inj_le (Qfloor (1 + q') ^ n) ).

      Zpower_Qpower
      eapply Qle_trans.
      apply Qfloor_le.
      apply Qle_refl.*) }
      (* reflexivity.
      eapply Qc_refl.
      rewrite /Qcpower.
      clear. 
      induction n; first done.
      simpl.
      done.
      simpl.
      simpl.
      rewrite -Qfloor_resp_le.
      setoid_rewrite <- (Z2Qc_inj_le (Qfloor (1 + q') ^ n) ).
      
      Set Printing All.
      rewrite /Z_of_Q.
      simpl.
      simpl.
      setoid_rewrite <- Z2Qc_inj_le.

      eapply Qlt_le_trans; last apply Qfloor_le.
      eapply Qclt_le_trans. admit. apply Z2Qc_inj_le. apply Qfloor_le. le.
      eapply (Qclt_le_trans _ ((inject_Z (Qfloor ((1 + q') ^ n))))); last first.
      apply Qcgt_alt.
      setoid_rewrite <- Z2Qc_inj_le.
      apply Qred_lt.
      zetoid_rewrite -Z2Qc_inj_le.

      rewrite -canon Qred_correct.
      setoid_rewrite Zle_Qle.
      setoid_rewrite Z2Qc_inj_lt.
        apply Qfloor_le.

      eapply (Qclt_le_trans _ ((Qc_of_Z (inject_Z (Qfloor ((1 + q') ^ n)))))); last first.
      setoid_rewrite Qred_le.
      last by apply Qfloor_le.*)
      eapply (Qcle_lt_trans _ (*(Qfloor ((1 + q') ^ n)%Qc)); last first*)((Qceiling (/ q)%Qc))).
      (* eapply Qcle_lt_trans. *)
      { eapply Qle_trans.
        apply Qle_ceiling.
        by rewrite -Zle_Qle. }
      (* pose proof (QNpower (((Qfloor (1 + q')))) (N.of_nat n)).
      rewrite nat_N_Z in H4. *)
      (* rewrite -H4.
      pose proof (QNpower (((Qfloor (1 + q')))) (N.of_nat n)). *)
      eapply (Qlt_compat _ _ _ (pow_N 1%Q Qmult (Qfloor (1 + q')) (N.of_nat n))).
      { 
      pose proof (QcNpower (Qfloor (1 + q')) (N.of_nat n)).
      rewrite Nat2N.id in H3.
      rewrite H3.
        clear.
        rewrite /pow_N /N.of_nat.
        destruct n; first done.
        induction n; first done.
        rewrite -Pos.succ_of_nat; last done.
        rewrite pow_pos_succ; last apply Qmult_assoc.
        rewrite pow_pos_succ; last apply Qcmult_assoc.
        setoid_rewrite Qred_correct.
        f_equiv.
        by rewrite -Pos.of_nat_succ. }
      rewrite Zlt_Qlt in Hn.
      rewrite /=. (*inject_Z.
      simpl.
      rewrite -QNpower nat_N_Z.
      rewrite -{1}(nat_N_Z n) in Hn. rewrite QNpower in Hn.
      Set Printing All.
      reflexivity.*)
      admit.

        (* rewrite Pos.succ_of_nat; last done.
        rewrite Pos.succ_of_nat; last done.
        rewrite pow_pos_succ.
        apply IHn.
        apply Z2Qc_inj_mul.
        rewrite Z2Qc 
       rewrite /Q2Qc.
        setoid_rewrite Q2Qc_eq_iff.
       rewrite /Q2Qc.
        rewrite canon.
        rewrite Qred_correct.
        simpl.
        ewrite -assoc.
        rewrite -Nat2Pos.inj_succ; last done.
        induction n; first done.
        rewrite pow_pos_
        simpl.
        rewrite /Qcmult /=.
        setoid_rewrite <- inject_Z_Qred.
        rewrite /Qcmult /Qc_of_Z /=.
        rewrite -canon.
        simpl.
        rewrite Z_to_Qc.
        rewrite inject_Z_Qred.
        rewrite 
        rewrite /Qcmult.
        simpldone.
        
        apply Q2Qc_eq_iff.
        cbn beta iota.
        simpl.
        
        
        induction n; first done.
        rewrite /Qcmult.
        simpl.

        setoid_rewrite <- IHn.
        rewrite -rpow_pow_N.
        reflexivity.
        done.
        clear.
        induction n.
        done.
        simpl.
        
        cbv.
        ring_simplify.
        destruct (1%Q).
        rewrite Qnum.rewrite Qnum.
        eapply Z2Qc_inj_iff.0ww
        rewrite /Qnum.
        rewrite /=.
        simpl.
        
        destruct n; simpl.
        done.
        field_simplify.
        f_equal.
        field_simplify.
        field.
        done.
        rewrite 
        
        simpl.
        simpl.
        f_equiv.
        f_equal.
        rewrite Z.mul_comm.
        simpl.
        done.
        congruence.
        
        eapply Q2Qc_eq_iff.
        
        simpl.
        pose proof (Qc_is_canon 1%Qc 1%Q).
        rewrite Qc_is_canon.
        f_equal. f_equal. destruct n; first done. destruct n; first done. simpl. destruct n; first done. simpl. rewrite /Qcmult /=. induction n; done. f_equal. last done.
        simpl.
        f_equal.
        rewrite -canon.
        setoid_rewrite <- inject_Z_Qred.
        rewrite Qred.
        setoid_rewrite Qred_correct.
        done.
        pose proof (pow_ext Q_Setoid (mk_reqe Qplus_comp Qmult_comp Qopp_comp ) (1%Q) 1).
        eapply H5.
        Zqe). *)
(*
        pose proof (pow_N_ext requiv). 1%Q Q_Setoid).
      f_equiv.
      rewrite -QNpower.
      rewrite -QcNpower.
      simpl.
      eapply Qpower_comp.
      eapply Qpow_compat.
      eapply 
      rewrite nat_N_Z in H4.
      assert (1%Q == 1%Qc) by done.
      setoid_rewrite H5 in H4 at 1.
      pose proof (pow_N_ext Q_Setoid (mk_reqe )).
      (ring_eq_ext)).
      rewrite H5 in H4 at 1.
      rewrite -H4.
      rewrite -(Qred_correct 1) in H4.

      Set Printing All.
      pose proof (Z2Qc_inj_lt (Qceiling (/ q)%Qc) (Qcpower (Qfloor (1 + q')%Qp) n)).
      setoid_rewrite <- inject_Z_Qred.

      simpl in Hn.
      apply Hn.
      done.
      setoid_rewrite Qred_correct in Hn.
      setoid_rewrite Z2Qc_inj; try done.
      
      f_eqiv.
      simpl.
      rewrite -(Qfloor_Z (1 + q')).
      (* setoid_rewrite <- Z2Qc_inj_lt. *)
      rewrite /Qclt.
      simpl.
      rewrite Zlt_Qlt.
      change (inject_Z (Qceiling (/ q)%Qc : Z)) with (inject_Z (Qceiling (/ q)%Qc)).
      rewrite /Qc_of_Z.
      
      rewrite -Zlt_Qlt.
      rewrite /Qc_of_Z.
      simpl.
      rewrite -canon.
      rewrite Qred_correct.
      simpl.
      pose proof (Z2Qc_inj_lt (Qceiling (/ q)%Qc) ((Qfloor (1 + q')) ^ n)).
      _Qlt.
      simpl in *.
      rewrite Qred
      pose proof (ZQc_inj (
      rewrite ZQc_inj_lt.
      rewrite 
      
      done
      rewrite Zlt_Qlt.
      done.

      
        rewrite inject_Z_injective.
         eapply Qle_trans.
         eapply Qle_floor_ceiling.
         eapply Qle_trans; last first.
        apply Qfloor_le.
        rewrite -Qle_floor_ceiling.
        _ceiling.
         rewrite Qceiling_lt.
        rewrite inject_Z_injective.
        rewrite -inject_Z_Qred.
        rewrite Qred_correct.
        rewrite Qceiling_Z.
      apply Qle_refl.
      apply 
apply Qle_ceiling.
      setoid_rewrite <- Z2Qc_inj_lt.


      rewrite Zpower_Qpower (Qfloor .
      setoid_rewrite <- Z2Qc_inj_lt.
      rewrite Hn.
      field_simplify.
      simpl.
      omega.
      lia.
      field_simplify.
      
      
      (* simpl.
      rewrite Qred_correct. *)
      rewrite /Qclt.
      simpl.
      rewrite /Qcpower.
      destruct n; simpl in Hn. 
      destruct n. simpl in *. simpl. apply Qred_lt. setoid_rewrite Qred_correct in Hn.
      Qedeauto with qarith.
      destruct n.
      simpl.
      rewrite Qred_correct.
      eapply (Qlt_le_trans _ (*((inject_Z (Qfloor ((1 + q') ^ n)%Qc)))*)); last by apply Qfloor_le.
      eapply Qle_lt_trans.
      
      apply Qle_ceiling.
      (* rewrite -Zlt_Qlt. *)
      setoid_rewrite <- Z2Qc_inj_lt.
      simpl.
      rewrite Qred_correct.
      rewrite /Qcpower.
      simpl.
      rewrite Qred_correct.
      simpl.
      rewrite Zpower_Qpower.

      simpl.
      rewrite Qred_correct.
      simpl.
      rewrite Qred_correct.
      rewrite 
      rewrite Zpower_Qpower.
      rewrite /Qcpower.
      simpl.
      rewrite {1}/Qcpower. /=.
      rewrite -Zpower_Qpower.
      rewrite -Zlt_Qlt.
      apply Z2Qc_inj_lt.
      simpl.
      done.
      rewrite -canon.
      rewrite Qred_lt.
      apply inject_Z_
      rewrite inject_Z_injective.
      _ (*((inject_Z (Qfloor ((1 + q') ^ n)%Qc)))*)); last by apply Qfloor_le.
 
      rewrite -canon.
      apply 
      apply Qred_le.
apply Qfloor_le.

      apply Qred_le.
      rewrite -inject_Z_Qred.
      simpl.
      apply Qfloor_le.
      etransitivity; last first.
      apply Qfloor_le.
      inject_Z_Qred.
      simpl in Hn.
      simpl in H3.
      pose proof (Qle_floor).
      ((1 + q') ^ n)%Qc).
      etransitivity; last first.
      apply Qred_lt.
      apply Qlt_floor.
      transitivity (Qfloor (1 + q')).
      apply Qred_lt.
      f_equiv.
      apply Qlt_floor.
      { 
      transitivity (Qceiling (/q)%Qc).
      apply Qlt_ceiling.
      rewrite /Qclt.
      simpl.
      rewrite (canon (/ q)).
      simpl.
apply (Qlt_shift_inv_l _ _ (Qp_prf _)).
      apply Qlt_floor.
      
      transitivity (Qceiling /q).
O      transitivity (Qceiling /q).
    

    iD
    setoid_rewrite <- (Qcmult_lt_compat_r _ _ q).
    setoid_rewrite <- Qcmult_lt_compat_r.
    (Qcmult_lt_compat_r _ _ q).
    rewrite Qcmult_inv_r; last by pose proof (Qcanon.Qclt_not_eq _ _ (Qp_prf q)).
    
    assert (ceil(1 + q') ^ n).
    iExists (ceil 
    assert (q * (Qcinv q) = 1) as Hqinv.
    { apply Qcmult_inv_r. by pose proof (Qcanon.Qclt_not_eq _ _ (Qp_prf q)). }
    rewrite -{1}Hqinv.
    exists %nat.
    apply Qp_lt_sum in Hq.
    destruct Hq as [q'' Hq%Qp_eq]. setoid_rewrite Hq at 1.
    simpl in Hq.
    simpl.
    assert (q * (Qcinv q) = 1) as Hqinv.
    { apply Qcmult_inv_r. by pose proof (Qcanon.Qclt_not_eq _ _ (Qp_prf q)). }
    rewrite -{1}Hqinv.
    exists %nat.
    simpl.
    apply Qp_lt_sum in Hq.
    destruct Hq as [q'' Hq%Qp_eq]. setoid_rewrite Hq at 1.
    simpl in Hq.
    pose proof (Qpower_decomp).
    assert (
    pose proof (pow_N_ext).
  assert (q''' < 1%Qp)%Qc as Hq'''.
  { apply Qred_lt, (Qlt_shift_inv_r _ _ (Qp_prf _)). by rewrite Qmult_1_l. }

    admit.*) }*)
    (* set y := (Z.log2_up (Qceiling (/ q)%Qc)).

    
    log2_spec
  clear Hq.*)
  iSpecialize ("Hκ" $! n).
  iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; first done; rename H3 into Hq'.
  setoid_rewrite frac_valid' in Hq'.
  by apply Qcanon.Qcle_not_lt in Hcontra.
Admitted.

Lemma lft_incl_stronger_idemp κ : lft_incl_stronger κ (κ ⊓ κ).
Proof.
  (*iIntros ([κ'' Hκ]). simplify_eq/=.*)
  rewrite /lft_incl_stronger /=.
  (* case_bool_decide as Hq. *)
  iAlways.
  destruct (decide (κ = static)) as [->|Hκ]; first by (iLeft; iPureIntro; rewrite right_id).
  iRight.
  iRight.
  iExists static, 2%positive.
  simpl.
  iSplitL.
  - rewrite lft_intersect_comm.
    rewrite {1}/lft_incl_stronger'.
    iPoseProof (@greatest_fixpoint_coind _ _ _ _ (λ p : prodO lftC lftC, sbi_internal_eq (A := lftC) (p.1) (p.2))) as "H".
    { solve_proper. }
    iApply "H"; last by rewrite left_id.
    iAlways.
    iIntros.
    rewrite /lft_incl_stronger'_pre' /go_lft_incl_stronger' /curry /uncurry /=.
    destruct y as [κ1 κ1'].
    simpl in *.
    iSplitL. rewrite /lft_incl_equiv. iIntros (q). iSplit; iIntros; by simplify_eq.
    iSplitL; last iSplit; iIntros; by simplify_eq.
  - iIntros (κ'0 n') "Hstrong".
    iIntros (q).
    rewrite -lft_tok_sep.
    iIntros "[Hκ1 Hκ2]".
    iCombine "Hκ1 Hκ2" as "Hκ".
    rewrite -!lft_tok_fractional.
    simpl.
    assert ((q + q)%Qp = (2%positive * q)%Qp) as ->.
    { apply Qp_eq.
      simpl.
      rewrite Z2Qc_inj_2.
      field. }
    by iDestruct (lft_tok_valid with "Hκ") as "[%|%]".
Qed.

(*Lemma lft_incl_stronger_idemp κ : lft_incl_stronger κ (κ ⊓ κ).
Proof.
  iAlways.
  iSplitL; last by (rewrite -lft_dead_or; iIntros "[$|$]").
  (* destruct (decide (κ = static)) as [->|Hκ].
  { iLeft.
    iApply (fupd_mono _ _ (|={↑lftN ∖ ↑lftN.@static,↑lftN}=> True)%I).
    { iIntros "H".
      iExists (1/2)%Qp.
      rewrite right_id.
      iSplitR; first by iApply lft_tok_static.
      iIntros "_".
      by iMod "H" as "_". }
    by iApply fupd_intro_mask; first solve_ndisj. }
  iRight.*)
  iExists (κ ⊓ κ)(*κ*), 2%positive.
  iSplit; first by (iPureIntro; apply lft_incl_syntactic_refl).
  rewrite /lft_incl_stronger_once.
  setoid_rewrite <- lft_tok_sep.
  iSplit.
  { destruct (decide (κ = static)) as [->|Hκ]; first by iLeft; rewrite right_id.
    iRight.
    (*rewrite -Qp_one_pos.
    setoid_rewrite Qp_mult_1_r.*)
    (*destruct (decide (κ' = static)) as [->|Hκ']; first by iLeft.
    iRight.*)
    (* iDestruct (lft_tok_valid with "Hκ") as "[->|$]"; first done. *)
    iIntros "!>" (q') "Hκ'".
    rewrite -lft_tok_fractional.
    assert (q' + q' = q' * 2%positive)%Qp as ->.
    { apply Qp_eq.
      rewrite /= Z2Qc_inj_2.
      field. }
    iIntros "H".
    iCombine "Hκ' H" as "Hκ'".
    by iDestruct (lft_tok_valid with "Hκ'") as "[%|$]".
    (*iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; first done. ; rename H3 into Hq'.*) }
  iIntros (q) "[$ $]"; auto.
  (* iSplitL; auto. *)
  (* iSplitL; iIntros (q) "Hκ !>".
  { rewrite -Qp_one_pos Qp_mult_1_r.
    assert ((q * 2%positive)%Qp = (q + q)%Qp) as ->.
    { apply Qp_eq. rewrite /= Z2Qc_inj_2. field. }
    iDestruct "Hκ" as "[$ $]". }
  { rewrite -Qp_one_pos Qp_mult_1_r.
    assert ((q * 2%positive)%Qp = (q + q)%Qp) as ->.
    { apply Qp_eq. rewrite /= Z2Qc_inj_2. field. }
    iDestruct "Hκ" as "[$ $]". } *)

  (* iExists 2%positive. *)

  (* iSplitR; first done.
  rewrite -lft_tok_sep.*)
  (*iDestruct "Hκ" as "[$ $]".
  (*by iIntros "!> [$ $]".*)
  by iIntros "[$ $]".*)
  (* (* rewrite -{1}(Qp_div_2 q) lft_tok_fractional. *)
  (* iExists (1/2)%Qp. *)
  iIntros "!> [$ $]".
  iSplitL; last by (iAlways; iApply lft_incl_dead; last iApply lft_incl_trans). 
  iSplitL.

  Abort.*)
Qed.*)

(* Lemma lft_incl_inj_l : ∀ κ κ'1 κ'2 : lft,
  lft_incl_stronger (κ ⊓ κ'1) (κ ⊓ κ'2) -∗ lft_incl_stronger (κ ⊓ κ'1) κ'2.
Proof.
  iIntros (κ κ'1 κ'2) "#Hincl".
  iSplitR; last first.
  { iIntros "!> Hκ'2".
    iDestruct "Hincl" as "[_ Hincl]".
    rewrite -lft_dead_or.
    iApply "Hincl".
    by iRight.
    (* iMod ("Hκ'2" with "[Hincl]").
    iAssert (†κ). *) }
  iAlways.
  iDestruct "Hincl" as "[Hincl _]".
  (* setoid_rewrite <- lft_tok_sep. *)
  iIntros (q) "Hκ".
  destruct (decide (κ'2 = static)) as [->|Hκ'2].
  { iIntros "{$Hκ} !>".
    iExists 1%positive.
    rewrite Qp_div_1.
    iSplit; first by iLeft.
    iSplitR; first by iApply lft_tok_static.
    auto. }
  iMod ("Hincl" with "Hκ") as (n) "([%|#?] & Hκ & Hclose)";
    first rename H3 into Hκ.
  { by rewrite lft_intersect_comm in Hκ; apply lft_intersect_static_L in Hκ. }
  destruct (decide (κ = static)) as [->|Hκ].
  { iExists n%positive.

    iExists 1%positive. 
    done.
    rewrite right_id.
    iMod ("Hincl" with "Hκ") as (n) "(_ & Hκ & Hclose)".

*)

Lemma can_non_static_work: ∀ κ κ', κ ⊑₀ κ' → κ' ≠ static → ∃ κ'' (n : positive),
  (Pos.iter_op lft_intersect n κ(* ⊓ κ''*)) = (κ' ⊓ Pos.iter_op lft_intersect n κ'').
Proof.
  intros κ κ' Hκ_κ' Hκ'.
  destruct Hκ_κ' as [κ'' <-].
  exists κ''(* ⊓ κ'*), 1%positive.
  simpl.
  by rewrite lft_intersect_comm.
Qed.

Lemma can_static_work: ∀ κ, ∃ κ'' (n : positive),
  (Pos.iter_op lft_intersect n κ) = (static ⊓ Pos.iter_op lft_intersect n κ'').
Proof.
  intros κ.
  exists κ(* ⊓ κ'*), 1%positive.
  simpl.
  by rewrite left_id.
Qed.

Lemma can_idemp_work: ∀ κ, ∃ κ'' (n : positive),
  (Pos.iter_op lft_intersect n κ = ((κ ⊓ κ) ⊓ Pos.iter_op lft_intersect n κ'')).
Proof.
  intros κ.
  exists static, 2%positive.
  simpl.
  by rewrite !right_id.
Qed.

(*Lemma can_trans_work: ∀ κ κ' κ'',
  (∃ κ0 (n : positive),
     (Pos.iter_op lft_intersect n κ(* ⊓ κ''*)) = (κ' ⊓ Pos.iter_op lft_intersect n κ0)) →
  (∃ κ'0 (n' : positive),
     (Pos.iter_op lft_intersect n' κ'(* ⊓ κ''*)) = (κ'' ⊓ Pos.iter_op lft_intersect n' κ'0)) →
  ∃ κ0 (n : positive),
  (Pos.iter_op lft_intersect n κ) = (κ'' ⊓ Pos.iter_op lft_intersect n κ0).
Proof.
  intros κ κ' κ'' [κ0 [n Hκ_κ']] [κ'0 [n' Hκ'_κ'']].
  assert (∀ n κ κ', Pos.iter_op lft_intersect n (κ ⊓ κ') = (Pos.iter_op lft_intersect n κ) ⊓ (Pos.iter_op lft_intersect n κ')) as Hassoc.
  { clear.
    intros n κ κ'.
    do 3 (rewrite Pos_iter_op_iter; last by apply lft_intersect_assoc).
    by rewrite -Nat_iter_inj. }
  destruct (decide (n ≤ n')%positive) as [Hn_n'|Hn_n'];
    [apply Pos.le_lteq in Hn_n' as [Hn_n' |  <-]|].
  { admit. }
  { revert n κ κ0 κ' κ'0 κ'' Hκ_κ' Hκ'_κ''.
    refine (Pos.peano_ind _ _ _); simpl.
    - intros κ κ0 κ' κ'0 κ'' Hκ_κ' Hκ'_κ''.
      exists (κ'0 ⊓ κ0), 1%positive.
      by rewrite assoc -Hκ'_κ''.
    - intros n IH κ κ0 κ' κ'0 κ''.
      repeat (rewrite Pos.iter_op_succ /=; last by apply lft_intersect_assoc).
      intros Hκ_κ' Hκ'_κ''.
      pose proof (IH (Pos.iter_op lft_intersect (Pos.succ n) κ)).
      exists κ'0, ((Pos.succ n) + (Pos.succ n))%positive.
      rewrite Pos_iter_op_add; last by apply lft_intersect_assoc.
      rewrite Pos_iter_op_add; last by apply lft_intersect_assoc.
      repeat (rewrite Pos.iter_op_succ /=; last by apply lft_intersect_assoc).
      rewrite Hκ_κ'.
      rewrite -assoc.
      rewrite -assoc.
      rewrite -assoc.
      rewrite (assoc _ κ'0 _ _).
      rewrite (assoc _ κ'').
      rewrite -Hκ'_κ''.
      rewrite -assoc.
      f_equal.
      rewrite (comm _ κ0).
      rewrite (assoc _ κ'').
      rewrite -assoc.
      
      rewrite -Hκ'_κ''.
      

      destruct (Pos.succ_pred_or n) as [->| Hneq].
      { exists ((*κ0 ⊓ *)κ'0), 3%positive.
        repeat (rewrite Pos.iter_op_succ /=; last by apply lft_intersect_assoc).
        (* rewrite Hassoc.
        rewrite (comm lft_intersect (Pos.iter_op lft_intersect _ κ0)). *)
        simpl in *.
        rewrite assoc.
        simpl in *.
        rewrite (assoc _ κ'0).
        rewrite (assoc _ κ'').
        rewrite -Hκ'_κ''.
        rewrite Hκ_κ'.
        rewrite (assoc _ κ'' κ'0 κ'0).
        rewrite -assoc.
        rewrite -Hκ'_κ''.
        rewrite -assoc.
        rewrite 
        rewrite (comm _ κ'0).
        rewrite (assoc _ κ0).
        rewrite (assoc _ κ0).
        rewrite (assoc _ κ'').
        rewrite (assoc _ κ'').
        rewrite -Hκ'_κ''.
        rewrite a(assoc 
        rewrite (assoc _ _ κ0 κ'0).
        rewrite -assoc.
        rewrite -Hκ'_κ''.
      exists (κ'0), (n * Pos.succ (Pos.succ n))%positive.
      rewrite Pos_iter_op_mul; last by apply lft_intersect_assoc.
      repeat (rewrite Pos.iter_op_succ /=; last by apply lft_intersect_assoc).
      rewrite Hassoc.
      rewrite Hκ_κ'.
      rewrite Hassoc.
      rewrite Pos_iter_op_mul; last by apply lft_intersect_assoc.
      repeat (rewrite Pos.iter_op_succ /=; last by apply lft_intersect_assoc).
      rewrite Hassoc.
      rewrite Hassoc.
      rewrite Hassoc.
      do 3 rewrite assoc.
      destruct (Pos.succ_pred_or n) as [->| Hneq].
      { simpl in *.
        rewrite assoc.
        rewrite (comm _ κ).
        rewrite Hκ'_κ''.
        rewrite -assoc.
        
      
      rewrite -Hκ'_κ''.


      rewrite Hκ'_κ''.
      rewrite -Hκ'_κ''.
      rewrite comm.
      rewrite (comm _ κ'0) (assoc _ κ'').
      rewrite -Hκ'_κ''.
      
      done.
      congruence.
      
    exists (Pos.iter_op lft_intersect n κ0 ⊓ κ'0), (n * n)%positive.
    (*rewrite (Pos_iter_op_mul _ _ _ _ (_ ⊓ κ'0)); last by apply lft_intersect_assoc.*)
    (*rewrite Pos_iter_op_mul; last by apply lft_intersect_assoc.*)
    do 2 (rewrite Pos_iter_op_mul; last by apply lft_intersect_assoc).
    rewrite Hassoc.
    rewrite Hassoc.
    rewrite (comm _ _ (_ n κ'0)) (assoc _ κ'').
    rewrite -Hκ'_κ''.
    rewrite -Hassoc.
    rewrite -Hκ_κ'.
    rewrite (comm _ (_ n κ0)) (assoc _ κ'').
    rewrite -Hκ'_κ''.
    rewrite Pos_iter_op_mul; last by apply lft_intersect_assoc.
    rewrite Hassoc.
    (*
      (q).κ'' becomes (q/n).(Pos.iter_op lft_intersect n κ'')
      (q).κ'' becomes (q/n).(Pos.iter_op lft_intersect n κ'')
     *)
    rewrite -Hκ'_κ''.
    rewrite Pos_iter_op_mul; last by apply lft_intersect_assoc.
    rewrite Hκ_κ'.
    rewrite Hassoc.
    rewrite Hκ'_κ''.
    rewrite -(assoc _ κ'') -(comm _ _ (_ n κ'0)).
    f_equal.
    rewrite -Hassoc.
    rewrite Pos_iter_op_mul; last by apply lft_intersect_assoc.
    rewrite Pos_iter_op_mul
    rewrite Hassoc.
    rewrite (comm _ _ (_ n κ'0)) (assoc _ κ'').
    rewrite -Hκ'_κ''.
    rewrite -Hassoc.
    rewrite -Hκ_κ'.
    rewrite -Pos_iter_op_mul; last by apply lft_intersect_assoc.

  exists ((*Pos.iter_op lft_intersect n *)(Pos.iter_op lft_intersect n κ0) ⊓ Pos.iter_op lft_intersect n' κ'0), (n'(* * n*))%positive.
  rewrite Hassoc.
  rewrite (comm _ _ (_ n' κ'0)) (assoc _ κ'').
  rewrite -Hκ'_κ''.
  rewrite -Hassoc.
  rewrite -Hκ_κ'.
  rewrite -Pos_iter_op_mul; last by apply lft_intersect_assoc.
  rewrite Hκ_κ'.
  rewrite !Hassoc.
  rewrite Hκ'_κ''.
  rewrite -assoc.
  f_equal.
  rewrite -Pos_iter_op_mul; last by apply lft_intersect_assoc.
  rewrite (lft_intersect_comm).
  f_equal.
  eapply (inj (Inj := lft_intersect_inj_2 _) _ _ _).
  eapply inj.
  rewrite Pos.mul_comm.
  rewrite Pos_iter_op_mul; last by apply lft_intersect_assoc.
  rewrite !Hassoc.
  simpl.
Abort.
 *)
(*
Lemma try_antisymm
      (R : lft → lft → iProp Σ) (S : lft → lft → iProp Σ)
      (R_ord : (∀ κ κ', R κ κ' -∗
                       κ' ≡ static ∨
                       (static ⊑ κ' ∧ (∀ q, (q).[κ'] ={↑lftN}=∗ ✓(q + q)%Qp)) ∨
                       ∃ (κ'' : lft) (n : positive),
                       S (Pos.iter_op lft_intersect n κ(* ⊓ κ''*))
                         (κ' ⊓ (*Pos.iter_op lft_intersect n *)κ''))%I)
      (R_persistent: ∀ κ κ', Persistent (R κ κ'))
      (R_inj: ∀ κ κ' κ'', (S (κ ⊓ κ') (κ ⊓ κ'') -∗ (*κ ≡ static ∨ *)S κ' κ'')%I)
      (R_refl: ∀ κ, (S κ κ)%I)
      (R_intersect_compat_l: ∀ κ κ' κ'', (S κ κ'' -∗ S (κ ⊓ κ')%I (κ ⊓ κ''))%I)
      (R_trans: ∀ κ κ' κ'', (S κ κ' -∗ S κ' κ'' -∗ S κ κ'')%I)
      (R_acc : ∀ κ κ', (S κ κ' -∗
               (∀ q, (|={↑lftN}=> (q).[κ]) ∗-∗ (|={↑lftN}=> (q).[κ'])))%I) :
      ∀ κ κ',
      (R κ κ' -∗
      R κ' κ -∗
      (κ ≡ static ∧ κ' ≡ static) ∨
      ∀ q, 
      ((q).[κ] ∧ (q).[κ'] ={↑lftN}=∗ ✓(q + q)%Qp) ∨
      ((|={↑lftN}=> (q).[κ]) ∗-∗
       (|={↑lftN}=> (q).[κ'])))%I.
Proof.
  iIntros (κ κ') "#H1 #H2".
  (*iDestruct (R_ord with "H1") as "[%|H1o]"; first rename H3 into Hκ.
  { apply leibniz_equiv in Hκ as ->. }*)
  destruct (decide (κ = static ∨ κ' = static)) as [[->| ->]|[Hκ Hκ']%Decidable.not_or].
  { iDestruct (R_ord with "H1") as "[%|[[_ H1o]|H1o]]"; first by iLeft.
    { iRight; iIntros (q); iLeft.
      iIntros "[_ Hκ]".
      by iApply "H1o". }
    destruct (decide (κ' = static)) as [->|Hκ']; first by iLeft.
    iDestruct "H1o" as (κ''1 n1) "H1o".
    rewrite lft_intersect_iter_static.
    (*rewrite Pos_iter_op_iter'; last by apply lft_intersect_assoc.
    pose proof (Pos2Nat.is_succ n1) as [n1' ->].
    rewrite (lft_intersect_assoc κ' κ''1) !(lft_intersect_comm _ κ''1) -lft_intersect_assoc.
    iDestruct (R_inj with "H1o") as "H1o'".*)
    iRight; iIntros (q).
    (* iRight; iSplit; iIntros "Hκ"; last by iApply lft_tok_static. *)
    iLeft.
    (*iDestruct (R_acc with "H1o'") as "H".*)
    iDestruct (R_acc with "H1o") as "H".
    iSpecialize ("H" $! (1 + q)%Qp).
    iDestruct "H" as "[H _]".
    rewrite -lft_tok_sep.
    iMod ("H" with "[]") as "[Hκ'' _]"; first by iApply lft_tok_static.
    iDestruct (lft_tok_valid with "Hκ''") as "[%|%]"; [done|rename H3 into Hκ''].
    by apply Qp_not_plus_q_ge_1 in Hκ''. }
  { iDestruct (R_ord with "H2") as "[%|[[_ H2o]|H2o]]"; first apply leibniz_equiv in H3 as ->.
    { by iLeft. }
    { iRight; iIntros (q); iLeft.
      iIntros "[Hκ _]".
      by iApply "H2o". }
    destruct (decide (κ = static)) as [->|Hκ']; first by iLeft.
    iDestruct "H2o" as (κ''2 n2) "H2o".
    rewrite lft_intersect_iter_static.
    (* rewrite Pos_iter_op_iter'; last by apply lft_intersect_assoc.
    pose proof (Pos2Nat.is_succ n2) as [n2' ->].
    rewrite (lft_intersect_assoc κ κ''2) !(lft_intersect_comm _ κ''2) -lft_intersect_assoc.
    iDestruct (R_inj with "H2o") as "H2o'". *)
    iRight; iIntros (q).
    (*iRight; iSplit; iIntros "Hκ"; first by iApply lft_tok_static.*)
    iLeft.
    (* iDestruct (R_acc with "H2o'") as "H". *)
    iDestruct (R_acc with "H2o") as "H".
    iSpecialize ("H" $! (1 + q)%Qp).
    iDestruct "H" as "[H _]".
    rewrite -lft_tok_sep.
    iMod ("H" with "[]") as "[Hκ'' _]"; first by iApply lft_tok_static.
    iDestruct (lft_tok_valid with "Hκ''") as "[%|%]"; [done|rename H3 into Hκ''].
    by apply Qp_not_plus_q_ge_1 in Hκ''. }
  iDestruct (R_ord with "H1") as "[%|[[_ H1o]|H1o]]"; first done.
  (*iDestruct (R_ord with "H1") as "[%|[[_ H1o]|H1o]]"; first apply leibniz_equiv in H3 as ->.*)
  (*{ iDestruct (R_ord with "H2") as "[%|[[_ H2o]|H2o]]"; first apply leibniz_equiv in H3 as ->.
    { by iLeft. }
    { iRight; iIntros (q); iLeft.
      iIntros "[Hκ _]".
      by iApply "H2o". }
    destruct (decide (κ = static)) as [->|Hκ]; first by iLeft.
    iDestruct "H2o" as (κ''2 n2) "H2o".
    rewrite lft_intersect_iter_static Pos_iter_op_iter'; last by apply lft_intersect_assoc.
    pose proof (Pos2Nat.is_succ n2) as [n2' ->].
    rewrite (lft_intersect_assoc κ κ''2) !(lft_intersect_comm _ κ''2) -lft_intersect_assoc.
    iDestruct (R_inj with "H2o") as "H2o'".
    iRight; iIntros (q); iRight.
    iSplit; iIntros "Hκ"; first by iApply lft_tok_static.
    iDestruct (R_acc with "H2o'") as "H".
    iSpecialize ("H" $! (1 + q)%Qp).
    iDestruct "H" as "[H _]".
    rewrite -lft_tok_sep.
    iMod ("H" with "[]") as "[Hκ'' _]"; first by iApply lft_tok_static.
    iDestruct (lft_tok_valid with "Hκ''") as "[%|%]"; [done|rename H3 into Hκ''].
    by apply Qp_not_plus_q_ge_1 in Hκ''.
    (* simpl.
    destruct (Pos.succ_pred_or n2) as [->| Hn2eq].
    { do 2 rewrite (comm _ _ κ''2).
      iDestruct (R_inj with "H2o") as "H2o'".
      iDestruct (R_acc with "H2o'") as "H".
      iRight; iIntros (q); iRight.
      iSplit; iIntros; by iApply "H". }
    { rewrite -Hn2eq.
      rewrite (Pos.iter_op_succ  _ _ _ _ κ''2); last by apply lft_intersect_assoc.
      rewrite (lft_intersect_assoc κ κ''2) !(lft_intersect_comm _ κ''2) -lft_intersect_assoc.
      iDestruct (R_inj with "H2o") as "H2o'".
      iDestruct (R_acc with "H2o'") as "H".
      iRight; iIntros (q); iRight.
      iAssert (□ |={↑lftN}=> κ''2 ≡ static)%I as "#Hstatic".
      { iAlways.
        iSpecialize ("H" $! ((1 + q) / (Pos.pred n2))%Qp).
        iDestruct "H" as "[H _]".
        rewrite -lft_tok_sep.
        rewrite -lft_tok_mul_intersect_iter Qp_mult_comm Qp_mult_div_r.
        iMod ("H" with "[]") as "[_ Hκ'']"; first by iApply lft_tok_static.
        iDestruct (lft_tok_valid with "Hκ''") as "[$|%]"; [done|rename H3 into Hκ''].
        by apply Qp_not_plus_q_ge_1 in Hκ''. }
      iSplit; iIntros "Hκ".
      - by iApply lft_tok_static.
      - iMod "Hstatic" as "%"; apply leibniz_equiv in H3 as ->.
        rewrite lft_intersect_iter_static.
        setoid_rewrite <- lft_tok_sep.
        iSpecialize ("H" $! q).
        iDestruct "H" as "[H _]".
        by iMod ("H" with "[]") as "[$ _]"; first by iApply lft_tok_static. *) }*)
  { iRight; iIntros (q); iLeft.
    iIntros "[_ Hκ']".
    by iApply "H1o". }
  iClear "H1".
  iDestruct "H1o" as (κ''1 n1) "H1o".
  (*iDestruct (Hacc with "H1o") as "H1a".*)
  (*iDestruct (Hacc with "H2") as (n2 κ''2) "H2a".*)
  (*iDestruct (R_ord with "H2") as (κ''2 n2) "H2o".
  iClear "H1 H2".*)
  iDestruct (R_ord with "H2") as "[%|[[_ H2o]|H2o]]"; first done.
  (*iDestruct (R_ord with "H2") as "[%|[[_ H2o]|H2o]]"; first apply leibniz_equiv in H3 as ->.
  { destruct (decide (κ' = static)) as [->|Hκ']; first by iLeft.
    rewrite lft_intersect_iter_static Pos_iter_op_iter'; last by apply lft_intersect_assoc.
    pose proof (Pos2Nat.is_succ n1) as [n1' ->].
    rewrite (lft_intersect_assoc κ' κ''1) !(lft_intersect_comm _ κ''1) -lft_intersect_assoc.
    iDestruct (R_inj with "H1o") as "H1o'".
    iRight; iIntros (q); iRight.
    iSplit; iIntros "Hκ'"; last by iApply lft_tok_static.
    iDestruct (R_acc with "H1o'") as "H".
    iSpecialize ("H" $! (1 + q)%Qp).
    iDestruct "H" as "[H _]".
    rewrite -lft_tok_sep.
    iMod ("H" with "[]") as "[Hκ'' _]"; first by iApply lft_tok_static.
    iDestruct (lft_tok_valid with "Hκ''") as "[%|%]"; [done|rename H3 into Hκ''].
    by apply Qp_not_plus_q_ge_1 in Hκ''. }*)
  { iRight; iIntros (q); iLeft.
    iIntros "[Hκ _]".
    by iApply "H2o". }
  iClear "H2".
  { iRight; iIntros (q); iLeft.
    iDestruct "H2o" as (κ''2 n2) "H2o".
    assert (∀ n κ κ', Pos.iter_op lft_intersect n (κ ⊓ κ') = (Pos.iter_op lft_intersect n κ) ⊓ (Pos.iter_op lft_intersect n κ')) as Hassoc.
    { clear.
      intros n κ κ'.
      do 3 (rewrite Pos_iter_op_iter; last by apply lft_intersect_assoc).
      by rewrite -Nat_iter_inj. }
    destruct (decide (n1 ≤ n2)%positive) as [[Hn|<-]%Pos.le_lteq|Hn].
    { admit. }
    { (* κ + κ' = (κ''1 + κ''2) / (n - 1) if n > 0
         κ = (κ' + κ''1) / n
         κ' = (κ + κ''2) / n
         κ = ((κ + κ''2) / n + κ''1) / n
           = (κ / n + κ''2 / n + κ''1) / n
           = κ / n^2 + κ''2 / n^2 + κ''1 / n
           = (κ + κ''2 + n * κ''1) / n^2.
         n^2 κ = (κ + κ''2 + n * κ''1)
         (n^2 - 1) κ = κ''2 + n * κ''1
         (n + 1)(n - 1)κ = (κ''2 + n * κ''1)
         (n + 1)(n - 1)κ - (n - 1)κ''1 = (κ''2 + κ''1)
         n(n - 1)κ + (n - 1)κ - (n - 1)κ''1 = (κ''2 + κ''1)
         (n - 1)(κ' + κ''1) + (n - 1)κ - (n - 1)κ''1 = (κ''2 + κ''1)
         (n - 1)(κ') + (n - 1)κ = (κ''2 + κ''1)

         Provided we can prove (κ''1 + κ''2) * 2n is valid, we are good.
       *)
      assert (∀ (n1 : positive) (κ κ' κ''1 κ''2 : Qc),
                 n1 * κ = κ' + κ''1 →
                 n1 * κ' = κ + κ''2 →
                 n1 = 1%positive ∨ κ + κ' = 0
             ).
      { clear.
        intros n1 κ κ' κ''1 κ''2 H1 H2.
        destruct (Pos.succ_pred_or n1) as [->| Hneq]; first by left.
        right.
        assert (∀ κ, κ * Pos.pred n1 + κ = n1 * κ) as Hsplit.
        { intros. rewrite -{2}Hneq /= Pos2Z.inj_succ Z2Qc_inj_add Z2Qc_inj_1; field. }
        enough (κ + κ' = (κ''1 + κ''2) / (Pos.pred n1)) as Hx; last first.
        { apply (Qcplus_inj_l (κ' / (Pos.pred n1))).
          field_simplify; try done.
          rewrite -H1 -Hsplit -(Qcplus_assoc _ κ) -H2 -Hsplit.
          by field. }
        destruct (decide (κ + κ' = 0)) as [Heq|Hκ'']; first auto.
        (* { rewrite Heq in Hx.
          rewrite Hx.
          by field. } *)
        assert (Pos.pred n1 = (κ''1 + κ''2) / (κ + κ') :> Qc).
        { field_simplify_eq; last done.
          field_simplify_eq in Hx; first done.
          rewrite -Hx.
          field. }
        assert (κ = (κ' + κ''1) / n1).
        { field_simplify [H1]; try done.
          rewrite Qmult_comp.
          apply           apply Qcmult P
          apply Qcmult_
          rewrite Qcdiv_mult_l.
          rewrite !(Fdiv_def Qcft).
          field_simplify [H1].
          field.
          
        
          field_simplify in Hx; try done.
          apply (Qcplus_inj_l κ').
          rewrite -H1 in Hx.
          rewrite -Hsplit in Hx.
          rewrite -(Qcplus_assoc _ κ) in Hx.
          rewrite -H2 in Hx.
          rewrite -Hsplit in Hx.
          rewrite H1 in H.
          rewrite Qcplus_assoc.
          
        }
        field_simplify=>//.
        rewrite -Qcplus_assoc Hsplit.
        rewrite H2.
        enough (κ + κ' + κ' / (Pos.pred n1) = 0 + κ' / (Pos.pred n1)).


        rewrite H1.
          rewrite Qcplus_0_l.
          apply Qcplus_
          apply Qc_eq_iff.
          rewrite -Qred_correct.
          rewrite -canon.
          simpl.
          replace κ' with (n + 1 - 1) / κ'). field_simplify [H].
          apply Q2Qc_eq_iff.
          simpl.
          rewrite Qred_correct.
          rewrite Qred_correct.
          rewrite Qred_correct.
          field_simplify [.
          rewrite canon.
          simpl.

        destruct n1.
        
      }
      simpl.
      (*
        n1 * κ ≡ κ' + κ''1
        n1 * κ' ≡ κ + κ''2
        n1 * n1 * κ ≡ n1 * (κ' + κ''1)
                    ≡ n1 * κ' + n1 * κ''1
                    ≡ κ + κ''2 + n1 * κ''1
        κ ≡ (1/(n1*n1))κ + κ''2/(n1*n1) + κ''1/n1
        (n1*n1-1)/(n1*n1)κ ≡ κ''2/(n1*n1) + κ''1/n1
        κ ≡ κ''2/(n1*n1-1) + κ''1 * n1 / (n1*n1-1)
        κ' ≡ κ''1/(n1*n1-1) + κ''2 * n1 / (n1*n1-1)

        κ + κ' ≡ κ''2 * (n1+1)/(n1*n1-1) + κ''1 * (n1+1)(n1*n1-1)
               ≡ κ''2 * (n1+1)/((n1+1)(n1-1)) + κ''1 * (n1+1)/((n1+1)(n1-1))
               ≡ κ''2 * 1/((n1-1)) + κ''1 * (1)/((n1-1))
               ≡ (κ''2 + κ''1)/(n1 - 1)


        κ + n1/(n1 - 1) * κ' ≡ (κ''2 + κ' + κ''1)/(n1-1)
                             ≡ (κ''2 + n1 * κ)/(n1-1)
                             ≡ (n1 * κ' + (n1-1 * κ))/(n1 - 1)
        κ + κ' ≡ static
        κ + n1/(n1 - 1) * κ'
        a ∧ b = c ∧ d = p →
        ∃ ac ad bc bd,
          (ac + ad) = a ∧ (bc + bd) = b ∧ (ac + bc) = c ∧ (ad + bd) = d
       *)
      iDestruct (R_acc with "H1o") as "H".
      iSpecialize ("H" $! q%Qp).
      simpl.
    }
  }

  iRight; iIntros (q); iRight.
  iInduction n1 as [|n1] "IH1" using Pos.peano_ind forall (κ''1)(*forall (κ') "H1 H2"*).
  - (*do 2 rewrite (comm _ _ κ''1).
    (* iDestruct (R_inj with "H1o") as "[% |H1o']"; first rename H3 into Hκ.
    { apply leibniz_equiv in Hκ as ->.
      rewrite !left_id.
      by iApply (R_acc with "H1o"). } *)
    iDestruct (R_inj with "H1o") as "H1o'".
    by iApply (R_acc with "H1o'"). *)
    iDestruct "H2o" as (κ''2 n2) "H2o".
    (* gmultiset_wf *)
    (* well_founded *)
    (* pose proof (Fix_F). *)
    iInduction n2 as [|n2] "IH2" using Pos.peano_ind forall (κ''2).
    + simpl.
      iDestruct "H1o" as "?".
  - rewrite (Pos.iter_op_succ _ _ _ _ κ''1) /=; last by apply lft_intersect_assoc.
    (* rewrite Pos.iter_op_succ /=; last by apply lft_intersect_assoc. *)
    rewrite (lft_intersect_assoc κ' κ''1) !(lft_intersect_comm _ κ''1) -lft_intersect_assoc.
    iDestruct (R_inj with "H1o") as "H1o'".
    iClear "H1o".
    iRename "H1o'" into "H1o".
    destruct (decide (κ = static)) as [->|Hκ].
    { rewrite !lft_intersect_iter_static.
      iDestruct (R_acc with "H1o") as "H1o'".
      iSplit; iIntros "H".
      - setoid_rewrite <- lft_tok_sep.
        iSpecialize ("H1o'" $! q).
        iDestruct "H1o'" as "[H1o' _]".
        by iMod ("H1o'" with "[]") as "[$ _]"; first by iApply lft_tok_static.
      - by iApply lft_tok_static. }
    iDestruct "H2o" as (κ''2 n2) "H2o".
    (* gmultiset_wf *)
    (* well_founded *)
    (* pose proof (Fix_F). *)
    iInduction n2 as [|n2] "IH2" using Pos.peano_ind forall (κ''2).
    + do 2 rewrite (comm _ _ κ''2).
      (* iDestruct (R_inj with "H2o") as "[%|H2o']"; first rename H3 into Hκ'.
      { apply leibniz_equiv in Hκ' as ->.
        rewrite !left_id.
        iDestruct (R_acc with "H2o") as "H".
        iSplit; iIntros; by iApply "H". } *)
      iDestruct (R_inj with "H2o") as "H2o'".
      iDestruct (R_acc with "H2o'") as "H".
      iSpecialize ("H" $! q).
      iSplit; iIntros; by iApply "H".
    + (*iClear "IH2".*)
      rewrite (Pos.iter_op_succ _ _ _ _ κ''2) /=; last by apply lft_intersect_assoc.
      (* rewrite Pos.iter_op_succ /=; last by apply lft_intersect_assoc. *)
      rewrite (lft_intersect_assoc κ κ''2) !(lft_intersect_comm _ κ''2) -lft_intersect_assoc.
      iDestruct (R_inj with "H2o") as "H2o'".
      iClear "H2o".
      iRename "H2o'" into "H2o".
      destruct (decide (κ' = static)) as [->|Hκ'].
      { rewrite !lft_intersect_iter_static.
        iDestruct (R_acc with "H2o") as "H2o'".
        iSplit; iIntros "H".
        - by iApply lft_tok_static.
        - setoid_rewrite <- lft_tok_sep.
          iSpecialize ("H2o'" $! q).
          iDestruct "H2o'" as "[H2o' _]".
          by iMod ("H2o'" with "[]") as "[$ _]"; first by iApply lft_tok_static. }
      (* rewrite (Pos.iter_op_succ _ _ _ _ κ) /=; last by apply lft_intersect_assoc. *)
      iDestruct (R_acc with "H1o") as "H1a".
      iDestruct (R_acc with "H2o") as "H2a".
      iDestruct ("H1a" $! (q * (Pos.succ n2))%Qp) as "H1a'".
      rewrite -!lft_tok_sep.
      rewrite (lft_tok_mul_intersect_iter _ ((*lft_intersect κ' _*)κ')).
      rewrite -(lft_tok_mul_intersect_iter _ κ).
      iDestruct ("H2a" $! q) as "H2a'".
      rewrite -lft_tok_sep.
      rewrite -!lft_tok_mul_intersect_iter.
      (* (q * Pos.succ n2 * Pos.succ n1).[κ] ≡
         (q).[κ] ∗ (q * n2).[κ''2] ∗ (q * Pos.succ n2 * n1).[κ''1] →

         (q * Pos.succ n2).[κ] ∗ (q * Pos.succ n2 * n1).[κ] ≡
         (q).[κ] ∗ (q * n2).[κ''2] ∗ (q * Pos.succ n2 * n1).[κ''1]

         (q * n2).[κ] ∗ (q * Pos.succ n2 * n1).[κ] ≡
         (q * n2).[κ''2] ∗ (q * Pos.succ n2 * n1).[κ''1]

         (q * n2).[κ   ] ∗ (q * n1).[κ   ] ∗ (q * n2 * n1).[κ] ≡
         (q * n2).[κ''2] ∗ (q * n1).[κ''1] ∗ (q * n2 * n1).[κ''1]

         (q * n2).[κ   ] ∗ (q * n1).[κ   ] ∗ (q * n2 * n1).[κ] ≡
         (q * n2).[κ''2] ∗ (q * n1).[κ''1] ∗ (q * n2 * n1).[κ''1]

         (∀ q, (q * (S n1)).[κ] ≡ (q).[κ'] ∗ (q * n1).[κ''1])
         (∀ q, (q * (S n2)).[κ'] ≡ (q).[κ] ∗ (q * n2).[κ''2])

         Now suppose 

         Induction n2...
         n2 → 1:
            (q).[κ   ] ∗ (q * n1).[κ   ] ∗ (q * n1).[κ] ≡
            (q).[κ''2] ∗ (q * n1).[κ''1] ∗ (q * n1).[κ''1]

            n2 → 1:
               (q).[κ] ∗ (q).[κ] ∗ (q).[κ] ≡
               

            (q).[κ] ≡

            (q * (S n2)).[κ] ∗ (q * (S n2))

         Suppose n1 = n2...
         (∀ q, (q * n).[κ] ≡ (q).[κ'] ∗ (q).[n * κ''1])
         (∀ q, (q * n).[κ'] ≡ (q).[κ] ∗ (q).[n * κ''2])

         
         *)
      iAssert ().
      rewrite (Pos.iter_op_succ _ _ _ _ κ') /=; last by apply lft_intersect_assoc.
      iRewrite "H".
      iApply "H".
      iFrame .
      auto.


    iSpecialize ("H" $! q).
    done.
    
    auto.
    (*iDestruct (Hacc with "H2o") as "H2a".*)
    iDestruct (R_ord with "H2") as (κ''2 n2) "H2o".
    iInduction n2 as [|n2] "IH2" using Pos.peano_ind.
    + simpl.
      do 2 rewrite (comm _ _ κ''1).
      by iApply R_acc.
      iDestruct (R_trans with "H1o H2o") as "H3o".
      rewrite Pos.mul_1_r /= -{5 6}(right_id static _ κ).
      change κ with (Pos.iter_op lft_intersect 1 κ) at 6.
      iDestruct (Hinj with "H3o") as "H3o'".
      iPoseProof (Hacc with "H3o'") as "H".
      iSpecialize ("H" $! (1 + q)%Qp).
      rewrite left_id right_id /=.
      iDestruct "H" as "[H _]".
      iAssert (□ |={↑lftN}=> κ''1 ⊓ κ''2 ≡ static)%I as "#Hstatic".
      { iAlways.
        iMod ("H" with "[]") as "Hκ''"; first by iApply lft_tok_static.
        iDestruct (lft_tok_valid with "Hκ''") as "[$|%]"; [done|rename H3 into Hκ''].
        by apply Qp_not_plus_q_ge_1 in Hκ''. }
      iSplit; iIntros "> Hκ"; iMod "Hstatic" as "%"; rename H3 into Hκ'';
        apply leibniz_equiv in Hκ'';
        pose proof (lft_intersect_static_L _ _ Hκ'') as ->;
        rewrite left_id in Hκ''; subst κ''2.
      { iDestruct (Hacc with "H1o") as "Hx".
        iDestruct ("Hx" $! q) as "[Hx' _]"; rewrite !right_id.
        by iApply "Hx'". }
      { iDestruct (Hacc with "H2o") as "Hx".
        iDestruct ("Hx" $! q) as "[Hx' _]"; rewrite !right_id.
        by iApply "Hx'". }
    + iDestruct (Htrans with "H1o H2o") as "H3o".
      rewrite Pos.mul_1_l /=.
      rewrite -{5 6}(right_id static _ κ).
      rewrite Pos.iter_op_succ /=; last by apply lft_intersect_assoc.
      iDestruct (Hinj with "H3o") as "H3o'".
      iPoseProof (Hacc with "H3o'") as "H".
        "[_ ?]".
        apply .
      { 
      { 
      simpl.
      iPoseProof ("H1a" $! q) as "H".
      iPoseProof ("H2a" $! q) as "H'".
      rewrite -lft_tok_sep.
      (*iRevert "H H'".*)
      iAssert (□ ((|={↑lftN}=> (q).[κ]) ∗-∗ (|={↑lftN}=> (q).[κ ⊓ κ''2] ∗ (q).[κ''1])))%I as "#Hv".
      { iAlways.
        rewrite -lft_tok_sep.
        iSplit.
        - iIntros "Hv". iDestruct ("H" with "Hv") as "> [Hv $]"; by iApply "H'".
        - iIntros "Hv". iDestruct "H" as "[_ H]". iApply "H".
          iDestruct ("Hv") as "> [Hv $]"; by iApply "H'". }
        (*iRewrite ("H1a" $! q).
        iPoseProof (bi_mixin_equiv_spec) as "?".*)
        rewrite -lft_tok_sep.
      (* R κ κ' R κ κ''1   R κ' κ''2    R κ' κ'
         ---------------   -------------------------
         R κ (κ' ∧ κ''1)   R (κ' ∧ κ''1) (κ''2 ∧ κ')

         R κ κ'    R κ' 
         ---------------------------
         R κ (

         R (κ' ∧ κ'') (κ'' ∧ κ)
         --------------------------------------
         R κ (κ' ∧ κ'')
         ∧ κ''), R (κ ∧ κ'') (κ' ∧ κ''), R (
       *)
      iAssert (□ ((|={↑lftN}=> (q).[static]) ∗-∗ (|={↑lftN}=> ((q).[κ''2]) ∗ (q).[κ''1])))%I as "#?".
      { 
        iAlways.
        iSplit.
        - iIntros "Hx".
          iDestruct (Hinj κ static (κ''2 ⊓ κ''1) with "[H1]") as "H1'".
          {  
          
        (*rewrite !bi.internal_eq_iff.*)
        iSplit; iIntros "> [Hv $]"; by iApply "H'". }
      iRewrite "H'" in "H".
      rewrite -{5}(right_id static _ κ).

      rewrite -lft_tok_sep.
      iRewrite ("H2a" $! q).
      rewrite -{6}(right_id static _ κ).
      rewrite -lft_tok_sep.
      iApply Hinj.
  iInduction (
  revert n2 n1.
*) 
   (*Global Instance llctx_elt_interp_fractional x :
    Fractional (llctx_elt_interp x).
  Proof.
    destruct x as [κ κs]. iIntros (q q'). iSplit; iIntros "H".
    - iDestruct "H" as (κ0) "(% & [Hq Hq'] & Hq0 & #?)".
      rewrite /=. 
      rewrite Qp_mult_plus_distr_l.
      iDestruct "Hq0" as "[Hq0 Hq0']".
      iSplitL "Hq Hq0"; iExists _; by iFrame "∗%".
    - iDestruct "H" as "[Hq Hq']".
      iDestruct "Hq" as (κ0) "(% & Hq & Hq0 & #?)".
      iDestruct "Hq'" as (κ0') "(% & Hq' & Hq0' & #?)". simpl in *.
      iExists κ0.
      simpl.
      iSplit; first done.
      destruct (decide (1%Qp ≤ κ.2.1)%Qc) as
          [[[q'' ->]%Qp_lt_sum | ->%Qp_eq]%Qcanon.Qcle_lt_or_eq
          |[q'' ->]%Qcanon.Qcnot_le_lt%Qp_lt_sum].
      { rewrite Qp_mult_plus_distr_l Qp_mult_plus_distr_r Qp_mult_1_r.
        iDestruct "Hq0" as "[Hq0_1 Hq0_2]".
        iCombine "Hq Hq0_1" as "Hq".
        iAssert (∀ x y : iProp Σ, ((x ∗ y) ≡ ((x ∗ y) ∧ x))%I)%I as "_".

        { simpl.
          iIntros (x y).
          (*iApply bi.equiv_internal_eq; last by iApply bi.True_intro.*)
          iApply prop_ext.
          iClear "#".
          iIntros "!#".
          iSplit.
          - iIntros "H".
            iSplit; first done.
            iDestruct "H" as "[$ _]".
          - iIntros "[$ _]". }
        (* Only true for plain or persistent propositions...
        iAssert (∀ x y : iProp Σ, ((x ∗ y) ≡ (x ∗ (y ∧ x)))%I)%I as "_".
        { simpl.
          iIntros (x y).
          iApply bi.equiv_internal_eq; last by iApply bi.True_intro.
          iSplit.
          - iIntros "H".
            
            iSplit; first done.
            iDestruct "H" as "[$ _]". } *)
        iAssert (∀ x y z : iProp Σ, ((x ∗ (y ∨ z)) ≡ ((x ∗ y) ∨ (x ∗ z))))%I as "_".
        { simpl.
          iIntros (x y z).
          iApply prop_ext.
          (*iApply bi.equiv_internal_eq; last by iApply bi.True_intro.*)
          iSplit.
          - rewrite -plainly_impl_wand.
            (*iApply plainly_impl_plainly.*)
            (*iApply plainly_wand.*)
            iClear "#".
            iIntros "!#".
            iIntros "H".
            iDestruct "H" as "[$ $]".
          - iClear "#".
            rewrite -plainly_impl_wand.
            iIntros "!#".
            iIntros "[[$ $]|[$ $]]". }
        (* (x ∗ y) ∨ z = (x ∗ y) ∨ (x ∗ z)
           x ≤ y ∧ 
           
           y ∨ x\(x•y)  =
         *)
        (* iAssert (∀ x y z : iProp Σ, ((x ∗ (y ∧ z)) -∗ ((x ∗ y) ∧ z)))%I as "_".
        { simpl.
          iIntros (x y z).
          (* iApply prop_ext. *)
          (*iApply bi.equiv_internal_eq; last by iApply bi.True_intro.*)
          (* iSplit. *)
          - (*rewrite -plainly_impl_wand.*)
            (*iApply plainly_impl_plainly.*)
            (*iApply plainly_wand.*)
            iClear "#".
            (*iIntros "!#".*)
            iIntros "[$ $]". }
        iAssert (∀ x y z : iProp Σ, ((x ∗ (*■ *)(y ∧ z))) ≡ (((x ∗ y(* ∗ (y -∗ z)*))) ∧ (x ∗ (*■ *)z(* ∗ (z -∗ y)*))))%I as "_".
        { iIntros (x y z).
          iApply prop_ext.
          iClear "#".
          iSplit.
          - rewrite -plainly_impl_wand.
            (*iApply plainly_impl_plainly.*)
            (*iApply plainly_wand.*)
            iIntros "!#".
            iIntros "[$ H]".
            iFrame.
          - rewrite -(bupd_plainly (x ∗ (y ∧ z))%I).
            rewrite -fupd_plainly_keep_r.
            rewrite bupd_fupd.
            rewrite -fupd_plainly_keep_r.
            rewrite -plainly_impl_wand.
            (* Key issue: *)
            iSplit.
            iPoseProof (bi.and_parallel with "H []") as "?".
            + iPoseProof (bi.and_parallel with "H") as "?".
              iDestruct "H" as "[Hy Hz]".
            iApply (bi.and_parallel with "H").
            iSplit.
            + iDestruct "H" as "[H _]".

          iApply prop_ext.
        iAssert (∀ x y z : iProp Σ, ((x ∗ (*■ *)(y ∧ z))) ≡ ((x ∗ (x → y)) ∧ (x ∗ (*■ *)(x → z))))%I as "_".
        { simpl.
          (* Basic issue: the way you get x ∗ y and x ∗ z "might" make it impossible to go back
             and choose z. *)
          iIntros (x y z).
          iApply prop_ext.
          (* iApply bi.equiv_internal_eq; last by iApply bi.True_intro. *)
          iSplit.
          - rewrite -plainly_impl_wand.
            iClear "#".
            (*iApply plainly_impl_plainly.*)
            (*iApply plainly_wand.*)
            iIntros "!#".
            iIntros "[$ H]".
            iSplit.
            + iDestruct "H" as "[H _]".
              iApply (bi.impl_intro_r y); last done.
              iIntros "[$ _]".
              (* iApply (bi.impl_elim_r y).
              iSplit; first done.
              iClear "∗".
              iApply bi.impl__l.
              iApply bi.entails_impl.
              iIntros "y".
              iApply bi.entails_impl.
              by auto.
              apply _. *)
            + iDestruct "H" as "[_ H]".
              iApply (bi.impl_intro_r z); last done.
              iIntros "[$ _]".
              (* by iDestruct "H" as "[_ $]". *)
          - rewrite -plainly_impl_wand.
            iClear "#".
            (* iApply bi_plainly.
            iApply 
            iApply plainly_absorb. *)
            iIntros "!#".
            iIntros "H"; iRevert "H".
            iApply bi.impl_elim.
            iApply (bi.impl_intro_r (x ∗ (x → y) → y)%I).
            iIntros "H".
            iApply fupd_plainly_keep_l.
            (* iAssert ((x ∗ (■ y ∧ z)) -∗ x ∗ (y ∧ z))%I as "H2"; last iApply "H2".
            { iIntros "[$ H]".
              iSplit; first by (iDestruct "H" as "[H _]"; iApply plainly_and_emp_elim; iSplit).
              iDestruct "H" as "[_ $]". } *)
            rewrite (comm _ x ((■ y ∧ z))%I).
            rewrite -plainly_and_sep_assoc.
            iSplit; last iDestruct "H" as "[_ [$ $]]".
            iDestruct "H" as "[H _]".
            
            iDestruct "H" as "[_ $]". }
            iDestruct "H" as "H".
            

            iDestruct "H" as "[[H $] _]".
            rewrite (comm _ x (plainly (y ∧ z))%I).
            rewrite 
            iDestruct "H" as "[[H $] _]".
            iApply plainly_and_emp_elim; iSplit; first done.
            iRevert "H".
            simpl.
            rewrite /bi_plainly_plainly /=.
            rewrite /uPred_plainly /=.
            simpl.
            rewrite -plainly_absorb.
            iIntros "!>".
            done.
            iAssert ((x ∗ (■ y ∧ z)) -∗ x ∗ (y ∧ z))%I as "H2"; last iApply "H2".
            { iIntros "[$ H]".
              iSplit; first by (iDestruct "H" as "[H _]"; iApply plainly_and_emp_elim; iSplit).
              iDestruct "H" as "[_ $]". }
            rewrite (comm _ x (■ (y ∧ z))%I).
            iDestruct "H" as "[[H $] _]".
            rewrite 
            by iFrame.

            rewrite plainly_and_sep_assoc.

              first by (iApply plainly_and_emp_elim; iSplit).
              by iSplit. }
            rewrite -plainly_and_sep_assoc.
            iApply 
              iDestruct "H" as ">H".
              iFrame "H".
              iApply 
            iAssert (
            rewrite (comm _ x (■ (y ∧ z))%I).
            
            rewrite plainly_and_sep_assoc.
            iApply bi.impl_elim_l.
            i
            iIntros "H".
            iSpli.
            iSplit.
            iApply bi.sep_mono'.
            iApply bi.impl_intro_r.
            iApply bi.sep_mono'.
            iApply bi.wand_intro_r.
            iApply bi.sep_mono'.
            iApply 
            iApply bi.wand_intro_r.
            iApply bi.and_intro.
            iApply bi.wand_intro_r.
            iApply (bi.and_parallel with "H").
            i
            iIntros "[$ $]".
          - rewrite -plainly_impl_wand.
            iClear "#".
            (* wand might not be strictly stronger than → *)
            iIntros "!#".
            iIntros "H".
            iAssert (∀ b, x ∗ y ∧ z)%I as "?".
            { iApply iIntros "Hx Hy".
            -∗ ∧ (x -∗ x ∗ (y ∧ z)))%I with "[H]" as "?" .
            { iSplit. 
              - iDestruct "H" as "[_ [$ _]]".
              - iIntros Hx.
                iFrame.
                iSplit.
              iFrame. }

            iAssert (∀ P, P (x 
            iRevert "H".
            iApply bi.impl_elim; last first.
            iIntros.
            iAssert (x ∧ y ∧ z)%I as "?".
            iPoseProof (bi.and_parallel _ _ (z → x ∗ (y ∧ z))%I with "H []") as "?".
            { iSplit. 
              iIntros "Hxy".
              iApply bi.impl_elim.
              iSplit.
              iIntros "Hz".
              i
            iAssert (y -∗ (x 
            iAssert (x ∗-∗ x ∗ y ∧ z)%I with "[H]" as "?".
            { iSplit.
              iIntros "Hx".
              
            iRevert "H".
            iApply bi.impl_wand_1.
            iIntros "H".
            iRevert "H".
            iApply bi.impl_wand_1.
            (* Okay, in this case they are the same strength, but I think that's only because
               there's no context.  What else can we do with no context? *)
            iPoseProof (plainly_and_sep_elim) as "?".
            iIntros "H".
            rewrite (comm _ x (y ∧ z)%I).
            
            
            
            symmetry.
            iAssert ((y ∧ y -∗ 
            iPoseProof (bi.and_parallel) as "H".
            iApply bi.wand_alt.
            rewrite -bi.impl_alt.
            iApply bi.impl_wand_1.
            iPoseProof (plainly_and_sep_assoc) as "?".
            iSplitR.
            (* Want to show: if *)
            iApply bi.sep_mono_l.
            iApply bi.sep_flip_mono'.
            iIntros "H".
            iAssert ().
            iApply (bi.impl_elim_l' with "H").
            iIntros "[Hx Hy]".
            iApply bi.impl_alt.
            iExists True%I.
            iSplit; first done.
            rewrite bi.persistently_wand.
            iAssert (x ∗ 
            
            
            iApply bi.and_parallel.
            iApply (bi.and_parallel with "Hx").
            iApply bi.sep_mono'.
            
            iSplit.
            iDestruct "Hy" as "[$ Hy]".
            
            iIntros "H".
            iPoseProof (bi.sep_and_r with "H") as "H".
            rewrite (comm _ x y) (comm _ x z).
            iApply (bi.sep_and_r y z with "[H]").
            iApply b
            iDestruct "H" as "[$ H]".
           iApply (bi.and_parallel with "H").
            iSplit.
            + iApply bi.and_parallel.

                by iDestruct "H".
            iIntros "[$ H]".
            iSplit.
            iLeft.
            by iApply "H".
          - iClear "#".
            rewrite -plainly_impl_wand.
            iIntros "!#".
            iIntros.
            iIntros "[[$ _] [$ _]]".
            iIntros "[[$ $]|[$ $]]".
            rewrite (comm _ x y) (comm _ x z).
            iApply (bi.sep_and_r y z with "[H]").
            iIntros "H".
            iDestruct (bi.sep_and_r with "H") as "H".
            rewrite bi.sep_and_r.
            iIntros "[Hx H]".
            iIntros "[Hx H]".
            iIntros "[Hx|H]".
            + iSplit.
            - 
            iDestruct "H" as "[]".
          - iClear "#".
            rewrite -plainly_impl_wand.
            iIntros "!#".
            iIntros "[[$ $]|[$ $]]". }
        iAssert (∀ x y z : iProp Σ, ((x ∗ (y ∧ z)) ≡ ((x ∗ y) ∧ (x ∗ z))))%I as "_".
        { simpl.
          iIntros (x y z).
          iApply prop_ext.
          (*iApply bi.equiv_internal_eq; last by iApply bi.True_intro.*)
          iSplit.
          - rewrite -plainly_impl_wand.
            (*iApply plainly_impl_plainly.*)
            (*iApply plainly_wand.*)
            iClear "#".
            iIntros "!#".
            iIntros "H".
            iSplit.
            + iDestruct "H" as "[$ [$ _]]".
            + iDestruct "H" as "[$ [_ $]]".
          - iClear "#".
            rewrite -plainly_impl_wand.
            iIntros "!#".
            
            H".
            iPoseProof (bi.and_mono) as "?".
            iIntros "H".
            iApply (bi.sep_mono' with ".
            (x ∗ y) ∧ x ∗ z
            iApply bi.and_mono'.
            iAssert ((x ∗ (y ∧ z)) ∧ (x ∗ (y ∧ z)))%I with "[H]" as "H2".
            { iSplit.

            iApply bi.impl_elim_l'.
            iIntros "H".
            iApply bi.impl_alt.
            iExists _.
            iSplit; last first.
            iApply bi.impl_wand_persistently_2.
            iApply bi.impl_intro_l.
            iIntros "H".
            rewrite bi.persistent_and_sep_assoc.
            iSplit.
            iApply bi.impl_elim_l'.  iApply bi.impl_elim_r'.
            iIntros "H".
            iRevert "H".
            iApply bi.impl_elim_r'.
            iIntros.
            done.
            iSplit.
            iSplit.
            iIntros "H1".
            intros Hx.
            iDestruct "H1" as "[$ H1]".
            iIntros "H2".
            iIntros "H".
            iApply bi.impl_intro_l.
            iApply bi.impl_alt.

            iApply bi_mixin_impl_intro_r.
            rewrite -bi.sep_and_l.
            .


            iAssert (x ).
            rewrite bi.sep_and_r.
          
        Lemma ()

        iPoseProof (bi.sep_and_r) as "?".

          iApply (bi.wand_iff_equiv (x ∗ y)%I).
          admit.
          iApply (bi.equiv_wand_iff (x ∗ y)%I ((x ∗ y) ∧ x)%I).
          rewrite bi_mixin_equiv_spec.
          iSplit.
          - done.
          - 
          iApply (bi.wand_iff_equiv (x ∗ y)%I (x ∗ y) ∧ x).
          rewrite -bi.wand_iff_equiv.
          iApply bi.wand_iff_equiv.
          iApply bi.equiv_wand_iff.
          admit.
          iApply (bi.equiv_wand_iff); last by iApply bi.True_intro.
          iPureIntro.
          rewrite (bi.equiv_internal_eq True%I with "[]").
          iApply bi_mixin_equiv_spec.
          iApply bi_mixin_equiv_spec. setoid_rewrite <- bi_mixin_equiv_spec.
          rewrite bi.bi_mixin_equiv_spec. eapply bi.internal_eq_iff.
          iPureIntro. setoid_rewrite bi.equiv_internal_eq.
          iApply bi.bi_wand_iff.*)
        (* Modular law: a ≤ b implies a ∨ (x ∧ b) = (a ∨ x) ∧ b

           Suppose we have (q).[κs ∧ κ.2.2] and (1).[κ0].  We can show that
           κ0 ∨ (κs ∧ κ.2.2) = static by killing κ0;
           ∀ b, κ0 ≤ b → ∀ x, κ0 ∨ (x ∧ b) = (κ0 ∨ x) ∧ b.

           Now let x = (κs ∧ κ.2.2).

           ∀ b, κ0 ≤ b → κ0 ∨ (κs ∧ κ.2.2 ∧ b) = (κ0 ∨ (κs ∧ κ.2.2)) ∧ b.

           Do the same thing with them swapped...

           ∀ b, κs ∧ κ.2.2 ≤ b → (κs ∧ κ.2.2) ∨ (κ0 ∧ b) = ((κs ∧ κ.2.2) ∨ κ0) ∧ b.

           Conclusion:
           ∀ b, κ0 ≤ b → κs ∧ κ.2.2 ≤ b → (κs ∧ κ.2.2) ∨ (κ0 ∧ b) = κ0 ∨ (κs ∧ κ.2.2 ∧ b)

           Mod ident:
               (a ∧ c) ∨ (b ∧ c) = [(a ∧ c) ∨ b] ∧ c.

               (a ∧ b) ∨ (x ∧ b) = [(a ∧ b) ∨ x] ∧ b.

               (a ∧ b) ∨ (x ∧ b) = [(a ∧ b) ∨ x] ∧ b.

               (κ0 ∧ b) ∨ (x ∧ b) = [(κ0 ∧ b) ∨ x] ∧ b.

               ((κ0 ∧ κ.2.2) ∧ b) ∨ (lft_intersect_list κs ∧ b) =
                    [((κ0 ∧ κ.2.2) ∧ b) ∨ lft_intersect_list κs] ∧ b

               (lft_intersect_list κs ∧ b) ∨ ((κ0 ∧ κ.2.2) ∧ b) =
                    [(lft_intersect_list κs ∧ b) ∨ (κ0 ∧ κ.2.2)] ∧ b

               [((κ0 ∧ κ.2.2) ∧ b) ∨ lft_intersect_list κs] ∧ b =
               [(lft_intersect_list κs ∧ b) ∨ (κ0 ∧ κ.2.2)] ∧ b

               Now, use (lft_intersect_list κs ∨ (κ0 ∧ κ.2.2)) as b...

               [((κ0 ∧ κ.2.2) ∧ (lft_intersect_list κs ∨ (κ0 ∧ κ.2.2))) ∨ lft_intersect_list κs] ∧ (lft_intersect_list κs ∨ (κ0 ∧ κ.2.2)) =
               [(lft_intersect_list κs ∧ (lft_intersect_list κs ∨ (κ0 ∧ κ.2.2))) ∨ (κ0 ∧ κ.2.2)] ∧ (lft_intersect_list κs ∨ (κ0 ∧ κ.2.2))

               Or, more shortly, let κs' = lft_intersect κs and κ0' = κ0 ∧ κ.2.2.


               (κ0' ∧ b) ∨ (κs' ∧ b) =
               [(κ0' ∧ b) ∨ κs'] ∧ b =
               [(κs' ∧ b) ∨ κ0'] ∧ b

               (κ0' ∧ κ0') ∨ (κs' ∧ κ0') =
               [(κ0' ∧ κ0') ∨ κs'] ∧ κ0' =
               [(κs' ∧ κ0') ∨ κ0'] ∧ κ0'

               (κ0' ∧ κ0') ∨ (κs' ∧ κ0') =
               [(κ0' ∧ κ0') ∨ κs'] ∧ κ0' =
               [(κs' ∧ κ0') ∨ κ0'] ∧ κ0'

               Distributive:
               κ0' ∨ (κs' ∧ κ0') =
               (κ0' ∨ κs') ∧ (κ0' ∧ κ0') =
               (κ0' ∨ κs') ∧ κ0' =

               [(κ0' ∧ κ0') ∨ κs'] ∧ κ0' =
               [(κs' ∧ κ0') ∨ κ0'] ∧ κ0'

               (x ⋅ (y ∨ z) = (x ⋅ y) ∨ (x ⋅ z)

               (∀ x y z, y ≤ x \ z ↔ x ⋅ y ≤ z ↔ x ≤ z / y)
               (∀ x y z, x ≤ y \ z ↔ y ⋅ x ≤ z ↔ y ≤ z / x)

               (∀ x y z, y ≤ x \ z ↔ x ≤ y \ z ↔ x ⋅ y ≤ z ↔ x ≤ z / y ↔ y ≤ z / x)

               (∀ x y z, y ≤ x \ z ↔ y ≤ z / x ↔ x ⋅ y ≤ z ↔ x ≤ y \ z ↔ x ≤ z / y)

               (∀ x y z, y ≤ (x → z) ↔ x ∗ y ≤ z)

               (∀ x y z, y = y ∧ (x → z) ↔ x ∗ y = (x ∗ y) ∧ z)

               (∀ x y z, y = y ∧ (x → z) ↔ x ∗ y = (x ∧ z) ∗ (y ∧ z))


               (∀ x y, y ≤ (x → x) ↔ x ∗ y ≤ x)
               (∀ x y, y = y ∧ (x → x) ↔ x ∗ y = (x ∗ y) ∧ x)
               (∀ x y, y = y ∧ (x → x) ↔ x ∗ y = (x ∧ x ∗ y ∧ x)
               (∀ x y, y = y ∧ (x → x) ↔ x ∗ y = x ∗ (y ∧ x)
               (∀ x y, y = y ∧ static ↔ x ∗ y = x ∗ (y ∧ x)
               (∀ x y, y = y ↔ x ∗ y = x ∗ (y ∧ x)
               NOT TRUE (∀ x y, x ∗ y = x ∗ (y ∧ x)

               This is weird, the monoid isn't acting cancellative.

               Maybe I'm distributing wrong... maybe ⋅ distributes over ∨ and ∧, but
               not the other way around.

               Indeed it's true that x ∗ y = (x ∗ y) ∧ x.
               But I suspect it's not true that x ∗ y = x ∗ (y ∧ x).
               Indeed, it's almost certainly not, since there's a lemma for plain and
               persistent propositions.

               Reminder

     (Distributivity) x•(y ∨ z) = (x•y) ∨ (x•z)
     (Probably)       x•(y ∧ z) = (x•y) ∧ (x•z)
               Ring mult = intersection, ring add = symmetric differenc

               https://en.wikipedia.org/wiki/Residuated_Boolean_algebra
               https://en.wikipedia.org/wiki/Boolean_algebra_(structure)
               https://en.wikipedia.org/wiki/Boolean_ring
               https://en.wikipedia.org/wiki/Semiring
               https://en.wikipedia.org/wiki/Ring_(mathematics)
               https://en.wikipedia.org/wiki/Ideal_(order_theory)
               https://en.wikipedia.org/wiki/Ideal_(ring_theory)

               Semiring: 
                  (M, e, ⋅) monoid, set of finite multisets of M form a semiring,
                  with elements functions f : M → nat (given an element of M, returns
                  cardinality of the element)
               Additive unit: constant zero function.
               Multiplicative unit: function mapping e to 1, and other elements of M to 0.
               Sum: (f + g)(x) = f(x) + g(x)
               Product: (fg)(x) = Σ { f(y)g(z) | y ⋅ z = x }

               (in other words: for any atomic lifetime x, its cardinality in the product is the
                product of its cardinalities in f and g).

                For sets:

                > If S is a set, then the power set of S becomes a ring if we define addition to be the symmetric difference of sets and multiplication to be intersection. This corresponds to a ring of sets and is an example of a Boolean ring.

                (1).[x + x] = (1).[static]

                (1).[x * x] = (1).[x]

                Then conjunction corresponds to ring multiplication...
                     x ∧ y = x ∩ y

                And symmetric difference (*not* disjunction) corresponds to ring addition.

                Then we define disjunction as:
                     x ∨ y := x + y + (x * y) and
                     x ∧ y := x * y.
                     ¬ x := 1 + x.

                (We can't easily define complement... well, maybe we can, if we use coPsets!)

                Anyway... we don't actually need the complement, do we?

                Ideals: subsets of the power set of atomic lifetimes
                        (i.e. sets of sets of atomic lifetimes).

                For additive group we only need additive identity, static.

                Subsets of a (commutative) semiring I are ideals if:
                        ∀ a, b ∈ I, a + b ∈ I
                        ∀ a ∈ I and b ∈ S, ba ∈ I (and ab ∈ I since it is commutative)

                Assuming product is intersection and sum is set difference,
                both properties should hold for the power set of any finite
                set of atomic lifetimes (downwards closure?).

                Let q be a ring.

                Define join as addition together with set symmetric difference.

                a ∧ b = a intersect b

                (1).[a ∧ a] = (1).[a]

                a ∨ b = a symmetric difference b symmetric difference (a intersection b)

                a ∨ b = ((a\b) ∪ (b\a))\(a ∩ b) ∪ ((a ∩ b)\(((a\b) ∪ (b\a))))
                      = ((a\b) ∪ (b\a)) ∪ (a ∩ b)
                      = a u b
                
                a ⋅ b = a symmetric difference b.

               (∀ x y z, y ≤ (x → z) ↔ x ⋅ y ≤ z)

               (∀ x y z, y ≤ (x → x) ↔ x ⋅ x ≤ z)
               (∀ x y z, y ≤ (x → x) ↔ x ⋅ x ≤ z)


               (∀ x y z, y ≤ x \ z ↔ x ⋅ y ≤ z)

               (∀ x y, y ≤ x \ (x ∨ y) ↔ x ⋅ y ≤ x ∨ y)

               (∀ x y, y = y ∧ (x \ (x ∨ y)) ↔ x ⋅ y = (x ⋅ y) ∧ (x ∨ y))
               (∀ x y, y = y ∧ (x \ (x ∨ y)) ↔ x ⋅ y = (x ⋅ y) ∧ (x ∨ y))
               (∀ x y, y = y ∧ (x \ (x ∨ y)) ↔ x ⋅ y = (x ∧ (x ∨ y)) ⋅ (y ∧ (x ∨ y))
               (∀ x y, y = y ∧ (x \ (x ∨ y)) ↔ x ⋅ y = x ⋅ y
               (∀ x y, y = y ∧ (x \ (x ∨ y))

               ∀ x y, x ⋅ y = (x ⋅ y) ∧ (x ∨ y)
               ∀ x y, (x ⋅ y) ∨ (x ∨ y) = x ∨ y

               Currently:
                (∀ x y, y = y ∧ static)

               But maybe that's not really needed in general (though we must assume the \
               is intuitively reversed, like all other ops; y ∪ ((x ∩ y) \ x)).

               Suppose
                x ⋅ y = (x ∨ y) ⋅ (x ∧ y)

                x ⋅ y = ((x ∨ y) ⋅ x) ∧ ((x ∨ y) ⋅ y)
                x ⋅ y = ((x ⋅ x) ∨ (y ⋅ x)) ∧ ((x ⋅ y) ∨ (y ⋅ y))
                x ⋅ y = (x ∨ (y ⋅ x)) ∧ ((x ⋅ y) ∨ y)

                (x ⋅ y) ∧ (x ⋅ y) = z ↔ 

               (∀ x a b z, a ∧ b ≤ x \ z ↔ x ⋅ (a ∧ b) ≤ z)

               x•(y ∨ z) = (x•y) ∨ (x•z)

                (1).[a] = (1).[a] 

                (q * q').[a ∧ a] = (q).[a ⊙ a] ∗ (q').[a ⊙ a]

                (q).[I(a ∨ b)] is given by "ideal intersection" (q).[I(a) intersect I(b)]
                
                (q).[I(a ⋅ b)] is defined by "ideal multiplication" (q1 * q2, a intersection b)

                a ∧ b is defined by "ideal addition" (|q1 + q2|, a symmetric difference b).


                Monoid multiplication is given by ⋅ (set union?) and ∅ acts as the identity.
                
                Then A\B = 
                

                For a residuated semilattice, we don't need complement.

"A family of sets closed under union and relative complement is also closed under symmetric difference and intersection. Conversely, every family of sets closed under both symmetric difference and intersection is also closed under union and relative complement. This is due to the identitiesa
   ..."
   (relative complement = set-theoretic difference)

             A, B 
             Define 

                For the cardinality version, 

                

                This is a complemented distributive lattice and a boolean algebra.

               (1).[x ∧ x] 

                split x into all possible pairs of subsets y, z whose union is x.
                


               (1).[κ] = (q).[κ] 

               Suppose ∧ is distributive, then
               (κ0' ∧ b) ∨ (κs' ∧ b) =
               (κ0' ∧ b) ∨ (κs' ∧ b) =
 

               κ0' ∨ (κs' ∧ κ0') =
               [κ0' ∨ κs'] ∧ κ0' =
               κ0' ∧ κ0'


               (κ0' ∧ (κs' ∨ κ0')) ∨ (κs' ∧ (κs' ∨ κ0')) =
               [(κ0' ∧ (κs' ∨ κ0')) ∨ κs'] ∧ (κs' ∨ κ0') =
               [(κs' ∧ (κs' ∨ κ0')) ∨ κ0'] ∧ (κs' ∨ κ0')

               (κ0' ∧ (κ0' ∨ κs')) ∨ (κs' ∧ (κ0' ∨ κs')) =
               [κ0' ∨ κs'] ∧ (κs' ∨ κ0'] =
               [κs' ∨ κ0'] ∧ (κs' ∨ κ0') =

               (κ0' ∨ κs') =
               [κ0' ∨ κs'] ∧ (κs' ∨ κ0'] =
               [κs' ∨ κ0'] ∧ (κs' ∨ κ0') =

               Now, if b ≠ static, then 

               ((κ0 ∧ κ.2.2) ∧ b) ∨ (lft_intersect_list κs ∧ b) =
                    [(κ0 ∧ b) ∨ lft_intersect_list κs] ∧ b

               (a ∧ c) ∨ (a ∧ c) = [(a ∧ c) ∨ a] ∧ c.

               (

           Now, suppose ∃ b . b ≠ static ∧ k0 ≤ κs ∧ κ.2.2 ∧ b

           Then 
           
           
           κ0 ≤ κ0 ∨ (κs ∧ κ.2.2) so

           ∀ x, κ0 ∨ (x ∧ (κ0 ∨ (κs ∧ κ.2.2)) = (κ0 ∨ x) ∧ (κs ∧ κ.2.2)
           *)
        rewrite lft_
      destruct (decide (1%Qp ≤ κ.2.1)%Qc) as [[[q'' ->]%Qp_lt_sum | ->%Qp_eq]%Qcanon.Qcle_lt_or_eq
      destruct (decide (q' ≤ q)%Qc) as [[[q'' ->]%Qp_lt_sum | ->%Qp_eq]%Qcanon.Qcle_lt_or_eq
      destruct (decide (q' ≤ q)%Qc) as [[[q'' ->]%Qp_lt_sum | ->%Qp_eq]%Qcanon.Qcle_lt_or_eq
                                       |[q'' ->]%Qcanon.Qcnot_le_lt%Qp_lt_sum].
      { admit. }
      { iCombine "Hq Hq0" as "Hq".
        rewrite lft_tok_sep.

        rewrite Qp_mult_plus_distr_l. iFrame "∗".
      iCombine "Hq Hq0" as "Hq".
      iMod (lft_inter
      rewrite (inj (lft_intersect (κ.2.2 ⊓ foldr lft_intersect static κs)) κ0' κ0).
      iExists κ0. rewrite /= Qp_mult_plus_distr_l; by iFrame "∗%".
      rewrite -!assoc !(comm _ κ.2.2); congruence.
      (* pose ((lft_intersect (foldr lft_intersect static κs)) κ0').
      pose ((lft_intersect (foldr lft_intersect static κs)) κ0).
      pose proof (lft_intersect_list_elem_of_incl κs κ0').
      pose (Inj eq eq (lft_intersect (lft_intersect_list κs))).
      unfold Inj in P.
      pose (lft_intersect_list κs ⊓ κ0' = lft_intersect_list κs ⊓ κ0 → κ0' = κ0).
      unfold llctx_elt_interp.
      simpl.
      simpl in P.
      (* Admitted. *)
      (* assert ((@inj _ _ eq eq (lft_intersect (foldr lft_intersect static κs)) κ0' κ0)).
      assert (inj (with "Hq")).
      unfold llctx_elt_interp.
      simpl.
      pose proof (lft_intersect_acc).
      SearchAbout lft_tok.
      pose proof (lft_tok_sep).
      iPoseProof (lft_intersect_acc κ0 κ0' q q' with "Hq Hq'") as "Hqz".
      iExists (κ0 ⊓ κ0')%I.
      
      
      iExists κ0.
      simpl.
      

      iFrame.
      iSplitR; first done.
      iAssert (κ0 ⊑ κ0')%I as "Hqz".
      {  }
        with "Hq'" as "Hqz".
      iSplitL; first iFrame.
      iFrame "%".
      (*rewrite (inj (lft_intersect (foldr lft_intersect static κs)) κ0' κ0); last congruence.*)*)*)
      (* iExists κ0. by iFrame "∗%". *)
  Qed.*)*)

Definition new_syntactic_incl' (κ κ' : lft) : iProp Σ :=
  (
    ∃ κ0 n, ⌜κ ⊑₀ κ0 ∧ κ' = Pos.iter_op lft_intersect n κ0⌝
  )%I.


Lemma new_syntactic_incl_old κ κ' :
  new_syntactic_incl' κ κ' -∗
  (∃ n, ⌜Pos.iter_op lft_intersect n κ ⊑₀ (*new_syntactic_incl' κ κ'*)κ'⌝).
Proof.
  iIntros ([κ0 [n [Hκ_κ0 ->]]]).
  iExists n; iPureIntro.
  apply Pos_iter_op_Proper=>//; try apply _.
Qed.

(*Lemma syntactic_incl'_antisymm κ κ' :
  (∃ n, Pos.iter_op lft_intersect n κ ⊑₀ (*new_syntactic_incl' κ κ'*)κ') →
  (∃ n, Pos.iter_op lft_intersect n κ' ⊑₀ (*new_syntactic_incl' κ κ'*)κ) →
  (κ = static ∧ κ' = static ∨
   ∃ (n : positive) (n' : positive) (κ0 : lft), κ0 ≠ static ∧ Pos.iter_op lft_intersect n κ ⊓ Pos.iter_op lft_intersect n' κ' ⊑₀ Pos.iter_op lft_intersect (n + n')%positive κ0(* ∧ Pos.iter_op lft_intersect n' κ' ⊑₀ Pos.iter_op lft_intersect n' κ0*)).
Proof.
  intros [n [κ0 Hκ0κ'_nκ]]
         [n' [κ'0 Hκ'0κ_n'κ']].
  destruct (decide (κ0 = static)) as [->|Hκ0].
  { (*rewrite lft_intersect_iter_static in Hκ'0κ_n'κ'.*)
    rewrite left_id in Hκ0κ'_nκ; subst κ'.
    rewrite -Pos_iter_op_mul in Hκ'0κ_n'κ'; last by apply lft_intersect_assoc.
    rewrite Pos_iter_op_iter' in Hκ'0κ_n'κ'; last by apply lft_intersect_assoc.
    pose proof (Pos2Nat.is_succ (n' * n)%positive) as [n0 Hn0].
    rewrite Hn0 /= (comm _ _ κ) in Hκ'0κ_n'κ'.
    apply (inj _ _) in Hκ'0κ_n'κ' as ->.
    destruct (decide (κ = static)) as [->|Hκ].
    { rewrite !lft_intersect_iter_static; auto. }
    right; exists 1%positive, 1%positive, κ; simpl.
    (*repeat split=>//; first by apply lft_incl_syntactic_refl.*)
    split=>//.
    f_equiv; first by apply lft_incl_syntactic_refl.
    apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
    intros _ ? ?.
    eapply lft_incl_syntactic_trans; last done.
    apply lft_intersect_incl_syntactic_r. }
  destruct (decide (κ'0 = static)) as [->|Hκ'0].
  { rewrite left_id in Hκ'0κ_n'κ'; subst κ.
    rewrite -Pos_iter_op_mul in Hκ0κ'_nκ; last by apply lft_intersect_assoc.
    rewrite Pos_iter_op_iter' in Hκ0κ'_nκ; last by apply lft_intersect_assoc.
    pose proof (Pos2Nat.is_succ (n * n')%positive) as [n0 Hn0].
    rewrite Hn0 /= (comm _ _ κ') in Hκ0κ'_nκ.
    apply (inj _ _) in Hκ0κ'_nκ as ->.
    destruct (decide (κ' = static)) as [->|Hκ].
    { rewrite !lft_intersect_iter_static; auto. }
    right; exists 1%positive, 1%positive, κ'; simpl.
    (*repeat split=>//; last by apply lft_incl_syntactic_refl.*)
    split=>//.
    f_equiv; last by apply lft_incl_syntactic_refl.
    apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
    intros _ ? ?.
    eapply lft_incl_syntactic_trans; last done.
    apply lft_intersect_incl_syntactic_r.
    (* rewrite -(left_id _ _ (Nat.iter _ _ _)) in Hκ'0κ_n'κ'.
    rewrite -Nat_iter_S in Hκ'0κ_n'κ'.
    assert (Nat.iter n0 (lft_intersect κ) static
    rewrite -lft_intersect_iter_static. *) }
  assert (κ ≠ static) as Hκ_static.
  { intros Hcontra.
    rewrite Hcontra in Hκ0κ'_nκ.
    apply Hκ0.
    rewrite lft_intersect_iter_static in Hκ0κ'_nκ.
    by eapply lft_intersect_static_L. }
  assert (κ' ≠ static) as Hκ'_static.
  { intros Hcontra.
    rewrite Hcontra in Hκ'0κ_n'κ'.
    apply Hκ'0.
    rewrite lft_intersect_iter_static in Hκ'0κ_n'κ'.
    by eapply lft_intersect_static_L. }
  right.
  destruct (decide (n ≤ n')%positive) as [Hn_n'|Hn_n'];
    [apply Pos.le_lteq in Hn_n' as [Hn_n' |  <-]|].
  { admit. }
  { exists n%positive, n, κ.
    split=>//.
    rewrite Pos_iter_op_add /=; last apply lft_intersect_assoc.
    rewrite -Hκ0κ'_nκ.
    rewrite -Hκ'0κ_n'κ'.
    { by intros ?%lft_intersect_static_L. }
    rewrite Hκ'0κ_n'κ.
    
    (*{ intros Hcontra.
      rewrite Hcontra in Hκ0κ'_nκ.
      apply Hκ0.
      rewrite lft_intersect_iter_static in Hκ0κ'_nκ.
      by eapply lft_intersect_static_L. }*)
    rewrite -Hκ'0κ_n'κ'.
    rewrite -Hκ0κ'_nκ.
    apply lft_syntactic_intersect_mono.
    exists (κ ⊓ κ').
    apply lft_syntactic_intersect_mono.
    apply lft_intersect_mono.
    rewrite Pos_iter_op_add; last apply lft_intersect_assoc.
  exists n%positive, n', κ0.
  simpl.
  split=>//.
  rewrite Pos_iter_op_add; last apply lft_intersect_assoc.
  rewrite -Hκ0κ'_nκ.
  destruct (decide (n ≤ n')%positive) as [Hn_n'|Hn_n'];
    [apply Pos.le_lteq in Hn_n' as [Hn_n' |  <-]|].
  { 
    exists (*n')*)n'%positive, (*(Pos.iter_op lft_intersect n κ)*)κ0.
    repeat split=>//.
    (* { intros Hcontra.
      rewrite Hcontra in Hκ0κ'_nκ.
      apply Hκ0.
      rewrite lft_intersect_iter_static in Hκ0κ'_nκ.
      by eapply lft_intersect_static_L. } *)
    { simpl.
      apply Plt_sum in Hn_n' as [z ->].
       rewrite Pos_iter_op_add; last apply lft_intersect_assoc.
       eauto.
     apply lft_incl_syntactic_refl. }
    { rewrite -Hκ'0κ_n'κ'.
      apply Plt_sum in Hn_n' as [z ->].
      rewrite Pos_iter_op_add; last apply lft_intersect_assoc.
      rewrite -Hκ0κ'_nκ.
      rewrite -Hκ'0κ_n'κ'.
      rewrite Hκ'0


  { exists (*n')*)n'%positive, (*(Pos.iter_op lft_intersect n κ)*)κ'.
    repeat split=>//.
    { intros Hcontra.
      rewrite Hcontra in Hκ'0κ_n'κ'.
      apply Hκ'0.
      rewrite lft_intersect_iter_static in Hκ'0κ_n'κ'.
      by eapply lft_intersect_static_L. }
    { rewrite -Hκ'0κ_n'κ'.
      apply Plt_sum in Hn_n' as [z ->].
      rewrite Pos_iter_op_add; last apply lft_intersect_assoc.
      rewrite -Hκ0κ'_nκ.
      rewrite Hκ'0κ_n'κ'.
      rewrite Pos_iter_op_add; last apply lft_intersect_assoc.
      rewrite Hκ.
      apply lft_incl_syntactic_refl. }
    { 

  destruct (decide (n ≤ n')%positive).

  right.
  destruct (decide (n ≤ n')).

  exists (*n')*)n%positive, (*(Pos.iter_op lft_intersect n κ)*)κ.
  repeat split=>//.
  { intros Hcontra.
    rewrite Hcontra in Hκ0κ'_nκ.
    apply Hκ0.
    rewrite lft_intersect_iter_static in Hκ0κ'_nκ.
    by eapply lft_intersect_static_L. }
  { simpl.
    apply lft_incl_syntactic_refl. }
  { rewrite -Hκ0κ'_nκ.
    destruct (decide (n ≤ n')).
    rewrite -(lft_intersect_iter_static n) in Hcontra.
    apply Hκ0.
    eapply pean
    apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.


  admit.
  { 
  { 


    
       rewrite 
    assert (κ'0 = static).
    { destruct n0; first done.
      rewrite -(Nat.pred_succ (S n0)) in Hκ'0κ_n'κ'.
      rewrite -Hn0 in Hκ'0κ_n'κ'.
      rewrite Succ
      rewrite -Pos_iter_op_iter' in Hκ'0κ_n'κ'.
      rewrite -Pos_iter_op_iter' in Hκ'0κ_n'κ'.
     rewrite -(Nat.pred_succ n0) in Hκ'0κ_n'κ'.
    rewrite -(Nat.pred_succ n0) in Hκ'0κ_n'κ'.
      rewrite 

    rewrite -(Nat.pred_succ n0) in Hκ'0κ_n'κ'.
    rewrite -Hn0 in Hκ'0κ_n'κ'.
    rewrite -Pos_iter_op_iter' in Hκ'0κ_n'κ'.
    rewrite Hn0 in Hκ'0κ_n'κ'.
    change n0 with (Nat.pred (Pos.of_nat n0)) in Hκ'0κ_n'κ'.
    assert (κ'0 = static).
    { destruct n0; first done.
      rewrite 
    rewrite -lft_intersect_iter_static in Hκ'0κ_n'κ'.
    rlft_intersect_
    rewrite lft_intersect_comm 
    apply SuccNat2Pos.inv in Hn0.
    rewrite Hn0 /= in Hκ'0κ_n'κ'.
    destruct n0; simpl in *.
    rewrite -Pos2Nat.inj_1 in Hκ'0κ_n'κ'.
      nat_of_pos_inj
    { apply nat_of_pos_inj in Hn0. ssert (n' = 1%positive) by lia.
    pose proof (Pos2Nat.is_succ (n' * n)%positive).
    destruct (Pos.succ_pred_or n') as [->| Hneq].
    { rewrite -Hn'eq in Hκ'0κ_n'κ'.

    destruct (decide (κ'0 = static)) as [->|Hκ0].
    { rewrite left_id in Hκ'0κ_n'κ'.
      

    right.
    
    
    pose proof (lft_incl_syntactic_anti_symm _ _ Hκ'_κ'0 (lft_incl_syntactic_static _)) as <-.
    rewrite !lft_intersect_iter_static; auto. } *)

Lemma new_syntactic_incl'_antisymm κ κ' :
  new_syntactic_incl' κ κ' -∗
  new_syntactic_incl' κ' κ -∗
  (κ ≡ static ∧ κ' ≡ static ∨
   ∃ (κ0 : lft), ⌜κ0 ≠ static ∧ κ ⊑₀ κ0 ∧ κ' ⊑₀ κ0⌝)%I.
Proof.
  iIntros ([κ0 [n [Hκ_κ0 ->]]]
           [κ'0 [n' [Hκ'_κ'0 ->]]]).
  iPureIntro.
  destruct (decide (κ0 = static)) as [->|Hκ0].
  { rewrite lft_intersect_iter_static in Hκ'_κ'0.
    pose proof (lft_incl_syntactic_anti_symm _ _ Hκ'_κ'0 (lft_incl_syntactic_static _)) as <-.
    rewrite !lft_intersect_iter_static; auto. }
  right.
  exists κ0.
  split; first done.
  split; first done.
  apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
  intros _ ? ?.
  eapply lft_incl_syntactic_trans; last done.
  apply lft_intersect_incl_syntactic_r.

  (*destruct (decide (κ'0 = static)) as [->|Hκ'0].
  { rewrite lft_intersect_iter_static in Hκ_κ0.
    pose proof (lft_incl_syntactic_anti_symm _ _ Hκ_κ0 (lft_incl_syntactic_static _)) as <-.
    done. }

  destruct (Pos.succ_pred_or n) as [->| Hneq].
  { simpl in *.
    exists κ'0.
    split; first done.
    split; last done.
    apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
    intros _ ? ?.
    eapply lft_incl_syntactic_trans; last done.
    apply lft_intersect_incl_syntactic_r. }
  destruct (Pos.succ_pred_or n') as [->| Hn'eq].
  { simpl in *.
    exists κ0.
    split; first done.
    split; first done.
    apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
    intros _ ? ?.
    eapply lft_incl_syntactic_trans; last done.
    apply lft_intersect_incl_syntactic_r. }
  pose proof (Hκ_κ0) as [κ1 Hκ0_κ1].
  pose proof (Hκ'_κ'0) as [κ'1 Hκ'0_κ'1].
  destruct (decide (κ1 = static)) as [->|Hκ1].
  { rewrite left_id in Hκ0_κ1.
    subst.
    exists (Pos.iter_op lft_intersect n' κ'0).
    split; first done.
    split; first by apply lft_incl_syntactic_refl.
    rewrite -Pos_iter_op_mul; last apply lft_intersect_assoc.
    rewrite Pos.mul_comm.
    rewrite Pos_iter_op_mul; last apply lft_intersect_assoc.
    apply Pos_iter_op_Proper; try apply _.
    apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
    intros _ ? ?.
    eapply lft_incl_syntactic_trans; last done.
    apply lft_intersect_incl_syntactic_r. }
  destruct (decide (κ'1 = static)) as [->|Hκ'1].
  { rewrite left_id in Hκ'0_κ'1.
    subst.
    exists (Pos.iter_op lft_intersect n κ0).
    split; first done.
    split; last by apply lft_incl_syntactic_refl.
    rewrite -Pos_iter_op_mul; last apply lft_intersect_assoc.
    rewrite Pos.mul_comm.
    rewrite Pos_iter_op_mul; last apply lft_intersect_assoc.
    apply Pos_iter_op_Proper; try apply _.
    apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
    intros _ ? ?.
    eapply lft_incl_syntactic_trans; last done.
    apply lft_intersect_incl_syntactic_r. }

  assert (κ1 ⊓ κ'1 = Pos.iter_op lft_intersect (Pos.pred n') κ'0 ⊓ Pos.iter_op lft_intersect (Pos.pred n) κ0).
  { enough ((κ1 ⊓ κ'1) ⊓ (κ0 ⊓ κ'0) = Pos.iter_op lft_intersect n' κ'0 ⊓ Pos.iter_op lft_intersect n κ0).
    { 
      rewrite -Hneq Pos.iter_op_succ in H3; last apply lft_intersect_assoc.
      rewrite -Hn'eq Pos.iter_op_succ in H3; last apply lft_intersect_assoc.
      rewrite (comm _ κ0) in H3.
      rewrite -(assoc _ κ'0) in H3.
      rewrite !(comm _ κ'0) in H3.
      rewrite !(comm _ κ0) in H3.
      rewrite -!assoc in H3.
      rewrite (assoc _ _ _ (κ0 ⊓ κ'0)) in H3.
      rewrite (assoc _ _ _ (κ'0 ⊓ κ0)) in H3.
      rewrite (comm _ κ'0 κ0) in H3.
      apply (inj (Inj := lft_intersect_inj_2 _) _) in H3.
      done. }
    rewrite -Hκ0_κ1 -Hκ'0_κ'1.
    rewrite -!assoc.
    f_equal.
    rewrite (comm _ κ'1).
    rewrite -assoc.
    f_equal.
    by rewrite (comm _ κ'0). }
  exists κ0.
  split; first done.
  split; first done.


    congruence.

  rewrite -Hneq Pos.iter_op_succ in Hκ'_κ'0; last apply lft_intersect_assoc.
  rewrite -Hn'eq Pos.iter_op_succ in Hκ_κ0; last apply lft_intersect_assoc.
  exists ((κ1 ⊓ κ'1)).
   split.
  { intros ?. apply Hκ1.
    by eapply lft_intersect_static_L. }
 split


     intros Hcontra.
      apply ft_intersect_iter_static in Hcontra.

  }

  exists ((κ1 ⊓ κ'1)).
  split.
  { intros ?. apply Hκ0.
    by eapply lft_intersect_static_L. }
  exists (κ1, κ'1).
  rewrite
    assert (∀ n κ κ', Pos.iter_op lft_intersect n (κ ⊓ κ') = (Pos.iter_op lft_intersect n κ) ⊓ (Pos.iter_op lft_intersect n κ')) as Hassoc.
    { clear.
      intros n κ κ'.
      do 3 (rewrite Pos_iter_op_iter; last by apply lft_intersect_assoc).
      by rewrite -Nat_iter_inj. }

  assert (Pos.iter_op lft_intersect n (κ1 ⊓ κ0) = Pos.iter_op lft_intersect n κ1 ⊓ κ'1 ⊓ κ'0).
  { rewrite Hκ0_κ1.
    rewrite -assoc.
    rewrite Hκ'0_κ'1.
    repeat (rewrite Pos_iter_op_iter'; last apply lft_intersect_assoc).
    rewrite Nat_iter_inj.
    rewrite right_id.
    repeat (rewrite -Pos_iter_op_iter'; last apply lft_intersect_assoc).
    apply Pos_iter_op_Proper; try apply _.
    done. }
  rewrite -assoc in H3.
  assert (Pos.iter_op lft_intersect n κ0 = Pos.iter_op lft_intersect n κ1 ⊓ κ'1 ⊓ κ'0).
  assert (Pos.iter_op lft_intersect (n * n') κ'0 = Pos.iter_op lft_intersect n κ1 ⊓ κ'1 ⊓ κ'0).
  { rewrite Pos_iter_op_mul; last by apply lft_intersect_assoc. congruence. }
  clear H3.
   rewrite -{2}Hneq in H4.
   rewrite Pos.iter_op_succ in H4; last apply lft_intersect_assoc.
   rewrite Pos_iter_op_mul in H4; last apply lft_intersect_assoc.
   rewrite (comm _ κ'0) in H4.
   pose proof H4.
     apply (inj (Inj := lft_intersect_inj_2 _) _) in H5.
     subst.

  exists ((κ0 ⊓ κ'0)).
  split.
  { intros ?. apply Hκ0.
    by eapply lft_intersect_static_L. }
  split.
  { eapply lft_incl_syntactic_trans; first done.
  rewrite -Hneq -Hn'eq.
  repeat (rewrite Pos.iter_op_succ; last apply lft_intersect_assoc).
  


  pose proof (Hκ_κ0) as [κ1 Hκ0_κ1].
  pose proof (Hκ'_κ'0) as [κ'1 Hκ'0_κ'1].
  rewrite -Hκ0_κ1.
  rewrite -Hκ'0_κ'1.
  exists (κ1 
  assert (Pos.iter_op n (κ1
  assert (Pos.iter_op lft_intersect n (κ1 ⊓ κ0) = Pos.iter_op lft_intersect n κ1 ⊓ κ'1 ⊓ κ'0).
  
        assert (
  apply leibniz_equiv_iff.
  pose proof (Hκ_κ0) as [κ1 Hκ0_κ1].
  pose proof (Hκ'_κ'0) as [κ'1 Hκ'0_κ'1].
  rewrite -Hκ0_κ1.
  rewrite -Hκ'0_κ'1.
  assert (Pos.iter_op lft_intersect n (κ1 ⊓ κ0) = Pos.iter_op lft_intersect n κ1 ⊓ κ'1 ⊓ κ'0).
  { rewrite Hκ0_κ1.
    rewrite -assoc.
    rewrite Hκ'0_κ'1.
    repeat (rewrite Pos_iter_op_iter'; last apply lft_intersect_assoc).
    rewrite Nat_iter_inj.
    rewrite right_id.
    repeat (rewrite -Pos_iter_op_iter'; last apply lft_intersect_assoc).
    apply Pos_iter_op_Proper; try apply _.
    done. }
  assert (Pos.iter_op lft_intersect (n * n') κ'0 = Pos.iter_op lft_intersect n κ1 ⊓ κ'1 ⊓ κ'0).
  { rewrite Pos_iter_op_mul; last by apply lft_intersect_assoc. congruence. }
  destruct (Pos.succ_pred_or n) as [->| Hneq].
  { simpl in *.
    rewrite Pos.mul_1_l in H4.
   destruct (Pos.succ_pred_or n') as [->| Hn'eq].
   { simpl in *.
     rewrite -{1}(left_id _ _ κ'0) in H4.
     apply (inj (Inj := lft_intersect_inj_2 _) _) in H4.
     symmetry in H4.
     pose proof (lft_intersect_static_L _ _ H4) as ->.
     rewrite left_id in H4; subst.
     by rewrite !left_id. }
   rewrite -Hn'eq in H4.
   rewrite Pos.iter_op_succ in H4; last apply lft_intersect_assoc.
   rewrite (comm _ κ'0) in H4.
   pose proof H4.
     apply (inj (Inj := lft_intersect_inj_2 _) _) in H5.
     subst.
   (*destruct (Pos.succ_pred_or (Pos.pred n')) as [Hn''eq| Hn''eq].
   rewrite Hn''eq in H5.*)
   rewrite H3 in Hκ0_κ1.
   rewrite -H5 in Hκ0_κ1.
   rewrite -{2}Hn'eq in Hκ0_κ1.
   simpl in *.
   (*rewrite Hn''eq in Hκ0_κ1.*)
   simpl in *.
   (*rewrite Hn''eq in H4.*)
   simpl in *.
   rewrite Pos_iter_op_succ.
   rewrite -Hn'eq in H4.
   simpl in *.
   
   subst.
    f_equal.

     


     congruence.
     eapply inj in H4.
    rewrite -H3 in H4.
    apply inj.
  destruct ().
  rewrite Hκ0_κ1.
    rewrite -assoc.
    rewrite Hκ'0_κ'1.
    repeat (rewrite Pos_iter_op_iter'; last apply lft_intersect_assoc).
    rewrite Nat_iter_inj.
    rewrite right_id.
    repeat (rewrite -Pos_iter_op_iter'; last apply lft_intersect_assoc).
    apply Pos_iter_op_Proper; try apply _.
    done. }

   apply Pos_iter
    rewrite Nat_iter_comm.
    rewrite right_id.
    apply Nat_iter_inj.
    repeat (rewrite -Pos_iter_op_iter'; last apply lft_intersect_assoc).
    rewrite -Pos_iter_op_iter'; last apply lft_intersect_assoc.
    rewrite 
    rewrite Pos_iter_op_iter'; last apply lft_intersect_assoc.
    rewrite Pos_iter_op_iter'; last apply lft_intersect_assoc.
    rewrite -Nat_iter_swap.
    rewrite -Nat_iter_assoc_2.
    rewrite -Nat_iter_comm.
    rewrite -Nat_iter_inj.
    rewrite Nat_iter_swap.
    rewrite Nat_iter_assoc_.
    rewrite -Nat_iter_assoc.
  assert (Pos.iter_op lft_intersect (n' * n) κ'0 ⊑₀ κ0).
  { rewrite Pos_iter_op_mul; last by apply lft_intersect_assoc.
    eapply lft_incl_syntactic_trans; last done.
    apply Pos_iter_op_Proper; try apply _.
    apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
    intros _ ? ?.
    eapply lft_incl_syntactic_trans; last done.
    apply lft_intersect_incl_syntactic_r. }
  assert (Pos.iter_op lft_intersect (n * n') κ'0 ⊑₀ Pos.iter_op lft_intersect (n' * n) κ0).
  { rewrite Pos_iter_op_mul; last by apply lft_intersect_assoc.
    eapply (lft_incl_syntactic_trans _ (Pos.iter_op lft_intersect n κ0)).
    { apply Pos_iter_op_Proper; try apply _.
      done. }

    done. }
  assert (Pos.iter_op lft_intersect (n' * n) κ0 ⊑₀ Pos.iter_op lft_intersect n' κ'0).
  { rewrite Pos_iter_op_mul; last by apply lft_intersect_assoc.
    apply Pos_iter_op_Proper; try apply _.
    done. }
    apply Pos

    
    done. *)
Qed.

(*
    ∃ n κ'0 κ'1, ⌜(*κ'0 ≠ static ∧ *)κ'0 ⊑₀ κ'1 ∧ κ' = Pos.iter_op lft_intersect n κ'1⌝
      (*new_syntactic_incl' κ'0 κ'*) ∧
      (∀ n' κ'' (*(_ : κ'' ≠ static)*)
        (_ : Pos.iter_op lft_intersect n' κ' ⊑₀ κ''),
          (*(Hκ : new_syntactic_incl' κ' κ''),*)
             ∃ κ''1, ⌜κ'0 ⊑₀ κ''1 ∧ κ'' = Pos.iter_op lft_intersect (n' * n) κ''1⌝
             (*new_syntactic_incl' κ'0 (*(Pos.iter_op n' κ''*)(*κ''*)(Pos.iter_op lft_intersect (proj1 Hκ) κ'*)) ∧
             R κ'0
  )%I.

*)
Definition atomic_incl (*n *)κ κ' : iProp Σ :=
  (
    ⌜(*κ ≠ static ∧ *)κ ⊑₀ κ'⌝ ∧
    ∀ n0 κ'0 (_ : Pos.iter_op lft_intersect (n0(* * n*))%positive κ' ⊑₀ κ'0),
      ∃ n'0 κ0, ⌜(*(n'0 ≤ n0)%positive ∧ *)κ ⊑₀ κ0 ∧
                Pos.iter_op lft_intersect n'0 κ'0 = Pos.iter_op lft_intersect ((*n'0 * *)n0(*n0 * n*))%positive κ0⌝
  )%I.
Axiom lft_intersect_cross_split :
  ∀ (p a b c d : lft),
  a ⊓ b = p →
  c ⊓ d = p →
  ∃ (ac ad bc bd : lft),
    ac ⊓ ad = a ∧
    bc ⊓ bd = b ∧
    ac ⊓ bc = c ∧
    ad ⊓ bd = d.

(*Lemma atomic_incl_antisymm n κ n' κ' :
  atomic_incl n κ κ' -∗
  atomic_incl n' κ' κ -∗
  (κ ≡ static ∧ κ' ≡ static ∨
   ∃ (κ0 : lft), ⌜κ0 ≠ static ∧
                  Pos.iter_op lft_intersect n κ ⊑₀ κ0 ∧
                  Pos.iter_op lft_intersect n' κ' ⊑₀ κ0⌝)%I.
Proof.
  iIntros ([Hκ_κ' Hκ'] [Hκ'_κ Hκ]).
  (* iIntros ([κ0 [Hκ_κ0 ->]]
           [κ'0 [Hκ'_κ'0 ->]]).*)
  iPureIntro.
  destruct (decide (κ = static)) as [->|Hκ0].
  { pose proof (lft_incl_syntactic_anti_symm _ _ Hκ_κ' (lft_incl_syntactic_static _)) as <-.
    auto. }
  right.
  exists κ.
  split; first done.
  split; apply lft_incl_syntactic_refl. 
  apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
  intros _ ? ?.
  eapply lft_incl_syntactic_trans; last done.
  apply lft_intersect_incl_syntactic_r.*)

Lemma lft_intersect_incl_atomic_l (*n*) κ κ' : atomic_incl (*n*) κ κ -∗ atomic_incl (*n*) (κ ⊓ κ') κ.
Proof.
  iIntros ([_ Hκ]).
  iSplit; first by (iPureIntro; apply lft_intersect_incl_syntactic_l).
  iIntros (n0 κ'0 Hincl).
  pose proof (Hκ _ _ Hincl) as [κ0 [n'0 (*[Hn'0 *)[Hκ0 Heq](*]*)]].
  iExists κ0, n'0.
  repeat iSplit; iPureIntro=>//.
  eapply lft_incl_syntactic_trans; last done.
  apply lft_intersect_incl_syntactic_l.
Qed.

Lemma one_is_atomic κ : (1).[κ] -∗ ⌜∀ n n' κ', κ' ≠ static → (Pos.iter_op lft_intersect n κ ⊑₀ Pos.iter_op lft_intersect n' κ' → (n' ≤ n)%positive)⌝%I.
Proof.
  iIntros "Hκ" (n n' κ' Hκ'_static Hcontra).
  destruct (decide (n < n')%positive) as [Hn_n'|?%Pos.le_nlt]; last done.
  destruct (Pos.succ_pred_or n')%positive as [->|Hn'_succ]; first lia.
  rewrite -Hn'_succ in Hcontra.
  rewrite -(Qp_mult_div_r 1%Qp n).
  rewrite Qp_mult_comm.
  rewrite lft_tok_mul_intersect_iter.
  rewrite Pos.iter_op_succ in Hcontra; last apply lft_intersect_assoc.
  destruct Hcontra as [κ0 Hcontra].
  rewrite -Hcontra.
  rewrite -lft_tok_sep.
  iDestruct "Hκ" as "[_ Hκ']".
  rewrite -lft_tok_sep.
  (* Pos.pred n + n = 1 *)
  rewrite -lft_tok_mul_intersect_iter.
  rewrite -lft_tok_fractional.
  clear Hcontra.
  iDestruct (lft_tok_valid with "Hκ'") as "[%|%]"; [done|rename H3 into Hcontra].
  clear -Hn'_succ Hcontra Hn_n'.
  setoid_rewrite frac_valid' in Hcontra.
  simpl in Hcontra.
  field_simplify in Hcontra=>//.
  apply Pos2Z.pos_lt_pos in Hn_n'.
  replace (1 / 1)%Qc with 1%Qc in Hcontra; last by field_simplify_eq.
  replace (1 / 1)%Qc with 1%Qc in Hcontra; last by field_simplify_eq.
  rewrite Pos2Z.inj_pred in Hcontra; last by lia.
  assert ((Z.pred (Z.pos n') + 1)%Qc = (Z.pos n')%Qc) as Heq.
  { rewrite -Z2Qc_inj_1. rewrite -Z2Qc_inj_add.
    apply Z2Qc_inj_iff.
    lia. }
  rewrite Heq in Hcontra.
  replace (Z.pos n') with (Z.pos n + (Z.pos n' - Z.pos n))%Z in Hcontra; last by lia.
  rewrite !Z2Qc_inj_add in Hcontra.
  rewrite (Fdiv_def Qcft) /= in Hcontra.
  rewrite Qcmult_plus_distr_l in Hcontra.
  rewrite Qcmult_inv_r in Hcontra; last done.
  exfalso.
  eapply Qclt_not_le; last by apply Hcontra.
  apply Qclt_minus_iff.
  assert (1 + (Z.pos n' + (- Z.pos n)%Z) * / Z.pos n + - (1) = (Z.pos n' + (- Z.pos n)%Z) * / Z.pos n) as ->; first by field.
  apply Qcmult_pos_pos; last done.
  rewrite -Z2Qc_inj_0.
  rewrite -Z2Qc_inj_add.
  rewrite -Z2Qc_inj_lt.
  lia.
  (*rewrite Z.add_opp_r.
  
  apply Z.lt_0_sub.
  
  field_simplify.
  lia.
  omega.
  
  apply Z2Qc_inj_lt.
  simpl.
  assert (
  simpl.
  lia.
  
  
  field.
  simpl.
  field_simplify; last done.
  
  simpl.
  apply Qcplus_pos_pos.
  done.

  omega.
  lia.
  replace ( / 1)%Qc with 1%Qc in Hcontra; last by field_simplify_eq.
  field.
  field_simplify in Hcontra; last done.
  replace (1 / 1)%Qc with 1%Qc in Hcontra; last by field_simplify_eq.
  rewrite -!Z2Qc_inj_add in Hcontra.
  rewrite 
  rewrite Qcmult_plus_distr_l in Hcontra.
  rewrite Z2Q
  rewrite Z.div_add_distr_l in Hcontra.
  lia.
  field_simplify in Hcontra.
  lia.
  field_simplify in Hcontra.
    rewrite rewrite -Z2Qc_inj. apply Zlia.
    in Hcontra; last first.
  simpl in Hcontra.
 e
  ipply Z2Qc_inj_lrewrite Hn'_succ in e in Hcontra.
 s
  field_simplify in Hcontra.
  ring in Hcontra.
  replace (Z.pos (Pos.pred n'))) with (Z.pos n + (Z.pos n' - Z.pos n - 1))%Z in Hcontra; last by lia.
$  pose proof (Z_of_nat_complete 
  
  lia.
  simpl in *.
  replace (1 / 1)%Qc with 1%Qc in Hcontra; last by field_simplify_eq.
  apply Z2Qc_inj_le in Hcontra.
  lia.
  
  rewrite 
  contradiction Hcontra.
  simpl.
  
  field_simplify.
  by apply Qp_not_plus_q_ge_1 in Hcontra.*)
Qed.

Lemma positive_wf : wf Pos.lt.
Proof.
  apply (well_founded_lt_compat _ Pos.to_nat).
  intros.
  lia.
Qed.

(*Instance lft_incl_syntactic_dec κ κ' : Decision (κ ⊑₀ κ').
Proof with (auto using lft_intersect_assoc, lft_incl_syntactic_refl).
  destruct (decide (κ ⊓ κ = κ' ⊓ κ')) as [Heq| Heq].
  { left.
    pose proof (lft_intersect_cross_split _ _ _ _ _ eq_refl Heq) as
      [ac[ad[bc[bd ((*<-*)Ha & Hb & (*<-*)Hc & (*<-*)Hd)]]]].
    { assert (ac ⊓ bc ⊓ bd = ad ⊓ bd ⊓ bd) as Hx by congruence.
      assert (ac ⊓ (bc ⊓ bd) = ac ⊓ (ac ⊓ ad)) as Hy by congruence.
      rewrite -{1}Hc. rewrite -{1}Ha. apply lft_intersect_mono...

      rewrite -assoc in Hx.
      rewrite Hb in Hx.
      
      enough (bc ⊓ bc ⊑₀ ad ⊓ bd).

    pose proof (lft_intersect_cross_split _ _ _ _ _ eq_refl Heq) as Hsplit.
    { 

    destruct (decide ()).
*)

(*Lemma lft_incl_syntactic_wf : wf (strict (lft_incl_syntactic)).
Proof with (auto using lft_intersect_assoc).
  rewrite /wf.
  intros κ.
  eapply (Acc_ind (R := strict (flip lft_incl_syntactic))).
  destruct (decide (κ = static)) as [->|Hκ_static].
  { constructor.
    intros κ Hκ_static.
    simpl in *.
    destruct Hκ_static as [A B].
    contradiction B.
    simpl in *.
    by apply lft_incl_static.

  split; first done.
  simpl.
  eapply Acc_ind.
  eapply Acc_ind.
  eapply Morphisms_Prop.Acc_rel_morphism.
  apply Acc_ind.
  intros a' Hy.
  eapply Acc_ind.
  admit.
  apply Acc_ind.
  eapply acc_lt_rel.
  apply well_founded_inv_lt_rel_compat.
  apply well_founded_inv_lt_rel_compat.
  apply well_founded_idn.
  constructor.
  apply well_f
Proof.

Lemma lft_intersect_iter_op_eq n κ κ' :
  Pos.iter_op lft_intersect n κ = Pos.iter_op lft_intersect n κ' →
  κ = κ'.
Proof with (auto using lft_intersect_assoc).
  assert (∀ n κ κ', Pos.iter_op lft_intersect n (κ ⊓ κ') = (Pos.iter_op lft_intersect n κ) ⊓ (Pos.iter_op lft_intersect n κ')) as Hassoc.
  { clear.
    intros n κ κ'.
    do 3 (rewrite Pos_iter_op_iter; last by apply lft_intersect_assoc).
    by rewrite -Nat_iter_inj. }
  revert κ κ'.
  induction n as [|n IHn] using Pos.peano_ind; first done.
  intros κ κ'.
  destruct (decide (κ' = static)) as [->|Hκ'_static].
  { rewrite lft_intersect_iter_static.
    rewrite Pos.iter_op_succ...
    intros Hκ_static.
    by eapply lft_intersect_static_L. }
  destruct (decide (κ = static)) as [->|Hκ_static].
  { rewrite lft_intersect_iter_static.
    rewrite Pos.iter_op_succ...
    intros Hκ_static.
    symmetry.
    by eapply lft_intersect_static_L. }
  rewrite !Pos.iter_op_succ...
  destruct (Pos.succ_pred_or n)%positive as [->|Hn_succ].
  { simpl in *.
    clear IHn. 
    intros Hκ.
    pose proof (lft_intersect_cross_split _ _ _ _ _ eq_refl Hκ) as
      [ac[ad[bc[bd ((*<-*)Ha & Hb & (*<-*)Hc & (*<-*)Hd)]]]].
    assert (κ ⊓ κ' = κ' ⊓ κ) as Hz1 by apply lft_intersect_comm.
    rewrite -{1}Hb -{2}Hd in Hz1.
    rewrite !assoc in Hz1.
    apply (inj (flip lft_intersect _)) in Hz1.
    assert (κ ⊓ κ' = κ' ⊓ κ) as Hz2 by apply lft_intersect_comm.
    rewrite -{1}Ha -{2}Hc in Hz2.
    rewrite !(comm _ ac) !assoc in Hz2.
    apply (inj (flip lft_intersect _)) in Hz2.
    assert (κ ⊓ κ' = κ' ⊓ κ) as Hz4 by apply lft_intersect_comm.
    rewrite -{1}Hb -{2}Hc in Hz4.
    rewrite !(comm _ bc) !assoc in Hz4.
    apply (inj (flip lft_intersect _)) in Hz4.
    assert (κ ⊓ κ' = κ' ⊓ κ) as Hz5 by apply lft_intersect_comm.
    rewrite -{1}Ha -{2}Hd in Hz5.
    rewrite !(comm _ ad) !assoc in Hz5.
    apply (inj (flip lft_intersect _)) in Hz5.
    (* assert (1/2 ≤ 3/4)%Q.
    { Require Import Lqa.
      by field_simplify.
      try nra. 
      try lra.
      field_simplify; try done.
      psatz Q 1. }*)
    assert (bc ⊓ bc = ad ⊓ ad) as Hz6.
    { apply (inj (lft_intersect κ)).
      rewrite assoc Hz1 (comm _ _ bc) !assoc (comm _ bc).
      congruence. }
    assert (ac ⊓ ac = bd ⊓ bd) as Hz8.
    { apply (inj (lft_intersect κ)).
      rewrite assoc Hz5 (comm _ _ ac) !assoc (comm _ ac).
      congruence. }
    assert (κ ⊓ κ = κ ⊓ κ').
    { rewrite -{1}Ha.
      apply (inj (lft_intersect κ)).
      
      
    assert ((ac ⊓ bc) ⊓ (bc ⊓ bd) = (ac ⊓ bc) ⊓ (ac ⊓ ad)) as Hz9 by congruence.
    rewrite {1}(comm _ ac bc) in Hz9.
    rewrite -assoc in Hz9.
    rewrite (assoc _ ac ac) in Hz9.
    rewrite Hz8 in Hz9.

    (*assert ((bc ⊓ bc) ⊓ (bc ⊓ bc) ⊓ (bc ⊓ bc)*)
    assert ((ac ⊓ ac) ⊓ 
    assert (bc ⊓ ad = ad ⊓ ad) as Hz7.
    { apply (inj (lft_intersect bc)).
      rewrite (assoc _ bc bc).
      rewrite (comm _ bc ad).
      rewrite -Hz6.
      rewrite (comm _ bc (_ ad bc)).
      rewrite (assoc _ _ _ bc).

      rewrite -Hz6.
      f_equal.
      apply (inj (bc ⊓ ad)).
      apply (inj (lft_intersect κ)).
      rewrite assoc Hz1 (comm _ _ ad) !assoc (comm _ ad).
      congruence. }
      by f_equal.
      by rewrite (comm _ bc). }
      congruence.
      (lft_intersect (κ ⊓ κ))).

    (* https://coq.inria.fr/refman/addendum/nsatz.html#more-about-nsatz *)
    Print OrderedRing.SOR.
    
    assert (κ' ⊓ κ' ⊓ κ = κ' ⊓ κ' ⊓ ) as Hz6 by congruence.
    rewrite {1}(comm _ κ κ') in Hz6.
    rewrite -!assoc in Hz6.
    rewrite -{1}Hz1 in Hz6.
    rewrite -{1}Hz1 in Hz6.
    rewrite lft_interset_comm in Hz6.

    rewrite -{1}Hb -{1}Hd in Hz4.
    rewrite -Hc in Hz1.
    rewrite -Ha in Hz1.

    assert ((κ ⊓ κ) ⊓ κ' = (κ' ⊓ κ) ⊓ κ) as Hz3; first by (rewrite (comm _ _ κ') -!assoc).
    rewrite -{1}Ha in Hz3.
    rewrite -Hb in Hz3.
      by auto using lft_intersect_assoc, lft_intersect_comm.
    destruct (decide (κ = κ')); first done.
    assert (∀ κ0, ¬(κ ⊑₀ κ0)).
  } 
  intros Hκ.

  pose proof (lft_intersect_cross_split _ _ _ _ _ eq_refl Hκ) as
    [ac[ad[bc[bd ((*<-*)Ha & Hb & (*<-*)Hc & (*<-*)Hd)]]]].
  destruct (Pos.succ_pred_or n)%positive as [->|Hn_succ].
  { simpl in *.
    clear IHn. 
    assert (κ ⊓ κ' = κ' ⊓ κ) as Hz1 by apply lft_intersect_comm.
    rewrite -{1}Hb -{2}Hd in Hz1.
    rewrite !assoc in Hz1.
    apply (inj (flip lft_intersect _)) in Hz1.
    assert (κ ⊓ κ' = κ' ⊓ κ) as Hz2 by apply lft_intersect_comm.
    rewrite -{1}Ha -{2}Hc in Hz2.
    rewrite !(comm _ ac) !assoc in Hz2.
    apply (inj (flip lft_intersect _)) in Hz2.
    rewrite -Hc in Hz1.
    rewrite -Ha in Hz1.

    rewrite -{1}Ha -{1}Hc in Hκ.

    rewrite -{1}Ha -{2}Hc in Hz1.
    rewrite !(comm _ ac) !assoc in Hz1.
    apply (inj (flip lft_intersect _)) in Hz1.
    { rewrite -{1}Ha.
      rewrite -{1}Hb.
      rewrite -{1}Hd.
      rewrite -{1}Ha.
    rewrite -{1}Ha -{1}Hc in Hκ.
    rewrite -{1}Hc 
    rewrite -Hb in Ha.
    rewrite -Hd in Hc.
  assert ().    
    

    congruence.
  subst κ κ'.
  rewrite !Hassoc in Hb Hd.


  assert (bc ⊓ bd ⊓ 
  destruct (decide (Pos.iter_op lft_intersect n ad = Pos.iter_op lft_intersect n bc)) as [Heq|Hcontra].
  { pose proof (IHn _ _ Heq). congruence. }
  subst.
  assert (Pos.iter_op lft_intersect n ac ⊓ Pos.iter_op lft_intersect n ad ≠ Pos.iter_op lft_intersect n ac ⊓ Pos.iter_op lft_intersect n bc) as Hcontra'.
  { by intros ?%(inj (lft_intersect _)). }
  clear Hcontra.
  rewrite -!Hassoc -Hb -Hd in Hcontra'.
  assert (bc ≠ ad) as Hcontra by congruence.
  clear Hcontra'.
  { intros ->.  congruence. %(inj (flip lft_intersect _)).
  assert ((bc ⊓ bd) ⊓ (ad ⊓ bd) = (Pos.iter_op lft_intersect n κ') ⊓ (Pos.iter_op lft_intersect n κ)) as Hz by congruence.
  assert ((bc ⊓ bd) ⊓ (ad ⊓ bd) = (Pos.iter_op lft_intersect n κ') ⊓ (Pos.iter_op lft_intersect n κ)) as Hz by congruence.
  rewrite -Ha -Hc !Hassoc in Hz.
  rewrite -Ha in Hb.
  rewrite -Hc in Hd.
  destruct (decide (Pos.iter_op lft_intersect n bc = Pos.iter_op lft_intersect n bc)) as [->|Hcontra].
  { congruence. }
  rewrite !Hassoc in Hb Hd.
  rewrite H
  rewrite -Hc in Hκ.
e subst κ' κ.
      pose proof (lft_intersect_cross_split _ _ _ _ _ eq_refl Hcontra) as

}

Lemma lft_intersect_iter_op_le n κ κ' :
  Pos.iter_op lft_intersect n κ ⊑₀ Pos.iter_op lft_intersect n κ' →
  κ ⊑₀ κ'.
Proof with (auto using lft_intersect_assoc).
  revert κ κ'.
  induction n using Pos.peano_ind; first done.
  intros κ κ'.
  destruct (decide (κ' = static)) as [->|Hκ'_static].
  { intros _; by apply lft_incl_syntactic_static. }
  destruct (decide (κ = static)) as [->|Hκ_static].
  { rewrite lft_intersect_iter_static.
    intros Hstatic.
    pose proof (lft_incl_syntactic_anti_symm _ _ Hstatic (lft_incl_syntactic_static _)) as ->.
    rewrite Pos.iter_op_succ...
    by apply lft_intersect_incl_syntactic_l. }
  rewrite !Pos.iter_op_succ...
  intros Hκ_κ0.
  destruct Hκ_κ0 as [κ0 Hκ_κ0].
  destruct (decide (κ0 = static)) as [->|Hκ0_static].
  { rewrite left_id in Hκ_κ0.

  pose proof (lft_intersect_cross_split _ _ _ _ _ eq_refl Hκ_κ0) as
    [ac[ad[bc[bd ((*<-*)Ha & Hb & (*<-*)Hc & (*<-*)Hd)]]]].
  des



  - done.*)

Lemma one_is_atomic' κ' :
  κ' ≠ static →
  (1).[κ'] -∗
  ⌜∀ n n' κ,
  (Pos.iter_op lft_intersect n κ ⊑₀ Pos.iter_op lft_intersect n' κ' →
   ∃ n0 κ0, (*Pos.iter_op lft_intersect n *)κ ⊑₀ Pos.iter_op lft_intersect n0 κ0 ∧
            Pos.iter_op lft_intersect (n * n0) κ0 (*⊑₀*)= Pos.iter_op lft_intersect n' κ' ∧
            ((*n * n0*)n' ≤ n * n0)%positive)⌝%I.
Proof.
  iIntros (Hκ'_static) "Hκ'".
  iIntros (n n' κ Hcontra).
  (*set (ind := well_founded_ind positive_wf).*)
  iInduction n as [n Hn] "IH" using (well_founded_ind positive_wf) forall (κ κ' (*n *)n' (*Hκ'0_static*) Hκ'_static Hcontra) "Hκ'".
  destruct (decide (κ = static)) as [->|Hκ_static].
  { rewrite lft_intersect_iter_static in Hcontra.
    iExists n'%positive, static.
    rewrite !lft_intersect_iter_static.
    repeat (iSplit=>//); iPureIntro=>//; first by apply lft_incl_syntactic_refl.
    by pose proof (lft_incl_syntactic_anti_symm _ _ Hcontra (lft_incl_syntactic_static _)) as <-.
    (*rewrite -{1}(Pos.mul_1_l n').*)
    (*apply Pos.mul_le_mono_r.*)
    (*lia.*) nia. }
  (*destruct (Pos.succ_pred_or n)%positive as [->|Hn_succ].
  { iExists n'%positive, κ'.
    simpl in *.
    iPureIntro; repeat (split=>//); first by apply lft_incl_syntactic_refl. }*)
  destruct (decide (n < n')%positive) as [Hn'_n|[Hn'_n | ->]%Pos.le_nlt%Pos.le_lteq]; last first.
  { iExists 1%positive, κ'.
    repeat (iSplit=>//);
      iPureIntro; [(*apply lft_incl_syntactic_refl*)admit|rewrite Pos.mul_1_r; done|lia]. }
  { 
    destruct Hcontra as [κ0 Hκ_κ'].
    destruct (decide (κ0 = static)) as [->|Hκ0].
    { 
      rewrite -{2}(Qp_mult_div_r 1%Qp n').
      rewrite Qp_mult_comm.
      rewrite lft_tok_mul_intersect_iter.
      rewrite left_id in Hκ_κ'.
      rewrite Hκ_κ'.
      rewrite -lft_tok_mul_intersect_iter.
      rewrite -(Qp_mult_comm n).
      replace n with (n' + (n - n'))%positive; last lia.
      assert (((n' + (n - n'))%positive) = (n'%positive + (n - n')%positive)%Qp :> Qp) as ->.
      { apply Qp_eq.
        simpl.
        rewrite -Z2Qc_inj_add.
        apply Z2Qc_inj_iff.
        lia. }
      rewrite Qp_mult_plus_distr_l.
      rewrite Qp_mult_div_r.
      iDestruct (lft_tok_valid with "Hκ'") as "[%|%]";
        [done|rename H3 into Hcontra].
      by apply Qp_not_plus_q_ge_1 in Hcontra. }
    replace n with ((n - n') + n')%positive in Hκ_κ'; last by lia.
    rewrite Pos_iter_op_add in Hκ_κ'; last apply lft_intersect_assoc.
    pose proof (lft_intersect_cross_split _ _ _ _ _ eq_refl Hκ_κ') as
        [ac[ad[bc[bd ((*<-*)Ha & Hb & (*<-*)Hc & (*<-*)Hd)]]]].
    

    apply (inj (flip lft_intersect _)) in Hκ_κ'.
    
    rewrite Pos_iter_op_add in H
    
      rewrite lft_tok_fractional.
      rewrite 
      rewrite lft_tok_mul_intersect_iter.
      rewrite -lft_tok_sep.
      iDestruct "Hκ'" as "[? ?]".
        field_simplify.
      rewrite Z2Qc
      simpl in "Hκ'".

      rewrite Qp_mult_div_r.

    iExists 1%positive, κ'.
    repeat (iSplit=>//);
      iPureIntro; [(*apply lft_incl_syntactic_refl*)admit|rewrite Pos.mul_1_r; done|lia]. }
  (*assert (Npos n ≠ 0)%N as Hn_pos by lia.
  pose proof (N.pos_div_eucl_remainder n' (Npos n) Hn_pos) as Hlt.*)
  pose proof (Pdiv_eucl_remainder n' n) as Hlt.
  (* N.pos_div_eucl *)
  (* Pdiv_eucl *)
  simpl in *.
  pose proof (Pdiv_eucl_correct n' n) as Heucl.
  destruct (N.discr (Pdiv_eucl n' n).1) as [[n''q Heucln''q]|?]; last first.
  { destruct (Pdiv_eucl n' n) as [q r]. simpl in *. subst. lia. }
  destruct (N.discr (Pdiv_eucl n' n).2) as [[n''r Heucln''r]|Heucln''r]; last first.
  { destruct (Pdiv_eucl n' n) as [q r]. simpl in *. subst. simpl in *.
    rewrite N.add_0_r in Heucl.
    apply Npos_inj in Heucl as ->.
    iExists n''q.
    iExists κ'.
    repeat (iSplit=>//).
    { admit. }
    { iPureIntro.
      rewrite Pos.mul_comm.
      apply lft_incl_syntactic_refl. }
    iPureIntro; lia. }
    destruct (Pdiv_eucl n' n) as [q r]. simpl in *. subst. simpl in *.
  (*destruct (Pos.succ_pred_or n)%positive as [->|Hn_succ].
  { iExists n'%positive, κ'.
    simpl in *.
    iPureIntro; repeat (split=>//); first by apply lft_incl_syntactic_refl. }*)
  replace (N.pos (n''q * n) + N.pos n''r)%N with (N.pos (n''q * n + n''r)) in Heucl; last by lia.
  apply Npos_inj in Heucl as ->.
  assert (n''r < n)%positive as Hlt' by lia; clear Hlt; rename Hlt' into Hlt.
  assert (1 < n)%positive as Hlt1 by lia.
  assert (n - 1 < n)%positive as Hlt2 by lia.
  (*assert (n - n''r < n)%positive as Hn''r_lt by lia.
  replace n with ((n - n''r) + n''r)%positive in Hcontra at 1 by lia.*)
  replace n with ((n - 1) + 1)%positive in Hcontra at 1 by lia.
  repeat (rewrite Pos_iter_op_add in Hcontra; last apply lft_intersect_assoc).
  (* iPoseProof ("IH" $! _ Hlt) as "H".
  iPoseProof ("IH" $! _ Hn''r_lt) as "H2". *)
  iPoseProof ("IH" $! _ Hlt1) as "H1".
  iPoseProof ("IH" $! _ Hlt2) as "H2".
  simpl in *.

  iSpecialize ("H" $! κ κ' (*n''q*)n''r%positive Hκ'_static with "[%] Hκ'").
  { simpl.
    eapply lft_incl_syntactic_trans.
    admit. }
  


  iExists (Pos.succ n''r).

  rewrite Npos

    setoid_rewrite Hlt.
    subst.
    lia. }
  iExists n''.
  (* Key idea:
       In κ', every factor appears at most once.

       So k'^n' has exactly 0 or n' occurrences of each factor.

       κ^n has n * rank(κ)(κ0) occurrences of each factor κ0 of κ.

       Since n < n', it follows that for each factor κ0,
       rank(κ')(κ0) = 0 ∨ n * rank(κ)(κ0) ≥ n'.

       Thus, for each factor κ0,
       rank(κ')(κ0) = 0 ∨ rank(κ)(κ0) ≥ n' / n.

       Thus the minimal rank over all factors κ0 s.t. rank(κ')(κ0) ≠ 0 must be
       ≥ n' / n.

       Moreover, each rank must be an integer, so each rank should be ≥ the integer
       ceiling of n' / n.

       - n' ≤ n * ceil(n' / n), so that part is done.
       - Similarly, n ≤ n * ceil(n' / n), so Pos.iter_op lft_intersect (n * ceil(n' / n)) κ
         ≤ Pos.iter_op lft_intersect n κ, hence by transitivity that part is done
         (or the same thing with κ').
       - Finally, since all the factors of κ are at least of rank ceil(n' / n''), we should
         be able to construct κ0 by multiplying all of those factors.  This is the
         part that may be tough to prove and should *probably* require using (1).[κ']...

         ...But actually, it might not?

         No, I think it does.  If we just used κ' as the basis, it would only work if n exactly
         divides n' (since then κ^n ≤ κ'^n' → κ ≤ κ'^(n'/n)).
         
         To show it works in other cases we do actually have to choose κ0 different from κ'.

         k^n = κ1 ⊓ κ'^n

         If we just use static as κ1, we need
         κ = κ0
          ⊑₀

         a + b = a symmetric difference b

         static + a = a
         a + b = b + a
         a ^ (b ^ c)
         a + (b + c) = (a + b) + c (true for symmetric difference I *think*, even for multisets;
                                    in general I think xor is associative).
         static * x = x
         x * y = y * x
         x * (y * z) = (x * y) * z
         (x + y) * z = (x * z) + (y + z) (true I *THINK*;
                                          (x ^ y) ∪ z = (x ∪ z) ^ (y ∪ z)...
                                          oh, actually, this might not work).

         May need *antisymmetric* difference; what elements are shared by x and y?
         "multiset intersection"

         This works okay except that there is no unit.

         Ring addition: 
              a + b = lcm(a,b) / gcd(a,b)
                      (a ∪+ b) \+ (a ∩+ b)
         https://en.wikipedia.org/wiki/Boolean_algebra_(structure)


Every Boolean algebra (A, ∧, ∨) gives rise to a ring (A, +, ·) by defining a + b := (a ∧ ¬b) ∨ (b ∧ ¬a) = (a ∨ b) ∧ ¬(a ∧ b) (this operation is called symmetric difference in the case of sets and XOR in the case of logic) and a · b := a ∧ b. The zero element of this ring coincides with the 0 of the Boolean algebra; the multiplicative identity element of the ring is the 1 of the Boolean algebra. This ring has the property that a · a = a for all a in A; rings with this property are called Boolean rings.
               
               a + b := (a \ b) ∪ (b \ a), a * b = a ∩ b.

               a + b := (a ∪ ¬b) ∩ (b ∪ ¬a)          a * b = a ∪ b.
                      = ¬¬((a ∪ ¬b) ∩ (b ∪ ¬a))
                      = ¬(¬(a ∪ ¬b) ∪ ¬(b ∪ ¬a))
                      = ¬((¬a ∩ ¬¬b) ∪ (¬b ∩ ¬¬a))
                      = ¬((¬a ∩ b) ∪ (¬b ∩ a))
                      = ¬((a ∩ ¬b) ∪ (b ∩ ¬a))
                      = ¬(a ∧ b)

               a + ∞ := (a ∪ ¬∞) ∩ (∞ ∪ ¬a)
                      = (a u static) ∩ ∞ = a

               
If R is an arbitrary ring and we define the set of central idempotents by 
A = { e ∈ R : e2 = e, ex = xe, ∀x ∈ R } 
then the set A becomes a Boolean algebra with the operations e ∨ f := e + f - ef and e ∧ f := ef.

https://en.wikipedia.org/wiki/Square-free_integer
   *)
  (* (q).a ∗ (q').b = (q + q').[a ⊓ b]
     (q).a ∧ (q').b = (q * q').[a ⊔ b]
     https://en.wikipedia.org/wiki/Chinese_remainder_theorem

 *)
  (* https://en.wikipedia.org/wiki/Unique_factorization_domain *)
  (* UFD = GCD + ascending chain condition on principal ideals *)
  (* https://en.wikipedia.org/wiki/Prime_ideal *)
  (* https://en.wikipedia.org/wiki/Principal_ideal =
     ideal generated by a single element a of R through multiplication
     by every element of R *)
  (* https://en.wikipedia.org/wiki/GCD_domain *)
  (* https://en.wikipedia.org/wiki/Integral_domain#Divisibility,_prime_elements,_and_irreducible_elements *)
  iExists κ'.
  repeat (iSplit=>//).
  { admit. }
  { iPureIntro.
    assert (n ≤ (n * n''))%positive by nia.
    rewrite Pos_iter_op_mul; last apply lft_intersect_assoc.
    apply Pos_iter_op_Proper. admit. }
  { iPureIntro. 
    destruct (Pdiv_eucl n' n) as [q r].
    simpl in *.
    subst.
    iPureIntro; [|rewrite Pos.mul_1_r; done|lia]. }
  iExists n''%positive.
  rewrite -e in Heucl. rewrite /Pdiv_eucl in e. simpl in *. simpl in *.
  assert (Pos.lft_incl_syntactic).
  iExists 1%positive.
  iPoseProof ("IH" $! _ Hn'_n) as "H".
  (*assert (Pos.pred n < n)%positive as Hpred_n by lia.
  iPoseProof ("IH" $! _ Hpred_n) as "H".*)
    assert (Pos.iter_op lft_intersect (Pos.pred n) κ  ⊑₀ Pos.iter_op lft_intersect (Pos.pred n) κ').
    { 
      rewrite -{1}Hn_succ in Hcontra.
      rewrite Pos.iter_op_succ in Hcontra; last apply lft_intersect_assoc.
      destruct Hcontra as [κ0 Hcontra].
      pose proof (lft_intersect_cross_split _ _ _ _ _ eq_refl Hcontra) as
          [ac[ad[bc[bd ((*<-*)Ha & Hb & (*<-*)Hc & (*<-*)Hd)]]]].
      subst.
      rewrite -Hb.

      assert (κ ⊓ Pos.iter_op lft_intersect (Pos.pred n) κ ⊑₀ κ ⊓ Pos.iter_op lft_intersect (Pos.pred n) κ').
      { eapply lft_syntactic_intersect_mono. destruct Hcontra as [κ0 Hcontra].
        exists κ0.
        rewrite assoc (comm _ κ0) -assoc.
        f_equal.
        rewrite (inj (lft_intersect κ)).
        simpl.

        apply (inj (λ _, lft_intersect _ κ) _ _). eauto. by eapply inj. }
    iSpecialize ("H" $! _ _ _ Hκ'_static _ with "Hκ'").

    iPoseProof (one_is_atomic κ' with "Hκ") as "%"; rename H3 into Hκ'.
    rewrite -(Qp_mult_div_r 1%Qp n').
    rewrite Qp_mult_comm.
    rewrite lft_tok_mul_intersect_iter.
    destruct Hcontra as [κ0 Hκ_κ'].
    destruct (decide (κ0 = static)) as [->|Hκ0].
    { rewrite left_id in Hκ_κ'.
      rewrite Hκ_κ'.
      rewrite -lft_tok_mul_intersect_iter.
      rewrite -Qp_mult_comm.
      rewrite Qp_mult_div_r.
      iPoseProof (one_is_atomic κ with "Hκ") as "%"; rename H3 into Hκ.
      iExists 1%positive.
      simpl in *.
      specialize (Hκ' 1%positive (*n'*)n'%positive κ Hκ_static).
      specialize (Hκ n'%positive n' κ' Hκ'_static).
      rewrite Hκ_κ' -Hκ_κ' in Hκ' Hκ.
      simpl in *.
      iExists κ'.
      specialize (Hκ' (lft_incl_syntactic_refl _)).
      specialize (Hκ (lft_incl_syntactic_refl _)).

      rewrite Qp_div_mult_l.

  rewrite -lft_tok_fractional.
    
    iExists 1%positive, κ'.
    simpl in *.
    repeat (iSplit=>//);
      [ |iPureIntro;rewrite Pos.mul_1_r; apply lft_incl_syntactic_refl|iPureIntro;lia].
        rewrite Hκ_κ'.
    rewrite Hcontra.
    rewrite Pos.iter_op_succ in Hcontra; last apply lft_intersect_assoc.
  destruct Hcontra as [κ0 Hcontra].
  rewrite Hcontra.

    rewrite -Pos_
    
    try apply lft_incl_syntactic_refl.
    apply Pos.le_lteq in Hn'_n as [Hn'_n |  <-].
    destruct (decide 
    iPureIntro; repeat (split=>//); first by apply lft_incl_syntactic_refl.


  destruct (Pos.succ_pred_or n)%positive as [->|Hn_succ].
  { iExists n'%positive, κ'.
    simpl in *.
    iPureIntro; repeat (split=>//); first by apply lft_incl_syntactic_refl.
    (* rewrite Pos.mul_1_l.
    apply lft_incl_syntactic_refl.
    lia.*) }
  (* assert (1 < n)%positive as Hmn by lia.
  clear Hn_succ.
  set (ind := λ A H2 IH (u : ()), Pos.lt_ind A 1%positive H2 IH n Hmn).
  iInduction (()) as [|m Hn] "IH" using ind forall (κ κ' (*n *)n' (*Hκ'0_static*) Hκ'_static Hcontra) "Hκ"; clear n Hmn ind.
  { iExists n'%positive, κ'.
    simpl in *.
    admit.
    (*iPureIntro; repeat (split=>//); first by apply lft_incl_syntactic_refl.*)
    (* rewrite Pos.mul_1_l.
    apply lft_incl_syntactic_refl.
    lia.*) }
  (* N.strong_right_induction *)
  (* Pdiv_eucl_remainder *) *)
  destruct (decide (n' < ((Pos.succ n) * n')%positive)) as [Hn_n'|?%Pos.le_nlt]; last first.
  { iDestruct ("IH" $! n').
    iExists 1%positive, κ'. simpl in *. iSplit; first done. iPureIntro; lia. }
  iInduction n as [] "IH" using Pos.peano_ind forall (κ κ' (*n *)n' (*Hκ'0_static*) Hκ'_static Hcontra Hn_n') "Hκ".
  iInduction n
  destruct (Pos.succ_pred_or n)%positive as [->|Hn_succ]; first lia.
  rewrite -Hn_succ in Hcontra.
  rewrite -(Qp_mult_div_r 1%Qp n').
  rewrite Qp_mult_comm.
  rewrite lft_tok_mul_intersect_iter.
  rewrite Pos.iter_op_succ in Hcontra; last apply lft_intersect_assoc.
  destruct Hcontra as [κ0 Hcontra].
  rewrite Hcontra.
  rewrite -lft_tok_sep.
  iDestruct "Hκ" as "[_ Hκ']".
  rewrite -lft_tok_sep.
  (* Pos.pred n + n = 1 *)
  rewrite -lft_tok_mul_intersect_iter.
  rewrite -lft_tok_fractional.
  clear Hcontra.
  iDestruct (lft_tok_valid with "Hκ'") as "[%|%]"; [done|rename H3 into Hcontra].
  clear -Hn'_succ Hcontra Hn_n'.
  setoid_rewrite frac_valid' in Hcontra.
  simpl in Hcontra.
  field_simplify in Hcontra=>//.
  apply Pos2Z.pos_lt_pos in Hn_n'.
  replace (1 / 1)%Qc with 1%Qc in Hcontra; last by field_simplify_eq.
  replace (1 / 1)%Qc with 1%Qc in Hcontra; last by field_simplify_eq.
  rewrite Pos2Z.inj_pred in Hcontra; last by lia.
  assert ((Z.pred (Z.pos n') + 1)%Qc = (Z.pos n')%Qc) as Heq.
  { rewrite -Z2Qc_inj_1. rewrite -Z2Qc_inj_add.
    apply Z2Qc_inj_iff.
    lia. }
  rewrite Heq in Hcontra.
  replace (Z.pos n') with (Z.pos n + (Z.pos n' - Z.pos n))%Z in Hcontra; last by lia.
  rewrite !Z2Qc_inj_add in Hcontra.
  rewrite (Fdiv_def Qcft) /= in Hcontra.
  rewrite Qcmult_plus_distr_l in Hcontra.
  rewrite Qcmult_inv_r in Hcontra; last done.
  exfalso.
  eapply Qclt_not_le; last by apply Hcontra.
  apply Qclt_minus_iff.
  assert (1 + (Z.pos n' + (- Z.pos n)%Z) * / Z.pos n + - (1) = (Z.pos n' + (- Z.pos n)%Z) * / Z.pos n) as ->; first by field.
  apply Qcmult_pos_pos; last done.
  rewrite -Z2Qc_inj_0.
  rewrite -Z2Qc_inj_add.
  rewrite -Z2Qc_inj_lt.
  lia.


Lemma lft_atomic_incl_refl κ : (1).[κ] -∗ atomic_incl (*1*) κ κ.
Proof.
  iIntros "Hκ".
  iSplit; first (iPureIntro; simpl; by apply lft_incl_syntactic_refl).
  iIntros (n0 κ'0).
  (*rewrite Pos.mul_1_r.*)
  (*destruct (decide (κ = static)) as [->|Hκ_static].
  { iPureIntro; simpl.
    rewrite lft_intersect_iter_static.
    intros Hstatic.
    pose proof (lft_incl_syntactic_anti_symm _ _ Hstatic (lft_incl_syntactic_static _)) as <-.
    exists static; repeat split=>//(*; first by apply lft_incl_syntactic_refl*).
    by rewrite lft_intersect_iter_static. }*)
  (* destruct (decide (κ'0 = static)) as [->|Hκ'0_static].
  { iPureIntro; simpl.
    exists static.
    by split; [apply lft_incl_syntactic_static|rewrite lft_intersect_iter_static]. } *)
  iIntros (Hκ_κ'0).
  (* iAssert (∃ κ0 : lft, ⌜κ0 ≠ static ∧ κ ⊑₀ κ0 ∧ κ'0 = Pos.iter_op lft_intersect n0 κ0⌝)%I
    with "[Hκ]" as (κ0) "[_ ?]"; last eauto.
    (* split; first by apply lft_incl_syntactic_refl.
    intros n0 κ Hstatic.
    pose proof (lft_incl_syntactic_anti_symm _ _ Hstatic (lft_incl_syntactic_static _)) as <-.
    exists (Pos.succ n0), static; repeat split=>//(*; first by apply lft_incl_syntactic_refl*).
    by rewrite lft_intersect_iter_static. } *) *)
  (* rewrite -(Qp_mult_div_r 1%Qp n).
  rewrite Qp_mult_comm.
  rewrite lft_tok_mul_intersect_iter.*)
  (*iIntros (n0 κ'0 Hκ_κ'0).*)
  iInduction n0 as [] "IH" using Pos.peano_ind forall ((*n *)κ κ'0 (*Hκ'0_static*) Hκ_κ'0) "Hκ".
  { iPureIntro.
    simpl in *.
    by exists 1%positive, κ'0. }
  destruct (decide (κ = static)) as [->|Hκ_static].
  { iPureIntro; simpl.
    revert Hκ_κ'0.
    rewrite lft_intersect_iter_static.
    intros Hstatic.
    pose proof (lft_incl_syntactic_anti_symm _ _ Hstatic (lft_incl_syntactic_static _)) as <-.
    exists (Pos.succ n0), static; repeat split=>//(*; first by apply lft_incl_syntactic_refl*).
    (*by rewrite lft_intersect_iter_static.*) }
  rewrite Pos.iter_op_succ in Hκ_κ'0; last by apply lft_intersect_assoc.
  pose proof (choose_correct (*(λ y, y ⊓ κ'0 = κ ⊓ Pos.iter_op lft_intersect n0 κ)*)_ Hκ_κ'0)
    as Hchoose.
  simpl in *.
  set (P := λ (κ κ'0 : lft),
            curry (λ (n0 : positive) (κ0 : lft),
                   Pos.iter_op lft_intersect n0 κ ⊑₀ κ'0 ∧
                   κ ⊑₀ κ0 ∧ κ = Pos.iter_op lft_intersect n0 κ0)).
  simpl in *.
  clear Hchoose P.
  (* Point: Either κ ⊑₀ κ'0, or not... but in the not case you will have problems. *)
  (* Specifically: in the not case you can get some lifetime out of κ^n that you can't get
     out of κ first, then iterate, i.e.
     κ^(1 + n0) = κ'0 * κ'1 and
     ∀ κ0 κ1, κ ⊑₀ κ0 → ¬((κ0 * κ1)^(1 + n0) = κ'0)
     Distributing...
     
     κ^(1 + n0) = κ'0 * κ'1 ∧
     ∀ κ0 κ1, κ ⊑₀ κ0 → ¬(κ0^(1 + n0) * κ1^(1 + n0) = κ'0)

     κ ⊑₀ κ so this tells us (among other things) that
     ∀ κ1, ¬(κ^(1 + n0) * κ1^(1 + n0) = κ'0)

     which means (plugging in static for κ1)
     ¬(κ^(1 + n0) = κ'0)

     and furthermore (plugging in static for κ0)
     ∀ κ1, ¬(κ1^(1 + n0) = κ'0)

     so
     ∀ κ1, ¬(κ1^(1 + n0) * κ'1 = κ'0 * κ'1)
     i.e.
     ∀ κ1, ¬(κ1^(1 + n0) * κ'1 = κ^(1 + n0))
     i.e.
     ∀ κ1, ¬(κ'1 = κ^(1 + n0) / κ1^(1 + n0))
     i.e.
     ∀ κ1, ¬(κ'1 = (κ/κ1)^(1 + n0))

     The tricky part here is:

     POINT:

     κ * k^n0 = κ'0 * κ'1

     (ac * bc) * (ad * bd) = (ac * ad) * (bc * bd)
         
*)
  destruct Hκ_κ'0 as [κ0_0 Hincl].
  destruct (decide (κ0_0 = static)) as [->|Hκ0_0_static].
  { rewrite left_id in Hincl.
    iExists 1%positive, κ.
    (*iExists (Pos.succ n0), κ.*)
    repeat iSplit; iPureIntro=>//; first by apply lft_incl_syntactic_refl.
    by rewrite Pos.iter_op_succ; last apply lft_intersect_assoc. }
  (* destruct (decide (κ'0 = static)) as [->|Hκ'0_static].
  { iExists (*(Pos.succ n0)*)1%positive, static.
    repeat iSplit; iPureIntro=>//; first by apply lft_incl_syntactic_static.
    by rewrite lft_intersect_iter_static. } *)
  (* κ0_0 * κ'0 = κ * (κ^n)  *)
  pose proof (lft_intersect_cross_split _ _ _ _ _ eq_refl Hincl) as
      [ac[ad[bc[bd ((*<-*)Ha & (*Hb*)Hincl' & (*<-*)Hc & (*<-*)Hd)]]]].
  (*
    κ = ac * ad
    κ0_0 = ac * bc 
    κ'0 = ad * bd
    κ^n0 = bc * bd
   *)
  (*clear Hincl.*)
  (* subst κ κ'0 κ0_0. *)
  assert (∀ n κ κ', Pos.iter_op lft_intersect n (κ ⊓ κ') = (Pos.iter_op lft_intersect n κ) ⊓ (Pos.iter_op lft_intersect n κ')) as Hassoc.
  { clear.
    intros n κ κ'.
    do 3 (rewrite Pos_iter_op_iter; last by apply lft_intersect_assoc).
    by rewrite -Nat_iter_inj. }
  (*destruct (decide (ac = static)) as [->|Hac_static].
  { rewrite !left_id in Ha Hc.
    subst ad bc.
    destruct (decide (bd = static)) as [->|Hbd_static].
    { rewrite !right_id in Hd Hincl'.
      subst κ'0 κ0_0.*)
  destruct (decide (ad = static)) as [->|Had_static].
  { rewrite left_id right_id in Hd Ha.
    (*subst bd ac.*)
    subst κ'0 κ.
    (* rewrite right_id left_id.
    rewrite right_id in Hκ_static, Hincl', Hincl.
    rewrite left_id in Hκ'0_static, Hincl. *)
    subst κ0_0.
    iPoseProof ("IH" $! _ (*(Pos.iter_op lft_intersect _ _)*)(*κ'0*)bd with "[%] Hκ") as "%";
      last destruct H3 as [n'0 [x (*[Hn'0 *)[Hadx Hadeq](*]*)]]; simpl in *.
    { rewrite -Hincl'. by apply lft_intersect_incl_syntactic_r. }
    (*iPoseProof ("IH" $! _ (*(Pos.iter_op lft_intersect _ _)*)(*κ'0*)bc with "[%] Hκ") as "%";
      last destruct H3 as [n'0 [y (*[Hn'0 *)[Hady ->](*]*)]]; simpl in *.
    { rewrite -Hincl'. by apply lft_intersect_incl_syntactic_l. }*)
   (* bd = x^n0 *)
    clear Hincl.
    destruct (decide (x = static)) as [->|Hx_static].
    { rewrite lft_intersect_iter_static in Hadeq.
      iExists (*1%positive*)n'0, static.
      destruct Hadx as [x' <-].
      rewrite right_id !lft_intersect_iter_static.
      repeat iSplit; iPureIntro=>//(*; first lia*).
      by apply lft_incl_syntactic_static.

      (*rewrite !left_id in Hκ_static Hκ0_0_static.*) }
    (* destruct (decide (x' = static)) as [->|Hx'_static].
    { rewrite !left_id in Hκ_static Hκ0_0_static Hincl'.
      rewrite left_id. *)
    destruct (decide (bd = static)) as [->|Hbd_static].
    { iExists (Pos.succ n0)%positive, static.
      repeat iSplit; iPureIntro=>//(*; first lia*).
      by apply lft_incl_syntactic_static. }
    destruct (Pos.succ_pred_or (n0(* * n0*))%positive) as [->|Hn0_succ].
    { simpl in *.
      subst x.
      destruct (Pos.succ_pred_or (n'0(* * n0*))%positive) as [->|Hn'0_succ].
      { simpl in *.
        iExists 2%positive, bd.
        repeat iSplit; iPureIntro=>//(*; first lia*).
        (*by apply lft_intersect_incl_syntactic_r.*) }
      destruct Hadx as [x' <-].
      rewrite -lft_tok_sep.
      iDestruct "Hκ" as "[_ Hκ]".
      rewrite -Hn'0_succ.
      rewrite Pos.iter_op_succ; last apply lft_intersect_assoc.
      rewrite -lft_tok_sep.
      rewrite -lft_tok_mul_intersect_iter.
      rewrite -lft_tok_fractional.
      iDestruct (lft_tok_valid with "Hκ") as "[%|%]";
        [done|rename H3 into Hcontra].
      by apply Qp_not_plus_q_ge_1 in Hcontra. }
    destruct (decide (n0 ≤ n'0)%positive) as [Hn_n'|Hn_n'];
      [apply Pos.le_lteq in Hn_n' as [Hn_n' |  <-]|].
    { rewrite Hadeq.
    destruct (decide (
    destruct Hadx as [x' <-].
      rewrite -lft_tok_sep.
    iDestruct "Hκ" as "[Hx' Hx]".
    iPoseProof ("IH" $! _ (*(Pos.iter_op lft_intersect _ _)*)(*κ'0*)(*bc*)((*Pos.iter_op lft_intersect n0 *)x) with "[%] Hx") as "%";
      last destruct H3 as [n''0 [y (*[Hn'0 *)[Hady (*->*)Hadyeq](*]*)]]; simpl in *.
    { apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
      intros _ ? ?.
      eapply lft_incl_syntactic_trans; last done.
      apply lft_intersect_incl_syntactic_r. }
    (*rewrite Hadyeq.
    destruct Hady as [y0 <-].*)
    destruct (decide (y = static)) as [->|Hy_static].
    { rewrite lft_intersect_iter_static in (*Hx'_static*)Hadyeq.
      contradiction Hx_static.
      (*rewrite Pos_iter_op_iter' in Hadyeq; last apply lft_intersect_assoc.*)
      clear -Hadyeq.
      revert n''0 Hadyeq.
      refine (Pos.peano_ind _ _ _); first done.
      intros.
      rewrite Pos.iter_op_succ in Hadyeq; last apply lft_intersect_assoc.
      by apply lft_intersect_static_L in Hadyeq. }
    destruct (decide (n0 ≤ n''0)%positive) as [Hn_n'|Hn_n'];
      [apply Pos.le_lteq in Hn_n' as [Hn_n' |  <-]|].
    { admit. }
    { 

    iPoseProof ("IH" $! _ (*(Pos.iter_op lft_intersect _ _)*)(*κ'0*)(*bc*)((*Pos.iter_op lft_intersect n0 *)x) with "[%] Hκ") as "%";
      last destruct H3 as [n''0 [y (*[Hn'0 *)[Hady (*->*)Hadyeq](*]*)]]; simpl in *.
    { apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
      intros _ ? ?.
      eapply lft_incl_syntactic_trans; last done.
      apply lft_intersect_incl_syntactic_r. }

    rewrite -{3}(Qp_mult_div_r 1%Qp n').
    destruct (Pos.succ_pred_or (n'0(* * n0*))%positive) as [->|Hn'0_succ].
    { simpl in *.
      subst bd.
      rewrite Hassoc in Hincl'.
      apply (inj (flip lft_intersect _)) in Hincl' as ->.
      admit. }
    
      rewrite -lft_tok_sep.
      iDestruct "Hκ" as "[_ Hκ]".
      iExists (Pos.succ n0), (Pos.iter_op lft_intersect n0 x).
    iPoseProof ("IH" $! _ (*(Pos.iter_op lft_intersect _ _)*)(*κ'0*)(*bc*)((*Pos.iter_op lft_intersect n0 *)x) with "[%] Hκ") as "%";
      last destruct H3 as [n''0 [y (*[Hn'0 *)[Hady (*->*)Hadyeq](*]*)]]; simpl in *.
    { apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
      intros _ ? ?.
      eapply lft_incl_syntactic_trans; last done.
      apply lft_intersect_incl_syntactic_r. }
      iExists (Pos.succ n0), (Pos.iter_op lft_intersect n0 x).


      rewrite -Hn0_succ.
      rewrite Pos.iter_op_succ; last apply lft_intersect_assoc.
      rewrite -lft_tok_sep.
      rewrite -lft_tok_mul_intersect_iter.
      rewrite -lft_tok_fractional.
      iDestruct (lft_tok_valid with "Hκ") as "[%|%]";
      iExists n0%positive, x.
      repeat iSplit; iPureIntro=>//(*; first lia*).
        by apply lft_intersect_incl_syntactic_r. }

    

      iExists 2%positive.
      subst ac.
      subst bd.
      destruct (Pos.succ_pred_or (n0(* * n0*))%positive) as [->|Hn0_succ].
      { simpl in *.
        subst ac.
      rewrite Hincl'.
      clear Hincl.
      subst ac.
      destruct (Pos.succ_pred_or (n0(* * n0*))%positive) as [->|Hn'0_succ].
      iExists
    last first.

    destruct Hadx as [x' <-].
    destruct (decide (x = static)) as [->|Hx'_static].
    { rewrite lft_intersect_iter_static in Hadeq.
      iExists (*1%positive*)n'0, static.
      rewrite right_id !lft_intersect_iter_static.
      repeat iSplit; iPureIntro=>//(*; first lia*).
      by apply lft_incl_syntactic_static.

      (*rewrite !left_id in Hκ_static Hκ0_0_static.*) }
    rewrite -lft_tok_sep.
    iDestruct "Hκ" as "[Hx' Hx]".
    iPoseProof ("IH" $! _ (*(Pos.iter_op lft_intersect _ _)*)(*κ'0*)(*bc*)((*Pos.iter_op lft_intersect n0 *)x) with "[%] Hx") as "%";
      last destruct H3 as [n''0 [y (*[Hn'0 *)[Hady (*->*)Hadyeq](*]*)]]; simpl in *.
    { apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
      intros _ ? ?.
      eapply lft_incl_syntactic_trans; last done.
      apply lft_intersect_incl_syntactic_r. }
    (*rewrite Hadyeq.
    destruct Hady as [y0 <-].*)
    destruct (decide (y = static)) as [->|Hy_static].
    { rewrite lft_intersect_iter_static in (*Hx'_static*)Hadyeq.
      contradiction Hx'_static.
      (*rewrite Pos_iter_op_iter' in Hadyeq; last apply lft_intersect_assoc.*)
      clear -Hadyeq.
      revert n''0 Hadyeq.
      refine (Pos.peano_ind _ _ _); first done.
      intros.
      rewrite Pos.iter_op_succ in Hadyeq; last apply lft_intersect_assoc.
      by apply lft_intersect_static_L in Hadyeq. }
    destruct (decide (n0 ≤ n''0)%positive) as [Hn_n'|Hn_n'];
      [apply Pos.le_lteq in Hn_n' as [Hn_n' |  <-]|].
    { admit. }
    { 

    destruct (Pos.succ_pred_or (n''0(* * n0*))%positive) as [->|Hn0_succ]; last first.
    { (*rewrite -lft_tok_sep.
      iDestruct "Hκ" as "[Hκ _]".*)
      (* Divide by n0, then get n''0.
         Disadvantage: learn nothing.
       *)
      destruct (decide (n0 ≤ n''0)%positive) as [Hn_n'|Hn_n'];
        [apply Pos.le_lteq in Hn_n' as [Hn_n' |  <-]|].
      { admit. }
      { admit. }
      { rewrite -{3}(Qp_mult_div_r 1%Qp n''0).

      rewrite -{3}(Qp_mult_div_r 1%Qp n''0).
      rewrite Qp_mult_comm.
      rewrite lft_tok_mul_intersect_iter.
      rewrite -{2}Hn0_succ.
      rewrite Pos.iter_op_succ; last apply lft_intersect_assoc.
      rewrite -lft_tok_sep.
      (* rewrite Hadyeq.
      rewrite Hadyeq. *)
      (* (n0 * n''0 - 1) / n0 would be enough. *)
      destruct (decide (n0 ≤ Pos.pred n''0)%positive) as [Hn_n'|Hn_n'];
        [apply Pos.le_lteq in Hn_n' as [Hn_n' |  <-]|].
      { admit. }
      { admit. }
      { 

      rewrite -lft_tok_mul_intersect_iter.
      rewrite Qp_mult_comm.
      rewrite Qp_div_mult_l.
      rewrite -lft_tok_fractional.
      rewrite p_mult_
      iDestruct (lft_tok_valid with "Hx") as "[%|%]";
        [apply leibniz_equiv in H3 as ->;
         by rewrite lft_intersect_iter_static in (*Hx'_static*)Hadyeq
         (*;by rewrite lft_intersect_iter_static in Had_static*)|rename H3 into Hcontra].
      by apply Qp_not_plus_q_ge_1 in Hcontra. }
    pose proof (Pos.mul_eq_1_r _ _ Hone) as ->.
    apply Pos.mul_eq_1_l in Hone as ->.
    simpl in *.
    rewrite Pos.mul_1_r in Hincl'.
    setoid_rewrite Pos.mul_1_r.
    destruct (Pos.succ_pred_or n'0) as [->|Hn'0_succ]; last first.
    { rewrite -Hn'0_succ in Hincl'.
      rewrite Pos.iter_op_succ in Hincl'; last apply lft_intersect_assoc.
      rewrite assoc (comm _ (_ bc _)) assoc in Hincl'.
      apply (inj (flip lft_intersect _)) in Hincl' as <-.
      rewrite -lft_tok_sep.
      iDestruct "Hx'" as "[Hy _]".
      rewrite -lft_tok_mul_intersect_iter.
      iCombine "Hx Hy" as "Hy".
      iDestruct (lft_tok_valid with "Hy") as "[%|%]";
        [done
         (*;by rewrite lft_intersect_iter_static in Had_static*)|rename H3 into Hcontra].
      by apply Qp_not_plus_q_ge_1 in Hcontra. }
    simpl in *.
    apply (inj (flip lft_intersect _)) in Hincl' as ->.
    rename Hx'_static into Hy'_static.
    destruct (decide (x' = static)) as [->| Hx'_static].
    { rewrite left_id.
      rewrite left_id in Hκ0_0_static.
  pose proof (lft_intersect_cross_split _ x' y y x' eq_refl (lft_intersect_comm _ _)) as
      [ac[ad[bc[bd (? & ? & ? & ?)]]]].

    iPoseProof ("IH" $! _ (*(Pos.iter_op lft_intersect _ _)*)(*κ'0*)(*bc*)((*Pos.iter_op lft_intersect n0 *)y') with "[%] Hy'") as "%";
    i


      rewrite (comm _ bc) in Hincl'.
    rewrite 
    assert (n''

      comm

    (* ac = x * x' *)
    rewrite Hassoc in Hincl'.
    destruct (Pos.succ_pred_or n'0) as [->|Hn'0_succ].
    { simpl in *.
      destruct (Pos.succ_pred_or n0) as [->|Hn0_succ].
      { simpl in *.
        apply (inj (flip lft_intersect _)) in Hincl' as ->.
       by apply lft_intersect_incl_syntactic_r.
 
    destruct Hady as [y' <-].
    rewrite Hassoc in Hincl'.
    rewrite (comm _ _ bd) in Hincl'.
    (*apply (inj (flip lft_intersect _)) in Hincl' as ->.*)
    destruct (decide (y' = static)) as [->|Hy'].
    { iExists 1%positive, static.
      rewrite left_id !lft_intersect_iter_static.
      repeat iSplit; iPureIntro=>//(*; first lia*).
      by apply lft_incl_syntactic_static.
      (*rewrite !left_id in Hκ_static Hκ0_0_static.*) }
    rewrite -lft_tok_sep.
    iDestruct "Hκ" as "[Hy' Hy]".
    iPoseProof ("IH" $! _ (*(Pos.iter_op lft_intersect _ _)*)(*κ'0*)(*bc*)((*Pos.iter_op lft_intersect n0 *)y') with "[%] Hy'") as "%";
      last destruct H3 as (*[n'0 *)[x (*[Hn'0 *)[Hadx ->](*]*)](*]*); simpl in *.
    { (*rewrite Hassoc.
      eapply lft_incl_syntactic_trans; first apply lft_intersect_incl_syntactic_l.*)
      apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
      intros _ ? ?.
      eapply lft_incl_syntactic_trans; last done.
      apply lft_intersect_incl_syntactic_r. }
    (*assert (x ≠ static) as Hxstatic.
    { intros ->. apply Hy', lft_intersect_iter_static. }*)
    destruct (Pos.succ_pred_or n0) as [->|Hn0_succ]; last first.
    { (*rewrite -lft_tok_sep.
      iDestruct "Hκ" as "[Hκ _]".*)
      rewrite -Hn0_succ.
      rewrite Pos.iter_op_succ; last apply lft_intersect_assoc.
      rewrite -lft_tok_sep.
      rewrite -lft_tok_mul_intersect_iter.
      rewrite -lft_tok_fractional.
      iDestruct (lft_tok_valid with "Hy'") as "[%|%]";
        [apply leibniz_equiv in H3 as ->; by rewrite lft_intersect_iter_static in Hy'
         (*;by rewrite lft_intersect_iter_static in Had_static*)|rename H3 into Hcontra].
      by apply Qp_not_plus_q_ge_1 in Hcontra. }
    simpl in *.
      { (*rewrite !lft_intersect_iter_static !left_id in Hc Hadx Hincl' Hκ_static.
        rewrite lft_intersect_iter_static !left_id.
        subst κ0_0 κ'0.
        pose proof (lft_incl_syntactic_anti_symm _ _ Hadx (lft_incl_syntactic_static _)) as <-.*)

    destruct (decide (x = static)).


    (* ac = x * x' *)
    (*rewrite Hassoc in Hincl'.
    destruct (Pos.succ_pred_or n'0) as [->|Hn'0_succ].
    { simpl in *.
      destruct (Pos.succ_pred_or n0) as [->|Hn0_succ].
      { simpl in *.
        apply (inj (flip lft_intersect _)) in Hincl' as ->.
       by apply lft_intersect_incl_syntactic_r.
       

    destruct n'0.*)
    iExists n'0, x.
    repeat iSplit; iPureIntro=>//(*; first lia*).
    by apply lft_intersect_incl_syntactic_r.
    (* rewrite Hassoc in Hincl'.
    apply (inj (flip lft_intersect _)) in Hincl' as ->.
    (* bc = x'^n0 *)
    rewrite left_id right_id in Hincl.
    iExists static.
    iExists x. *) }
  destruct (decide (bd = static)) as [->|Hbd_static].
  { rewrite !right_id in Hincl' Hd.
    subst κ.
    subst κ0_0.
    subst κ'0.
    subst bc.
    iExists 1%positive, ad.
    repeat iSplit; iPureIntro=>//(*; first lia*).
    by apply lft_intersect_incl_syntactic_r. }
  destruct (decide (ac = static)) as [->|Hac_static].
  { rewrite !left_id in Ha Hc.
    subst κ0_0 κ.
    (* rewrite right_id left_id.
    rewrite right_id in Hκ_static, Hincl', Hincl.
    rewrite left_id in Hκ'0_static, Hincl. *)
    subst κ'0.
    destruct (Pos.succ_pred_or n0) as [->|Hn0_succ].
    { simpl in *.
      subst ad.
      
    iDestruct (Pos.succ_pred_or n0) as Hx.


    iPoseProof ("IH" $! _ (*(Pos.iter_op lft_intersect _ _)*)(*κ'0*)(*bc*)(ad ⊓ ad) with "[%] Hκ") as "%";
      last destruct H3 as [n'0 [x (*[Hn'0 *)[Hadx Hbcx](*]*)]]; simpl in *.
    { rewrite -Hincl'.
      apply lft_incl_syntactic_refl.
                 (*rewrite -Hincl'. (*rewrite -Hincl'.*)
        by apply lft_intersect_incl_syntactic_l.*)
      (*apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
      intros _ ? ?.
      eapply lft_incl_syntactic_trans; last done.
      apply lft_intersect_incl_syntactic_r.*)
    }
    destruct Hadx as [x' <-].
  destruct (decide (n0 ≤ n'0)%positive) as [Hn_n'|Hn_n'];
    [apply Pos.le_lteq in Hn_n' as [Hn_n' |  <-]|].
  { admit. }
  { rewrite Hassoc (comm _ (_ _ x)) in Hincl'.
    apply (inj (flip lft_intersect _)) in Hincl' as ->.
    (* Need to get x'^(1 + n0) * x = κ0^n'0 *)
    (* x'^n0 = κ0^n'0 / x *)
   
    (*rewrite -lft_tok_sep.
    iDestruct "Hκ" as "[Hx' Hx]".*)
    (*destruct (Pos.succ_pred_or n0) as [->|Hn'0_succ].
    { simpl in *.
*)
    iExists (Pos.succ n0)%positive.
    simpl in *.
    setoid_rewrite Pos.iter_op_succ; last apply lft_intersect_assoc.
    (* Need to get  = Pos.iter_op lft_intersect n κ0 *)
    iPoseProof ("IH" $! _ (*(Pos.iter_op lft_intersect _ _)*)(*κ'0*)(*bc*)((x' ⊓ x) ⊓ Pos.iter_op lft_intersect (*(Pos.succ n0)*)n0 x') with "[%] Hκ") as "%";
      last destruct H3 as [n'0 [y (*[Hny0 *)[Hadx Heq](*]*)]]; simpl in *.
    { (*by apply lft_incl_syntactic_refl.*)admit. }
    simpl in *.
    simpl in *.
    iExists n0, static.
    rewrite -lft_tok_sep.
    iDestruct "Hκ" as "[Hx' Hx]".
    iExists (Pos.succ n0), x.
    repeat iSplit; iPureIntro=>//.
    { apply lft_intersect_incl_syntactic_r. }
    rewrite Pos.iter_op_succ; last apply lft_intersect_assoc.


    destruct 

    destruct (
    (* ac = x * x' *)
    iExists n'0, x.
    repeat iSplit; iPureIntro=>//; first lia.
    by apply lft_intersect_incl_syntactic_r.

    destruct (Pos.succ_pred_or n'0) as [->|Hn'0_succ]; last first.
    { rewrite -Hn'0_succ.
      rewrite Pos.iter_op_succ; last apply lft_intersect_assoc.
      rewrite -lft_tok_sep.
      rewrite -lft_tok_mul_intersect_iter.
      rewrite -lft_tok_fractional.
      iDestruct (lft_tok_valid with "Hκ") as "[%|%]";
        [apply leibniz_equiv in H3 as ->;
         by rewrite lft_intersect_iter_static in Had_static|rename H3 into Hcontra].
      by apply Qp_not_plus_q_ge_1 in Hcontra. }
    simpl in *.
    iExists n0, bc.
    by rewrite lft_intersect_iter_static. }

    iExists 1%positive, static.
       rewrite lft_intersect_iter_static left_id.
       repeat iSplit; iPureIntro=>//; first lia.


    (* bd = x^n0 *)
    destruct Hadx as [x' <-].
    rewrite Hassoc in Hincl'.
    (* ac = x * x' *)
    iExists n'0, x.
    repeat iSplit; iPureIntro=>//; first lia.
    by apply lft_intersect_incl_syntactic_r.
  {
    iPoseProof ("IH" $! _ (*(Pos.iter_op lft_intersect _ _)*)(*κ'0*)ac with "[%] Hκ") as "%";
      last destruct H3 as [n'0 [x [Hn'0 [Hadx ->]]]]; simpl in *.
    { rewrite -Hincl'. rewrite Hincl'.
      subst κ.
      rewrite Hassoc.
      eapply lft_incl_syntactic_trans; first apply lft_intersect_incl_syntactic_l.
      apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
      intros _ ? ?.
      eapply lft_incl_syntactic_trans; last done.
      apply lft_intersect_incl_syntactic_r.
      (* by apply lft_intersect_incl_syntactic_l.*) }
    destruct (Pos.succ_pred_or n'0) as [->|Hn'0_succ]; last first.
    { subst κ.
      rewrite -lft_tok_sep.
      iDestruct "Hκ" as "[Hκ Hκ']".
      rewrite -Hn'0_succ.
      rewrite Pos.iter_op_succ; last apply lft_intersect_assoc.
      rewrite -lft_tok_sep.
      rewrite -lft_tok_mul_intersect_iter.
      rewrite -lft_tok_fractional.
      iDestruct (lft_tok_valid with "Hκ") as "[%|%]";
        [apply leibniz_equiv in H3 as ->
         (*;by rewrite lft_intersect_iter_static in Had_static*)|rename H3 into Hcontra].
      { rewrite !lft_intersect_iter_static !left_id in Hc Hadx Hincl' Hκ_static.
        rewrite lft_intersect_iter_static !left_id.
        subst κ0_0 κ'0.
        pose proof (lft_incl_syntactic_anti_symm _ _ Hadx (lft_incl_syntactic_static _)) as <-.
    exists (Pos.succ n0), static; repeat split=>//(*; first by apply lft_incl_syntactic_refl*).
    by rewrite lft_intersect_iter_static. }

      by apply Qp_not_plus_q_ge_1 in Hcontra. }

  (*destruct (decide (ac = static)) as [->|Hac_static].*)
  { (*rewrite !left_id in Ha Hc.
    subst κ0_0 κ.
    subst κ'0.*)
    iPoseProof ("IH" $! _ (*(Pos.iter_op lft_intersect _ _)*)(*κ'0*)ad with "[%] Hκ") as "%";
      last destruct H3 as [n'0 [x [Hn'0 [Hadx ->]]]]; simpl in *.
    { rewrite -Hincl'. rewrite Hincl'.
      subst κ.
      rewrite Hassoc.
      eapply lft_incl_syntactic_trans; first apply lft_intersect_incl_syntactic_r.
      apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
      intros _ ? ?.
      eapply lft_incl_syntactic_trans; last done.
      apply lft_intersect_incl_syntactic_r.
      (* by apply lft_intersect_incl_syntactic_l.*) }
    destruct (Pos.succ_pred_or n'0) as [->|Hn'0_succ]; last first.
    { subst κ.
      rewrite -lft_tok_sep.
      iDestruct "Hκ" as "[_ Hκ]".
      rewrite -Hn'0_succ.
      rewrite Pos.iter_op_succ; last apply lft_intersect_assoc.
      rewrite -lft_tok_sep.
      rewrite -lft_tok_mul_intersect_iter.
      rewrite -lft_tok_fractional.
      iDestruct (lft_tok_valid with "Hκ") as "[%|%]";
        [apply leibniz_equiv in H3 as ->;
         by rewrite lft_intersect_iter_static in Had_static|rename H3 into Hcontra].
      by apply Qp_not_plus_q_ge_1 in Hcontra. }
    (* destruct (decide (x = static)) as [->|Hx_static].
    { by rewrite lft_intersect_iter_static in Had_static. } *)
    simpl in *.
    subst κ κ'0 κ0_0.

      pose proof (Pos.le_1_l (Pos.pred n'0)) as Hx.
      destruct (Pos.succ_pred_or (Pos.pred n'0)) as [Hn'02|Hn'02].
      destruct ((*(proj1 (Pos.le_lteq _ _)) (Pos.le_1_l n)*)Pos.succ_pred_or n) as [->| Hneq].

      destruct (decide (n'0 
      assert (1 <= Pos.pred n'0)%Qc.
      

    subst κ.
    destruct (decide (ac = static)) as [->|Hac_static].
    { rewrite !left_id in Ha Hc.
      iExists n'0, x.
      repeat iSplit; iPureIntro=>//; first lia.
    subst κ.
    rewrite -lft_tok_sep.
    destruct (decide (ac = static)) as [->|Hac_static].
    { rewrite !left_id in Ha Hc.
    destruct (decide (ad = 
    destruct Hadx as [x' <-].
    (* ac = x * x' *)
    iExists (Pos.succ n'0), (x).
    repeat iSplit; iPureIntro=>//; first lia.
    { apply lft_intersect_incl_syntactic_r. }
    rewrite Pos.iter_op_succ; last apply lft_intersect_assoc.
    by apply lft_intersect_incl_syntactic_r.

  subst κ κ0_0 κ'0.
  (* If ad = x^n where x ≠ static and n > 1, then we have False. *)
  rewrite -lft_tok_sep.
  iDestruct "Hκ" as "[Hac Had]".
  iPoseProof ("IH" $! _ (*(Pos.iter_op lft_intersect _ _)*)ad with "[%] Had") as "%"; last rename H3 into Hadx.
  { apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
    intros _ ? ?.
    eapply lft_incl_syntactic_trans; last done.
    apply lft_intersect_incl_syntactic_r. }
  simpl in *.
  refine (Pos.peano_ind _ _ _).
  { intros κ'0 Hκ'κ'0 n'.
    exists κ'0, n'.
    by split; first by eapply lft_incl_syntactic_trans. }

    apply Pos_iter_op_Proper=>//; try apply _.
    apply lft_intersect_incl_syntactic_r.
    (*exists static.
    rewrite left_id.
    done.*) }
  simpl in *.

  assert (ad ⊓ (bc ⊓ bd) = ad ⊓ Pos.iter_op lft_intersect n0 (ac ⊓ ad)) as Hfoo1.
  { by f_equal. }
  rewrite Hassoc in Hfoo1.
  rewrite (comm _ ad (_ (_ _ _ _))) -assoc (comm _ _ ad) in Hfoo1.
  rewrite -Pos.iter_op_succ in Hfoo1; last apply lft_intersect_assoc.
  iPoseProof ("IH" $! _ (Pos.iter_op lft_intersect _ _) with "[%] Hκ") as "%"; last rename H3 into Hx_.
  { apply Pos_iter_op_Proper=>//; try apply _.
    apply lft_intersect_incl_syntactic_r.
    (*exists static.
    rewrite left_id.
    done.*) }
  (* ac * ad = x0 * x1 ∧
     x0^n = (ac + ad)^n *)
  rewrite -lft_tok_sep.
  iDestruct "Hκ" as "[Hac Had]".
  (* iPoseProof ("IH" $! _ Hκ_static with "[%] Hκ") as "%"; last rename H3 into Hx.
  { exists static.
    rewrite left_id.
    done. } *)
  iPoseProof ("IH" $! (ac ⊓ ad) with "[%] [Hac Had]") as "%"; last rename H3 into Hx.
  { eapply lft_incl_syntactic_trans; last eapply lft_intersect_incl_syntactic_r.
    exists static.
    rewrite left_id.
    done. }
  { rewrite -lft_tok_sep; iFrame. }
  (*{
    rewrite -Hincl'.
    exists static.
    rewrite left_id.
    eapply (inj (lft_intersect _)).
    eapply Pos_iter_op_Proper=>//; try apply _.
    
    eapply (inj (Inj := lft_intersect_inj_1 ad) _ _).
    eapply lft_incl_syntactic_trans; last eapply lft_intersect_incl_syntactic_r.
    exists static.
    rewrite left_id.
    done. }*)
  simpl in *.
  (*destruct Hx as [bd' [Hbd' ->]].*)
  iPoseProof ("IH" $! (ac ⊓ ad) with "[%] [Hac Had]") as "%"; last rename H3 into Hy.
  { eapply lft_incl_syntactic_trans; last eapply lft_intersect_incl_syntactic_l.
    exists static.
    rewrite left_id.
    done. }
  { rewrite -lft_tok_sep; iFrame. }
  simpl in *.
  (* destruct Hy as [bc' [Hbc' ->]]. *)
  (* Suppose ac ∧ ad bd = Pos.iter_op lft_intersect n0 x.
     Then bd ∧ ad 
   *)
  (* if x and y disjoint, so are *)
  clear Hincl.
  iExists bc'.
  iSplit.
  { iPureIntro. done. (*by apply lft_intersect_incl_syntactic_r.*) }
  iPureIntro.
  rewrite Pos.iter_op_succ; last apply lft_intersect_assoc.
  f_equal.
  apply Pos_iter_op_Proper=>//; try apply _.
  iApply ("IH" $! .



  destruct (decide (ac = static)) as [->|Hac].
  { rewrite left_id.
    rewrite left_id in Hκ_static, Hincl'.
    iPoseProof ("IH") as "?".
  eapply "IH".
  iExists ac.
  rewrite -{2}(Qp_mult_div_r 1%Qp (Pos.succ n0)).
  rewrite Qp_mult_comm.
  rewrite lft_tok_mul_intersect_iter.
  rewrite Pos.iter_op_succ; last by apply lft_intersect_assoc.
  rewrite -lft_tok_sep.
  rewrite -lft_tok_mul_intersect_iter.
  rewrite Qp_mult_comm.
  rewrite Qp_div_mult_l.
  rewrite Qp_mult_comm -Qp_mult_div_r.
  rewrite -Hincl'.

  rewrite -Hincl'.
  rewrite -lft_tok_sep.
  iDestruct "Hκ" as "[Hκ1 Hκ2]".
  rewrite lft_tok_mul_intersect_iter.
  rewrite Hincl.
  iPoseProof ("IH" $! _ with "[%]") as (b0) "%"; last destruct H3 as [Hb0 Hb1].
  pose proof (lft_intersect_cross_split _ _ _ _ _ eq_refl Hincl) as
      [ac[ad[bc[bd (<- & Hincl' & <- & <-)]]]].
  /


  rewrite Qp_mult_assoc.
  rewrite Qp_mult_1_l.
  rewrite lft_tok_mul_intersect_iter.
  iExists κ'0.

  
  iDestruct (lft_tok_valid with "Hκ") as "[->|%]".

  
    exists static; split
    eauto.

    po
    exists static; split; first by apply lft_incl_syntactic_refl.
    rewrite 
    eauto.
    iIntros.
  iExists static.
  simpl.


  done.

  iInduction n0 as [] "IH" using Pos.peano_ind forall (κ' κ'0 Hincl).
  - simpl in *.
    iExists κ'0.
    iSplit; last done.
    iPureIntro.
    eapply lft_incl_syntactic_trans; last done.
    by apply lft_intersect_incl_syntactic_l.
  - rewrite Pos.iter_op_succ in Hincl; last by apply lft_intersect_assoc.
    destruct Hincl as [κ0_0 Hincl].
    pose proof (lft_intersect_cross_split _ _ _ _ _ eq_refl Hincl) as
        [ac[ad[bc[bd (<- & Hincl' & <- & <-)]]]].
    iPoseProof ("IH" $! static _ with "[%]") as (b0) "%"; last destruct H3 as [Hb0 Hb1].
    { exists static. rewrite left_id. apply Hincl'. }
    clear -Hincl' Hb0 Hb1.
    rewrite right_id in Hb0.
    
    iExists _.
    rewrite Pos.iter_op_succ; last by apply lft_intersect_assoc.
    iExists κ0_0.
    iSplit; last done.
    destruct Hincl as [κ0_0 Hincl].
  iExists κ'0.
  rewrite -(left_id _ _ (Pos.iter_op _ _ _)) in Hincl.
  pose proof (lft_intersect_cross_split _ _ _ _ _ eq_refl Hincl).
  iSplit; last done.
  iExists κ.
  iSplit; iPureIntro; first by apply lft_intersect_incl_syntactic_l.
  destruct Hincl as [κ0_0 Hincl].
(* Definition atomic_incl n κ κ' : iProp Σ :=
  (
    ⌜(*κ ≠ static ∧ *)κ ⊑₀ κ'⌝ ∧
    ∀ n0 κ'0 (_ : Pos.iter_op lft_intersect (n0 * n)%positive κ' ⊑₀ κ'0),
      ∃ κ0, ⌜κ ⊑₀ κ0 ∧ κ'0 = Pos.iter_op lft_intersect (n0 * n)%positive κ0⌝
  )%I. *)
    

Definition new_semantic_incl'
           (R : lft → iProp Σ)
           (κ κ' : lft) : iProp Σ :=
  (
    ∃ n κ'0 κ'1, ⌜(*κ'0 ≠ static ∧ *)κ'0 ⊑₀ κ'1 ∧ κ' = Pos.iter_op lft_intersect n κ'1⌝
      (*new_syntactic_incl' κ'0 κ'*) ∧
      (∀ n' κ'' (*(_ : κ'' ≠ static)*)
        (_ : Pos.iter_op lft_intersect n' κ' ⊑₀ κ''),
          (*(Hκ : new_syntactic_incl' κ' κ''),*)
             ∃ κ''1, ⌜κ'0 ⊑₀ κ''1 ∧ κ'' = Pos.iter_op lft_intersect (n' * n) κ''1⌝
             (*new_syntactic_incl' κ'0 (*(Pos.iter_op n' κ''*)(*κ''*)(Pos.iter_op lft_intersect (proj1 Hκ) κ'*)) ∧
             R κ'0
  )%I.

(*Definition new_syntactic_incl'
           (κ κ' : lft) : iProp Σ :=
  (
    ∃ n, ⌜Pos.iter_op lft_intersect n κ ⊑₀ κ'⌝
  )%I.*)

Lemma new_syntactic_semantic_incl_trans R κ κ' κ'' :
  (
    new_semantic_incl' R κ κ' -∗
    new_syntactic_incl' κ' κ'' -∗
    (*new_syntactic_incl' κ κ'' ∨ *)(*κ'' ≡ static ∨ *)new_semantic_incl' R κ κ''
  )%I.
Proof.
  simpl.
  iIntros "Hκκ' Hκ'κ''".
  iDestruct "Hκκ'" as (n κ0 κ1) "([% ->] & % & Rκκ')";
    simpl in *; rename H3 into Hκ0_κ1; rename H4 into Hκ0.
  iDestruct (new_syntactic_incl_old with "Hκ'κ''") as (n') "%";
    simpl in *; rename H3 into Hκ'_κ''.
  destruct (Hκ0 n' κ'' (*Hκ''*) Hκ'_κ'') as [κ''1 [Hκ''0_κ''1 ->]].
  (*iRight.*)
  iExists (n' * n)%positive, κ0, κ''1.
  repeat iSplit=>//; iPureIntro; simpl.
  (*{ done. (*eapply lft_incl_syntactic_trans; first done.*) }
  { done. }*)
  iIntros (n'' κ'').
  setoid_rewrite <- (Pos_iter_op_mul n'' (n' * n)%positive); last by apply lft_intersect_assoc.
  intros (*Hκ''_static*) Hκ''_2 .
  specialize (Hκ0 (n'' * n')%positive).
  rewrite -Pos_iter_op_mul in Hκ0; last by apply lft_intersect_assoc.
  rewrite -Pos.mul_assoc in Hκ0.
  assert (Hdone : Pos.iter_op lft_intersect (n'' * (n' * n)) κ1 ⊑₀ κ'').
  { eapply lft_incl_syntactic_trans; last done.
    do 2 (rewrite (Pos_iter_op_mul n''); last by apply lft_intersect_assoc).
    apply Pos_iter_op_Proper=>//; try apply _.
    rewrite (Pos_iter_op_mul n'); last by apply lft_intersect_assoc.
    done.
    (*apply Pos_iter_op_Proper=>//; try apply _.
    apply lft_incl_syntactic_refl.*) }
  specialize (Hκ0 κ'' (*Hκ''_static*) Hdone) as [κ''1_2 [Hκ'1_Hκ''1_2 ->]].
  exists κ''1_2.
  split; last done.
  done.

  (*apply new_semantic_
  iDestruct "Hκ'κ''" as "%";
    simpl in *; rename H3 into Hκ'_κ''.
  destruct Hκ'_κ'' as [κ'1 [n' [Hκ'_κ'1 ->]]];
    simpl in *.
  assert (Pos.iter_op lft_intersect n' (Pos.iter_op lft_intersect n κ1)
  ⊑₀ Pos.iter_op lft_intersect n' κ'1) as Hfirst.
  { apply Pos_iter_op_Proper=>//; apply _. }
  destruct (Hκ0 n'%positive (*κ''*) (Pos.iter_op lft_intersect n' κ'1) (*Hκ''*) (*Hκ'_κ'1*)Hfirst) as [κ''1 [Hκ''0_κ''1 ->]].
  iExists (n' * n)%positive, κ0, κ''1.
  repeat iSplit=>//; iPureIntro; simpl.
  iIntros (n'' κ'').
  setoid_rewrite <- (Pos_iter_op_mul n'' (n' * n)%positive); last by apply lft_intersect_assoc.
  intros (*Hκ''_static*) Hκ''_2 .
  specialize (Hκ0 (n'' * n')%positive).
  rewrite -Pos_iter_op_mul in Hκ0; last by apply lft_intersect_assoc.
  rewrite -Pos.mul_assoc in Hκ0.
  specialize (Hκ0 (Pos.iter_op lft_intersect n' κ'')).
  assert (Pos.iter_op lft_intersect (n'' * (n)) κ1 ⊑₀ Pos.iter_op lft_intersect (n'' * n') κ'').
  { rewrite Pos.mul_assoc. rewrite (Pos.mul_comm _ n').
    rewrite -Pos.mul_assoc.
    rewrite Pos_iter_op_mul; last apply lft_intersect_assoc.
    apply Pos_iter_op_Proper=>//; try apply _.
    eapply lft_incl_syntactic_trans; last done.
    do 2 (rewrite (Pos_iter_op_mul n''); last by apply lft_intersect_assoc).
    apply Pos_iter_op_Proper=>//; try apply _.
    apply 
    rewrite -{2}(Pos.mul_1_r n').
    apply Pos_iter_op_Proper=>//; try apply _.
    eapply lft_incl_syntactic_trans; last done.

  eapply Hκ0.
  eapply lft_incl_syntactic_trans; last done.
  do 2 (rewrite (Pos_iter_op_mul n''); last by apply lft_intersect_assoc).
  apply Pos_iter_op_Proper=>//; try apply _.

  { eapply Heapply Pos_iter_op_Proper=>//; try apply _.
  assert (Hdone : Pos.iter_op lft_intersect (n'' * (n' * n)) κ1 ⊑₀ κ'').
  { eapply lft_incl_syntactic_trans; last done.
    do 2 (rewrite (Pos_iter_op_mul n''); last by apply lft_intersect_assoc).
    apply Pos_iter_op_Proper=>//; try apply _.
    rewrite (Pos_iter_op_mul n'); last by apply lft_intersect_assoc.
    eapply lft_incl_syntactic_trans; first done.
    rewrite (Pos_iter_op_mul n'); last by apply lft_intersect_assoc.
    admit.
    (*done.*)
    (*apply Pos_iter_op_Proper=>//; try apply _.
    apply lft_incl_syntactic_refl.*) }
  specialize (Hκ0 κ'' (*Hκ''_static*) Hdone) as [κ''1_2 [Hκ'1_Hκ''1_2 ->]].
  exists κ''1_2.
  split; last done.
  done.


  iIntros "Hκκ' Hκ'κ''".
  rewrite /new_semantic_incl'.
  rewrite /new_syntactic_incl'.
  iDestruct "Hκκ'" as (κ0 Hκ0_κ' Hκ0) "Rκκ'";
    simpl in *.
  iDestruct "Hκ'κ''" as "%";
    simpl in *; rename H3 into Hκ'_κ''.
  pose proof (Hκ0 _ Hκ'_κ'') as Hκ''_2.
  destruct Hκ'_κ'' as [κ'1 [n' [Hκ'_κ'1 ->]]];
    simpl in *.
  (* assert (∃ x0 x1, κ' ⊑₀ (*Pos.iter_op lft_intersect n' *)x0 ∧ Pos.iter_op lft_intersect n' κ'1 = Pos.iter_op lft_intersect x1 x0) as Hκ''.
  { exists κ'1, n'. split; last done. done. }
  pose proof (Hκ0 (*Hκ''*) (*(Pos.iter_op lft_intersect n' κ'1)*)_ Hκ'') as Hκ''_2.*)
  iExists κ0.
  repeat iSplit=>//; iPureIntro; simpl.
  clear Hκ''_2.
  intros κ'' Hκ''_3.
  eapply Hκ0.
  exists κ'1.
  destruct Hκ0_κ' as [κ'0_2 [n'0_2 [Hκ' ->]]].
  destruct Hκ''_3 as [κ'0 [n'' [Hκ'0 ->]]].
  
  eapply Hκ0.
  exists ((*Pos.iter_op lft_intersect n' κ'0)*)κ'0, (n'' * n')%positive.
  split.
  { eapply lft_incl_syntactic_trans; first done.
  split; last done.
  
  destruct Hκ''_3 as [κ'0 [n'' [Hκ'0 ->]]].
  destruct Hκ0_κ' as [κ'0_2 [n'0_2 [Hκ' ->]]].
  exists (*(Pos.iter_op lft_intersect n' κ'0)*)(*(Pos.iter_op lft_intersect n' κ0)*)κ'1, (n' * n'0_2)%positive.
  split.
  { done. }
  { 
  eapply lft_incl_syntactic_trans; last done.
  spli
  assert (Hdone : ∃ x x0, κ' Pos.iter_op lft_intersect n' κ'1 

  pose proof (Hκ0 _ Hκ''_3).
  intros κ'' [κ'0 [n'' [Hκ'0 ->]]].
  destruct Hκ''_2 as [x0 [x1 [Hx1 Hf]]].
  eapply Hκ0.
  destruct Hκ'' as [x0 [x1 [Hx1 Hf]]].
  exists (*(Pos.iter_op lft_intersect n' κ'1)*)κ'1.
  exists (n'' * n')%positive.
  split; first done.
  exists κ'0, n''.
  split; last done.
  specialize (Hκ0 κ'').
  assert (Hdone : Pos.iter_op lft_intersect (n'' * (n' * n'')) κ'1 ⊑₀ κ'').

  exists _, (n'' * n')%positive.
  eapply Hκ''_2.
  iIntros (n'' κ'').
  setoid_rewrite <- (Pos_iter_op_mul n'' (n' * n)%positive); last by apply lft_intersect_assoc.
  intros (*Hκ''_static*) Hκ''_2 .
  specialize (Hκ'0 (n'' * n')%positive).
  rewrite -Pos_iter_op_mul in Hκ'0; last by apply lft_intersect_assoc.
  rewrite -Pos.mul_assoc in Hκ'0.
  assert (Hdone : Pos.iter_op lft_intersect (n'' * (n' * n)) κ'1 ⊑₀ κ'').
  { eapply lft_incl_syntactic_trans; last done.
    do 2 (rewrite (Pos_iter_op_mul n''); last by apply lft_intersect_assoc).
    apply Pos_iter_op_Proper=>//; try apply _.
    rewrite (Pos_iter_op_mul n'); last by apply lft_intersect_assoc.
    done.
    (*apply Pos_iter_op_Proper=>//; try apply _.
    apply lft_incl_syntactic_refl.*) }
  specialize (Hκ'0 κ'' (*Hκ''_static*) Hdone) as [κ''1_2 [Hκ'1_Hκ''1_2 ->]].
  exists κ''1_2.
  split; last done.
  done.

  
  
  .
  [κ''1 [Hκ''0_κ''1 ?]].
  rename H3 into Hκ'_κ'1
  destruct (Hκ'0 n' κ'' (*Hκ''*) Hκ'_κ'') as [κ''1 [Hκ''0_κ''1 ->]].

  destruct Hκ0_κ' as [κ1 [n [Hκ0_κ1 ->]]].
  iDestruct "Hκ'κ''" as (κ'1 n') "[% ->]";
    simpl in *; rename H3 into Hκ'_κ'1.
  iDestruct "Hκ'κ''" as (n' κ'0) "%";
    simpl in *.
  iDestruct "Hκκ'" as (κ1 n Hκ0_κ' Hκ0) "Rκκ'";
    simpl in *.
  iDestruct "Hκ'κ''" as (n' κ'0) "%";
    simpl in *; rename H3 into Hκ'_κ''.

  iDestruct "Hκκ'" as (n κ'0 κ'1) "([% [% ->]] & % & Rκκ')";
    simpl in *; rename H3 into Hκ'; rename H4 into Hκ'0_κ'1; rename H5 into Hκ'0.
  iDestruct "Hκ'κ''" as (n') "%";
    simpl in *; rename H3 into Hκ'_κ''.
  (* destruct (decide (κ'1 = static)) as [->|Hκ'1].
  { by rewrite lft_intersect_iter_static in Hκ'. } *)
  (* destruct (decide (κ'' = static)) as [->|Hκ''].
  { destruct Hκ'_κ'' as [κ''0 Hκ'_κ''].
    rewrite right_id in Hκ'_κ''.
    subst κ''0.
    rewrite Pos_iter_op_iter'; last apply lft_intersect_assoc.
    (* iLeft. *)
    iExists 1%positive.
    iPureIntro.
    apply lft_incl_syntactic_static. }*)
  (* assert (Hκ_κ'' : Pos.iter_op lft_intersect n' (Pos.iter_op lft_intersect n κ'1) ⊑₀ κ'').
  { admit. }*)
  destruct (Hκ'0 n' κ'' (*Hκ''*) Hκ'_κ'') as [κ''1 [Hκ''0_κ''1 ->]].
  (*iRight.*)
  iExists (n' * n)%positive, κ'0, κ''1.
  repeat iSplit=>//; iPureIntro; simpl.
  (*{ done. (*eapply lft_incl_syntactic_trans; first done.*) }
  { done. }*)
  iIntros (n'' κ'').
  setoid_rewrite <- (Pos_iter_op_mul n'' (n' * n)%positive); last by apply lft_intersect_assoc.
  intros (*Hκ''_static*) Hκ''_2 .
  specialize (Hκ'0 (n'' * n')%positive).
  rewrite -Pos_iter_op_mul in Hκ'0; last by apply lft_intersect_assoc.
  rewrite -Pos.mul_assoc in Hκ'0.
  assert (Hdone : Pos.iter_op lft_intersect (n'' * (n' * n)) κ'1 ⊑₀ κ'').
  { eapply lft_incl_syntactic_trans; last done.
    do 2 (rewrite (Pos_iter_op_mul n''); last by apply lft_intersect_assoc).
    apply Pos_iter_op_Proper=>//; try apply _.
    rewrite (Pos_iter_op_mul n'); last by apply lft_intersect_assoc.
    done.
    (*apply Pos_iter_op_Proper=>//; try apply _.
    apply lft_incl_syntactic_refl.*) }
  specialize (Hκ'0 κ'' (*Hκ''_static*) Hdone) as [κ''1_2 [Hκ'1_Hκ''1_2 ->]].
  exists κ''1_2.
  split; last done.
  done.
    (*eapply lft_incl_syntactic_trans; last done.

    eauto.
    specialize (Hκ
      simpl //=.
      done.
      f_equal.
    eapply Hκ'0.
    apply Hκ'0.
    apply Hκ'0.
    (assoc Pos.mul) in Hκ'0.
    rewrite -Pos_iter_op_mul in Hκ'0; last by apply lft_intersect_assoc.
    rewrite -Pos_iter_op_mul; last by apply lft_intersect_assoc.

    apply Hκ'0.
    iIntros (n'' κ'' Hκ''_static Hκ''_2).
  apply Hκ'0.
  rewrite -Pos_iter_op_mul in Hκ''_2; last by apply lft_intersect_assoc.
  
  iSplit.
  { iPureIntro.
    split; first by eapply lft_incl_syntactic_trans. *)*)
Qed.


Lemma new_any_semantic_incl_trans R κ κ' κ'' :
  (
    new_semantic_incl' R κ' κ'' -∗
    new_semantic_incl' R κ κ''
  )%I.
Proof.
  simpl.
  iIntros "Hκ'κ''".
  rewrite /new_semantic_incl'.
  iDestruct "Hκ'κ''" as (n' κ''0 κ''1) "([% ->] & % & Rκ'κ'')";
    simpl in *; rename H3 into Hκ''0_κ''1; rename H4 into Hκ''0.
  (*iDestruct "Hκ'κ''" as (n' κ''0 κ''1) "([% [% ->]] & % & Rκ'κ'')";
    simpl in *; rename H3 into Hκ'0; rename H4 into Hκ''0_κ''1; rename H5 into Hκ''0.*)
  iExists n'%positive, κ''0, κ''1.
  by repeat iSplit.
Qed.

(* κ = κ0 * κ1
   κ0^n = κ'
   κ' = κ'0 * κ'1
   κ'0^n = κ''

   Want:
   κ = κ''0 * κ''1
   κ''0^n'' = κ''

   κ''0 = (κ'')^(1/n'') = (κ'0^n)^(1/n'') = κ'0^(n - n'')

   κ''0 * κ''1 = κ = κ0 * κ1
   κ''0 = κ0 * κ1 / κ''1

   κ0 * κ1 / κ''1 = κ'0^(n - n'')

   

   
   
   *)

Lemma new_syntactic_syntactic_incl_trans κ κ' κ'' :
  (
    new_syntactic_incl' κ κ' -∗
    new_syntactic_incl' κ' κ'' -∗
    new_syntactic_incl' κ κ''
  )%I.
Proof.
  simpl.
  iIntros ([κ0 [n [Hκ_κ0 ->]]]) "Hκ'κ''".
  (*iDestruct (new_syntactic_incl_old with "Hκκ''") as (n') "%"; rename H3 into Hκ'κ'0.*)
  iDestruct "Hκ'κ''" as (κ'0 n') "[% ->]"; rename H3 into Hκ'κ'0.
  iPureIntro; simpl.
  revert n κ'0 Hκ'κ'0 n'.
  refine (Pos.peano_ind _ _ _).
  { intros κ'0 Hκ'κ'0 n'.
    exists κ'0, n'.
    by split; first by eapply lft_incl_syntactic_trans. }
  { intros n IHn κ'0 Hκ'κ'0 n'.
    destruct (decide (κ'0 = static)) as [->|Hκ'0].
    { exists static, n'%positive.
      split=>//.
      by apply lft_incl_syntactic_static. }
    destruct (decide (κ0 = static)) as [->|Hκ0].
    { rewrite lft_intersect_iter_static in Hκ'κ'0.
      pose proof (lft_incl_syntactic_anti_symm _ _ Hκ'κ'0 (lft_incl_syntactic_static _)) as <-.
      done.
      (*rewrite Pos.iter_op_succ in Hκ'κ'0; last by apply lft_intersect_assoc.
      rewrite left_id in Hκ'κ'0.
      by eapply IHn; eexists _; eauto. *) }
    destruct Hκ'κ'0 as [κ'1 Hκ'κ'0].
    destruct (decide (κ'1 = static)) as [->|Hκ'1].
    { rewrite left_id in Hκ'κ'0; subst κ'0.
      exists κ0, (n' * (Pos.succ n))%positive.
      by rewrite -Pos_iter_op_mul; last apply lft_intersect_assoc. }
    rewrite Pos.iter_op_succ in Hκ'κ'0; last by apply lft_intersect_assoc.
    pose proof (lft_intersect_cross_split _ _ _ _ _ Hκ'κ'0 eq_refl)
      as (ac & ad & bc & bd & ? & ? & ? & Hκ).
    subst.
    subst κ'0.
    pose proof (IHn (ac ⊓ bc)) as Hy.
    assert (Hdone : Pos.iter_op lft_intersect n (ac ⊓ bc) ⊑₀ (ac ⊓ bc)).
    { apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
      intros _ ? ?.
      eapply lft_incl_syntactic_trans; last done.
      apply lft_intersect_incl_syntactic_r. }
    subst κ0.
    specialize (Hy Hdone (n' * n)%positive).
    eapply IHn.
    subst.
    exists ad.
    (* rewrite left_id. *)
    rewrite (comm _ _ bd) assoc Hκ.
    eapply (inj (Inj := lft_intersect_inj_1 (ac ⊓ bc)) _ _).
    rewrite assoc (comm _ _ bc) assoc (comm _ _ ac) -assoc.
    rewrite 
    exists (ac ⊓ ad).
    eapply (inj (Inj := lft_intersect_inj_1 κ) _ _).
    (* If Pos.iter_op lft_intersect n' (bc ⊓ bd) ⊓ q = Pos.iter_op lft_intersect x0 x ⊓ q,
       we are good. *)
    clear Hκ'κ'0.
    subst.
    eexists _, _.
    rewrite Pos_iter_op_add.
    subst κ0 κ'0.
    rewrite assoc (comm _ _ bc) assoc (comm _ _ ac) -assoc in Hκ'κ'0.
    
    eexists bc, (n' * n)%positive.
    rewrite Pos_iter_op_iter' in Hκ; last apply lft_intersect_assoc.
    pose proof (IHn (ac ⊓ bc)) as Hy.
    assert (Hdone : Pos.iter_op lft_intersect n (ac ⊓ bc) ⊑₀ (ac ⊓ bc)).
    { apply lft_intersect_iter_ind_2; first by apply lft_incl_syntactic_refl.
      intros _ ? ?.
      eapply lft_incl_syntactic_trans; last done.
      apply lft_intersect_incl_syntactic_r. }
    specialize (Hy Hdone (n' * n)%positive).
    rewrite Pos_iter_op_mul in Hy; last apply lft_intersect_assoc.
    rewrite -Hκ in Hy.

      eapply lft_incl_syntactic_trans; last done.
    (* do 2 (rewrite (Pos_iter_op_mul n); last by apply lft_intersect_assoc).
    apply Pos_iter_op_Proper=>//; try apply _. *)
    rewrite (Pos_iter_op_mul n'); last by apply lft_intersect_assoc.
    done.
    (*apply Pos_iter_op_Proper=>//; try apply _.
    apply lft_incl_syntactic_refl.*) }
    e 
    t1 ⊑₀ κ'').
    eapply Hy.
    exists ac.
    pose proof (IHn (ad ⊓ bd)) as Hx.
    rewrite -Hκ in Hx.
    specialize (Hx (lft_incl_syntactic_refl _) n').
    rewrite Hκ in Hx.
    destruct Hx as [x [x0 [Hx Hxeq]]].
    exists x.
    exists x0.
    rewrite -Hκ in Hxeq.
    rewrite -Hxeq.
    rewrite Hκ.
    rewrite -H4.
    rewrite -Pos_iter_op_mul in Hx; last apply lft_intersect_assoc.
    rewrite Hκ in Hxeq.
    exists (ac ⊓ bc).
    exists (n' * n)%positive.
    split=>//.
    subst.
    destruct 
    exists (Pos.iter_op 
    exists (ac ⊓ bc).
    exists (n' * n)%positive.
    split;=>//.
    rewrite Pos_iter_op_mul; last apply lft_intersect_assoc.
    rewrite assoc (comm _ _ bc) assoc (comm _ _ ac) -assoc in Hκ'κ'0.
    rewrite -Hκ in Hκ'κ'0.
    eapply IHn.
    eapply (inj _ _ _) in Hκ'κ'0.
    exists static. rewrite left_id.
    rewrite assoc in Hκ'κ'0.
    rewrite -assoc in Hκ'κ'0.
    exists 
    assert (∃ κ: lft, κ'1 ⊓ κ'0 = κ'0 ⊓ κ'') as [κ'' Hκ''] by admit.
    rewrite Hκ'' in Hκ'κ'0.
    eapply IHn.
    exists κ''.
    eapply (inj _ _) in Hκ'κ'0 as ->.
    exists κ'1.
    eapply IHn.
    exists κ'1.
    exists κ0, n.
    rewrite Pos.iter_op_succ in Hκ'κ'0; last by apply lft_intersect_assoc.
    (* destruct (decide (κ0 = static)) as [->|Hκ0].
    { rewrite left_id in Hκ'κ'0.
      by eapply IHn; eexists _; eauto.
      (*eexists _; eauto.*)
      (* rewrite lft_intersect_iter_static.
      exists κ'0, n'.
      split; first by eapply lft_incl_syntactic_trans. *) } *)
    (* destruct Hκ'κ'0 as [κ''0 Hκ'κ'0].
    destruct Hκ'κ'0 as [κ''0 Hκ'κ'0]. *)
    destruct Hκ_κ0 as [κ1 <-].
    exists κ0.
    exists (n' * n)%positive.
    split; first done.
    pose proof (choose_correct (λ y, y ⊓ κ'0 = κ0 ⊓ Pos.iter_op lft_intersect n κ0) Hκ'κ'0).
    simpl in *.
    destruct (decide (∃ y, y = κ0)).
    exists n, κ0.
  revert n'.
  refine (Pos.peano_ind _ _ _).
  { simpl.
    destruct Hκ'κ'0 as [x Hx].
    exists κ0, n.
    split; first done.
  iExists κ'0.
  iExists 

  iExists κ0.
  iExists (n' * n)%positive.
  iPureIntro.
  split; first done.
  idestruct "Hκ_κ'" as (
  rewrite /new_semantic_incl'.
  iDestruct "Hκ'κ''" as (n' κ''0 κ''1) "([% ->] & % & Rκ'κ'')";
    simpl in *; rename H3 into Hκ''0_κ''1; rename H4 into Hκ''0.
  (*iDestruct "Hκ'κ''" as (n' κ''0 κ''1) "([% [% ->]] & % & Rκ'κ'')";
    simpl in *; rename H3 into Hκ'0; rename H4 into Hκ''0_κ''1; rename H5 into Hκ''0.*)
  iExists n'%positive, κ''0, κ''1.
  by repeat iSplit.
Qed.


  done.
  done.
  done.

  iDestruct "Hκ'κ''" as (n') "%";
    simpl in *; rename H3 into Hκ'_κ''.
  destruct (decide (κ'' = static)) as [->|Hκ''].
  { iLeft.
    iExists 1%positive.
    iPureIntro.
    apply lft_incl_syntactic_static. }
  (* assert (Hκ_κ'' : Pos.iter_op lft_intersect n' (Pos.iter_op lft_intersect n κ'1) ⊑₀ κ'').
  { admit. }*)
  destruct (Hκ'0 n' κ'' Hκ'' Hκ'_κ'') as [κ''1 [Hκ''0_κ''1 ->]].
  iRight.
  iExists (n' * n)%positive, κ'0, κ''1.
  repeat iSplit; last done; iPureIntro; simpl.
  { done. (*eapply lft_incl_syntactic_trans; first done.*) }
  { done. }
  iIntros (n'' κ'').
  setoid_rewrite <- (Pos_iter_op_mul n'' (n' * n)%positive); last by apply lft_intersect_assoc.
  intros Hκ''_static Hκ''_2 .
  specialize (Hκ'0 (n'' * n')%positive).
  rewrite -Pos_iter_op_mul in Hκ'0; last by apply lft_intersect_assoc.
  rewrite -Pos.mul_assoc in Hκ'0.
  assert (Hdone : Pos.iter_op lft_intersect (n'' * (n' * n)) κ'1 ⊑₀ κ'').

Lemma lft_incl_stronger_trans κ κ' κ'': lft_incl_stronger κ κ' -∗ lft_incl_stronger κ' κ'' -∗ lft_incl_stronger (*(κ ⊓ κ)*)κ κ''.
Proof.
  iIntros "H1 H2".
  iPoseProof (lft_incl_stronger_semantic with "H1") as "#H1s".
  iPoseProof (lft_incl_stronger_semantic with "H2") as "#H2s".
  destruct (decide (κ'' = static)) as [->|Hκ'']; first by (iLeft; iAlways).
  destruct (decide (κ' = static)) as [->|Hκ'].
  { iRight; iLeft.
    iDestruct "H2" as "#[%|[H2|H2]]"; first done; iAlways.
    { iMod "H2" as (n') "(H2acc & _ & H2)".
      iExists n'%positive.
      rewrite !lft_intersect_iter_static.
      iSplitL "H2acc".
      { iIntros "!>" (q) "$".
        iMod ("H2acc" with "[]") as "[$ _]"; first by iApply lft_tok_static.
        auto. }
      iSplitR; first by (iAlways; iApply lft_incl_dead; last iApply lft_incl_trans). 
      iIntros "!>" (κ''0 n'') "{H1s H2s} Hstrong".
      iIntros (q) "[_ Hκ'']".
      iApply ("H2" $! (κ ⊓ κ''0) n'' with "[Hstrong] [$Hκ'']"); first by rewrite left_id.
      iApply lft_tok_static. }
    iDestruct "H2" as (κ'0 n') "(H2 & _)".
    rewrite lft_intersect_iter_static /lft_incl_stronger' greatest_fixpoint_unfold.
    iDestruct "H2" as "(H2acc & _)".
    iSpecialize ("H2acc" $! (1 + 1)%Qp).
    iDestruct "H2acc" as "[H2acc _]".
    rewrite -lft_tok_sep.
    iMod ("H2acc" with "[]") as "[Hκ'' _]"; first by iApply lft_tok_static.
    iDestruct (lft_tok_valid with "Hκ''") as "[%|%]"; [done|rename H3 into Hcontra].
    by apply Qp_not_plus_q_ge_1 in Hcontra. }
  iDestruct "H2" as "[%|[#H2|H2]]"; first done.
  { iDestruct "H1" as "[%|[#H1|H1]]"; first done.
    { iRight; iLeft; iAlways.
      iPoseProof "H1" as "> H1'".
      iPoseProof "H2" as "> H2'".
      iDestruct "H1'" as (n) "(H1acc & H1dead & H1')".
      iDestruct "H2'" as (n') "(H2acc & H2dead & H2')".
      (* iMod (inv_alloc (↑lftN) with "[H1acc H2acc]"). *)
      iExists (n' * n)%positive.
      iSplitL "H1acc H2acc".
      { iIntros "!>" (q) "Hκ".
        rewrite Pos_iter_op_mul; last by apply lft_intersect_assoc.
        rewrite -lft_tok_mul_intersect_iter.
        iMod ("H1acc" with "Hκ") as "[Hκ' Hclose']".
        rewrite lft_tok_mul_intersect_iter.
        iMod ("H2acc" with "Hκ'") as "[$ Hclose'']".
        iIntros "!> Hκ''".
        iMod ("Hclose''" with "Hκ''") as "Hκ'".
        by iApply "Hclose'". }
      iSplitR; first by (iAlways; iApply lft_incl_dead; last iApply lft_incl_trans). 
      iIntros "!>" (κ''0 n'') "Hs2".
      iIntros (q) "[Hκ Hκ''1]".
      destruct (decide (κ''0 = static)) as [->|Hκ''0].
      { rewrite right_id.
        rewrite {5}/lft_incl_stronger' greatest_fixpoint_unfold.
        iDestruct "Hs2" as "(Hs2acc & Hs2inj & Hs2dead)".
        change (uncurry _) with (lft_incl_stronger').
        iSpecialize ("Hs2acc" $! q).
        iDestruct "Hs2acc" as "[_ Hs2acc]".
        iMod ("Hs2acc" with "Hκ") as "Hκ''2".
        rewrite -(lft_tok_mul_intersect_iter n'' κ'').
        admit.
         (* If we *know* the second n ≥ the first, we can pick the bigger n2 and n1 for "our"
            n (proving the acc part, and using to prove the validity part) but use the smaller
            n for the "acc" part of proving validity. *) }
      admit. }
    iDestruct "H1" as (κ0 n) "(H1 & H1v)".
    rewrite {2}/lft_incl_stronger' greatest_fixpoint_unfold.
    iDestruct "H1" as "#(H1acc & H1inj & H1dead)".
    change (uncurry _) with (lft_incl_stronger').
    iRight; iLeft; iAlways.
    iPoseProof "H2" as "> H2'".
    iDestruct "H2'" as (n') "(H2acc & H2dead & H2')".
    iExists (n' * n)%positive.
    iSplitL "H2acc".
    { iIntros "!>" (q) "Hκ".
      rewrite Pos_iter_op_mul; last by apply lft_intersect_assoc.
      rewrite -lft_tok_mul_intersect_iter.
      iSpecialize ("H1acc" $! (q * n')%Qp).
      iDestruct "H1acc" as "[H1acc Hclose']".
      rewrite -lft_tok_sep.
      iMod ("H1acc" with "Hκ") as "[Hκ' Hκ0]".
      rewrite (lft_tok_mul_intersect_iter n' κ').
      iMod ("H2acc" with "Hκ'") as "[$ Hclose'']".
      iIntros "!> Hκ''".
      iMod ("Hclose''" with "Hκ''") as "Hκ'".
      by iApply ("Hclose'" with "[$Hκ' $Hκ0]"). }
    iSplitR; first by (iAlways; iApply lft_incl_dead; last iApply lft_incl_trans). 
    iIntros "!>".
    (* rewrite {2}/lft_incl_stronger'. rewrite greatest_fixpoint_unfold.
    change (uncurry _) with (lft_incl_stronger').
    iDestruct "H2acc" as "(H2acc & _)".
    iSpecialize ("H2acc" $! (1 + 1)%Qp).
    iDestruct "H2acc" as "[H2acc _]".
    rewrite -lft_tok_sep.*)
    (* iMod ("H2acc" with "[]") as "[Hκ'' _]"; first by iApply lft_tok_static.
    iDestruct (lft_tok_valid with "Hκ''") as "[%|%]"; [done|rename H3 into Hcontra].
    by apply Qp_not_plus_q_ge_1 in Hcontra. }

    iDestruct  *)
    admit. }
  iDestruct "H2" as (κ'0 n') "(#H2 & H2v)".
  iPoseProof "H2" as "H2'".
  rewrite {2}/lft_incl_stronger' greatest_fixpoint_unfold.
  iDestruct "H2'" as "(H2acc & H2inj & H2dead)".
  change (uncurry _) with (lft_incl_stronger').
  iDestruct "H1" as "[%|[#H1|H1]]"; first done.
  { iRight; iLeft.
    iDestruct "H2v" as "#H2v".
    iAlways.
    iPoseProof "H1" as "> H1'".
    iDestruct "H1'" as (n) "(H1acc & H1dead & H1')".
    iExists (n' * n)%positive.
    iSplitL "H1acc".
    { iIntros "!>" (q) "Hκ".
      rewrite Pos_iter_op_mul; last by apply lft_intersect_assoc.
      rewrite -lft_tok_mul_intersect_iter.
      iSpecialize ("H2acc" $! q).
      iDestruct "H2acc" as "[H2acc Hclose'']".
      rewrite -lft_tok_sep.
      iMod ("H1acc" with "Hκ") as "[Hκ' Hclose']".
      rewrite (lft_tok_mul_intersect_iter n' κ').
      iMod ("H2acc" with "Hκ'") as "[$ Hκ'0]".
      iIntros "!> Hκ''".
      iMod ("Hclose''" with "[$Hκ'' $Hκ'0]") as "Hκ'"; first done.
      by iApply ("Hclose'" with "Hκ'"). }
    iSplitR; first by (iAlways; iApply lft_incl_dead; last iApply lft_incl_trans). 
    iIntros "!>" (κ''0 n''0) "{H1s H2s} Hs2".
    iIntros (q) "[Hκ Hκ'']".
    (* destruct (Pos.succ_pred_or n') as [->| Hn'eq].
    { simpl.
      admit. } *)
    (* n' * κ' ≡ κ'' + κ'0
       n''0 * κ'' ≡ κ + κ''0
       n' * n''0 * κ' ≡ n''0 * κ'' + n''0 * κ'0
                      ≡ κ + κ''0 + n''0 * κ'0

       Then: ∀ q0, (q0).[κ] ∗ (q0).[κ'] =∗ ✓ (q0 + n * q0)

       n * κ → κ'
       n * n''0 * κ'' ≡ n * κ + n * κ''0
                      → κ' + n * κ''0

       n * n''0 * κ'' ≡ n * κ + n * κ''0
                      → κ' + n * κ''0

       Then need: (q0 + n' * q0 = q + (n' * n) * q)
                   q0 * (1 + n') = (1 + n' * n) * q
                   q0 = (1 + n' * n) / (1 + n') * q
                      = (1 + n' * (n - 1) / (1 + n')) * q

       So we have to get ((1 + (n - 1) / (n' + 1)) * q).[κ' ⊓ κ''] to win.

       

       (1 + n' * n) * q = (1 + n) * q0
       (1 + n' * n) / (1 + n) * q = q0
       (1 + n + (n' - 1) * n) / (1 + n) * q = q0
       (1 + (n' - 1) / (1 + n)) * q = q0

       So we have to get ((1 + (n' - 1) / (n + 1)) * q).[κ ⊓ κ'] to win.

       We can easily get (1 / n''0) * (κ + κ''0) * q.

       We can also easily (once we fix things) get (1 / n) * κ).
     *)
    iSpecialize ("H1'" $! (κ''0 ⊓ (Pos.iter_op lft_intersect (*(Pos.pred n')*)n' κ'0)) (n' * n''0)%positive).
    (* destruct (Pos.succ_pred_or n) as [->| Hneq].
    { simpl.
      admit. } *)
    iSpecialize ("H2v" $! ((*κ0 ⊓*)(Pos.iter_op lft_intersect (*(Pos.pred n)*)n κ''0)) (n * n''0)%positive).
    (* REasoning:
       Suppose that we always require 1/2 of the token to be preserved for non syntactic
       inclusion.

       If B is non-syntactic, just choose B and you get half the token.

       If A is non-syntactic and B is syntactic, you can get B from A, so you can get half of
       B (assuming we fix the lattice issue).

       If both syntactic, just use normal transitivity.

       Interesting thing (for syntactic' possibility): suppose we can show that for κ ≤ κ'
       to be non-syntactic, κ' cannot be syntactically included in κ0 ⊓ κ0 for any κ0 ≠ static.
       Then if κ'^n = κ'' ∧ κ'0, either κ'' = static (in which case we're done and can easily
       show standard syntactic inclusion), κ'0 = static (in which case we know κ'' = κ'^n and
       thus can show that (q'').[κ] -∗ ✓(q'' * n)), or κ'' = κ''_1^n and κ'0 = κ'0_1^n.  Then
       these are the GLB cases.  In these cases you can get

       ∃ κ0, (1/2).[κ0] where κ'' = (κ0)^n,

       (in this case κ0 = κ').

       so if you have at least (1/(2n)).[κ''] you are definitely done no matter what n is.

       Moreover if this was the case initially, then what you actually show is that you can't have
       *κ0* syntactically included in κ1 ⊓ κ1 for any κ1 ≠ static, or another way of saying it
       is that κ' is not syntactically included in Pos.iter_op lft_intersect (Pos.succ n) κ1
       for any κ1 ≠ static.  It's not clear to me whether one of these statements is stronger
       under the multiset model.  I think the latter implies the former but I'm not sure about
       the other direction.  I think it probably still works though and is easier to use.  I mean
       it is basically saying every non-1 factor in κ0 appears at most once, so presumably this
       means every non-1 factor in κ' appears either 0 or n times?  Then of course every factor
       that's not static (1) appears at most n times as well.  But that does make me think the
       former might actually be a stronger statement, but probably not once you factor in the
       knowledge that κ' = (κ0)^n.

       Anyway in this case 

       Should be able to prove:
⊑

       Definition new_semantic_incl (κ κ' : lft) (R : iProp Σ) : iProp Σ :=
       ∃ κ'0, κ' ⊑₀ κ'0 ∧ κ' = Pos.iter_op κ'0 ∧
       ∀ (n' : positive) κ'' (_ : Pos.iter_op n' κ' ⊑₀ κ''),
         ∃ κ''0, ⌜κ'0 ⊑₀ κ''0 ∧ κ'' = Pos.iter_op n' κ''0⌝

       in addition to being able to derive the existence
       of (1/2).[κ'], so we can conclude that (q).[κ''] -∗ ✓(q * (n + 1)) which means )
       
       non-static in it with higher 

       If both A and B are syntactic, then we're fine and can just use transitivity as usual.
     *)

    iSpecial
    (* Pos.iter_op lft_intersect n''0 κ'' ⊓ κ'0 ≡ Pos.iter_op lft_intersect n'0 κ' ⊓ κ'1 *)

    iMod "H1" as (n) "(H1acc & H2inj & H2)".
      iExists n2%positive.
      rewrite !lft_intersect_iter_static.
      iSplitL "H2acc".
      { iIntros "!>" (q) "$".
        iMod ("H2acc" with "[]") as "[$ _]"; first by iApply lft_tok_static.
        auto. }
      iSplitR; first by (iAlways; iApply lft_incl_dead; last iApply lft_incl_trans). 
      iIntros "!>" (κ'0 n') "{H1s H2s} Hstrong".
      iIntros (q) "[_ Hκ'']".
      iApply ("H2" $! (κ ⊓ κ'0) n' with "[Hstrong] [$Hκ'']"); first by rewrite left_id.
      iApply lft_tok_static. }

      iSplitL "H2acc".
      { iIntros "!>" (q) "$".
    iSpecialize ("H" $! (1 + q)%Qp).

        iMod ("H2acc" with "[]") as "?"; first by iApply lft_tok_static.
        auto. }
      
      
      (* iIntros (q). *)
    (* iRight; iSplit; iIntros "Hκ"; last by iApply lft_tok_static. *)
    (*iLeft.*)
    (*iDestruct (R_acc with "H1o'") as "H".*)
    (*iDestruct (R_acc with "H1o") as "H".*)
    iSpecialize ("H" $! (1 + q)%Qp).
    iDestruct "H" as "[H _]".
    rewrite -lft_tok_sep.
    iMod ("H" with "[]") as "[Hκ'' _]"; first by iApply lft_tok_static.
    iDestruct (lft_tok_valid with "Hκ''") as "[%|%]"; [done|rename H3 into Hκ''].
    by apply Qp_not_plus_q_ge_1 in Hκ''.
      iApply "H2".
      setoid_rewrite (right_id _ lft_intersect static).


      iIntros "{$H2dead}".
      iFrame "H2".
      iDestruct 
      /lft_incl_stronger' greatest_fixpoint_unfold.
      iExists static.
  (*iDestruct "H2" as "[%|[[#H2static H2]|H2]]"; first done.*)
  iDestruct "H2" as "[%|[H2|H2]]"; first done.
  { iDestruct "H1" as "[%|[H1|H1]]"; first apply leibniz_equiv in H3 as ->.
    { 
    (*iDestruct "H1" as "[%|[[#H1static #H1v]|H1]]".*)
    iRight; iLeft.
    iDestruct "H2" as "#H2".
    iAlways.
    iMod "H2" as (n) "H2".
    iExists n.
  }
  (* { by simplify_eq=>//; iApply lft_incl_stronger_static. } *)
  (* { iDestruct "H1" as "[%|[[#H1static #H1v]|H1]]".
    { simplify_eq=>//.
      iRight; iLeft.
    iRight; iLeft.
    iSplitR; first done.
    { by iRight; iLeft.
    { simplify_eq=>//.
      iRight; iLeft.
      setoid_rewrite <- lft_tok_static.
      iRight; iLeft. iSplitR; first done.
      iDestruct "H2" as "#H2".
      iIntros "!#" (q) "[_ Hκ]".
      iApply "H2"; auto.
      (*iApply lft_incl_stronger_static.*) }
    

    first by iLeft.
    iRight; iLeft.
    iSplitR; first done.
    iIntros (q).
    

  }*)
  iDestruct "H2" as (κ2 n2) "[H2 H2v]".
  destruct (decide (κ' = static)) as [->|Hκ'].
  { iRight; iLeft.
    iSplitR; first done.
    iIntros (q).
    (* rewrite left_id.
    iDestruct ("Hv2" $! κ 1%positive) as "#Hv2". *)
    rewrite lft_intersect_iter_static /lft_incl_stronger' greatest_fixpoint_unfold.
    iDestruct "H2" as "(H2acc & _ & _)".
    iDestruct ("H2acc" $! q) as "[#H2acc _]".
    rewrite -lft_tok_sep.
    iIntros "!# Hκ''1".
    iMod ("H2acc" with "[]") as "[Hκ''2 _]"; first by iApply lft_tok_static.
    iCombine "Hκ''1 Hκ''2" as "Hκ''".
    by iDestruct (lft_tok_valid with "Hκ''") as "[%|%]". }
  (*destruct (decide (κ = static)) as [->|Hκ].
  { 
    iDestruct "H1" as "[%|[[#H1static #H1v]|H1]]"; first done.
    { iRight; iLeft.
      iExists κ2, n2.
      rewrite lft_intersect_iter_static.

    iRight; iLeft.
    iSplitR.
    { iAlways. by iApply lft_incl_trans. }
    iIntros (q).
    { iDestruct "H1o" as (κ''1 n1) "H1o".
    rewrite lft_intersect_iter_static.
    (*rewrite Pos_iter_op_iter'; last by apply lft_intersect_assoc.
    pose proof (Pos2Nat.is_succ n1) as [n1' ->].
    rewrite (lft_intersect_assoc κ' κ''1) !(lft_intersect_comm _ κ''1) -lft_intersect_assoc.
    iDestruct (R_inj with "H1o") as "H1o'".*)
    iRight; iIntros (q).
    (* iRight; iSplit; iIntros "Hκ"; last by iApply lft_tok_static. *)
    iLeft.
    (*iDestruct (R_acc with "H1o'") as "H".*)
    iDestruct (R_acc with "H1o") as "H".
    iSpecialize ("H" $! (1 + q)%Qp).
    iDestruct "H" as "[H _]".
    rewrite -lft_tok_sep.
    iMod ("H" with "[]") as "[Hκ'' _]"; first by iApply lft_tok_static.
    iDestruct (lft_tok_valid with "Hκ''") as "[%|%]"; [done|rename H3 into Hκ''].
    by apply Qp_not_plus_q_ge_1 in Hκ''.

    iDestruct "H1" as "(H2acc & _ & _)".
    rewrite lft_intersect_iter_static.
    (*rewrite Pos_iter_op_iter'; last by apply lft_intersect_assoc.
    pose proof (Pos2Nat.is_succ n1) as [n1' ->].
    rewrite (lft_intersect_assoc κ' κ''1) !(lft_intersect_comm _ κ''1) -lft_intersect_assoc.
    iDestruct (R_inj with "H1o") as "H1o'".*)
    iRight; iIntros (q).
    (* iRight; iSplit; iIntros "Hκ"; last by iApply lft_tok_static. *)
    iLeft.
    (*iDestruct (R_acc with "H1o'") as "H".*)
    iDestruct (R_acc with "H1o") as "H".
    iSpecialize ("H" $! (1 + q)%Qp).
    iDestruct "H" as "[H _]".
    rewrite -lft_tok_sep.
    iMod ("H" with "[]") as "[Hκ'' _]"; first by iApply lft_tok_static.
    iDestruct (lft_tok_valid with "Hκ''") as "[%|%]"; [done|rename H3 into Hκ''].
    by apply Qp_not_plus_q_ge_1 in Hκ''. } *)
  iDestruct "H1" as "[%|[[#H1static #H1v]|H1]]"; first done.
  { { iRight; iLeft.
      iSplitR.
      { iAlways. by iApply lft_incl_trans. }
      destruct (decide (κ2 = static)) as [->|Hκ2].
      { rewrite right_id.
        rewrite {1}/lft_incl_stronger' greatest_fixpoint_unfold.
        iDestruct "H2" as "(#H2acc & H2inj & H2dead)".
        iIntros (q).
        iDestruct ("H2acc" $! q%Qp) as "[_ H2acc']".
        iIntros "!# Hκ''".
        iMod ("H2acc" with "Hκ''") as "Hκ'".
        rewrite -lft_tok_mul_intersect_iter.
        iDestruct (lft_tok_valid with "Hκ'") as "[%|%]"; first done.
        setoid_rewrite frac_valid' in H3.
        iAssert ().
        nrewrite -(Pos2Nat.id n2).
        pose proof (Pos2Nat.is_succ n2) as [n ->].
        rewrite -Pos.of_nat_succ.
        rewrite Zpos_P_of_succ_nat.
        simpl.
        rewrite SuccNat2P


        iIntros "!# Hκ''1".
    iMod (lft_incl_acc _ _ _ q with "H1static []") as (q') "[Hκ' Hclose']"; first done.
      setoid_rewrite lft_intersect_iter_static.

    iRight; iRight.
    
    iRight; iLeft.
    iSplitR.
    { iAlways. by iApply lft_incl_trans. }
    iIntros (q).
    iDestruct "H2" as "#H2".
    iDestruct "H2v" as "#H2v".
    rewrite {1}/lft_incl_stronger' greatest_fixpoint_unfold.
    iDestruct "H2" as "(#H2acc & H2inj & H2dead)".
    iIntros "!# Hκ''1".
    iMod (lft_incl_acc _ _ _ q with "H1static []") as (q') "[Hκ' Hclose']"; first done.
    { iApply lft_tok_static. }
    rewrite (lft_tok_div_intersect_iter n2 κ').
    iDestruct ("H2acc" $! (q' / n2)%Qp) as "[H2acc' _]".
    iMod ("H2acc'" with "Hκ'").
    (* iMod (lft_incl_acc with "H2s Hκ'") as (q'') "[Hκ''2 Hclose'']"; first done.
    iCombine "Hκ''1 Hκ''2" as "Hκ''".
    iDestruct (lft_tok_valid with "Hκ''") as "[%|%]"; [done|rename H3 into Hv].*)
    admit. }
  iDestruct "H1" as (κ1 n1) "[H1 H1v]".
(*    
    iSplit.
  { iRight; iLeft.
    iSplitR; first done.
    iIntros (q).
    (* rewrite left_id.
    iDestruct ("Hv2" $! κ 1%positive) as "#Hv2". *)
    rewrite lft_intersect_iter_static /lft_incl_stronger' greatest_fixpoint_unfold.
    iDestruct "H2" as "(H2acc & H2inj & H2dead)".
    iDestruct ("H2acc" $! q) as "[#H2acc _]".
    rewrite -lft_tok_sep.
    iIntros "!# Hκ''1".
    iMod ("H2acc" with "[]") as "[Hκ''2 _]"; first by iApply lft_tok_static.
    iCombine "Hκ''1 Hκ''2" as "Hκ''".
    by iDestruct (lft_tok_valid with "Hκ") as "[%|%]".

    by iApply lft_tok_valid.
    
    "Hκ".
    iSplit; first done.
    
  iIntros "[->|[[#Hκ' _]|#Hstrong]]".
  { by iApply lft_incl_static. }
  { iApply lft_incl_trans; last done.
    by iApply lft_incl_static. }
  iDestruct "Hstrong" as (κ'' n) "[Hstrong _]".*)
  rewrite /lft_incl_stronger' greatest_fixpoint_unfold.
  iDestruct "Hstrong" as "(Hacc & _ & [Hdead _])".
  rewrite -lft_dead_intersect_iter -lft_dead_or.
  iApply lft_incl_intro.
  iAlways; iSplitL; last by (iIntros; iApply "Hdead"; auto).
  iIntros (q) "Hκ".
  iExists (q / n)%Qp.
  iDestruct ("Hacc" $! (q / n)%Qp) as "[H Hclose]".
  rewrite -lft_tok_div_intersect_iter -lft_tok_sep.
  iMod ("H" with "Hκ") as "[$ Hκ'']".
  iIntros "!> Hκ".
  by iApply ("Hclose" with "[$Hκ Hκ'']").

  (* κ and κ ∧ κ *)
  (* destruct (decide (κ'' = static)) as [->|Hκ''].
  { iApply lft_incl_stronger_static. } *)
  iPoseProof (lft_incl_stronger_semantic with "H1") as "H1s".
  iPoseProof (lft_incl_stronger_semantic with "H2") as "H2s".
  iDestruct "H1" as "[H1 _]".
  iDestruct "H2" as "[H2 _]".
  iSplitL; last by (iAlways; iApply lft_incl_dead; last iApply lft_incl_trans). 
  iClear "H1s H2s".
  iDestruct ("H1") as (κ0 n) "[% H1]"; rename H3 into Hκ0κ'.
  iDestruct ("H2") as (κ'0 n') "[% H2]"; rename H3 into Hκ'0κ''.
  iDestruct "H2" as "(#H2s & H2)".
  (* iDestruct "H2" as "(#H2s & H2 & Hclose)". *)
  destruct (decide (κ'0 = static)) as [->|Hκ'0].
  { iExists static, n'.
    iAlways.
    iSplit; first by (iPureIntro; apply lft_incl_syntactic_static).
    iSplit; first auto.
    by iFrame "#". }
  destruct (decide (κ' = static)) as [->|Hκ'].
  { simpl.
    destruct Hκ'0κ'' as [? Hcontra].
    rewrite lft_intersect_comm in Hcontra.
    rewrite lft_intersect_iter_static in Hcontra.
    by apply lft_intersect_static_L in Hcontra. }
  (* destruct (decide (κ'' = static)) as [->|Hκ'0].
  { iIntros (q) "Hκ".
    iMod ("H1" with "Hκ") as (n) "(_ & Hκ' & Hclose)".
    iExists 1%positive.
    iMod ("H2" with "Hκ'") as (n') "(_ & Hκ' & Hclose')".
    iSplit; last done.
    by (iPureIntro; apply lft_incl_syntactic_static). } *)
  rewrite /lft_incl_stronger_once.
  destruct (decide (κ0 = static)) as [->|Hκ0].
  { iAlways.
    (* destruct (decide (κ = static)) as [->|Hκ]; last first.
    { destruct Hκ0κ' as [? Hcontra].
      rewrite lft_intersect_comm in Hcontra.
      rewrite left_id in Hcontra.
      subst x.
      by apply lft_intersect_static_L in Hcontra. } *)
    iExists static, n'.
    iSplit; first by (iPureIntro; apply lft_incl_syntactic_static).
    (* iExists (κ'0(* ⊓ Pos.iter_op lft_intersect n' κ*))(*κ'0*), n'%positive. *)
    (* iExists (κ'0 ⊓ Nat.iter (Pos.to_nat n) (lft_intersect κ) static)(*κ'0*), n'%positive. *)
    (* iSplit.
    { iPureIntro.
      eapply lft_incl_syntactic_trans; [apply lft_intersect_incl_syntactic_l|done]. } *)
    iSplit; first by iLeft.
    (*iSplit; first by iRight.*)
    iDestruct "H1" as "(_ & H1)".
    (* iDestruct "H1" as "(_ & H1 & Hclose')". *)
    (*iSplitL; *)iIntros (q) "Hκ".
    (*- iMod ("H1" $! (q * n')%Qp with "[]") as "Hκ'"; first by iApply lft_tok_static.*)
      iMod ("H1" $! (q * n')%Qp with "[]") as "[Hκ' Hclose']"; first by iApply lft_tok_static.
      rewrite (lft_tok_mul_intersect_iter).
      iDestruct (lft_incl_syntactic_acc _ _ _ Hκ'0κ'' with "Hκ'") as "[Hκ' Hclose'']".
      (* rewrite -Qp_one_pos Qp_mult_1_r. *)
      (*by iMod ("H2" $! q with "Hκ'") as "$".*)
      iMod ("H2" $! q with "Hκ'") as "[$ Hclose]".

      (* iMod ("H2" $! q with "[]") as "$".
      rewrite -lft_tok_sep.
      iMod ("H2" $! q with "[]") as "$".
      { iApply lft_tok_static. }
      rewrite -Qp_one_pos Qp_mult_1_r.
      iIntros "!>".
      iClear "#".
      iInduction n' as [|n'] "IH" using Pos.peano_ind.
      { by rewrite -Qp_one_pos Qp_mult_1_r. }
      rewrite (Pos.iter_op_succ _ _ lft_intersect_assoc) -lft_tok_sep -Pos.add_1_l.
      assert (q * (1 + n')%positive = q * 1 + q * n'%positive)%Qp as ->.
      { assert ((1 + n') = (1 + n')%positive)%Qp as <-.
        { apply Qp_eq.
          by rewrite /= -Z2Qc_inj_1 -Z2Qc_inj_add -Pos2Z.inj_add. }
        rewrite Qp_one_pos.
        apply Qp_eq.
        simpl.
        field. }
      rewrite Qp_mult_1_r.
      iDestruct "Hκ" as "[$ Hκ]".
      by iApply "IH". *)
    - (* rewrite -lft_tok_sep.
      iDestruct "Hκ" as "[Hκ'0 Hκ]".
      iMod ("Hclose" $! q with "Hκ'0") as "_".
      rewrite -Qp_one_pos Qp_mult_1_r.
      iIntros "!>".
      iClear "#".
      iInduction n' as [|n'] "IH" using Pos.peano_ind.
      { by rewrite -Qp_one_pos Qp_mult_1_r. }
      rewrite (Pos.iter_op_succ _ _ lft_intersect_assoc) -lft_tok_sep -Pos.add_1_l.
      assert (q * (1 + n')%positive = q * 1 + q * n'%positive)%Qp as ->.
      { assert ((1 + n') = (1 + n')%positive)%Qp as <-.
        { apply Qp_eq.
          by rewrite /= -Z2Qc_inj_1 -Z2Qc_inj_add -Pos2Z.inj_add. }
        rewrite Qp_one_pos.
        apply Qp_eq.
        simpl.
        field. }
      rewrite Qp_mult_1_r.
      iDestruct "Hκ" as "[$ Hκ]".
      by iApply "IH".*)
      iIntros "!> _ !>".
      by iApply lft_tok_static.
  }
  iDestruct "H2s" as "[->|#H2s]"; first done.
  destruct (decide (κ = static)) as [->|Hκ].
  { destruct Hκ0κ' as [x Hcontra].
    rewrite lft_intersect_comm in Hcontra.
    rewrite lft_intersect_iter_static in Hcontra.
    by apply lft_intersect_static_L in Hcontra. }
  (*iDestruct "H1" as "([->|#H1s] & H1 & Hclose')"; first done.*)
  iDestruct "H1" as "([->|#H1s] & H1)"; first done.
  (*   exists (Nat.iter (S n'') (lft_intersect κ'0) κ''0), ((S n'') * n' + n'')%nat. *)
  iAlways.
  (* ⊓ *)
  iExists ((*⊓*)Pos.iter_op lft_intersect n' κ0), (n' (***)* n)%positive.
  (* iExists ((Pos.iter_op lft_intersect n κ0) ⊓ κ'0), (n * n')%positive. *)
  iSplit(*; first done*).
  { iPureIntro.
    rewrite Pos_iter_op_mul; last by apply lft_intersect_assoc.
    by apply (Pos_iter_op_Proper); try apply _. }
  iSplit; last first.
  (* iSplitL; iIntros (q) "Hκ". *)
  iIntros (q) "Hκ".
  { rewrite -(lft_tok_mul_intersect_iter n').
    (*iMod ("H1" with "Hκ") as "Hκ'".*)
    iMod ("H1" with "Hκ") as "[Hκ' Hclose']".
    rewrite (lft_tok_mul_intersect_iter n').
    iDestruct (lft_incl_syntactic_acc _ _ _ Hκ'0κ'' with "Hκ'") as "[Hκ' Hclose'']".
    (*by iApply "H2". }
  { *)
    iMod ("H2" with "Hκ'") as "[$ Hclose]".
    iIntros "!> Hκ".
    iMod ("Hclose" with "Hκ") as "Hκ'0".
    rewrite -(lft_tok_mul_intersect_iter n').
    iDestruct ("Hclose''" with "Hκ'0") as "Hκ'".
    by iApply "Hclose'". }
  (*iAssert (□ (∀ q : Qp, (q).[κ] ∗ (q).[κ''] ={↑lftN ∖ ↑lftN.@static}=∗ ✓ (q * (n * n')%positive)%Qp))%I as "_".*)
  iRight.
  {
    iIntros "!>" (q) "Hκ Hκ''".
    iInduction n as [|n] "IH" using Pos.peano_ind forall (κ0 Hκ0κ' Hκ0) "H1".
    { rewrite Pos.mul_1_r -Qp_one_pos. setoid_rewrite Qp_mult_1_r.
      iDestruct (lft_incl_syntactic_acc _ _ _ Hκ0κ' with "Hκ") as "[Hκ0_1 Hclose'']".
      iMod ("H1" with "Hκ0_1") as "[Hκ'2 Hclose]".
      by iApply ("H2s" with "Hκ'2 Hκ''"). }
    { rewrite Pos.iter_op_succ in Hκ0κ'; last by apply lft_intersect_assoc.

    destruct (Pos.succ_pred_or n) as [->| Hneq].
    
    { 
      rewrite Pos.mul_1_r -Qp_one_pos. setoid_rewrite Qp_mult_1_r.
      iDestruct (lft_incl_syntactic_acc _ _ _ Hκ0κ' with "Hκ") as "[Hκ0_1 Hclose'']".
      iMod ("H1" with "Hκ0_1") as "[Hκ'2 Hclose]".
      by iApply ("H2s" with "Hκ'2 Hκ''"). }
    destruct (Pos.succ_pred_or n') as [->| Hn'eq].
    { 
      rewrite Pos.mul_1_l -Qp_one_pos. setoid_rewrite Qp_mult_1_r.
      iDestruct (lft_incl_syntactic_acc _ _ _ Hκ0κ' with "Hκ") as "[Hκ0_1 Hclose'']".
      iMod ("H1" with "Hκ0_1") as "[Hκ'2 Hclose]".
      by iApply ("H2s" with "Hκ'2 Hκ''"). }


      iCombine "Hκ' Hκ'2" as "Hκ'".
    rewrite -Qp_one_pos. setoid_rewrite Qp_mult_1_r.
    iDestruct (lft_tok_static with "Hκ'").
    by iMod ("Hs" with "Hκ0_1") as "$".
    by iMod ("Hs" with "Hκ0_1") as "$".
    rewrite (lft_tok_div_intersect_iter n κ).
    (*rewrite -(lft_tok_mul_intersect_iter n').*)
    iDestruct (lft_incl_syntactic_acc _ _ _ Hκ0κ' with "Hκ") as "[Hκ0 Hclose'']".
    (*iMod ("H1" with "Hκ") as "Hκ'".*)
    iMod ("H1" with "Hκ0") as "[Hκ' Hclose']".
    rewrite (lft_tok_div_intersect_iter n' κ').
    iDestruct (lft_incl_syntactic_acc _ _ _ Hκ'0κ'' with "Hκ'") as "[Hκ'0 Hclose''2]".
    iMod ("H2" with "Hκ'0") as "[Hκ''2 Hclose]".
    rewrite (lft_tok_div_intersect_iter (n * n') κ'').
    rewrite -(lft_tok_mul_intersect_iter (n * n') κ'').


    rewrite -(lft_tok_div_intersect_iter n κ').
    rewrite (lft_tok_mul_intersect_iter n').
    rewrite -Qp_one_pos.
    rewrite -(Qp_mult_1_r q).
    iMod ("Hclose" with "Hκ''") as "Hκ'".
    iDestruct (lft_incl_syntactic_acc _ _ _ Hκ0κ' with "Hκ") as "[Hκ Hclose'']".
    assert (0 < (q / n))%Qc as Hq'''0.
    { apply Qred_lt.
      rewrite -(Qmult_0_r q) !(Qmult_comm q).
      by apply (Qmult_lt_compat_r _ _ _ (Qp_prf _)). }
    set (q''' := mk_Qp _ Hq'''0).
    iMod ("H1" $! (q''')%Qp with "[Hκ]") as (*"Hκ''"*)"Hκ'2".
    { assert (q''' * n = q)%Qp as ->.
      { rewrite -(Qp_mult_1_r q).
        apply Qp_eq. simpl; by field. }
      by rewrite Qp_mult_1_r. }
    
    iMod ("H1" with "Hκ") as "Hκ'2'".
    rewrite -(Qp_mult_1_r (q * n')).
    iMod ("Hclose'" $! (q * n')%Qp with "Hκ'") as "Hκ".
    iMod ("H1" with "Hκ").
  iSplit; last by (iAlways; iApply lft_incl_dead; last iApply lft_incl_trans). 
  iSplit.
  f
    
 }      { 
 }      intros n'_.
 }        simpl.


      apply 
    iMod ("H2" with "[]") as (n) "([->|Hv] & Hκ'' & Hclose)"; [|done|].
    { by iApply (lft_tok_static q). }
    iExists n.
    iIntros "!> {$Hκ''}".
    iSplit; first by iRight.
    iIntros "Hκ''".
    by iMod ("Hclose" with "Hκ''").
    (* iExists 1%positive.
    iMod ("H2" with "Hκ'") as (n') "(_ & Hκ' & Hclose')".
    iSplit; last done.
    by (iPureIntro; apply lft_incl_syntactic_static).*) }
  (* destruct (decide (κ'0 = static)) as [->|Hκ'0].
  { iExists static.
    iSplit; last done.
    by (iPureIntro; apply lft_incl_syntactic_static). }
  destruct (decide (κ' = static)) as [->|Hκ'].
  { destruct Hκ'κ'0 as [? Hcontra].
    rewrite lft_intersect_comm in Hcontra.
    by apply lft_intersect_static_L in Hcontra. }
  destruct (decide (κ0 = static)) as [->|Hκ0].
  { iExists static.
    iSplit; first done.
    iIntros (q) "Hκ0".
    iMod ("H1" with "Hκ"). }*)
  (* x ≤ y
     y ≤ z
     x ∧ y ≤ y ∧ z
     x ∧ y ≤ z ∧ y
     x ≤ z

     (∀ x, x ≤ a ∧ x ≤ b → a-x ≤ b-x)

     x = a ∧ a'
     y = b ∧ a'
     a = static ∨ ¬(a ≤ a) ∧ ¬(b' ≤₀ a)

     x ∧ x ≤ x ∧ y
     x 

     x ∧ y ≤ z ∧ y
     x ≤ z

     ≤ y ∧ y ≤ y ≤ z
   *)
  (* q / n / n' → (q' * n).[] *)
  (* First, suppose q ≤ 1 / (n * n').  Then we're done!
  Otherwise, we know q ≤ 1 / n and q / n ≤ n' / n, but q < 1 / (n * n').

  
  
  (q * n) ≤ 1
  Suppose q ≥ 1 / n.

  ∀ q', (q').[κ] -∗ q' * n ≤ 1
  ∀ q', (q').[κ'] -∗ q' * n' ≤ 1
  ∀ q', (q').[κ] -∗ (q' / n) * n' ≤ 1.

  ∀ q', (q').[κ] -∗ q' ≤ n' / n.

  ∀ q', (q').[κ] -∗ q' ≤ n / n'.

  α ≤ β

  goes to κ'' (subset of κ') and can flip back and forth between κ'' and κ'.
  idea: Allow going forwards for "any subset of κ" rather than just κ.

  Further idea:
  from κ^n I get κ' and κ'0.

  I can go *back* from κ' and κ'0 to get κ^n.
  So it follows that if (q).[κ' ∧ κ'0] is valid, so is κ^n.


    (x -∗ ∃ nx, (y * y')^(-nx)) ∧ (y = static ∨ y * (y' -∗ x^nx))
    (y -∗ ∃ ny, (x * x')^(-ny)) ∧ (x = static ∨ x * (x' -∗ y^ny))

    (q / n).[κ'] ∗ (q).[κ0]

    κ0

    (q).κ becomes (q / n).κ' and (q).κ0.
    (q).κ becomes (q / n).κ' and (q).κ0.
 
    

    (κ^m)^n becomes (κ'^m) ∧ κ0^n
    Then we can also say (κ' ∧ κ1)^m becomes (κ'^m) ∧ (κ1)

    (q / n / n').[κ''] ∗ (q).[κ0] ∗ (q / n).[κ0']
    if nx > ny, 

  ∀ κ0, κ ⊑₀ κ0 ∧ (∀ q, (q).[])

  ∃ κ0 ≠ static, (q * n).[κ0]

  ∀ κ0, κ0 ⊑₀ κ → ∃ κ1, κ' ⊑₀ κ1 →
    (

  q ≤ 1 / n
  (q * n') ≤ 1
  1 ≤ 1 / n'
  q * q ≤ 1 / (n * n')
        q ≤ (1 / q) / (n * n')

        If (1/q) > (n * n'), we have issues.
  But can resolve: in that case, 1 / (n * n') > q, *)


  iDestruct ("H2") as "[H2|H2]"; first by iLeft.
  iDestruct ("H2") as "[H2|H2]"; first by iLeft.
  iDestruct ("H1") as "[H1|H1]".
  { iRight.
    (*iLeft.*)
    iIntros "!>".
    iMod "H1" as (q) "[[Hκ' [Hκ'2 Hκ'3]] Hclose]".
    iMod ("H2" $! (1 / 2 + q / 2)%Qp with "[$Hκ' $Hκ'2]") as (n) "(% & Hκ'' & Hclose')";
      rename H3 into Hq.
    (*                 (Qp_div (Qp_plus (Qp_div Qp_one (xO xH)) (Qp_div q (xO xH))) n) κ'')) *)
    assert ((1 / 2 + q / 2) / n = (1 / 2 / n + q / 2 / n))%Qp as ->.
    { apply Qp_eq.
      rewrite /= (Fdiv_def Qcft _ n) /=.
      by field. }
    iDestruct "Hκ''" as "[Hκ'' Hκ''2]".
    setoid_rewrite frac_valid' in Hq.
    revert n Hq.
    refine (Pos.peano_rect _ _ _).
    { iIntros (Hq).
      rewrite Qp_div_1.
      iMod ("H2" with "Hκ'3") as (n') "(_ & Hκ''3 & _)".
      iExists (q / 2 / n')%Qp.
      iIntros "{$Hκ'' $Hκ''3} !> Hκ''".
      rewrite Qp_div_1.
      iMod ("Hclose'" with "[$Hκ'' $Hκ''2]") as "[Hκ' _]".
      by iApply "Hclose". }
    iIntros (n _ Hq).
    simpl in Hq.
    exfalso.
    rewrite Pos2Z.inj_succ in Hq.
    pose proof (Pos2Z.is_pos n).
    (* assert (1 ≤ Z.succ (Z.pos n))%Z as Hsucc.
    { rewrite -Z.add_1_r. pose proof (Zle_0_pos n). omega. } *)
    assert (2%Z ≤ (Z.succ (Z.pos n)))%Z as Hz.
    { omega. }
    apply Z2Qc_inj_le in Hz.
    admit.
    (* field_simplify in Hq.
    field.
    omega.
    
    simpl in Hz.
    omega.
    apply Z.le_exists_sub in Hz.
    destruct Hz as [p Ho].
    simpl in Ho.
    
    simpl. rewrite -Z.add_1_r. pose proof (Pos2Z.is_pos n). simpl in *. remember (Z.pos n).
      omega.
      simpl in H4. omega. pose proof (Zl_0_pos n). rewrite -Z.add_1_r. omega.
    apply Z.le_exists_sub in Hsucc as [p [Hp Hp']].
    rewrite Hp in Hq.
    rewrite Z2Qc_inj_add in Hq.
    destruct (decide (p <= 0%Z)). omega. first omega.
    
    field_simplify in Hq.
    omega.
    
    ...
    apply Z2Qc_inj_mul in Hq.
    

    assert (Z.pos (Z.succ n) ≤ 2).
    lia.
    rewrite Pos2Z.inj_succ in Hq.
    lia.
    simpl.
    omega.
      revert n' Hq'.
      refine (Pos.peano_rect _ _ _).
      { iIntros (Hq).


      iFrame "Hκ''".
      iIntros "!> Hκ''".
      iMod "Hclose'" 
      done.
     
      iMod ("H2" with "Hκ''") as "[Hκ'' Hclose]".
      rewrite -Qp_one_pos Qp_mult_1_r in Hq.
      simpl in *.
    iRevert (n Hq) "H2 Hκ'' Hclose Hclose'".
    refine (@Pos.peano_rect _ _ _). *)
    (* iApply (Pos.peano_rect).
    pose proof (@Pos.peano_rect).
    apply (@Pos.peano_ind).
    iRevert (n Hq) "Hκ'' Hclose'".
    iApply Pos.peano_ind.
    { iIntros.
    apply N_ind.
    pose proof (N_ind).

    admit.
    remember n as m.
    revert n Heqm.
    apply Pos.peano_case.
    admit.
    destruct (decide (n = 1%positive)).
    destruct n.
    { exfalso.
      simpl in Hq.
      rewrite 

    (* iIntros "!>" (q) "Hκ". *) *)
  (* iDestruct ("H1" with "Hκ") as "[H|H]".
  { iLeft.
    iMod "H" as "[Hκ' Hclose]".
    iMod ("Hclose" with "Hκ'") as (q') "[Hκ Hκ2]".
    iDestruct ("H2" with "Hκ2") as "[H|H]".
    { iFrame "Hκ".
      iMod "H" as "[$ Hclose]".
      iIntros "!> Hκ''".
      iMod ("Hclose" with "Hκ''") as (?) "[_ ?]".
      eauto. }
    iMod (fupd_intro_mask' _ (↑lftN ∖ ↑lftN.@static)) as "Hmask"; first solve_ndisj.
    iMod "H" as (n) "(% & Hκ'' & Hclose)".
    iMod "H".
    

  iMod ("H1" with "Hκ") as "[> [Hκ' Hclose]|> H]"; rename H3 into Hκ.
*)
  } 
  iRight.
  iIntros "!>" (q) "Hκ".
  iMod ("H1" with "Hκ") as (n) "(% & Hκ' & Hclose)"; rename H3 into Hκ.
  iMod ("H2" with "Hκ'") as (n') "(% & Hκ'' & Hclose')"; rename H3 into Hκ'.
  iExists (Pos.mul n n').
  assert ((q / n / n')%Qp = (q / (*((Pos.mul (n : positive) n'))*)(Pos.mul n n'))%Qp) as <-.
  { apply Qp_eq.
    rewrite /= Pos2Z.inj_mul Z2Qc_inj_mul.
    by field. }
  iFrame "Hκ''".
  (* (q * n) ≤ 1
     (q) ≤ 1 / n
     (q) / n 
     (q / n * n') ≤ 1
     (q * q * n') ≤ 1

     But wait!  We know q ≤ 1 / n.  So we have

     1/n ≤ q / n * n'.

     (q/n).[κ'] -∗ (q).[κ0]

     (Abstractly: if I have α ⇒ α / m and β ⇒ β / m,

     ∃ κ''1 κ1, q.[κ] -∗ q.[κ''1] ∗ (q * n1).[κ1]

     ∃ κ''2 κ2, q.[κ'] -∗ q.[κ''2] ∗ (q * n2).[κ2]

     ∃ κ''2 κ2, q.[κ] -∗ q.[κ''2] ∗ (q * n2).[κ2]

   *)
  (* Want: ∃ κ0, ∀ q, (q).[κ] -∗ (q).[κ0^n]

  ∀ q n, (q0).[κ'^n] ⇒

  (q).[κ0] ⇒ (q).[κ'0^n] and (q).[κ'0^n] ∗ (q).[κ']

∀ κ'0 n'0, (∀ q, (q).[κ] -∗ (q * n'0).[κ'0]) -∗ ∃ κ'', (∀ q, (q).[κ'] -∗ (q * n'0 * n).[κ''] *)
  iSplitR. iIntros "!>". iPureIntro.
  rewrite frac_valid'.
  setoid_rewrite frac_valid' in Hκ'.
  simpl in *.
  rewrite /= Pos2Z.inj_mul Z2Qc_inj_mul.
  done.
  field.

  simpl. Set Printing All.
  apply frac_op'.  rewrite /= Pos2Z.inj_mul. apply Qp_eq simpl.
  assert ((q / n / n')%Qp = (q / (*((Pos.mul (n : positive) n'))*)(Pos.mul n n'))%Qp) as <-.
  { apply Qp_eq.
    rewrite /= Pos2Z.inj_mul Z2Qc_inj_mul.
    by field. }


  iMod ("H1" with "Hκ") as (n) "[[%|%] [Hκ' Hclose]]"; rename H3 into Hκ.
  { apply leibniz_equiv in Hκ as ->.
    iMod ("H2" with "Hκ'") as (n') "[_ [Hκ'' Hclose']]".
    iExists (Pos.mul n n').
    iSplitR; first by iLeft.
             (*(@lft_tok Σ (@type_lftG Σ H) (Qp_div q (Pos.mul n n')) κ'')*)
    assert ((q / n / n')%Qp = (q / (*((Pos.mul (n : positive) n'))*)(Pos.mul n n'))%Qp) as <-.
    { apply Qp_eq.
      rewrite /= Pos2Z.inj_mul Z2Qc_inj_mul.
      by field. }
    iFrame "Hκ''".
    iIntros "!> _".
    by iApply lft_tok_static.
    (* auto.
    iIntros "!> Hκ''".
    iMod ("Hclose'" with "Hκ''").
    done.
      done.
      change (Qp_car (Qp_div (Qp_div q n) n')) with (Qcdiv (Qcdiv q n) n').
      change (Qp_car (Qp_div q (Pos.mul n n'))) with ((Qcdiv q (Qp_car (Pos.mul n n')))).
      simpl in *.
      rewrite Pos2Z.inj_mul.
      rewrite Z2Qc_inj_mul.
      done.
      simpl.
      rewrite /pos_to_Qp.
      pose proof (Z2Qc_inj (Zpos (n * n'))).
      field.
      simpl.
      field.
      simpl.
      field.
      Set Printing All.
      rewrite /Qp_car.
      simpl.
      field.
      simpl.
      field.
      field_simplify.
      simpl.
      field_simplify.
      simpl.
      by field.
    iMod ("H2" with "Hκ'") as (n') "[[%|%] [Hκ'' Hclose']]"; rename H3 into Hκ'.
    { apply leibniz_equiv in Hκ' as ->.
      
    iS
    iMod ("H1" with "Hκ").
    iExists n.
    rewrite left_id.
    setoid_rewrite Hκ. subst. rewrite H3.

    iSplit.
    { iAlways.
      iMod "H1" as (q) "Hκ'".
      iMod (lft_incl_acc with "H2s Hκ'") as (q') "[Hκ'' _]"; first solve_ndisj.
      by iExists q'. } *) }
  iMod ("H2" with "Hκ'") as (n') "([%|%] & Hκ'' & Hclose')"; rename H3 into Hκ'.
  { apply leibniz_equiv in Hκ' as ->.
    iMod ("Hclose" with "[]") as "Hκ"; first by iApply lft_tok_static.
    iFrame "Hκ".
    iMod ("H2" with "[]"). { iApply (lft_tok_static (n * n)%Qp). }
    iExists (Pos.mul n n').
    iMod (lft_tok_valid with "Hκ''") as "%".
    iExists (n * n').
    iMod ("Hclose'" with "Hκ''"). 

  iSplit
  iIntros "#H1 #H2".
  destruct (decide (κ = κ'')) as [->|Hκκ'']; first by iApply lft_incl_stronger_refl.
  destruct (decide (κ = κ')) as [->|Hκκ']; first by iApply "H2".
  destruct (decide (κ' = κ'')) as [->|Hκ'κ'']; first by iApply "H1".
  iPoseProof (lft_incl_stronger_semantic with "H1") as "H1s".
  iPoseProof (lft_incl_stronger_semantic with "H2") as "H2s".
  rewrite /lft_incl_stronger.
  iDestruct "H1" as "#[[#H1 H1']|H1]".
  {
    iDestruct "H2" as "#[[#$ H2']|H2]".
    { by iLeft.
      (* (∀ q, (q).[κ] -∗ ((q * q').[κ'] * (q * q').[κ'] -∗ (q).[κ])
         (∀ q, (q).[κ'] -∗ ((q * q'').[κ] * (q * q'').[κ] -∗ (q).[κ'])

         (q' < 1) ∧ (q'' < 1)

         Assume wlog q' ≤ 1 - q''.

         And I have (1/2).[κ] and (1/2).[κ'].

         I have a way of transferring (∀ q, (q).[κ''1] * (q * q').[κ'] -∗ (q).[κ]).

         If κ''1 = static, we are already done--we can transfer > 1 κ' to κ.

         So κ''1 ≠ static.

         κ2 ≤ (κ2 ∧ κ1)

         (q).[κ2] -∗ (1 * q).[κ2] ∗ (q).[static]
         (1 * q).[κ2] ∗ (q).[static] -∗ (q).[κ2]

         (q).[κ2] -∗ (1 * q).[κ1] ∗ (q).[static]
         (1 * q).[κ1] ∗ (q).[static] -∗ (q).[κ2]

         Mono follows almost trivially (I think).

         (q).[α^(1+nα)] -∗ (q).[β]

         (q).[β^(1+nβ)] -∗ (q).[α]

         (q*(1+nα)).[α] -∗ (q).[β]

         (q*(1+nβ)).[β] -∗ (q).[α]

         Good:
         ∀ q, (q).[α^(1+nα)] -∗ (q).[β] ∗ (q).[β'^(1+nα)]
         ∀ q, (q).[β] ∗ (q).[β'^(1+nα)] -∗ (q).[α^(1+nα)]

         1/(2*(1+nα)).[

         ∀ q, (q).[β^(1+nβ)] -∗ (q).[α] ∗ (q).[α']
         ∀ q, (q).[α] ∗ (q).[α'] -∗ (q).[β^(1+nβ)]

         
         (q).[

         Suppose we have (q/(1+nβ)).[β] -∗ (q).[α] and (q/(1+nα)).[β] and (q).[β]
         and ∀ q, (q).[β^(1+nβ)] -∗ (q).[α].

         If (1/(1+nα)) < (1/(1+nβ)), we should be able to provide 

         1/(1+nβ)

         (q).[κ2 ∧ κ2] -∗ (1 * q).[κ2 ∧ κ1] * (q).[static ∧ static]
         (1 * q).[κ2 ∧ κ1] ∗ (q).[static ∧ static] -∗ (q).[κ2 ∧ κ2]

         In general:
         (Nat.iter (n'') (lft_intersect (κ' ⊓ κ'0)) κ'0 ⊓
          Nat.iter (n') (lft_intersect (κ'' ⊓ κ''0)) κ''0)

         (q).[(α ∧ β)^((1 + nβ) * (1 + nα))] -∗
                 (q).[α ∧ β] ∗ (q).[(α ∧ α')^(nα) ∧ (β ∧ β')^(nβ) ∧ (α' ∧ β')]

         If you have more than min(1/nα, 1/nβ) of κ', you die.

         (q).[(α ∧ β)^((1 + nβ) * (1 + nα))] -∗
                 (q).[α ∧ β] ∗ (q).[(α ∧ α')^(nα) ∧ α' ∧ (β ∧ β')^(nβ) ∧ β']

         (q).[(α ∧ β)^((1 + nβ) * (1 + nα))] -∗
                 (q).[α ∧ β] ∗ (q).[(α ∧ α')^(nα) ∧ α'] ∗
                               (q).[(β ∧ β')^(nβ) ∧ β']

         (q).[(α ∧ β)^((1 + nβ) * (1 + nα))] -∗
                 (q).[α ∧ β] ∗ (q * nα).[(α ∧ α')]
                             ∗ (q * nβ).[(β ∧ β')]
                             ∗ (q).[α' ∧ β']

                  Either nα = nβ = 0, or we are a SYNTACTIC sublifetime 

         (q).[α ∧ β] -∗ (qα * q).[α] ∗ (qβ * q).[β] ∗ (q).[α' ∧ β'] ∗ (q).[β ∧ β]
         (qα * q).[α] ∗ (qβ * q).[β] ∗ (q).[α' ∧ β'] -∗ (q).[α ∧ β]

         ∃ P, (P q -∗ (q).[κ]) → (P q -∗ (q).[κ]) → (P q -∗ (q).[κ] ∧ (q).[κ])

         P := λ q, (some stuff) is fractiona.

         P q implies anded thing 
         and'd stuff) is fractional.

         Therefore, 

         ∧ P → (q).[κ']

         How about idemp (κ2 ≤ κ2 ∧ κ2)?
         (q).[κ2] -∗ (1).[κ2] ∗ (q).[static]

         (q).[κ2] -∗ (1/2).[κ2 ∧ κ2] ∗ (q).[static]
         (1/2 * q).[κ2 ∧ κ2] ∗ (q).[static] -∗ (q).[κ2]

         lft_intersect_l (α ∧ β ≤ α)?
         (q).[α ∧ β] -∗ (1 * q).[α] ∗ (q).[β]
         (1 * q).[α] ∗ (q).[β] -∗ (q).[α ∧ β]

         Moment of truth: it seems clear that 

         (1 * q).[κ1] ∗ (q).[κ2] -∗ (1 * q).[κ1] ∗ (q).[static]
 


         (q).[κ2] -∗ (1/2 q).[κ2 ∧ κ1]
                  and 

         Now suppose we insist that κ' is syntactically included in κ''1 intersect κ.
         κ2 synt included in κ1 intersect (κ1 intersect κ2).

         (κ2) becomes (1/2) κ2 * static.

         (κ2) becomes (κ2) * (κ1)

         κ1 intersect κ2 synt included in κ2.
         Then we can always get (q).[κ''1] from (q).[κ'], if we happen to have it hanging
         around.

         I start out by transfering my (1/2).[κ] to (1/2 * q').[κ'] ∗ (1/2).[κ''].

         Now I have a way of transferring (∀ q, (q).[κ''] * (q * q').[κ'] -∗ (q).[κ]).

         

         Now since since q' ≤

         I now have a way to turn (1/2 * q).[κ'] into (1/2 * (1 + q'0) * q).[κ],
           where 1 + q'0 = (/ q').

         Since q'' ≤ q', I can turn this into (1/2 * q'') * (

         Since q'' ≤ q', 1 - q'', so ∃ q'0, (1 - q') = q' + q'0 (or they're equal) so we have

         (1/2 * q').[κ'] ∗ (1/2 * q'0).[κ'] ∗ (1/2 * (1 - q'')).

         
         
      (* destruct (bool_decide_reflect (κ = static)) as [->|_].
      { destruct (bool_decide_reflect (κ' = static)) as [->|_]; first done.
        iLeft.
        (* iRight.
        iSplit; last by (iAlways; iApply lft_incl_dead; last iApply lft_incl_trans). 
        iExists κ''.
        rewrite left_id.
        iSplit.
        iLeft.*)
        iIntros (E HE) "!>".
        iMod 
        iMod ("H2")
        
      destruct (bool_decide_reflect (κ' = static)) as [->|Hκ'static].
      { destruct (bool_decide_reflect (κ = static)) as [->|_]; first done.
        iLeft.
        iIntros (E HE) "!>".
        iSpecialize ("H2'" $! E with "[%]").
        { solve_ndisj. }
        i
        done.
        
        { 


    destruct (decide (κ = static
      iLeft.
      iIntros (E HE) "!>".
      iDestruct ("H2" $! E HE) as "#[H2a H2']".
      iSplit.
      iDestruct ("H2" $! (E ∪ ↑lftN.@static.@κ) with "[%]") as "#[H2a H2']".
      { transitivity ((↑lftN.@static ∖ ↑lftN.@static.@κ) ∪ ↑lftN.@static.@κ : coPset).
        { rewrite difference_union.
          set_solver. }
        set_solver.
        (*rewrite -union_difference_L.
        set_solver.
        solve_ndisj.
        set_solver. solve_ndisj. rewrite -union_difference_L. set_solver. last done. set_solver. solve_ndisj. set_solver. solve_ndisj. *)
      (* { etransitivity; last done. solve_ndisj. }*) }
      (* iDestruct ("H2'" $! E with "[%]") as "#[$ H2]".
      { solve_ndisj.

      a
      a
      iDestruct ("H2'" $! E HE) as "#[$ H2]". *)
      (* iSplit.
      { iDestruct ("H2" $! E with "[%]") as "#[$ _]".

      }*)
      iDestruct ("H1" $! (E(* ∪ ↑lftN.@static.@κ'*))(* ∖ ↑lftN.@κ'.@κ'')*) with "[%]") as "#H1'".
      { set_solver. }
      iSplit; first done.
      iIntros "{H2a} Hκ".
      iApply fupd_trans.
      iMod ("H1'" with "[$Hκ]") as "[Hκ' Hclose]".
      
      iSpecialize ("H2'" with "[$Hκ']").
      iAssert (|={?H4,E}=> (1 / 2).[κ'']
                          ∗ ((1 / 2).[κ''] ={E,E ∪ ↑lftN.@static.@κ}=∗ (1 / 2).[κ])).
      iApply (fupd_mask_frame _ _ _ ((*E ∖ *)(*↑lftN.@static.@κ ∪ *)↑lftN.@static.@κ')); last first.
      iMod "H2'" as "[$ Hclose']".
      iMod (fupd_intro_mask' _ (E(* ∪ (↑lftN.@static.@κ)*))).
      { set_solver. }
      iApply fupd_mask_weaken.
      { 
      iApply fupd_intro_mask.
      iDestruct (fupd_intro_mask E (E ∖ (E ∪ ↑lftN.@static.@κ ∪ ↑lftN.@static.@κ'))) as "?".
(E ∖ (E ∪ ↑lftN.@static.@κ ∪ ↑lftN.@static.@κ')) 
      iApply fupd_intro_mask.
      
      iFrame.
      iMod (bi_fupd_mixin_
      iIntros "Hκ'".
      done. *)
    } *)
    iDestruct "H2" as "[H2 #H2dead]".
    (*iDestruct "H2" as (κ''0 κ''1 κ''2 q'') "[[-> %] H2]"; rename H3 into Hκ''1.
    iLeft.
    iSplit.
    { iAlways.
      iMod "H1" as (q) "Hκ'".
      iMod (lft_incl_acc with "H2s Hκ'") as (q') "[Hκ'' _]"; first solve_ndisj.
      by iExists q'. }
    iIntros (E HE) "!>".*)
    (* iDestruct "H2" as (κ'_0 κ'_1 q2) "[[-> %] H2]"; rename H3 into Hκ'_1. *)
    iDestruct "H2" as (κ'_0 q2) "H2".
    iLeft.
    iSplit.
    { iAlways.
      iMod "H1" as (q) "Hκ'".
      iMod (lft_incl_acc with "H2s Hκ'") as (q') "[Hκ'' _]"; first solve_ndisj.
      by iExists q'. }
    iIntros (E HE) "!>".
    iSpecialize ("H1'" $! E HE).
    iDestruct "H1'" as "#H1'".
    destruct (decide (Qcanon.Qcle q2 1%Qp)) as [Hq''|Hq''%Qcanon.Qcnot_le_lt].
    { apply (Qcanon.Qcle_lt_or_eq q2 1%Qp) in Hq'' as [Hq| ->%Qp_eq].
      { admit. }
      { iMod "H1'" as "[Hκ' Hclose]".
        iDestruct ("H2" $! (E ∖ ↑lftN.@static) (1/2)%Qp with "[%]") as "[#H2' #Hclose']";
          first solve_ndisj.
        rewrite Qp_mult_1_r.
        iMod ("H2'" with "Hκ'") as "[$ Hκ'_0]".
        iIntros "!> Hκ''".
        iMod ("Hclose'" with "[$Hκ'_0 $Hκ'']") as "Hκ'".
        by iApply "Hclose". }
    }

    destruct (decide (κ'_0 = static)) as [->|Hκ'_0].
    { rewrite right_id in Hκκ', Hκ'κ''.
      rewrite right_id.
      destruct (decide (κ = static)) as [->|Hκ].
      { iLeft. 
      iRight.
      iLeft.
      rewrite right_id.

    assert (κ ≠ static). intros ->. apply Hκκ'. symmetry. apply lft_intersect_incl_l. apply lft_intersect_static_L.
    destruct (decide (κ = static)) as [->|Hκ].
    { iRight.
    iLeft.
    admit.
    (* Take 2: If function body is *parametric* in the lifetime--i.e. it must work for all of
       them--it is not allowed to depend on it being static.

    (∀ A, fp A -∗ ...)

    Problem?  We can't easily make this parametricity condition part of the *type* definition.
    With this version, the fact that the functions work is not an automatic property of the
    type ghostcell α--it's a property of (∀ α, ghostcell α -∗ P).  What we need is some condition
    that forces the creation of the type into unsafe code, perhaps by not making sure the
    type is satisfied for the function that creates the instance of the ghostset--only that the
    type is legal to assign *given a function parametric in the type.*

    In other words: if we are given a function that works for
      (∀ κ κ', lft_incl κ κ' -∗ lft_incl κ' κ -∗ (ghostcell κ -∗ P κ) -∗ (ghostcell κ' -∗ P κ'))

    maybe we are okay?

    To put it another way: suppose that the function type itself basically enforces the above
    property.  The callee of a function only learns lifetimes up to isomorphism.

    Instead of functions being modeled taking concrete lifetimes, instead it should be more like:
    if the function can pick an infinite set of lifetimes that satisfy the lifetime constraints of
    its type, you are golden.  This characterizes input lifetime parameters *can't* matter; the
    called functions constrain the lifetimes of the calling functions, not the other way around.
    While when creating a lifetime in the outermost function you do you get to pick it, if you
    actually use it with any functions it must be constrained by their API requirements.

    Since each instantiation of a function now "knows" all the possible lifetimes it can take,
    it may be possible to perform negative reasoning.  For example, the cofinite set of "lifetimes
    that aren't static" should be satisfiable by just pushing this requirement up to the caller.
    Similarly if a fresh type owns an infinite set of reservations, we can insist that the actual
    lifetime must come from this set of reservations.

    To prove a value is of a function type, its body:
    * TAKES a predicate on each quantified lifetime parameter.
    * RETURNS a predicate on each quantified lifetime parameter.

    A function call is well-typed if the input set for each lifetime parameter is included
    in the set of well-formed lifetimes for each of its input types, and the returned set is
    included in the set of well-formed lifetimes for each of its output types
    (any lifetime constraints explicitly on the function must also be satisfied by the input
    and output).

    So, if you don't know what type you are returning, you cannot normally set a lifetime to
    static--or indeed, affect its inclusion at all--because it might not be in the output set.
    However, if a function never returns, it never has to prove this criterion, so lifetimes can
    go to static in such cases!  But you can ONLY do this if the input set for the lifetime in
    question definitely contains static.  For reference types, the well-formed initial set will be
    "all lifetimes", while for invariant types (like ghostcell) the set will be a singleton
    lifetime.

    Input set: contravariant (T2 ≤ T1 ⇒ U1 ≤ U2 ⇒ (T1 → U1 ≤ T2 → U2)).

    So the input set (what you need to prove to call the function) should be *smaller* than the
    accepted input set,
    while the output (what you use to prove things after the function call) should be *larger*
    than the accepted output set.

    For a reference type &'a T to be well-formed, the only restrictions on 'a are those derived
    from restrictions on 'a for T... specifically, if T restricts 'a in any way, &'a T has that
    same restriction.  Additionally, if T puts restrictions on other lifetimes (e.g. 'b) then
    the interpretation of &'a T for 'a should also include the restrictions for T on
    ('a intersected with 'b).  In other words:

    interp(&'static T, 'b) = λ x, ∃ y, x ∈ interp(T, 'static) ∧  x ∈ interp(T, 'b)

    (A lifetime x is a valid selection for 'b to satisfy &'a T,
     if x is in interp(T, 'b) and
     for all y in interp(T, 'a), x intersect y is in interp(T, 'a).

    interp(&'a T, 'b) = λ x, x ∈ interp(T, 'b) ∧ ∀ y, y ∈ interp(T, 'a) → x ∧ y ∈ interp(T, 'a)

    interp(&'static T, 'b) = λ x, x ∈ interp(T, 'b) ∧ ∀ y, y ∈ interp(T, 'static) → x ∧ y ∈ interp(T, 'static)

    (x can be interpreted as 'b in &'static T if x can be interpreted as 'b in T,
     and there exists some y such that x ∧ y can be interpreted as static in T).

    interp(&'static T, 'b) = λ x, x ∈ interp(T, 'b) ∧ ∃ y, x ∧ y ∈ interp(T, 'static)

    interp(&'a T, 'b) =
      λ x, x ∈ interp(T, 'b) ∧
           if 'b = 'a then
              ∀ 'c, ∃ y, y ∈ interp(T, 'c) ∧ x ⊓ y ∈ interp(T, 'a)
           else
              ∃ x', (x' ∈ interp(T, 'a) ∧
                     ∀ 'c, ∃ y, y ∈ interp(T, 'c) ∧ x' ⊓ y ∈ interp(T, 'a)) ∧
                    x' ⊓ x ∈ interp(T, 'a)

    Perhaps the interpretation is more like:
    You GIVE a mapping of lifetime assignments and the interpretation decides whether
    the assignment satisfies the constraints.  Providing a mapping rather than deciding
    on a lifetime by lifetime basis helps because you can "impredicatively" define your
    lifetime constraints (and their validity can rely on one another).

    Inhabitation condition on interpretations:
        ∀ T M, interp(T, M) → map_Forall (λ _ f, ∃ v, f v) M

    Monotonicity condition on all interpretations (basically, adding new lifetimes shouldn't
    invalidate an interpretation):
        interp(T, M) → map_Forall (λ _ f, ∃ v, f v) N → dom M ## dom N → interp(T, M ∪ N)

    Monotonicity condition 2 on all interpretations (reducing the number of satisfying
    lifetimes shouldn't invalidate an interpretation):
        interp(T, M) → map_Forall2 (λ _ _ f1 f2, (∀ v, f2 v → f1 v) ∧ ∃ v, f2 v) M M' →
        interp(T, M')

    Idea: as you proceed through your proof, as with WP, you prove that your code works for
    ALL lifetimes satisfying the interpretation up to this point.  Filtering that set down
    still leaves you with a valid path!

    To generate a fresh lifetime (uses gset_positive_fresh etc. under the hood):

    ∀ T M, interp (T, M) →
           ∃ κ M', κ ∈ M' ∧ interp(T, M') ∧ M' !! κ = Some (λ _, True)

    interp(&'a T, M) :=
        interp(T, map_Filter (λ 'b _, 'a ⊑₀ 'b))

    There SHOULD be a way (using fixpoints maybe?) to make every lifetime in scope that 'a is
    syntactically included in, static.

    Idea:

    llctx_interp (((κ1, (qκs, static)) ⊑ₗ[κ2]) :: L) 1

    means:

    let κ' := lft_intersect_list [κ2] in
    (∃ κ'',
       ⌜κ1 = (κ' ⊓ κ'') ⊓ static⌝
       ∗ (1).[κ'']
       ∗ (1 * qκs).[static]
       ∗ □ ((1).[κ''] ={↑lftN,∅}▷=∗ [†κ''])
    )%I

    Now suppose we rewrote this as:

    let κ' := lft_intersect_list [κ2] in
    (∃ κ'',
       ⌜κ1 = κ' ⊓ (κ'' ⊓ static)⌝
       ∗ (1).[κ'']
       ∗ (1 * qκs).[static]
       ∗ □ ((1).[κ''] ={↑lftN,∅}▷=∗ [†κ''])
    )%I

    κ1 ⊑₀ κ', with two extra parts: one is an atomic lifetime (κ'') over which we own the
    whole fraction (or at least the whole local lifetime fraction q) and one is an unrestricted
    lifetime (static, in this case, but in general κs) over which we own only qκs of the whole
    fraction (or q * qκs when the local lifetime context is fractionally owned).

    We have already seen that the end of the function call doesn't *really* care if you use up
    the function lifetime f.  In fact, it doesn't even use it to kill anything.

    Now, the question is: what if we tweak this 
     κ1 = κ' ⊓ static
     ∨
     κ1 = κ'' ⊓ (κ' ⊓ static)

    interp (uninit n, M) :=    
        map_Forall (λ _ f, ∃ v, f v) M

    interp(ghostset 'a, M) :=
        ∃ f, M !! 'a = Some f ∧
          ∃ v, v ≠ static ∧ f v ∧
          ∀ v', f v' → v = v'

    To equivalize, we just remove alternate interpretations.

    k1 ∧ k2 → k2

    Need: k2 → k1 ∧ k2 

    ∀ T M κ1 κ2 f, interp (T, M) → M !! κ1 = Some f1 → M !! κ2 = Some f2 →
                (∀ v, f1 v) →
                ∃ M', interp (T, M') ∧
                (∃ f1', M' !! κ1 = Some f1' ∧ M' !! κ2 = Some f2 ∧
                 (∀ v, f1' v ↔ v = static))

 gset_positive_fresh (dom M)
    gmap

    To turn a fresh lifetime into static:

        ∃ v, v ≠ static ∧ M !! 'a = Some v ∧
        ∀ v', M 'a v → v = v'
[<'b (λ v, 'a ⊑₀ 'b ∧ M 'b v))

    interp(ghostset 'a, M) :=
        ∃ v, v ≠ static ∧ M 'a v ∧
             ∀ v', M 'a v → v = v'.


    newlft := λ M, 
    interp(newlft, M) :=
        ∃ v, v ≠ static ∧ M 'a v ∧
             ∀ v', M 'a v → v = v'.

        interp(T, (λ 'b v, 'b = 'a))

        interp(T, filter_keys (λ 'b _, 'a ⊑₀ 'b) M)
        

    interp(&'static T, 'b) =
      λ x, x ∈ interp(T, 'b) ∧
           if 'b = 'static then
              ∀ 'c, ∃ y, y ∈ interp(T, 'c) ∧ x ⊓ y ∈ interp(T, 'static)
           else
              ∃ x', (x' ∈ interp(T, 'static) ∧
                     ∀ 'c, ∃ y, y ∈ interp(T, 'c) ∧ x' ⊓ y ∈ interp(T, 'static)) ∧
                    x' ⊓ x ∈ interp(T, 'static)

    i.e. (assuming T is always inhabited for every lifetime and there is a rule
            (∀ x y, x ⊓ y ∈ interp(T, 'static) → x ∈ interp(T, 'static))
          or possibly
            (∀ x, x ∈ interp(T, 'static) ↔ x = static)
          )

    interp(&'static T, 'b) =
      λ x, x ∈ interp(T, 'b) ∧
           if 'b = 'static then
              ∀ 'c, ∃ y, y ∈ interp(T, 'c) ∧ y ∈ interp(T, 'static)
           else
              (∀ 'c, ∃ y, y ∈ interp(T, 'c) ∧ y ∈ interp(T, 'static)) ∧
              x ∈ interp(T, 'static)
   
    or (with rule 2)

    interp(&'static T, 'b) =
      λ x, x ∈ interp(T, 'b) ∧
           if 'b = 'static then
              ∀ 'c, static ∈ interp(T, 'c)
           else
              (∀ 'c, static ∈ interp(T, 'c)) ∧
              x = static

    i.e.

    interp(&'static T, 'b) =
      λ x, x = static ∧ (∀ 'c, static ∈ interp(T, 'c))

    Actually the second rule for static is probably wrong.

y ∈ interp(&'a T, 'a) → (x ∧ y ∈ interp(T, 'a))

     and for every y that can be interpreted as static in T, x ^ y can be interpreted as static
     in T).


    interp(&'a1 &'a2 T, 'b) = λ x, x ∈ interp(&'a1 T, 'b) ∧ ∀ y, y ∈ interp(&'a2 T, 'a1) → x ∧ y ∈ interp(&'a2 T, 'a1)

    interp(&'a mut T, 'b) = λ x, x ∈ interp(T, 'b) ∧
                            ∀ y, y ∈ interp(T, 'a) → x ∧ y ∈ interp(T, 'a)

     if there exists some 'c, y in interp(T, 'c), such that
     x intersect y is in interp(T, 'a).

     if there exists some y in interp(T, 'b) and 
     if x is in interp(T, 'b) and there exists some y 'c such that 'a = 'b intersect 'c).


     if there exists some 'c such that x is in interp(T, 'c) → x is in interp(T, 'b) and
     
     if x is a valid selection for 'b satisfying T,
    and x is a valid selection for 'b satisfying T).

x ∈ interp(T, 'static) → x ∈ interp(T, 'b)

    interp(&'a T, 'b) = λ x, x ∈ interp (T, 'a) → x ∈ interp(T, 'b)

if 'b = 'a then (λ x, ∀ 'c, x ∈ interp(T, 'a) → x ∈ interp (T, 'c)) else interp (T, 'b)

    interp(&'a mut T, 'b) = interp (T, 'b)

    interp(&'

    interp T 'a ∪ 
 ∩ { 'b ∈ lft } (interp ('a ∩ 'b) T)

    Additionally, any restrictions on the interpretation of 'a should further
    restrict the interpretation of all other lifetimes in T; that is, if the interpretation of
    T for 'b is S, and the set of restrictions for 'a is U, then the set of restrictions for 'b
    contains at least (U intersect T).

the predicate is "all lifetimes well-formed for
    T that outlive 'a".
    

    So--if a function takes *any* predicate on lifetimes, you cannot normally set one
    of them to static--or indeed, affect its inclusion at all--because it might not be in the
    input set.  But if a function never returns, then it never has to prove this criterion, which
    explains why lifetimes can go to static in such cases!  However, you can ONLY do this if you
    know for sure that the input set to the function includes static.
    Conversely, if you call a function
    that returns some input predicate 

    For every typing rule, 
    * RETURNS an infinite predicate on each quantified lifetime parameter.
      The key is that the predicate reflects all lifetimes 

    To prove a *call* of a function type, 

    The function gets to pick two lifetimes that satisfy the type.
    Then provided we can learn (∀ κ', P -∗ κ = κ' -∗ False)
 -∗
      (∀ κ, ghostcell κ -∗ P κ).

       (∀ κ, ghostcell κ -∗ (∀ κ', ) P κ) -∗ (∀ κ', ghostcell κ -∗ P κ), we know
    that the function cannot tell that we passed in (or didn't pass in!) static.

       □ (∀ κ', (P -* κ ≡ κ') -∗ False) (∀ κ, ghostcell κ) -∗ (∀ κ', ghostcell κ')
*)
    (* iDestruct "H2" as (κ''0) "[H2i H2]".
    iLeft.
    iIntros (E HE) "!>".
    destruct (decide (κ' = κ'')) as [->|Hκ'κ''].
    { by iDestruct ("H1" $! E with "[%]") as "#H1'". }
    iDestruct ("H1" $! (E(* ∖ ↑lftN.@κ'.@κ'')*)) with "[%]") as "#H1'".
    { done. }
    iMod "H1'" as (q) "[[Hκ'1 [[Hκ'2 Hκ'3] [Hκ'4 Hκ'5]]] Hclose]".
    iDestruct ("H2i" $! (E ∖ ↑lftN(*.@κ'*).@static) (1/2 + q / 2 / 2)%Qp with "[%]") as "#H2'".
    { solve_ndisj. }
    iMod ("H2'" with "[$Hκ'1 $Hκ'2 $Hκ'3]") as "[$ Hclose']".
    iClear "H2'".
    iDestruct ("H2" $! (E ∖ ↑lftN(*.@κ'*).@static) (1/2 + q / 2 / 2)%Qp (q / 2 / 2)%Qp with "[%]") as "#H2'".
    { (*assert (κ' ≠ static). admit. *)solve_ndisj. }
    iExists (q / 2 / 2)%Qp.
    iMod ("H2'" with "[$Hκ'1 $Hκ'2 $Hκ'3]") as "[$ Hclose']".
    iClear "H2'".
    iApply fupd_mask_weaken. solve_ndisj. fupd_intro_mask'.
    iDestruct ("H1" $! E with "[%]") as "#H1'".
    { done.
      (* etransitivity; last done.
      solve_ndisj.
      HE.
      apply namespace_subseteq_difference. apply ndot_inj. solve_ndisj.
      solve_ndisj.*) }
    iMod "H1'" as (q) "[[Hκ'1 [[Hκ'2 Hκ'3] [Hκ'4 Hκ'5]]] Hclose]".
    iDestruct ("H2" $! (E ∖ ↑lftN.@static) (1/2 + q / 2 / 2)%Qp (q / 2 / 2)%Qp with "[%]") as "#H2'".
    { solve_ndisj. }
    iExists (q / 2 / 2)%Qp.
    (* iDestruct ("H2i" $! E (1/2 + q / 2 / 2)%Qp with "[%]") as "#H2'".*)
    iMod ("H2'" with "[$Hκ'1 $Hκ'2 $Hκ'3]") as "[$ Hclose']".
    iClear "H2'".
    iDestruct ("H2" $! (E∖ ↑lftN.@static(* ∖ ↑lftN.@κ''*)) (q / 2 / 2)%Qp (q / 2 / 2)%Qp with "[%]") as "#H2'".
    { solve_ndisj. }
    iIntros "!> Hκ''".
    iMod ("H2'" with "[$Hκ'4 $Hκ'5]") as "[Hκ''2 Hclose'']".
    iMod ("Hclose'" with "[$Hκ'' $Hκ''2]") as "[[Hκ' Hκ'1] Hκ'2]".
    iClear "H2'".
    iDestruct ("H2" $! E (q / 2 / 2)%Qp (q / 2 / 2)%Qp with "[%]") as "#H2'".
    { solve_ndisj. }
    iMod ("H2'" with "[$Hκ'1 $Hκ'2]") as "[$ Hclose']".
    by iMod ("Hclose" with "Hκ'").*) }
  iDestruct "H2" as "#[H2|H2]".
  { by iLeft. }
  iRight.
  iDestruct "H1" as "[H1 #H1dead]".
  iDestruct "H2" as "[H2 #H2dead]".
  iSplit; last by (iIntros "!> H"; iMod ("H2dead" with "H"); iApply "H1dead").
  iDestruct "H1" as (κ_0 κ_1 q1) "[[-> %] H1]";
  (* iDestruct "H1" as (κ''1 q1) "[#H1i [% H1]]"; *)
  (*iDestruct "H1" as (κ_0 κ_1 κ_2 q1) "[[% [% %]] H1]";*)
  (*rename H3 into Hκ; *)rename H3 into (*Hκ_0, H4 into Hκ_1, H5 into Hκ_2*)(*Hκ''1*)Hκ_1.
  (* destruct Hκ_2. *)
  (*iDestruct "H2" as (κ'_0 κ'_1 κ'_2 q2) "[[% [% %]] H2]"; (*rename H3 into Hκ'; *)(*rename H3 into Hκ_2*)
      rename H3 into Hκ'_0, H4 into Hκ'_1, H5 into Hκ'_2.*)
  (* iDestruct "H2" as (κ''2 q2) "[#H2i [% H2]]";
    rename H3 into Hκ''2. *)
  iDestruct "H2" as (κ'_0 κ'_1 q2) "[[-> %] H2]";
    rename H3 into Hκ'_1.
  (* intros [κ'0 Ha] [κ''0 Hb].
  rewrite -Ha -Hb.
  rewrite assoc. *)
  (* destruct Hκ_2 as [??]. 
  destruct Hκ'_2 as [??].  *)
  (* subst κ κ''.
  iExists κ_0.
  iExists κ'_1.
  iExists κ_2.*)
  iExists κ_0, κ_1, (q1 * q2)%Qp.
  (* iExists static, (κ_1 ⊓ κ_0), (q1 * q2)%Qp.
  rewrite right_id.
  assert (κ_1 ⊓ κ_0 ≠ static) as Hκ1κ0; first by intros Hcontra%lft_intersect_static_L. *)
  iSplit; first done.
  (* iExists (κ''1 ⊓ κ''2), (q1 * q2)%Qp. *)
  (* subst. *)
  (* iExists _.
  iExists κ_2.
  (* subst κ'.
  subst κ.
  subst. *)
  iExists (κ_1 ⊓ κ_0).
  iExists (κ'_2 ⊓ κ'_0).
  rewrite right_id right_id.
  iExists static.
  assert (κ_1 ≠ κ_2) by congruence.
  subst.
  assert ((κ_2 ⊓ κ_0) ⊓ (κ'_2 ⊓ κ'_0) = (κ'_1 ⊓ κ'_0) ⊓ (κ'_2 ⊓ κ'_0)) by congruence.
  rewrite assoc assoc in H4.
                                                                        eapply inj in H4.
                                                                        = κ'_1 ⊓ κ'_0).
  iExists static.
  iExists κ.
  iExists κ''.
  (* assert () by congruence.
 { congruence. intros Hcontra.
   apply Hκκ'.
   by subst. }

  assert (κ_1 ≠ κ_2).
 { intros Hcontra.
   apply Hκκ'.
   by subst. }
*)*)
  iIntros (E q HE).
  (*iSplit; *)iIntros "!#".
  { iIntros "Hκ".
    rewrite Qp_mult_assoc.
    rewrite Qp_mult_comm.
    rewrite Qp_mult_assoc.
    iSpecialize ("H1" $! E (q2 * q)%Qp HE).
    (* iDestruct "H1" as "[H1 Hclose]".
    iMod ("H1" with "Hκ") as "Hκ'". *)
    iMod ("H1" with "Hκ") as "[Hκ' Hclose]".
    iSpecialize ("H2" $! E q%Qp HE).
    rewrite (Qp_mult_comm q2 q).
    rewrite -lft_tok_sep.
    iDestruct "Hκ'" as "[Hκ'_1 Hκ'_0]".
    (* iClear "Hκ'_0".
    iDestruct "H2" as "[H2 Hclose']".
    by iMod ("H2" with "Hκ'_1") as "$". *)
    iMod ("H2" with "Hκ'_1") as "[$ Hclose']".
    iIntros "!> Hκ''".
    iMod ("Hclose'" with "Hκ''") as "Hκ'_1".
    by iApply ("Hclose" with "[$Hκ'_0 $Hκ'_1]").
    (* iPoseProof (boo) as "#?".
    iMod ("H1" *) }
  (* { iIntros "Hκ".
    rewrite Qp_mult_assoc.
    rewrite Qp_mult_comm.
    rewrite Qp_mult_assoc.
    iSpecialize ("H1" $! E (q2 * q)%Qp HE).
    iSpecialize ("H2" $! E q%Qp HE).
    iDestruct "H1" as "[H1 Hclose]".
    iDestruct "H2" as "[H2 Hclose']".
    iMod ("Hclose'" with "Hκ") as "Hκ'".
    rewrite (Qp_mult_comm q q2).
    iMod ("Hclose" with "Hκ'") as "Hκ".
    iSpecialize ("H2" $! E q%Qp HE).
    iDestruct "H2" as "[H2 Hclose']".
    rewrite (Qp_mult_comm q2 q).
    rewrite -lft_tok_sep.
    iDestruct "Hκ'" as "[Hκ'_1 Hκ'_0]".
    iClear "Hκ'_0".
    by iMod ("H2" with "Hκ'_1") as "$".
    (* iPoseProof (boo) as "#?".
    iMod ("H1" *) }

  { iIntros "!#" (q) "Hκ''".
    iMod ("H2i" with "Hκ''") as "[Hκ'2 Hclose]".
  destruct (decide (Qcanon.Qcle q2 1%Qp)) as [Hq''|Hq''%Qcanon.Qcnot_le_lt].
  { (*rewrite -{2 4}(Qp_mult_1_r q).*)
    apply (Qcanon.Qcle_lt_or_eq q2 1%Qp) in Hq'' as [Hq| ->%Qp_eq].
    { admit. }
    { subst.
      iExists κ'_0, κ'_0, κ'_1.
      iExists q1.
      iSplit; first done(*; last done *).
      iIntros (E q HE) "!> Hκ".
      iMod ("H1" $! _ q%Qp HE with "Hκ") as "[Hκ' Hclose]".
      rewrite -lft_tok_sep.
      rewrite -{2 4}(Qp_mult_1_r q).
      iMod ("H2" $! _ q%Qp HE with "Hκ'") as "[$ Hclose']".
      iIntros "!> Hκ''".
      iMod ("Hclose'" with "Hκ''") as "Hκ'".
      by iApply "Hclose". }M do
    (* rewrite Qp_mult_plus_distr_r. *)
    (* iIntros "[Hκ_1 [Hκ_0 Hκ_0']]". *)

      (* iSpecialize ("Hstrong" $! (↑lftN ∖ ↑lftN.@static) q with "[%]"); first solve_ndisj.
    iApply (fupd_mask_mono (↑lftN ∖ ↑lftN.@static)); first solve_ndisj.
    iExists q.
    apply (Qcanon.Qcle_lt_or_eq q'' 1%Qp) in Hq'' as [Hq| ->%Qp_eq].
    { apply Qp_lt_sum in Hq as [q0 ->].
      rewrite Qp_mult_plus_distr_r.
      iDestruct "Hκ" as "[Hκ''1 [Hκ $]]".
      iMod ("Hstrong" with "[$Hκ $Hκ''1]") as "[$ Hclose]".
      iIntros "!> H".
      iApply (fupd_mask_mono (↑lftN ∖ ↑lftN.@static)); first solve_ndisj.
      by iApply "Hclose". }
    { iMod ("Hstrong" with "Hκ") as "[$ Hclose]".
      iIntros "!> H".
      iApply (fupd_mask_mono (↑lftN ∖ ↑lftN.@static)); first solve_ndisj.
      by iApply "Hclose". } *)
  }
  { (* destruct (Qp_lower_bound q1 q2) as (qq & q0 & q'0 & -> & ->). *)
    (* iExists (q2 + q0)%Qp. *)
    iExists κ_1'.
    iExists (q2 * q1)%Qp.
    (* iExists (*(q2 * q1)%Qp*)q1%Qp. *)
    iSplit; first admit(*; last done *).
    iIntros (E q HE) "!>".
    apply Qp_lt_sum in Hq'' as [q0 ->].
    rewrite assoc Qp_mult_plus_distr_r Qp_mult_plus_distr_l Qp_mult_1_r.
    iIntros "[Hκ_1 [Hκ_0 Hκ_0']]".
    iMod ("H1" $! _ q%Qp HE with "[Hκ_1 Hκ_0]") as "[Hκ' Hclose]".
    { iFrame. }
    iMod ("H1" $! _ q%Qp HE with "[Hκ_1 Hκ_0]") as "[Hκ' Hclose]".
    apply Qp_lt_sum in Hq'' as [q0 ->].
    rewrite assoc Qp_mult_plus_distr_r Qp_mult_plus_distr_l Qp_mult_1_r.
    (* iIntros "[Hκ_1 [Hκ_0 Hκ_0']]". *)
    iIntros "[Hκ_1 Hκ_0]".
    (* rewrite assoc. *)
    iMod ("H1" $! _ q%Qp HE with "[Hκ_1 Hκ_0]") as "[Hκ' Hclose]".
    { iFrame. }
    rewrite -lft_tok_sep.
    
    iSpecialize ("Hstrong" $! (↑lftN ∖ ↑lftN.@static) (q * q''')%Qp with "[%]"); first solve_ndisj.

  iMod ("Hstrong" with "[Hκ''1]") as "[$ Hclose]".

  iMod (""
  by apply lft_intersect_incl_syntactic_r.

  iExists κ_1 κ_0.

  iIntros (E q q' HE) "!> [Hκ1 [Hκ2 Hκ3]]".
  iMod ("H1" $! _ (q + q' / 2)%Qp (q' / 2)%Qp with "[//] [$Hκ1 $Hκ2 $Hκ3]") as "[[Hκ1' Hκ2'] Hclose]".
  iMod ("H2" $! _ q (q' / 2)%Qp with "[//] [$Hκ1' $Hκ2']") as "[$ Hclose']".
  iIntros "!> Hκ''".
  iMod ("Hclose'" with "Hκ''") as "Hκ'".
  by iMod ("Hclose" with "Hκ'") as "[[$ $] $]".*)
Qed.

  Definition elctx_elt_interp'' (x : elctx_elt) : iProp Σ :=
    lft_incl_stronger x.1 x.2.

  Lemma lctx_equalize_lft'' (*qL*) κ1 κ2 `{!frac_borG Σ} :
    lft_ctx -∗ llctx_elt_interp ((κ2 ⊓ κ1,(1%Qp,static)) ⊑ₗ [κ2]%list) (*qL*)1%Qp
    -∗ (□ ((1).[κ2] ={↑lftN,∅}▷=∗ [†κ2]))
    ={(*↑lftN*)⊤(*⊤ ∖ ↑lftN, ⊤*)}▷=∗
      elctx_elt_interp'' (κ2 ⊓ κ1 ⊑ₑ κ2) ∗ elctx_elt_interp'' (κ2(* ⊓ κ2*) ⊑ₑ κ2 ⊓ κ1).
  Proof.
(* From iris.base_logic.lib Require Import viewshifts . *)

    (*
     iIntros "#LFT". iDestruct 1 as (κ) "(% & Hκ & _)"; simplify_eq/=.
     iMod (lft_eternalize with "Hκ") as "#Hincl".
     iModIntro. iSplit.
     - iApply lft_incl_trans; iApply lft_intersect_incl_l.
     - iApply (lft_incl_glb with "[]"); first iApply (lft_incl_glb with "[]").
       + iApply lft_incl_refl
       + iApply lft_incl_static.
       + iApply lft_incl_trans; last done. iApply lft_incl_static.
    *)
    iIntros "#LFT". iDestruct 1 as (κ) "(% & Hκ & Hq & #Hdead)"; simplify_eq/=. (*iDestruct 1 as (κ) "(% & Hκ & ?)"; simplify_eq/=.*)
    iIntros "#Hdead2".
    rewrite !lft_intersect_right_id in H3.
    eapply (inj (lft_intersect κ2)) in H3.
    subst κ.
    rewrite /elctx_elt_interp'' /=.
    iAssert (elctx_elt_interp'' (κ2 ⊓ κ1 ⊑ₑ κ2))%I as "$".
    { by iApply lft_intersect_incl_stronger_l. }
    destruct (decide (κ2 = static)) as [->|Hκ2].
    { rewrite lft_dead_static.
      rewrite step_fupd_plain.
      iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first done.
      iPoseProof (lft_tok_static 1%Qp) as "Hκ'".
      iMod ("Hdead2" with "Hκ'") as "Hcontra".
      iMod "Hclose" as "_".
      iIntros "!> !>".
      iDestruct "Hcontra" as "> []". }
    destruct (decide (κ1 = static)) as [->|Hκ1].
    { rewrite lft_dead_static.
      rewrite step_fupd_plain.
      iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first done.
      iPoseProof (lft_tok_static 1%Qp) as "Hκ'".
      iMod ("Hdead" with "Hκ'") as "Hcontra".
      iMod "Hclose" as "_".
      iIntros "!> !>".
      iDestruct "Hcontra" as "> []". }
    (* iAssert (⌜κ2 ⊓ κ1 ⊑₀ κ2⌝)%I as "$"
      first by (iPureIntro; apply lft_intersect_incl_syntactic_l). *)
    set (κ' := κ2 ⊓ κ1(* ⊓ κ*)(*static*)(*κ2*)).
    set (κ := κ2(* ⊓ κ2*)(* ⊓*)(*κ1*)).
    (* iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose". set_solver.
    iMod (bor_create (↑lftN) κ2 with "LFT Hκ") as "[Hbor Hdead']"; first done.
    iMod "Hclose" as "_".
    iMod (bor_acc_atomic_strong with "LFT Hbor") as "[H|[#Hκ2† Hclose]]"; first done; last first.
    { iMod "Hclose".
      subst κ κ'.
    { iD
    iMod (bor_acc  *)
    iMod (cinv_alloc_strong ∅ _ ((lftN .@ "a"))) as (γ) "[_ [Hown Hinv']]".
    (* iMod (inv_alloc (lftN *)
    (* if q = 1, own whole invariant. *)
    iMod (inv_alloc (lftN .@ κ1) _
          (∀ q' q'', ((q' + q'').[κ2] -∗ ((q').[κ1] ∗ (q').[κ2] ∗ (∃ q, (q).[κ1]) ∗ (q'').[κ2](*(q'.[κ1] ∗ (q').[κ2] -∗ (q' + q'').[κ2])*)))
          (* 1.[κ2] ∨ *)
           (* ∃ q q'', cinv_own γ q ∗ (∀ q0, cinv_own γ q0 -∗ (q0).[κ2])))%I.
           ∃ γ q q' q'', ⌜(q + q' + q'')%Qp = 1%Qp⌝ ∗ cinv_own γ q ∗ q''.[κ1] ∗ (q').[κ2 ⊓ κ1] *)
           (* ∃ q q' q'', (q).[κ2] (q'' / 2)%Qp.[κ1] ∗ (q').[κ2]
           ∃ q q' q'', ⌜(q + q' + q'')%Qp = 1%Qp⌝ ∗ (*cinv_own γ q''*)(q'')%Qp.[κ1] ∗ ∀ q0, (q').[κ1] ∗ q0.[κ2] -∗ (q0).[κ1] ∗ (q').[κ2](*((q')%Qp.[κ2] -∗ (q + q').[κ1])*)(*∀ q0 (_ : q0 ≤ q'), (q0).[κ2] -∗ (q0).[κ1]*)(*(q'')%Qp.[κ1] ∗ cinv_own γ q'*)*)
         )%I with "[Hκ]" (*"[$Hown]"*)) as "#Hinv".
    { iIntros "!>" (q' q'').
      (* iExists 1%Qp.
      iFrame "Hκ".
      iIntros "Hκ H".*)
      iIntros "H".
      iDestruct (lft_tok_valid with "H") as "%".
      rename H3 into Hq.
      setoid_rewrite leibniz_equiv_iff in Hq.
      destruct Hq as [->|Hq]; first done.
      rewrite -frac_op' in Hq.
      pose proof (cmra_included_l q' q'') as Hq'.
      apply frac_included in Hq'.
      setoid_rewrite frac_valid' in Hq.
      pose proof (Qcanon.Qclt_le_trans _ _ _ Hq' Hq) as Hq''%Qp_lt_sum.
      destruct Hq'' as [q0 Hq''].
      rewrite Hq''.
      iDestruct "Hκ" as "[$ Hκ1]".
      iDestruct "H" as "[$ Hκ2]".
      iFrame "Hκ2".
      by iExists q0.
      (* iFrame "Hκ2".
      iSplitL "Hκ1".
      { by iExists q0. }
      (* iFrame "Hκ1 Hκ2". *)
      by iIntros "[? $]". *) }
      (* by iFrame.
      done.
      destruct (Qp_lower_bound 1 (q' + q'')) as (qq & q0 & q'0 & Hq0 & ->).
      iIntros "[? $]".
      apply Qp_eq in Hq''.
      subst.
      simplify_eq=>//.
      apply (Qcanon.Qcle_lt_trans _ _ _ Hq) in Hq'.
      
      setoid_rewrite "H".
      apply frac_included in Hq'.
      setoid_rewrite frac_valid' in Hq.
      rewrite Hq in Hq'.
      apply Qp_lt_sum
      setoid_rewrite frac_valid' in Hq.
      destruct (Qcanon.Qcle_lt_or_eq (q' + q'')%Qp 1%Qp) as [Hq'|Hq']; first done.
      { *)

    (* iMod ("Hinv'" (*inv_alloc (lftN .@ "b") _*) $!
          (1.[κ1](*cinv_own γ 1*) ∨
           ∃ q' q'', ⌜(q' + q'')%Qp = 1%Qp⌝ ∗ (q'')%Qp.[κ1] ∗ cinv_own γ q'(*cinv_own γ q'' ∗ (q')%Qp.[κ1]*)
         )%I with "[$Hκ]" )as "#Hinv'". *)
    (* iMod (inv_alloc lftN (*.@ κ*) _
                    ((*[†κ1] ∨ *)1.[κ1] ∗ cinv_own γ 1 ∨
                     (*1.[κ2] ∨ *)∃ q' q'', ⌜(q' + q'')%Qp = 1%Qp(* ∧
                     (*(q' ≤ (1/2)%Qp)%Qc*)True*)⌝ ∗ (q'')%Qp.[κ1] ∗ cinv_own γ q'(*(q' / 2)%Qp.[κ2]*))%I with "[Hκ Hown]" ) as "#Hinv". *)
    (* { iLeft.
      by iFrame. } *)
    (* iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose". set_solver. *)
    rewrite /elctx_elt_interp'' /lft_incl_stronger.
    iApply step_fupd_intro. done.
    iIntros "!>".
    simpl.
    iRight.
    iSplitL.
    - subst κ κ'.
      iIntros (E q q' HE) "!> [Hκ2 Hκ2']".
      iInv (lftN.@κ1) as "> H" "Hclose".
      iDestruct ("H" $! q q' with "[$Hκ2 $Hκ2']") as "Hacc".
      rewrite -lft_tok_sep.
      iDestruct "Hacc" as "[[$ $] [$ Hacc]]".
      (* iDestruct ("Hacc" with "[$Hκ1] [$Hκ2 $Hκ2']") as "[[$ $] [$ Hacc]]".
      iFrame "Hκ2". *)
      iInv (lftN.@κ1) as "> [Hκ|H]" "Hclose".
      + iDestruct (lft_tok_valid with "Hκ2") as "%".
        rename H3 into Hq.
        setoid_rewrite leibniz_equiv_iff in Hq.
        destruct Hq as [->|Hq]; first done.
        setoid_rewrite frac_valid' in Hq.
        destruct (Qcanon.Qcle_lt_or_eq (q + q')%Qp 1%Qp) as [Hq'|Hq']; first done.
        { rewrite -!lft_tok_sep.
          apply Qp_lt_sum in Hq'.
          destruct Hq' as [q'' Hq''].
          rewrite {5 7}Hq''.
          iDestruct "Hκ2" as "[$ Hκ2']".
          iDestruct "Hκ" as "[[$ Hκ1'] Hκ1'']".
          iMod ("Hclose" with "[Hκ2' Hκ1' Hκ1'']") as "_".
          { iRight.
            iExists q, q', q''.
            iSplit; first done.
            iFrame.
            rewrite -lft_tok_sep; by iFrame.
            (* iFrame "Hκ2'".
            iFrame "Hκ1'".
            iFrame "Hκ1''".
            iAssert (∀ q0, (q'').[κ1] -∗ (q').[κ1]).
            iFrame "Hκ1''".
            iFrame "Hκ'2".
            iFrame "Hκ1'".
            i
            iFrame "Hκ1'' Hκ1'".
            iIntros (q0) "!> Hq0".
            iFrame "Hq0".
            iFrame "Hκ1'' Hκ2'". done.*) }
          iIntros "!> [Hκ2 Hκ1]".
          iInv (lftN.@κ1) as "> [Hκ|H]" "Hclose".
          { iCombine "Hκ Hκ1" as "Hκ".
            iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; first done.
            rename H3 into Hκ''.
            setoid_rewrite frac_valid' in Hκ''.
            by apply Qp_not_plus_q_ge_1 in Hκ''. }
          { iDestruct "H" as (q0 q'0 q''0) "[% [Hκ1' Hκ2']]"; rename H3 into Hq0.
            rewrite -lft_tok_sep.
            
            iDestruct "H" as (q0 q'0 q''0) "[% [[Hκ0' Hκ1'] Hκ2']]"; rename H3 into Hq0.
            iCombine "Hκ1 Hκ0' Hκ1'" as "Hκ1".
            rewrite Qp_plus_assoc.
            iDestruct (lft_tok_valid with "Hκ1") as "[%|%]"; first done.
            rename H3 into Hκ''.
            setoid_rewrite frac_valid' in Hκ''.
            assert (q ≤ q0)%Qc.
            { apply Qp_eq in Hq0.
              simpl in *.
              eapply (Qcplus_le_mono_r _ _ (Qcanon.Qcplus q'0 q''0)).
              rewrite Qcanon.Qcplus_assoc.
              rewrite Qcanon.Qcplus_assoc.
              rewrite Hq0.
              done. }
            assert ((q'0 + q''0)%Qp ≤ (q' + q'')%Qp)%Qc.
            { admit. }
            iFrame "Hκ2".
            rewrite Hq'' in Hq0.
            
            iDestruct (lft_tok_valid with "Hκ") as "[%|%]"; first done.
               assert 

            assert ().

            destruct (Qcanon.Qcle_lt_or_eq (q + q')%Qp 1%Qp) as [Hq'|Hq']; first done.
            { rewrite {5 7}Hq''.
          iDestruct "Hκ2" as "[$ $]".
          iDestruct "Hκ" as "[[H $] Hκ1'']".
          iMod ("Hclose" with "[Hκ2' Hκ1'' Hκ1']") as "_".
          { iRight.
            iExists q, q', q''.
            iSplit; first done.
            iFrame "Hκ1'' Hκ2'". done. }
          iIntros "!> [Hκ2 Hκ1]".


          iInv 
            iFrame "Hκ1' Hκ2".
            by iFrame.
          iFrame "Hκ2'".
          iApply (fupd_mono _ _ ((q' + q'').[κ1] ={E ∖ ↑lftN.@static, E ∖ ↑lftN.@static ∖ ↑lftN.@κ1}=> (q).[κ1] ={E ∖ ↑lftN.@static(* ∖ ↑lftN.@κ1, E ∖ ↑lftN.@static*)}=∗ True)%I).
          { iIntros "Hclose [$ H]".
            iMod (fupd_intro_mask' _ (E ∖ ↑lftN.@static ∖ ↑lftN.@κ1)) as "Hmask";
              first solve_ndisj.
            iMod "Hmask" as "_".
            by iIntros. }
          rewrite fupd_trans.
          first by iIntros "H $ {$H}".

          
          i
          iFrame "Hκ2".
          iApply fupd_intro.
        case_bool_decide; rename H3 into Hκ2κ1; subst.
      { iFrame "Hκ". 
        iApply step_fupd_intro; first solve_ndisj.
        iSplitL; first by iApply lft_tok_static.
        by iIntros "!> !> _". }


      (* apply namespace_subseteq_difference. apply ndot_inj. solve_ndisj. *)
      iExists κ1.
      iSplitL.
      { rewrite lft_intersect_comm.
        by iIntros (q) "$ !> $".
      }
      iSplitL.
      { admit. }
      iIntros (q) "Hκ".
      iDestruct (lft_tok_valid with "Hκ") as "%".
      rename H3 into Hq.
      setoid_rewrite leibniz_equiv_iff in Hq.
      destruct Hq as [->|Hq]; first done.
      (* { iClear "Hκ".
        rewrite lft_dead_static.
        rewrite step_fupd_plain.
        iAssert (□ (|={↑lftN}=> ▷ ◇ False))%I as "#Hdie".
        { iAlways.
          iApply "Hdead2".
          iApply lft_tok_static. } *)
      setoid_rewrite frac_valid' in Hq.
      case_bool_decide; rename H3 into Hκ2κ1; subst.
      { iFrame "Hκ". 
        iApply step_fupd_intro; first solve_ndisj.
        iSplitL; first by iApply lft_tok_static.
        by iIntros "!> !> _". }
      (* { by pose proof (lft_intersect_static_L _ _ Hκ2κ1); subst. } *)
      simpl.
      case_bool_decide; first done; clear H3.
      simpl.
      (* iApply (fupd_elim _ (↑lftN)). done.
      iApply fupd_mask_mono. *)
      destruct (Qcanon.Qcle_lt_or_eq q 1%Qp) as [Hq'|Hq']; first done.
      { apply Qp_lt_sum in Hq'.
        destruct Hq' as [q' Hq'].
        rewrite {3 4 5}Hq'.
        (* rewrite -{1}lft_tok_sep. *)
        iInv (lftN.@"b") as "> [[Hκ'1 Hκ'2]|[H|H]]" "Hclose".
        { iIntros "{$Hκ'1}".
          iMod ("Hclose" with "[Hκ Hκ'2]") as "_".
          { do 2 iRight.
            iExists q, q'.
            by iFrame. }
          iApply fupd_intro_mask; first solve_ndisj.
          iIntros "Hκ1".
          rewrite -{1}Hq'.
          iInv (lftN.@"b") as "> [Hcontra|[[Hκ'1 Hκ'2]|H]]" "Hclose".
          { iCombine "Hcontra Hκ1" as "Hcontra".
            iDestruct (lft_tok_valid with "Hcontra") as "[%|%]"; first done.
            rename H3 into Hcontra.
            setoid_rewrite frac_valid' in Hcontra.
              by apply Qp_not_plus_q_ge_1 in Hcontra. }
          { iFrame "Hκ'1".
            iApply ("Hclose" with "[Hκ1 Hκ'2]").
            { do 2 iRight.
              iExists q', q.
              rewrite Qp_plus_comm.
              by iFrame. } }
          { iDestruct "H" as (q0' q0'') "(% & Hq0'' & Hq0')".
            assert (Qcanon.Qclt (q' / 2)%Qp (1/2)%Qp)%Qc.
            { admit. }
            apply Qp_lt_sum in H4.
            destruct H4 as [q'0 Hq'0].
            destruct H3 as [H3 H3''].
            assert ((q' + q'')%Qp = 1%Qp) as H3' by done.
            rewrite -Qp_half_half {2}Hq'0 in H3.
            assert ((q' / 2 + q'')%Qp = (1/2 + q'0)%Qp).

            destruct (Qp_lower_bound ) as (qq & q0 & q'0 & Hq0 & ->).
            destruct (Qcanon.Qcle_lt_or_eq q 1%Qp) as [Hq'|Hq']; first done; clear Hq.

            iDestruct (lft_tok_valid with "Hcontra") as "[%|%]"; first done.
            rename H3 into Hcontra.
            setoid_rewrite frac_valid' in Hcontra.

1          subst.
            iDestruct "H" as "[Hκ2|H]".

            iInv (lftN.@"b") as "> [[Hκ'1 Hκ'2]|[H|H]]" "Hclose".

              


            iDestruct (lft_v
            iDestruct ("H2v" with "Hκ'") as "[[#% [%|#>%]]|%]"; try done; last rename H3 into Hκ''.
      setoid_rewrite frac_valid' in Hκ''.
        by apply Qp_not_plus_q_ge_1 in Hκ''.
            iCombine "Hκ1 Hκ'3" as "Hκ1".

            iMod ("Hκ1" 


        (* rewrite {3 5 6}Hq'.
        (* rewrite -{1}lft_tok_sep. *)
        iInv (lftN.@"b") as "> [[Hown1 Hown2]|H]" "Hclose".
        { iInv (lftN.@"a") with "Hown2" as "[> [[Hκ1 Hκ1']|H'] Hown2]" "Hclose'".
          { clear H4.
            (* iIntros "{$Hκ1 $Hκ}". *)
            iIntros "{$Hκ1}".
            iMod ("Hclose'" with "[Hκ1' Hown1]") as "_".
            { iRight.
              iExists q, q'.
              by iFrame. }
            rewrite -(fupd_trans ∅ (↑lftN ∖ ↑lftN.@"b") (↑lftN)).
            iApply fupd_intro_mask; first solve_ndisj.
            iMod ("Hclose" with "[Hκ Hown2]") as "_".
            { iRight.
              iExists q, q'.
              by iFrame. }
            iInv (lftN.@"b") as "> [[Hown1 Hown2]|H]" "Hclose".
            { iInv (lftN.@"a") with "Hown2" as "[> [[Hκ1 Hκ1']|H'] Hown2]" "Hclose'".
              { clear H4.
            iMod ("Hclose'" with "[Hκ1' Hown1]") as "_".
            { iRight.
              iExists q, q'.
              by iFrame. }
            rewrite -(fupd_trans ∅ (↑lftN ∖ ↑lftN.@"b") (↑lftN)). *)


            iIntros "!> Hκ1".
            iInv (lftN.@"a") with "Hown2" as "[> [[Hκ1 Hκ1']|H'] Hown2]" "Hclose'".

            iMod "Hinv".
            


        rewrite {3 4 5}Hq'.
        iInv lftN as "> [[[Hκ1 Hκ1'] [Hown1 Hown2]]|H]" "Hclose".
        { (* iDestruct "Hκ2" as "[$ Hκ2]". *)
          iIntros "{$Hκ1 $Hκ}".
          (* iDestruct "Hown" as "[Hown1 Hown2]". *)
          iMod ("Hclose" with "[Hκ1' Hown1]") as "_".
          { iRight.
            iExists q, q'.
            by iFrame. }
          rewrite -lft_tok_sep.
          iApply fupd_intro_mask; first solve_ndisj.
          iIntros "[Hκ2 Hκ1]".
          iFrame "Hκ2".
          by iFrame. }
        { admit. }
      }
      { apply Qp_eq in Hq'; subst q.
        rewrite -{1}lft_tok_sep.
        (* iApply fupd_mask_same; first set_solver.
        iIntros "!>". *)
        rewrite -lft_tok_sep.
        rewrite (comm bi_sep ((1).[κ2])%I).
        rewrite -bi.wand_curry.
        simpl.
        (* iAssert ((1).[κ2] ={↑lftN}=∗ (1).[κ2])%I as "$"; first by iIntros. *)
        rewrite (comm bi_sep ((1).[κ1])%I ((1).[κ2])%I).
        rewrite -{1}assoc.
        iInv lftN as "> [[Hκ2 Hown]|H]" "Hclose"; last first.
        { iDestruct "H" as (q' q'') "([% _] & Hκ' & Hown)".

Lemma lft_incl_syntactic_stronger κ κ' : (*□ ((1).[κ] ={↑lftN,∅}▷=∗ [†κ']) -∗ *)κ ⊑₀ κ' → lft_incl_stronger κ κ'.
Proof.
  (* iIntros (*"#Hkill" *)"#[Hacc Hdead]". *)
  iIntros ([κ'' Hκ]). simplify_eq/=.
  rewrite /lft_incl_stronger /=.
  (* case_bool_decide as Hq. *)
  destruct (decide ((κ'' ⊓ κ') = static)) as [Hq|Hq].
  { assert (κ'' = static) as -> by eauto using lft_intersect_static_L.
    rewrite left_id in Hq; subst κ'.
    iLeft.
    iIntros (E HE) "!>".
    iExists (1/2)%Qp.
    iDestruct (lft_tok_static (1/2 + 1/2)%Qp) as "$".
    (* rewrite right_id. *)
    iApply (fupd_mono _ _ (|={E ∖ ↑lftN.@static,E}=> True)%I); first by iIntros "H $ {$H}".
    by iApply fupd_intro_mask; first solve_ndisj. }
  destruct (decide (κ' = static)) as [->|Hκ'].
  { iLeft.
    iIntros (E HE) "!>".
    iExists (1/2)%Qp.
    iDestruct (lft_tok_static (1/2 + 1/2)%Qp) as "$".
    (* rewrite right_id. *)
    iApply (fupd_mono _ _ (|={E ∖ ↑lftN.@static,E}=> True)%I); first by iIntros "H $ {$H}".
    by iApply fupd_intro_mask; first solve_ndisj. }
  iRight.
  iSplit.
  - iExists [κ'(*; κ''⊓ κ']*)].
    iSplit; first by iPureIntro; set_solver.
    (* iIntros (E q q' HE). *)
    iIntros (E q q' HE%Forall_cons).
    destruct HE as [HE1 HE2].
    setoid_rewrite Forall_singleton in HE2.
    rewrite (*big_opL_cons *)big_opL_singleton.
    iIntros "!>".
    rewrite -!lft_tok_sep.
    iIntros "[Hκ'' $]".
    iApply (fupd_mono _ _ (|={E(* ∪ ↑lftN .@ κ' *)∖ ↑lftN.@((*if b then κ'' ⊓ κ' else κ'*)(*κ'' ⊓ κ')*)κ'),E(* ∪ ↑lftN .@ κ'*)}=> _ ∗ _)%I with "[Hκ'']").
    { iIntros "H $".
      iMod "H" as "[H1 H2]".
      iSplitL "H2"; first done.
      by iIntros "!> $". }
    (* destruct (decide (κ'' = static)).
    { subst.
      rewrite left_id in Hq.
      rewrite left_id in HE.
      rewrite left_id.
      i }*)
    rewrite -fupd_intro_mask; last set_solver.
    (* iApply fupd_intro_mask; first solve_ndisj. *)
    by iDestruct "Hκ''" as "[$ $]".
  - rewrite -lft_dead_or.
    by iIntros "!> $".
Qed.


Lemma lft_incl_stronger_semantic κ κ' : (*□ ((1).[κ] ={↑lftN,∅}▷=∗ [†κ']) -∗ *)lft_incl_stronger κ κ' -∗ κ ⊑ κ'.
Proof.
  (* iIntros "Hstrong".
  iPoseProof (lft_incl_strong_valid with "Hstrong") as "#?". *)
  iIntros "#Hstrong".
  (* iPoseProof (lft_incl_strong_valid with "Hstrong") as "#Hvalid". *)
  iApply lft_incl_intro.
  iIntros "!>".
  rewrite /lft_incl_stronger.
  iDestruct "Hstrong" as "[#Hstrong|#Hstrong]".
  (* case_bool_decide as Hq. *)
  { (* subst κ. *)
    iSpecialize ("Hstrong" $! (↑lftN) with "[]"); first solve_ndisj.
    iDestruct "Hstrong" as "#Hstrong".
    iSplitL.
    - iIntros (q) "$".
      iMod "Hstrong" as (q') "[[Hκ'1 Hκ'2] Hclose]".
      iExists q'.
      iMod ("Hclose" with "Hκ'1") as "_".
      by iIntros "!> {$Hκ'2} _ !>".
    - iIntros "Hκ'†".
      iMod "Hstrong" as (q') "[Hκ' _]".
      by iDestruct (lft_tok_dead with "Hκ' Hκ'†") as "[]". }
  iDestruct "Hstrong" as "[Hstrong #$]".
  iDestruct "Hstrong" as (κs) "[[% _] Hstrong]".
  rename H3 into Hκ'.
  iIntros (q) "[Hκ1 Hκ2]".
  iExists (q/2)%Qp.
  iSpecialize ("Hstrong" $! (↑lftN) (q/2)%Qp (q/2)%Qp with "[%]").
  { apply Forall_true; solve_ndisj; done. }
  (* assert ((↑(lftN : namespace) ∪ ↑((lftN.@κ') : namespace)) = (↑(lftN : namespace))) as ->.
  { apply leibniz_equiv.
    rewrite (comm _ (↑lftN) (↑(lftN.@κ'))).
    apply leibniz_equiv_iff.
    apply subseteq_union_1_L.
    solve_ndisj. } *)
  iMod (big_sepL_elem_of _ _ _ Hκ' with "Hstrong [$Hκ1 $Hκ2]") as "[[$ Hκ'] Hclose]".
  by iMod ("Hclose" with "Hκ'") as "[$ $]".
Qed.

Lemma lft_intersect_incl_stronger_l  κ κ' : (lft_incl_stronger (κ ⊓ κ') κ)%I.
Proof. iApply lft_incl_syntactic_stronger. by apply lft_intersect_incl_syntactic_l. Qed.

Lemma lft_intersect_incl_stronger_r  κ κ' : (lft_incl_stronger (κ' ⊓ κ) κ)%I.
Proof. iApply lft_incl_syntactic_stronger. by apply lft_intersect_incl_syntactic_r. Qed.

Lemma lft_incl_stronger_refl κ : (lft_incl_stronger κ κ)%I.
Proof. iApply lft_incl_syntactic_stronger. by apply lft_incl_syntactic_refl. Qed.

Lemma lft_incl_stronger_trans κ κ' κ'': lft_incl_stronger κ κ' -∗ lft_incl_stronger κ' κ'' -∗ lft_incl_stronger (*(κ ⊓ κ)*)κ κ''.
Proof.
  iIntros "#H1 #H2".
  iPoseProof (lft_incl_stronger_semantic with "H1") as "H1s".
  iPoseProof (lft_incl_stronger_semantic with "H2") as "H2s".
  rewrite /lft_incl_stronger.
  iDestruct "H1" as "#[H1|H1]".
  (* destruct (bool_decide_reflect (κ = static)) as [->|Hκ]. *)
  { (* destruct (bool_decide_reflect (κ' = static)) as [->|Hκ']. *)
    iDestruct "H2" as "#[H2|H2]".
    { by iLeft.
      (* by iSpecialize ("H2" $! E HE). *)
      (* iMod "H1".
      iSpecialize ("H2" $! E HE).
      iDestruct "H2" as "#H2".
      iApply (fupd_mono _ _ (|={E,E ∖ ↑lftN .@ κ'}=> ∃ q : Qp, _ ∗ _)%I).
      { iIntros "H".
      iMod "H" as "[H1 H2]".
      iSplitL "H2"; first done.
      by iIntros "!> $".
      iApply (fupd_mono _ _ (|={E ∖ ↑lftN.@κ,E}=> True)%I); first by iIntros "H $ {$H}".

      iApply fupd_mono.
      iApply fupd_trans.
      iMod "H2" as (q) "H2".
      iExists q.
      iDestruct "H2" as "[$ Hclose]".

      iMod "H2".
      iApply fupd_trans_frame.
      iSplit; first by iApply "H2".

      iApply fupd_mono; last first.
      { iApply fupd_intro_mask; first set_solver. eauto. }
      { 
      iMod "H2" as (q) "H2".
      iExists q.
      iDestruct "H2" as "[$ Hclose]".
      iApply fupd_mono.
      iApply fupd_trans.
      iMod "Hclose".
      iExists *)
    }
    (* destruct (decide (κ'' = static)) as [->|Hκ''].
    {
      iLeft.
      iIntros (E HE) "!>".
      iSpecialize ("H1" $! E HE).
      iDestruct "H1" as "#H1".
      iApply (fupd_mono _ _ (|={E ∖ ↑lftN.@((*if b then κ'' ⊓ κ' else κ'*)static),E ∪ ↑lftN.@static}=> True)%I).
      { iIntros "H".
        iExists (1/2)%Qp.
        iSplitR; first by iApply lft_tok_static.
        iIntros "$".
        iMod "H".
        by iApply fupd_mask_weaken; first set_solver. }
      assert ((E ∪ ↑((lftN.@static))) = E) as ->.
      { apply leibniz_equiv.
        rewrite (comm union).
        apply leibniz_equiv_iff.
        apply subseteq_union_1_L.
        solve_ndisj. }
      by iApply fupd_intro_mask; first solve_ndisj. } *)
    (* destruct (decide (κ' = κ'')) as [->|Hκ']; first done. *)
    iDestruct "H2" as "[H2 #H2dead]".
    iDestruct "H2" as (κs) "[[% %] H2]".
    rename H3 into Hκs; rename H4 into Hκs'.
    destruct (decide (κ'' = static)) as [->|Hκ'']; first done.
    (* destruct HE as [HE1 HE2].
    setoid_rewrite Forall_singleton in HE2. *)
    destruct (decide (κ' = static)) as [->|Hκ'].
    { iLeft.
      iIntros (E HE) "!>".
      iSpecialize ("H1" $! E HE).
      iDestruct "H1" as "#H1".
      iDestruct ("H2" $! (E(* ∖ ↑lftN.@κ''*)) ((1/2/2 + 1/2) + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H2'".
      { apply Forall_true; solve_ndisj; done. }
      iExists (1/2/2)%Qp.
      iMod (big_sepL_elem_of _ _ _ Hκs with "H2' []")  as "[[[[$ [$ Hκ']] $] $] Hclose']"; first by iApply lft_tok_static.
      iMod ("Hclose'" with "Hκ'").
      iMod (fupd_intro_mask' _ (E ∖ ↑lftN.@static)); first solve_ndisj.
      by iIntros "!> _".
      (* iLeft.
      iIntros (E HE) "!>".
      iSpecialize ("H1" $! E HE).
      iDestruct "H1" as "#H1".
      iDestruct ("H2" $! (E(* ∖ ↑lftN.@κ''*)) ((1/2/2 + 1/2) + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H2'".
      { apply Forall_cons. }

      iExists (1/2/2)%Qp.
      iMod (big_sepL_elem_of _ _ _ Hκs with "H2' []")  as "[[[[$ [$ Hκ']] $] $] Hclose']"; first by iApply lft_tok_static.
      iMod ("Hclose'" with "Hκ'").
      iMod (fupd_intro_mask' _ (E ∖ ↑lftN.@static)); first solve_ndisj.
      by iIntros "!> _". }
      iMod "H1".
      iDestruct ("H2" $! (E(* ∖ ↑lftN.@κ''*)) ((1/2/2 + 1/2) + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H2'".
      { apply Forall_forall. intros. apply elem_of_cons in H3. destruct H3; subst. solve_ndisj. strue; solve_ndisj; done. }

      iRight.
      iSplit; last by (iAlways; iApply lft_incl_dead; last iApply lft_incl_trans).
      iExists (static::κs).
      iSplit; first by (iPureIntro; set_solver).
      iIntros (E q q' HE%Forall_cons).
      destruct HE as [HE1 HE%Forall_cons].
      destruct HE as [HE2 HE].
      iDestruct ("H2" $! (E(* ∖ ↑lftN.@κ''*)) ((1/2/2 + 1/2) + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H2'".
      { by apply Forall_cons. }
      (* apply Forall_forall. apply HE1. eauto. done. solve_ndisj. done. solve_ndisj; done. } *)

      (* iLeft. *)
      iIntros (E).
      iMod (lft_incl_acc).
      iMod ("H2s" with "Hκ''").
      iMod "H1".
      iRight.
      iSplit; last by (iAlways; iApply lft_incl_dead; last iApply lft_incl_trans).
      iLeft.
      iIntros (E HE) "!>".
      iSpecialize ("H1" $! E HE).
      iDestruct "H1" as "#H1".
      iDestruct ("H2" $! (E(* ∖ ↑lftN.@κ''*)) ((1/2/2 + 1/2) + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H2'".
      { apply Forall_forall. intros. apply elem_of_cons in H3. destruct H3; subst. solve_ndisj. strue; solve_ndisj; done. }
      (* assert ((E ∪ ↑((lftN.@κ''))) = (E)) as ->.
      {  apply leibniz_equiv.
        rewrite (comm union).
        apply leibniz_equiv_iff.
        apply subseteq_union_1_L.
        solve_ndisj. } *)
      iExists (1/2/2)%Qp.
      iMod (big_sepL_elem_of _ _ _ Hκs with "H2' []")  as "[[[[$ [$ Hκ']] $] $] Hclose']"; first by iApply lft_tok_static.
      iMod ("Hclose'" with "Hκ'").
      iMod (fupd_intro_mask' _ (E ∖ ↑lftN.@static)); first solve_ndisj.
      by iIntros "!> _".*) }
    (* destruct (decide (static ∈ κs)) as [Hκs'|Hκs'].
    { (* iLeft.
      iIntros (E HE) "!>".
      iSpecialize ("H1" $! E HE).
      iDestruct "H1" as "#H1".
      iDestruct ("H2" $! (E(* ∖ ↑lftN.@κ''*)) ((1/2/2 + 1/2) + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H2'".
      { apply Forall_true; solve_ndisj; done. }
      iExists (1/2/2)%Qp.
      iMod (big_sepL_elem_of _ _ _ Hκs with "H2' []")  as "[[[[$ [$ Hκ']] $] $] Hclose']"; first by iApply lft_tok_static.
      iMod ("Hclose'" with "Hκ'").
      iMod (fupd_intro_mask' _ (E ∖ ↑lftN.@static)); first solve_ndisj.
      by iIntros "!> _". }

      done. *)
      iRight.
      iSplit; last first.
      { iIntros "!> Hκ''".
        iMod ("H2dead" with "Hκ''") as "Hκ'".
        iDestruct ("H1" $! (↑lftN) with "[%]") as "# >H1'"; first solve_ndisj.
        iDestruct "H1'" as (q) "[H _]".
        by iDestruct (lft_tok_dead with "H Hκ'") as "[]". }
      iExists (κ'::κs).
      iSplit; first by (iPureIntro; set_solver).
      (* iSplit; first done. *)
      iIntros (E q q' HE%Forall_cons).
      destruct HE as [HE1 HE%Forall_cons].
      destruct HE as [HE2 HE].
      iDestruct ("H1" $! (*(↑lftN.@static)*)E with "[%]") as "#H1'".
      { setoid_rewrite Forall_forall in HE; auto; done. }
      iApply big_sepL_forall.
      iIntros (k κ0 Hk%elem_of_list_lookup_2) "!>".
      (* iDestruct (fupd_big_sepL E _ κs with "[H1']") as "?".
      { iApply (big_sepL_mono κs).
        

        iPoseProof (big_sepL_id_mono' with "[H1']") as "?". done.
        iApply 
        
      iDestruct "H1" as "> H1".
      iApply big_sepL_impl.
      
      rewrite modality_intuitionistic_forall_big_sep.
      iApply big_sepL_lookup_acc.
      rewrite big_sepL_lookup_acc.
      rewrite big_sepL_impl.
      iApply big_sepL_impl.
      admit.
      iApply big_sepL_forall.

      iApply big_sepL_impl.
      iApply big_sepL_forall.
      iApply (big_sepL_mono with "[]").
      iMod 
      iApply big_sepL_forall.
      apply _.
      iMod   *)
      iMod "H1'" as (q'') "H1'".
      iIntros "_".
      clear k.
      iAlways.
      iPoseProof (HE1).

      
      iMod ("H1" ).
        iDestruct ("H1" $! (↑lftN(* ∖ ↑lftN.@κ''*)) ((1/2/2 + 1/2) + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H2'".

        iDestruct ("H2" $! (↑lftN(* ∖ ↑lftN.@κ''*)) ((1/2/2 + 1/2) + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H2'".
        { apply Forall_true; solve_ndisj. }

        iMod (big_sepL_elem_of _ _ _ Hκs' "[%] H2").
      iExists κs.
      iDestruct ("H2" $! (E(* ∖ ↑lftN.@κ''*)) ((1/2/2 + 1/2) + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H2'".
      { apply Forall_true; solve_ndisj; done. }
      iExists (1/2/2)%Qp.
      iMod (big_sepL_elem_of _ _ _ Hκs' with "H2' []")  as "[[[[? [? Hκ']] ?] ?] Hclose']".
      { 
      first by iApply lft_tok_static.
      iMod ("Hclose'" with "Hκ'").
      iMod (fupd_intro_mask' _ (E ∖ ↑lftN.@static)); first solve_ndisj.
      by iIntros "!> _". }
      iDestruct ("H2" $! (E) (1/2 + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H2'".

    destruct (decide (κ' = static)) as [->|Hκ'].
    {
      iLeft.
      iIntros (E HE) "!>".
      iSpecialize ("H1" $! E HE).
      iDestruct "H1" as "#H1".
      iDestruct ("H2" $! (E(* ∖ ↑lftN.@κ''*)) ((1/2/2 + 1/2) + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H2'".
      { apply Forall_true; solve_ndisj; done. }
      (* assert ((E ∪ ↑((lftN.@κ''))) = (E)) as ->.
      {  apply leibniz_equiv.
        rewrite (comm union).
        apply leibniz_equiv_iff.
        apply subseteq_union_1_L.
        solve_ndisj. } *)
      iExists (1/2/2)%Qp.
      iMod (big_sepL_elem_of _ _ _ Hκs with "H2' []")  as "[[[[$ [$ Hκ']] $] $] Hclose']"; first by iApply lft_tok_static.
      iMod ("Hclose'" with "Hκ'").
      iMod (fupd_intro_mask' _ (E ∖ ↑lftN.@static)); first solve_ndisj.
      by iIntros "!> _". } *)
    (* destruct (decide (static ∈ κs)) as [Hκs'|Hκs'].
    { (* iLeft.
      iIntros (E HE) "!>".
      iSpecialize ("H1" $! E HE).
      iDestruct "H1" as "#H1".
      iDestruct ("H2" $! (E(* ∖ ↑lftN.@κ''*)) ((1/2/2 + 1/2) + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H2'".
      { apply Forall_true; solve_ndisj; done. }
      iExists (1/2/2)%Qp.
      iMod (big_sepL_elem_of _ _ _ Hκs with "H2' []")  as "[[[[$ [$ Hκ']] $] $] Hclose']"; first by iApply lft_tok_static.
      iMod ("Hclose'" with "Hκ'").
      iMod (fupd_intro_mask' _ (E ∖ ↑lftN.@static)); first solve_ndisj.
      by iIntros "!> _".*) } *)
    iLeft.
    iIntros (E HE) "!>".
    iDestruct ("H1" $! (*(↑lftN.@static)*)E with "[%]") as "#H1'".
    { done. }
    iMod "H1'" as (q) "[[Hκ'1 [Hκ'2 [Hκ'3 Hκ'4]]] Hclose]".
    iExists (q / 2 / 2)%Qp.
    iDestruct ("H2" $! (E ∖ ↑lftN.@static(* ∖ ↑lftN.@κ''*)) (1/2 + q / 2 / 2)%Qp (q / 2 / 2)%Qp with "[%]") as "#H2'".
    { apply Forall_cons.
      split; first solve_ndisj.
      apply Forall_forall.
      solve_ndisj.
      (* setoid_rewrite Forall_singleton.
      apply Forall_true. solve_ndisj. *) }
    iMod (big_sepL_elem_of _ _ _ Hκs with "H2' [$Hκ'1 $Hκ'3 $Hκ'4]") as "[[[$ Hκ'] $] Hclose']".
    (* iMod ("H2'" with "[$Hκ'1 $Hκ'3 $Hκ'4]") as "[[[$ Hκ'] $] Hclose']". *)
    iClear "H2'".
    iMod ("Hclose'" with "Hκ'") as "[Hκ''1 Hclose']".
    iIntros "!> Hκ''2".
    iDestruct ("H2" $! (E ∖ ↑lftN.@static(* ∖ ↑lftN.@κ''*)) (q / 2)%Qp (q /2 / 2)%Qp with "[%]") as "#H2'".
    { apply Forall_cons.
      split; first solve_ndisj.
      apply Forall_forall.
      solve_ndisj. }
    (* assert ((E ∖ ↑(lftN.@static) ∪ ↑((lftN.@κ''))) = ((E ∖ ↑(lftN.@static)))) as ->.
    { apply leibniz_equiv.
      rewrite (comm union).
      apply leibniz_equiv_iff.
      apply subseteq_union_1_L.
      solve_ndisj. } *)
    iMod (big_sepL_elem_of _ _ _ Hκs with "H2' [$Hκ'2 $Hκ''1]") as "[[[$ Hκ''1] Hκ''3] Hclose'']".
    iClear "H2'".
    iMod ("Hclose''" with "Hκ''3") as "[? Hclose'']".
    iMod ("Hclose'" with "[$Hκ''2 $Hκ''1]") as "[Hκ'1 Hκ'2]".
    by iMod ("Hclose" with "Hκ'1").
    (* assert ((E ∖ ↑(lftN.@static) ∪ ↑((lftN.@κ''))) = ((E ∖ ↑(lftN.@static)))) as ->.
    { apply leibniz_equiv.
      rewrite (comm union).
      apply leibniz_equiv_iff.
      apply subseteq_union_1_L.
      solve_ndisj. }


      iRight.
      iSplit; last first.
      { iIntros "!> Hκ''".
        iMod ("H2dead" with "Hκ''") as "Hκ'".
        iDestruct ("H1" $! (↑lftN) with "[//]") as "# >H1'".
        iDestruct "H1'" as (q) "[H _]".
        by iDestruct (lft_tok_dead with "H Hκ'") as "[]". }
      iExists κs.
      iSplit; first done.
      iIntros (E q q' HE).
      iDestruct ("H1" $! (*(↑lftN.@static)*)E with "[%]") as "H1'".
      { done. }
      iMod ("H1" ).
        iDestruct ("H1" $! (↑lftN(* ∖ ↑lftN.@κ''*)) ((1/2/2 + 1/2) + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H2'".

        iDestruct ("H2" $! (↑lftN(* ∖ ↑lftN.@κ''*)) ((1/2/2 + 1/2) + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H2'".
        { apply Forall_true; solve_ndisj. }

        iMod (big_sepL_elem_of _ _ _ Hκs' "[%] H2").
      iExists κs.
      iDestruct ("H2" $! (E(* ∖ ↑lftN.@κ''*)) ((1/2/2 + 1/2) + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H2'".
      { apply Forall_true; solve_ndisj; done. }
      iExists (1/2/2)%Qp.
      iMod (big_sepL_elem_of _ _ _ Hκs' with "H2' []")  as "[[[[? [? Hκ']] ?] ?] Hclose']".
      { 
      first by iApply lft_tok_static.
      iMod ("Hclose'" with "Hκ'").
      iMod (fupd_intro_mask' _ (E ∖ ↑lftN.@static)); first solve_ndisj.
      by iIntros "!> _". }
      iDestruct ("H2" $! (E) (1/2 + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H2'".

    iMod "H1" as (q) "[[Hκ'1 [Hκ'2 [Hκ'3 Hκ'4]]] Hclose]".
    iExists (q / 2 / 2)%Qp.
    iDestruct ("H2" $! (E ∖ ↑lftN.@static(* ∖ ↑lftN.@κ''*)) (1/2 + q / 2 / 2)%Qp (q / 2 / 2)%Qp with "[%]") as "#H2'".
    { apply Forall_cons.
      split; first solve_ndisj.
      apply Forall_forall.
      intros.
      setoid_rewrite Forall_singleton.
      apply Forall_true. solve_ndisj.
    assert ((E ∖ ↑(lftN.@static) ∪ ↑((lftN.@κ''))) = ((E ∖ ↑(lftN.@static)))) as ->.
    { apply leibniz_equiv.
      rewrite (comm union).
      apply leibniz_equiv_iff.
      apply subseteq_union_1_L.
      solve_ndisj. }
    iMod ("H2'" with "[$Hκ'1 $Hκ'3 $Hκ'4]") as "[[[$ Hκ'] $] Hclose']".
    iClear "H2'".
    iMod ("Hclose'" with "Hκ'") as "[Hκ''1 Hclose']".
    iIntros "!> Hκ''2".
    iDestruct ("H2" $! (E ∖ ↑lftN.@static(* ∖ ↑lftN.@κ''*)) (q / 2)%Qp (q /2 / 2)%Qp with "[%]") as "#H2'"; first solve_ndisj.
    assert ((E ∖ ↑(lftN.@static) ∪ ↑((lftN.@κ''))) = ((E ∖ ↑(lftN.@static)))) as ->.
    { apply leibniz_equiv.
      rewrite (comm union).
      apply leibniz_equiv_iff.
      apply subseteq_union_1_L.
      solve_ndisj. }
    iMod ("H2'" with "[$Hκ'2 $Hκ''1]") as "[[[$ Hκ''1] Hκ''3] Hclose'']".
    iClear "H2'".
    iMod ("Hclose''" with "Hκ''3") as "[? Hclose'']".
    iMod ("Hclose'" with "[$Hκ''2 $Hκ''1]") as "[Hκ'1 Hκ'2]".
    by iMod ("Hclose" with "Hκ'1").*) }
  iDestruct "H2" as "#[H2|H2]".
  (* destruct (bool_decide_reflect (κ' = static)) as [->|Hκ']. *)
  { by iLeft.
    (* destruct (bool_decide_reflect (κ'' = static)) as [->|Hκ''].
    { iSplit; last by (iIntros "!> H"; iDestruct (lft_dead_static with "H") as "[]").
      iIntros (E q q' _) "!> [$ $]".
      iDestruct (lft_tok_static _) as "$".
      iApply fupd_mono; last first.
      { iApply fupd_intro_mask; first set_solver. iApply (bi.True_intro True%I). }
      iIntros "H _".
      iMod "H".
      by iIntros "!> _". }
    
      done.
        by iApply fupd_intro_mask.
      iIntros "_".
      
      rewrite -fupd_plain_mask.
      iDestruct (lft_tok_static _) as "$".
      iApply fupd_mask_weaken; first set_solver.
      iSplitR; first by iApply lft_tok_static.
      iIntros "_".
      iDestruct (lft_tok_static _) as "$".
      iDestruct (lft_tok_static _) as "$".

    iDestruct "H1" as "[H1 H1dead]".

    iSplit; last done.

    iIntros (E HE) "!>". *) }

(*
  destruct (bool_decide_reflect (κ' = static)) as [->|Hκ''0].
  { 
    destruct (bool_decide_reflect (κ = static)) as [->|Hκ''0].
    { iIntros (E HE) "!>".
      iExists (1/2)%Qp.
      


  case_bool_decide as Hq.
  rewrite /=.
  case_bool_decide as Hq.
  { assert (κ'' = static) as -> by eauto using lft_intersect_static_L.
    rewrite left_id in Hq; subst κ'.
    iIntros (E HE) "!>".
    iExists (1/2)%Qp.
    iDestruct (lft_tok_static (1/2 + 1/2)%Qp) as "$".
    iApply (fupd_mono _ _ (|={E ∖ ↑lftN,E}=> True)%I); first by iIntros "$ _".
    by iApply fupd_intro_mask; first solve_ndisj. } *)
  destruct (bool_decide_reflect (κ = static)) as [->|Hκ].
  { iLeft.
    iIntros (E HE) "!>".
    iDestruct "H1" as "[H1 _]".
    iDestruct "H1" as (κs) "[[% %] H1]"; rename H3 into Hκs; rename H4 into Hκs'.
    (* iSpecialize ("H1" $! E HE).
      iDestruct "H1" as "#H1". *)
    iDestruct ("H1" $! (E(* ∖ ↑lftN.@κ''*)) ((1/2 + 1/2/2) + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H1'".
    { apply Forall_true; solve_ndisj; done. }
    iExists (1/2/2)%Qp.
    iMod (big_sepL_elem_of _ _ _ Hκs with "H1' []")  as "[[Hκ'1 Hκ'2] Hclose]";
      first by iApply lft_tok_static.
    iMod ("Hclose" with "Hκ'2") as "_".
    iClear (κs Hκs Hκs') "H1 H1'".
    iDestruct "H2" as "[H2 #H2dead]".
    iDestruct "H2" as (κs) "[[% %] H2]"; rename H3 into Hκs; rename H4 into Hκs'.
    iDestruct ("H2" $! (E(* ∖ ↑lftN.@κ''*)) (1/2 + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H2'".
    { apply Forall_cons.
      split; first solve_ndisj.
      apply Forall_forall.
      solve_ndisj.
      (* setoid_rewrite Forall_singleton.
      apply Forall_true. solve_ndisj. *) }
    iMod (big_sepL_elem_of _ _ _ Hκs with "H2' Hκ'1") as "[[[$ Hκ'] $] Hclose']".
    iMod ("Hclose'" with "Hκ'") as "_".
    iApply (fupd_mono _ _ (|={E ∖ ↑lftN.@static,E}=> True)%I); first by iIntros "H [$ _] {$H}".
    by iApply fupd_intro_mask; first solve_ndisj. }
  iRight.
  iDestruct "H1" as "[H1 #H1dead]".
  iDestruct "H2" as "[H2 #H2dead]".
  iSplit; last by (iIntros "!> H"; iMod ("H2dead" with "H"); iApply "H1dead").
  iDestruct "H1" as (κs) "[[% %] H1]"; rename H3 into Hκs1; rename H4 into Hκs1'.
  iDestruct "H2" as (κs') "[[% %] H2]"; rename H3 into Hκs2; rename H4 into Hκs2'.
  destruct (decide (κ'' ∈ κs)) as [Hκ''|Hκ''].
  { iExists κs.
    iSplit; first done.
    done.
    (* iSplit; first done.
    done.
    iIntros (E q q' HE).
    (* iIntros (E q q' HE%Forall_cons).
    destruct HE as [HE1 HE]. *)
    iDestruct ("H1" $! (E(* ∖ ↑lftN.@κ''*)) q q' HE) as "#H2'".
    iApply (big_sepL_impl with "H2'").
    iIntros "{H2'}" (k κ0 Hk%elem_of_list_lookup_2) "!> #H2' !>".

    iIntros "!>" (k κ0).

    iApply big_sepL_mono.
    iApply elem_of_cons
    iApply "H2'".

    iApply (fupd_mask_mono
    iApply  *) }
  destruct (decide (κ' = κ)) as [->|Hκ'].
  { done. }
  iDestruct "H2" as (κs') "[[% %] H2]"; rename H3 into Hκs2; rename H4 into Hκs2'.
  (* destruct (decide (κ' ∈ κs')) as [Hκs'|Hκs'].
  { iExists κs'.
    iSplit; first done.
    iIntros (E q q' HE).
    iDestruct ("H2" $! E q q' with "[%]") as "H2'".

    iDestruct 
    
    by iSplit.
*)
  (* destruct (decide (κ ∈ κs')) as [Hκs'|Hκs'].
  { admit.  } *)
  (* { destruct (decide (Forall (λ κ'', κ'' ∈ κs) κs')) as [Hex|Hex%not_Forall_Exists%Exists_exists].
    destruct (decide ()).
  destruct (decide (Forall (λ κ'', κ'' ∈ κs') κs)) as [Hex|Hex%not_Forall_Exists%Exists_exists].
  { setoid_rewrite Forall_forall in Hex.
    specialize (Hex κ'').
    destruct (decide (κ ∈ κs')) as [Hκs|Hκs]; last first.
    { contradiction Hκs.
      setoid_rewrite Forall_forall in Hex.
      apply Hex.
    set_solver.
    done.
    clear.
    iExists (*κs*)[κ].
    iSplit.
    { iPureIntro.
      split; last set_solver.
      setoid_rewrite Forall_forall in Hex.
      apply Hex in Hκs1.
      set_solver.
      setoid_rewrite Forall_forall in Hex.
      set_solver.
      split; first set_solver.
        first done.
    iIntros (E q q' HE%Forall_cons).
    (* destruct HE as [HEκ HE%Forall_app]. *)
    destruct HE as [HE1 HE2].
    iIntros.

  destruct  *)
  (* destruct (decide (Exists (λ κ'', κ'' ∈ κs) κs')) as [Hex%Exists_exists|Hex%not_Exists_Forall].
  { destruct Hex as [κ0 [Hκs' Hkκs]].
    setoid_rewrite Forall_forall in Hex.
    exfalso.
    set_solver. } *)

  destruct (decide (κ' ∈ κs')) as [Hκs'|Hκs'].
  { iExists (κs ++ κs').
    iSplit; first by (iPureIntro; set_solver).
    iIntros (E q q' HE%Forall_cons).
    destruct HE as [HEκ HE%Forall_app].
    destruct HE as [HE1 HE2].
    rewrite big_opL_app.
    (*destruct HE as [HEκ HE%Forall_cons].
    destruct HE as [HEκ'' HE].
    *)
    iDestruct ("H1" $! E q q' with "[%]") as "#H1'".
    { by apply Forall_cons. }
    iSplit; first done.
    destruct (decide (κ ∈ κs')) as [Hκs''|Hκs''].
    { iApply big_sepL_forall.
      iIntros (k κ0 Hk%elem_of_list_lookup_2) "!> Hκ".
      clear k.
      destruct (decide (κ = κ0)) as [->|Hκ0].
      { iFrame "Hκ".
        iApply (fupd_mono _ _ (|={E ∖ ↑lftN.@κ0,E}=> True)%I); first by iIntros ">H $ !> $".
        by iApply fupd_intro_mask; first solve_ndisj. }
      destruct (decide (κ'' = κ0)) as [->|Hκ0''].
      { iDestruct (big_sepL_elem_of _ _ _ Hκs1 with "H1'")  as "#H1''".
        iDestruct ("H2" $! (E ∖ ↑lftN.@κ) q q' with "[%]") as "#H2'".
        { apply Forall_cons.
          (* split; last done. *)
          setoid_rewrite Forall_forall in HE2.
          split.
          solve_ndisj.
          setoid_rewrite Forall_forall in HE1.
          apply Forall_forall.
          intros.
transitivity (↑lftN .@ κs : coPset). solve_ndisj. done. set_solver. apply nclose_subseteq'. etrans. . solve_ndisj.
          set_solver.
          solve_ndisj.
          done.
          (* set_solver.
          split; last done.
          split; first done.
          split; first solve_ndisj. *) }
        iMod (big_sepL_elem_of _ _ _ Hκs1 with "H1' Hκ")  as "[[Hκ'1 Hκ'2] Hclose]".
        iMod (big_sepL_elem_of _ _ _ Hk with "H2' [$Hκ'1 $Hκ'2]")  as "H2''".
        iMod (big_sepL_elem_of _ _ _ Hκs1 with "H1' Hκ")  as "[[Hκ'1 Hκ'2] Hclose]".

      apply elem_of_cons in Hk.

        exfalso.
        setoid_rewrite Forall_forall in HE.
        set_solver. iFrame "Hκ".
        iApply (fupd_mono _ _ (|={E ∖ ↑lftN.@κ0,E}=> True)%I); first by iIntros ">H $ !> $".
        by iApply fupd_intro_mask; first solve_ndisj. }
      destruct Hk as [<-|Hk]; first done.
      destruct (decide (κ0 = κ'')) as [->|Hκ0κ''].
      { done.
      iDestruct (big_sepL_elem_of _ _ _ Hk with "H1'")  as "#H2''".

    (* iIntros (E q q' HE%Forall_cons).
    destruct HE as [HE1 HE].
    iDestruct ("H1" $! E q q' with "[%]") as "#H1'".
    { apply Forall_cons.
      split; first done.
      setoid_rewrite Forall_forall in HE.
      apply Forall_forall.
      solve_ndisj.
      set_solver.
      solve_ndisj.
      split; last done.
      setoid_rewrite Forall_forall in HE.
      apply HE.
      done. } *)
    iDestruct ("H2" $! E q q' with "[%]") as "#H2'".
    { apply Forall_cons.
      split; last done.
      setoid_rewrite Forall_forall in HE2.
      apply HE2.
      done. }
    destruct (decide (κ ∈ κs')) as [Hκs''|Hκs''].
    { iApply big_sepL_forall.
      iIntros (k κ0 Hk%elem_of_list_lookup_2) "!> Hκ".
      clear k.
      iDestruct (big_sepL_elem_of _ _ _ Hκs'' with "H2'")  as "#H2''".

    iMod (big_sepL_elem_of _ _ _ Hκs1 with "H1' Hκ")  as "[[Hκ'1 Hκ'2] Hclose]".



    i
  destruct (decide (κ ∈ κs')) as [Hκs'|Hκs'].
  { iExists κs'.
    iSplit; first done.
    iIntros (E q q' HE%Forall_cons).
    destruct HE as [HE1 HE].
    iDestruct ("H2" $! E q q' with "[%]") as "#H2'".
    { apply Forall_cons.
      split; last done.
      setoid_rewrite Forall_forall in HE.
      apply HE.
      done.
      split; last solve_ndisj.

  iApply big_sepL_forall.
  iIntros (k κ0 Hk%elem_of_list_lookup_2) "!> Hκ".
  clear k.

    iIntros.
  }

  iExists (filter (λ κ'', κ'' ≠ κ) κs ++ filter (λ κ'', κ'' ≠ κ) κs').
  iExists (κs ++ κs').
  (* iSplit. iPureIntro. split; first set_solver. simpl. set_solver. *)
  iSplit; first by (iPureIntro; set_solver).
  iIntros (E q q' HE%Forall_cons).
  destruct HE as [HEκ HE%Forall_app].
  destruct HE as [HE1 HE2].
  rewrite big_opL_app.
  iDestruct ("H1" $! E q q' with "[%]") as "#H1'".
  { by apply Forall_cons. (*split; first done. setoid_rewrite Forall_forall in HE1. apply Forall_forall. set_solver.*) }
  iSplit; first done.
  iApply big_sepL_forall.
  iIntros (k κ0 Hk%elem_of_list_lookup_2) "!> Hκ".
  clear k.
  (* destruct (decide (κ' ∈ κs')) as [Hκs'|Hκs'].
  { iDestruct ("H2" $! E q q' with "[%]") as "H2'".
    { apply Forall_cons.
      split; last done.
      setoid_rewrite Forall_forall in HE2. solve_ndisj. } *)
  (* iApply (big_sepL_impl with "H2' []"). *)
  (* iApply (big_sepL_impl with "H2' []").
  iIntros "{H2'}" (k κ0 Hk%elem_of_list_lookup_2) "!> #H2' !> Hκ". *)
  destruct (decide (κ = κ0)) as [->|Hκ0].
  { iFrame "Hκ".
    iApply (fupd_mono _ _ (|={E ∖ ↑lftN.@κ0,E}=> True)%I); first by iIntros ">H $ !> $".
    by iApply fupd_intro_mask; first solve_ndisj. }
  destruct (decide (κ0 ∈ κs)) as [Hκ0'|Hκ0'].
  { by iApply (big_sepL_elem_of _ _ _ Hκ0' with "H1' Hκ"). }
  (* destruct (decide (κ0' ∈ κs)) as [Hκ0'|Hκ0'].
  { by iApply (big_sepL_elem_of _ _ _ Hκ0' with "H1' Hκ"). } *)
  destruct (decide (Forall (λ κ'', κ'' ∈ κs) κs')) as [Hex|Hex%not_Forall_Exists%Exists_exists].
  { setoid_rewrite Forall_forall in Hex.
    exfalso.
    set_solver. }
  destruct (decide (κ ∈ κs)) as [Hκκ|Hκκ].
  { 
  destruct (decide (Exists (λ κ'', κ'' ∈ κs') κs)) as [Hex%Exists_exists|Hex%not_Exists_Forall].
  { destruct Hex as [κ0' [Hex1 Hex2]].
    iDestruct ("H2" $! (E ∖ ↑lftN.@κ) q q' with "[%]") as "H2'".
    { apply Forall_cons.
      split.
      { setoid_rewrite Forall_forall in HE1; solve_ndisj. }
      apply Forall_forall.
      setoid_rewrite Forall_forall in HE2.
      solve_ndisj. }
    iMod (big_sepL_elem_of _ _ _ Hκs1 with "H1' Hκ")  as "[[Hκ'1 Hκ'2] Hclose]".
    iDestruct (big_sepL_elem_of _ _ _ Hk with "H2'")  as "#H2''".
    iMod ("H2''" with "[$Hκ'1 $Hκ'2]")  as "[[$ $] Hclose']".
    iApply (fupd_mono _ _ (|={E ∖ ↑lftN.@κ, E ∖ ↑lftN.@κ ∖ ↑lftN.@κ'}=> (_ ={E ∖ ↑lftN.@κ ∖ ↑lftN.@κ', E ∖ ↑lftN.@κ}=∗ _ ∗ (_ ={E ∖ ↑lftN.@κ, E}=∗ _ ∗ (_ ={E}=∗ _))))%I).
    { iIntros "> H Hκ".
      iMod ("H" with "Hκ") as "[Hκ H]".
      iMod ("H" with "Hκ") as "[Hκ H]".
      iIntros "!>".
      iSplitL "Hκ"; first by iExact "Hκ".
      iIntros "Hκ0".
      iApply ("H" with "Hκ0"). }
    iApply fupd_intro_mask.
    { admit. }
    iIntros "H".
    iMod ("Hclose'" with "H") as "[H' Hclose']".
    iIntros "!>".
    iSplitL "H'"; first by iExact "H'".
    iIntros "Hκ'".
    iMod ("Hclose" with "Hκ'") as "[$ Hclose]".
    iIntros "!> H".
    iMod (fupd_intro_mask' _ (E ∖ ↑lftN.@κ)) as "Hmask"; first solve_ndisj.
    iMod ("Hclose'" with "H") as "H".
    iMod "Hmask" as "_".
    by iApply "Hclose". }
  setoid_rewrite Forall_forall in Hex.

  (* rewrite -{2}(fupd_trans (E ∖ ↑lftN.@κ) (E ∖ ↑lftN.@κ ∖ ↑lftN.@κ') E). *)
  iApply (fupd_mask_frame_acc _ _ (E ∖ ↑lftN.@κ) (↑lftN.@κ')
          ((q + q').[κ0] ∗ ((q').[κ0] ={E ∖ ↑lftN.@κ,E}=∗ (q').[κ] ∗ ((q).[κ0] ={E}=∗ (q).[κ])))%I
          ((q + q').[κ0] ∗ ((q').[κ0] ={E ∖ ↑lftN.@κ,E}=∗ (q').[κ] ∗ ((q).[κ0] ={E}=∗ (q).[κ])))%I
            with "[Hκ'1 Hκ'2 Hclose]"); first solve_ndisj.
  { iMod ("H2''" with "[$Hκ'1 $Hκ'2]")  as "[[Hκ'1 Hκ'2] Hclose']".
    iFrame "Hκ'1 Hκ'2".
    iApply fupd_mono.
    iApply fupd_mono.
    iApply (fupd_mono _ _ (((q').[κ0] ={E ∖ ↑lftN.@κ ∖ ↑lftN.@κ',E}=∗ (q').[κ] ∗ ((q).[κ0] ={E ∖ ↑lftN.@κ}=∗ (q).[κ])) ={E ∖ ↑lftN.@κ ∖ ↑lftN.@κ', E ∖ ↑lftN.@κ}=> True%I)%I).
    { iIntros "H Hκ0".
      iMod ("H" with "Hκ0").
      iMod "H".
    iIntros "!>".
    iIntros "Hκ0".
    iMod ("Hclose'" with "Hκ0").
    iApply "Hclose'".
    iSplit.
    iMod ("Hclose'" with "Hκ'2").
    iExact "Hclose'". }
  iIntros "H".
    iMod ("Hclose'" with "Hκ'2").
    i
    

  iApply fupd_trans.
  { admit.
    iApply fupd_trans.
    iApply fupd_trans.
      iApply fupd_trans_frame_r.
  iApply fupd_mono; last first.
  { iMod ("H2''" with "[$Hκ'1 $Hκ'2]")  as "[[Hκ'1 Hκ'2] Hclose']".
    iApply fupd_intro_mask.
    iMod "H2''".
  iAssert ((q + q').[κ0] ∗ ((q').[κ0] ={E ∖ ↑lftN.@κ,E}).
  iApply (fupd_mono _ _ (|={E ∖ ↑lftN.@κ ∖ ↑lftN.@κ', E ∖ ↑lftN.@κ}=> True)%I).
  iMod (big_sepL_elem_of _ _ _ Hk with "H2' [$Hκ'1 $Hκ'2]")  as "[[$ $] Hclose']".
  iApply (fupd_mono _ _ (|={E ∖ ↑lftN.@κ ∖ ↑lftN.@κ', E ∖ ↑lftN.@κ}=> True)%I).
  { admit. }
  iMod ("Hclose" with "Hκ'1").
  iApply fupd_mask_weaken; first solve_ndisj.
  iApply fupd_intro_mask.
  admit.
  iMod (big_sepL_elem_of _ _ _ Hκs1 with "H1' Hκ")  as "[[Hκ'1 Hκ'2] Hclose]".
  iDestruct ("H2" $! (E ∖ ↑lftN.@κ) q q' with "[%]") as "H2'".
  { apply Forall_cons.
    split.
    { setoid_rewrite Forall_forall in HE1; solve_ndisj. }
    apply Forall_forall.
    setoid_rewrite Forall_forall in HE2.
    solve_ndisj. }
  iMod (big_sepL_elem_of _ _ _ Hk with "H2' [$Hκ'1 $Hκ'2]")  as "[[$ $] Hclose']".
  iApply fupd_trans.
  iApply (fupd_mono _ _ (|={E ∖ ↑lftN.@κ, E ∖ ↑lftN.@κ ∖ ↑lftN.@κ'}=> _)%I); last first.
  { iApply fupd_intro_mask. set_solver.
  { iIntros "H Hκ".
    iApply fupd_trans.
    iMod "H".
  first by iIntros ">H $ !> $".
    by iApply fupd_intro_mask; first solve_ndisj. 

  
  done.
  
  

    

    destruct (decide (κ0' ∈ κs)).
    apply Forall_cons.
    split.
    { setoid_rewrite Forall_forall in HE1; solve_ndisj.

  destruct (decide (κ ∈ κs)) as [Hκa|Hκa].
  { 
    destruct (decide (Forall (λ κ'', κ'' ∈ κs') κs)) as [Hex|Hex%not_Forall_Exists%Exists_exists].
    { setoid_rewrite Forall_forall in Hex.
      iDestruct ("H2" $! (E ∖ ↑lftN.@κ) q q' with "[%]") as "H2'".
      { apply Forall_cons.
        split.
        { setoid_rewrite Forall_forall in HE1; solve_ndisj. }
        apply Forall_forall.
        intros κ0' Hκ0''.
        setoid_rewrite Forall_forall in HE2.
        apply HE2 in Hκ0''.
        destruct (decide (κ0' = κ)) as [->|Hweird].
        { 
apply         solve_ndisj.
        apply HE2.
        set_solver.
        solve_ndisj.
    destruct (decide (κ0' ∈ κs)).

      iMod (big_sepL_elem_of _ _ _ (Hex κ Hκa) with "H1' Hκ")  as "[[Hκ'1 Hκ'2] Hclose]".
    exfalso.
    apply Hκ0'.
    apply Hex.
    done.
    (* set_solver.
    clear.
    done.
    app *) }
  destruct (decide (Exists (λ κ'', κ'' ∈ κs') κs)) as [Hex%Exists_exists|Hex%not_Exists_Forall].
  { destruct Hex as [κ0' [Hex1 Hex2]].
    iMod (big_sepL_elem_of _ _ _ Hex1 with "H1' Hκ")  as "[[Hκ'1 Hκ'2] Hclose]".
  iMod (big_sepL_elem_of _ _ _ Hκs1 with "H1' Hκ")  as "[[Hκ'1 Hκ'2] Hclose]".
  iDestruct ("H2" $! (E ∖ ↑lftN.@κ) q q' with "[%]") as "H2'".
  { apply Forall_cons.
    split.
    { setoid_rewrite Forall_forall in HE1; solve_ndisj. }
    apply Forall_forall.
    destruct (decide (κ0' ∈ κs)).

    solve_ndisj.
    intros κ0' Hκ0'.
    setoid_rewrite Forall_forall in HE2.
    specialize (HE2 κ0' Hκ0').
    set_solver.
    solve_ndisj.

    solve_ndisj.
    setoid_rewrite Forall_forall in HE2.
    specialize (HE2 κ0 Hκ0).
    solve_ndisj.
    by apply HE1.
    solve_ndisj.


  iMod (
  iMod (big_sepL_elem_of _ _ _ Hκs2 with "H1' Hκ")  as "[[Hκ'1 Hκ'2] Hclose]".
    as "$". "[[Hκ'1 Hκ'2] Hclose]".

  iMod (big_sepL_elem_of _ _ _ Hκs1 with "H1' Hκ")  as "[[Hκ'1 Hκ'2] Hclose]".
  iFrame "Hκ'1".
  iMod ("H").
  iIntros "!>".

    iMod (big_sepL_elem_of _ _ _ HE1 with "H1' []")  as "[[Hκ'1 Hκ'2] Hclose]".
      first

    iMod ("H2'".
    iMod "H1'".
    iMod ("H1'"
    iMod ("H2" .
    solve_ndisj.
    iSplit; first done.


  iDestruct ("H2" $! (E ∖ ↑lftN.@κ) q q' with "[%]") as "H2'".
  { apply Forall_cons.
    split.
    { setoid_rewrite Forall_forall in HE1; solve_ndisj. }
    apply Forall_forall.
    intros κ0 Hκ0.
    setoid_rewrite Forall_forall in HE2.
    specialize (HE2 κ0 Hκ0).
    solve_ndisj.
    by apply HE1.
    solve_ndisj.
    set_solver.
    solve_ndisj.
    setoid_rewrite Forall_forall in HE1.
    by apply HE1. }
    transitivity (↑lftN .@ κs : coPset). solve_ndisj. done. set_solver. apply nclose_subseteq'. etrans. . solve_ndisj. }
  iApply (big_sepL_impl with "H1'").


    
  iSplit.
  { iDestruct ("H1" $! E q q' with "[%]") as "?"; last done.
    by apply Forall_cons. }
  iDestruct ("H1" $! (E(* ∖ ↑lftN.@κ''*)) ((1/2/2 + 1/2) + 1 / 2 / 2)%Qp (1 / 2 / 2)%Qp with "[%]") as "#H2'".
      { apply Forall_true; solve_ndisj; done. }

  iIntros (E q q' HE) "!>".
  iIntros "Hκ".
  iDestruct ("H1" $! E (q + q'/2)%Qp (q' / 2)%Qp HE) as "#H1'".
  iApply fupd_trans.
  iMod ("H1'" with "[Hκ]").
  iDestruct ("H1" $! (E (* ∖ ↑lftN.@κ''*)) (1/2 + q / 2 / 2)%Qp (q / 2 / 2)%Qp with "[%]") as "#H1'"; first done

  iDestruct ("H2" $! (E ∖ ↑lftN.@static(* ∖ ↑lftN.@κ''*)) (1/2 + q / 2 / 2)%Qp (q / 2 / 2)%Qp with "[%]") as "#H2'"; first solve_ndisj.

  

  rewrite !lft_tok_sep.
    iIntros "[Hκ'' $]".
    iApply (fupd_mono _ _ (|={E ∖ ↑lftN,E}=> _ ∗ _)%I with "[Hκ'']").
    { iIntros "H $".
      iMod "H" as "[H1 H2]".
      iSplitL "H2"; first done.
      by iIntros "!> $". }
    iApply fupd_intro_mask; first solve_ndisj.
    by iDestruct "Hκ''" as "[$ $]".
  - rewrite -lft_dead_or.
    by iIntros "!> $".

  iA*)
Abort.

Lemma foo tid p κ T P :
  (∀ κ, (tctx_elt_interp tid (p ◁{κ} &shr{static} T) -∗ P) -∗
  tctx_elt_interp tid (p ◁ &shr{κ} T) -∗ P) -∗
  (tctx_elt_interp tid (p ◁{κ} &shr{static} T) -∗ P) -∗
  tctx_elt_interp tid (p ◁ &shr{κ} T) -∗ P.
Proof.
  iIntros "Hequalize He HT".
  by iApply ("Hequalize" with "He").
Qed.

Lemma foo' tid E L qL p κ T P:
 (∀ κ, lft_ctx -∗ elctx_interp E -∗ llctx_interp L qL -∗ (tctx_elt_interp tid (p ◁(*{κ}*) &shr{static} T) ∧ tctx_elt_interp tid (p ◁{κ} &shr{static} T)) (*={⊤, ⊤ ∖ ↑lftN}▷=∗*)={⊤}=∗ P) →
 (lft_ctx -∗ elctx_interp E -∗ llctx_interp (((κ,(1%Qp,static)) ⊑ₗ []%list)::L) qL -∗ tctx_elt_interp tid (p ◁ &shr{κ} T) ={⊤, ⊤ ∖ ↑lftN}▷=∗ P).
Proof.
  iIntros (He) "#LFT #HE [Hκ HL] #HT".
  iDestruct "Hκ" as (κ') "(% & Hκ & _ & #Hkill)"; simplify_eq/=.
  (* rewrite left_id right_id in He. *)
  rewrite left_id right_id.

  iApply step_fupd_fupd.
  iPoseProof (step_fupd_mask_frame_r (↑lftN) ∅ ((*⊤*)(↑lftN)(* ∖ ↑lftN*)) (⊤ ∖ ↑lftN)) as "Hmask".
  { set_solver. }
  { set_solver. }
  assert (↑lftN ∪ ⊤ ∖ ↑lftN = ⊤) as ->; first by apply leibniz_equiv; rewrite -union_difference.
  assert (∅ ∪ ⊤ ∖ ↑lftN = ⊤ ∖ ↑lftN) as ->; first by set_solver.
  (* assert (⊤ ∪ ⊤ ∖ ↑lftN = ⊤) as ->; first by set_solver. *)
  (* iMod (bor_create _ κ' with "LFT Hα") as "[Hidx Hinh1]". solve_ndisj.
  (* Once κ is dead you can say anything is included in κ, including static.
     If κ is included in v (which just requires creating a borrow at κ of [1].v)
   *)
  iMod (bor_fracture (λ q', (_ * q').[α])%I with "LFT [Hidx]") as "#Hfrac1". solve_ndisj.
  { by rewrite Qp_mult_1_r. }
   iDestruct (frac_bor_lft_incl with "LFT Hfrac1") as "#Hκs".
  iMod ("Hkill" with "Hκ") as "Hκ".
  iIntros "!> !>".
  iMod "Hκ" as "#Hκ".
  iMod ("Hinh1" with "Hκ"). *)
  (* setoid_rewrite step_fupd_fupd in He. *)
  iApply "Hmask".
  iApply (He with "LFT HE HL [-]"); [try solve_typing..|].
  iMod (lft_create with "LFT") as (α) "[Hα #Hkill']"; first solve_typing.

  iApply (He with "LFT HE HL [Hκ]"); [try solve_typing..|].
  
  iApply step_fupd_intro; first solve_ndisj.
  rewrite -!tctx_interp_singleton.
  iIntros "!>".
  rewrite !tctx_interp_singleton /tctx_elt_interp /=.
  iDestruct "HT" as (v) "[-> HT]".
  iExists (v); iSplit; first done.
  iIntros "Hdead".
  rewrite /shr_bor /ty_own /=.
    destruct v as [[|?|]|]=>//.
    iMod "Hα".
    by iApply ty_shr_mono. }
      iMod (bor_create _ κ' with "LFT Hν'1") as "[Hidx Hinh1]". solve_ndisj.
      iMod (bor_fracture (λ q', (_ * q').[ν])%I with "LFT [Hidx]") as "#Hfrac1". solve_ndisj.
  rewrite 
  iIntros "?".
  iModIntro.
  iIntros "!>".
  iMod (lft_eternalize with "[Hα]").
  iAssert (static ⊑ α)%I as "#?".
  { 
  iAssert (lft_incl_intro ).
  iMod (frac_bor_fake with 

  iMod (lft_eternalize with "Hκ") as "#Hincl".
  (* iAssert (lft_incl_fake with "?") as "?". *)
  iAssert (tctx_interp tid [p ◁{κ'} &shr{static} T])%I with "[HT]" as "?".
  { rewrite !tctx_interp_singleton /tctx_elt_interp /=.
    iDestruct "HT" as (v) "[-> HT]".
    iExists (v); iSplit; first done.
    rewrite /shr_bor /ty_own /=.
    destruct v as [[|?|]|]=>//.
    by iApply ty_shr_mono. }
      iMod (bor_create _ κ' with "LFT Hν'1") as "[Hidx Hinh1]". solve_ndisj.
      iMod (bor_fracture (λ q', (_ * q').[ν])%I with "LFT [Hidx]") as "#Hfrac1". solve_ndisj.

   iDestruct (frac_bor_lft_incl with "LFT Hincl") as "#Hκs". *)
(*      (* { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)
      (* iMod (bor_create _ κ' with "LFT Hν'2") as "[Hidx Hinh2]". solve_ndisj.
      iDestruct (frac_bor_lft_incl with "LFT [>Hidx]") as "#Hκs'".
      { iApply (bor_fracture with "LFT"). solve_ndisj. rewrite Qp_mult_1_r. done. } *)

  iMod (unblock_tctx_cons_unblock with "[] []").
  iMod (He with "LFT HE HL []").
  rewrite left_id right_id.
  rewrite -!tctx_interp_singleton.
  iApply (unblock_tctx_cons_unblock with "[] []").
  
  iApply (tctx_extract_blocked_here with "LFT HE").
  iApply unblock_tctx.

  
  iFrame.
  by
  iFrame.
  
    rewrite 
    
    rewrite /shr_bor /=.
    iDestruct "HT" as 
    
    iApply (ty_shr_mono with "Hincl HT").
    iApply "Hincl".
    iFrame.
    iApply "Hown".
    
    iIntros ">".
  rewrite !tctx_interp_singleton.
  rewrite /tctx_elt_interp /=.
  iAssert (tctx).
  iMod (shr_mono'.
  rewrite shr_type_incl.
  rewrite tctx_hasty_val'; last eauto. /tctx_elt_interp.
  iPoseProof (shr_mono' with "HL HE") as "?".
  
  iMod (tctx_reborrow_shr with "LFT HE HL HT").
  { 
  iPoseProof (subtype_tctx_incl _ _ p (&shr{static} T) with "LFT HE HL [HT]") as "> [? HL]"; [try solve_typing..|].
  iApply 
  solve_typing.
  solve_typing
  iApply (He with "LFT HE HL []").
  rewrite left_id right_id.
  rewrite -!tctx_interp_singleton.
  iApply (subtype_tctx_incl with "LFT HE HL").
  iApply tctx_extract_
  iApply tctx_
  iApply tctx_extract_hasty_here.
  rewrite !tctx_interp_singleton /tctx_elt_interp.
  iDestruct "HT" as (v) "[% HT]".
  iExists v; iSplit; first done.
  iIntros "Hκ' !>".
  
  iMod "[Hincl]".
  rewrite shr_mono'.
  iMod (shr_mono' with "[Hincl] []").
  solve_typing.
  iApply (ty_shr_mono with "Hincl HT").
  iPoseProof (shr_type_incl κ' static with "Hincl []") as "Hty".
  (* iApply lft_incl_static. *)
  iApply type_incl_refl.
  rewrite /type_incl.
  iApply ("Hty" with "HT").
  iApply shr_type_incl.
  iApply ty_shr_mono.
  solve_typing.
  done.
  solve_typing.
  iApply (ty_shr_mono with "HT").
  iMod (lft_tok_dead with "[Hκ Hκ']").
  iMod ("Hκ'" with "H").

  simpl.
  assert (UnblockTctx κ' [p ◁{κ'} &shr{static} T] [p ◁ &shr{κ'} T]).
  { rewrite /UnblockTctx.
    iIntros (tid') "Hκ HT".

    as "#?".
  iMod (unblock_tctx with "Hκ []") as "HT'"; last first.
  iApply ("He" with "LFT HE HL HT").
  iApply (unblock_tctx with "Hκ [] HT").
  iIntros (?).
  simpl.
  iApply (tctx_extract_blocked_here with "LFT").
  
  iApply unblock_tctx
iIntros (tid) "Hκ1 HT".
      simpl.
  iDestruct "Hκ" as (κ') "(% & Hκ & _ & #Hkill)"; simplify_eq/=.
  
(* tyl_outlives_E_elctx_sat:
  ∀ (Σ : gFunctors) (H : typeG Σ) (E : elctx) (L : llctx) (tyl : list type) 
    (WF : TyWfLst tyl) (α β : lft),
    tyl_outlives_E tyl β ⊆+ E → lctx_lft_incl E L α β → elctx_sat E L (tyl_outlives_E tyl α)
 *)

(* Idea: well-formedness of a type implies that for any lifetime κ in its lifetime parameter list,
   ∃ ty' s.t. static is in the lifetime parameter list for ty' and UnblockTctx static ty ty' holds.

   To amke this work, TyWf should parameterize the type it's covering over lists of lifetimes.

   For types that can prove the existence of a lifetime token, this should work fine.  In
   particular, we can easily show that (lft_dead static) is False, so we only need to handle the
   case where the lifetime isn't static, and in those cases reasonable models of lifetime
   inclusion work fine.

   The tricky part is making this "proper" in a nice way.  A key point is that we want:
   ([†κ'] ={E}=∗ [†κ]) -∗ ([†κ] -∗ ty κ')

   In short, all types need to support "moving down" to a dead lifetime.

   Oh wait, I think we're *contravariant* in the argument...
  
   ([p ◁{κ} &shr{static} T] -∗ P) -∗ ([p ◁ &shr{κ} T] -∗ P).

   

   Then to prove &shr{κ) -∗ P you need to show &shr{κ'} -∗ P

   

   &{κ'} T -

   Then we can set κ' = static and know

   ([†κ'] ={E}=∗ [†κ]) -∗
   (∀ (p : path), (ty : list lft → type),
   (∀ l, TyWf (ty l)) →
   tctx_elt_interp tid (p ◁{κ} (ty κ'))) -∗
   (tctx_elt_interp tid (p ◁ ty κ)).


(∀ (tid : thread_id), [†κ] -∗ tctx_elt_interp tid (ty κ)) ={⊤}=∗ ty κ
*)

(*
  ∀ (Σ : gFunctors) (H : typeG Σ) (E : elctx) (L : llctx) (κs : list lft) 
    (T : tctx) (p : path) (ps : list path) (A : Type) (fp : A → fn_params (length ps)) 
    (k : val) (x : A),
    Forall (lctx_lft_alive E L) κs
    → (∀ ϝ : lft, elctx_sat (((λ κ : lft, ϝ ⊑ₑ κ) <$> κs) ++ E) L (fp_E (fp x) ϝ))
      → typed_body E L [k ◁cont(L, λ v : vec val 1, (v !!! 0 ◁ box (fp_ty (fp x))) :: T)]
          ((p ◁ fn fp) :: zip_with TCtx_hasty ps (box <$> fp_tys (fp x)) ++ T)
          (p ((λ: ["_r"], (#☠;; #☠);; k ["_r"])%E :: ps))
 *)
(* Basic idea: if the types are all well-formed in the context, then they should (1)
   be proper with respect to those lifetimes under inclusion given their elctx, and
   (2) should respect lifetime equivalence for all lifetimes not in the well-formedness
   context.

   (In fact, if two types externally outlive each other they are equal.  So we have this easily
    here).

   The real idea is that we want types that are well-formed to provide proof that...

   Let's see.

   To make a lifetime "outlive" static, you pretty much should have to kill it, grab all the
   types, and move them over.

   If we always borrow everything 
   It should be the case that κs is provably ...


   Type *union*: return value in Some case should be alive as long as at least one of κ and κ'
   are alive.

   Idea: q.(κ ∪ κ') ∗-∗ (q).[κ] ∧ (q).[κ']

   Idea: &{κ ∪ κ'} P ∗-∗ &{κ} P ∧ &{κ'} P

   Then we can kill κ in both arms.
*)
  Lemma type_equivalize_lft_' (*p*) E L C (T : (*type*)_ → tctx) (*(κ : lft)*) κ2 κs qκs e :
    (∀ κ1', Closed [] (e κ1')) →
    (∀ κ1', typed_body ((κ1' ⊑ₑ κ2) :: (κ2 ⊑ₑ κ1') :: E (*κ1*)) L(*κ1)*) (C κ1') (*(&shr{κ} T)%T*)(*[p ◁ &uniq{κ2} T]*)(T κ1') (e κ1'))%I →
    ∀ κ1,
    typed_body E (((κ1,(qκs,κs)) ⊑ₗ [κ2]) :: L(*κ1*)) (C κ1) (*(&shr{κ} T)%T*)(*[p ◁ &uniq{κ2} T]*)(T κ1) (Endlft;; e κ1).
  Proof.
    iIntros (Hc(* Hub*) He κ1).
    iIntros (tid) "#LFT #HE Htl [Hκ HL] HC HT".
    change ([∗ list] _ ∈ _, _)%I with (llctx_interp L 1%Qp).
    iDestruct "Hκ" as (Λ) "(% & Htok & Htok' & #Hend)".
    simplify_eq/=.
    rewrite Qp_mult_1_l.
    iSpecialize ("Hend" with "Htok"). wp_bind Endlft.
    iApply (wp_mask_mono _ (↑lftN)); first done.
    iApply (wp_step_fupd with "Hend"). done. set_solver. wp_seq.
    iIntros "#Hdead !>". wp_seq.
    rewrite right_id.
    iAssert ().
    iMod (tctx_extract_blocked_here with "LFT HE HL [HT]").
    iPoseProof (He $! static with "LFT HE Htl HL HC [> -]") as "?".
    iApply (Hub with "[Htok'] HT"). simpl in *. subst κ.
    do 2 rewrite -lft_dead_or.

    iIntros (Hclosed He).
    iApply (type_endlft (E κ1) (L κ1) (C κ1) (T κ1) (T static) κ1 qκs κs [κ2] (e κ1)); [try solve_typing..|].
    { rewrite /UnblockTctx /tctx_interp.
      iIntros (tid) "Hκ1 HT".
      simpl.
    [solve_typing| |].
    iIntros (tid) "#LFT #HE Htl [Hκ HL] HC HT".
    iDestruct "Hκ" as (κ) "(% & Hκ & Hκ' & #Hkill)"; simplify_eq/=.
    rewrite /typed_body in He.
    rewrite right_id Qp_mult_1_l.
    rewrite /elctx_interp in He.
    iMod (
    iMod (lctx_equalize_lft with "LFT Hκ") as "[#Hκ1 #Hκ2]".
    rewrite /=.
    iApply (He with "Hκ2 LFT [Hκ1 HE] Htl HL HC HT").
    rewrite /elctx_interp /=. iFrame "∗#".
  Qed.

  Lemma lft_incl_strong_trans κ κ' κ'': lft_incl_strong κ κ' -∗ lft_incl_strong κ' κ'' -∗ lft_incl_strong (*(κ ⊓ κ)*)κ κ''.
  Proof.
  iIntros "#Hκκ' #Hκ'κ''".
  (* (κ'0 ⊓ κ''0) ⊓ κ'' ⊑₀ κ'' *)
  (* iDestruct (lft_incl_strong_valid with "Hκκ'") as "#H1v".
  iDestruct (lft_incl_strong_valid with "Hκ'κ''") as "#H2v". *)
  iPoseProof "Hκκ'" as "H1".
  iPoseProof "Hκ'κ''" as "H2".
  iDestruct "H1" as "[H1 H1†]".
  iDestruct "H2" as "[H2 H2†]".
  iDestruct "H1" as (κ'0) "[H1i [H1' H1]]".
  iDestruct "H2" as (κ''0) "[H2i [H2' H2]]".
  (*  (κ'0 ⊓ κ''0) ⊓ κ'' ⊑₀ κ'' *)
  iIntros "!#".
  iSplitR.
  - iExists κ'. (*(*(κ' ⊓ κ'')*)(κ'0 ⊓ κ''0(*'0*)). (* ⊓ κ''0).*)*)
    iSplitL.
    { iIntros (q).
      (*iIntros "Hκ''".*)
      (* rewrite lft_tok_sep. *)
      (* iIntros "[Hκ' Hκ''0]". *)
      destruct (bool_decide_reflect (κ''0 = static)) as [->|Hκ''0].
      { admit. }
      destruct (bool_decide_reflect (κ'0 = static)) as [->|Hκ'0].
      { admit. }
      destruct (bool_decide_reflect (κ' = static)) as [->|Hκ'].
      { admit. }
      destruct (bool_decide_reflect (κ = static)) as [->|Hκ].
      { admit. }
      simpl.
      rewrite -lft_tok_sep.
      iIntros "[[Hκ1 Hκ2] [Hκ1' Hκ2']]".
      iMod ("H1"  with "Hκ1") as "> [Hκ'0 Hclose]".
      iCombine "Hκ2 Hκ'0" as "Hκ".
      rewrite lft_tok_sep.
      iMod ("H1i" with "Hκ") as "[Hκ''0 Hclose']".
      iMod ("H2" with "Hκ''0") as "> [Hκ2 Hclose2]".
      iCombine "Hκ2' Hκ2" as "Hκ''0".
      rewrite lft_tok_sep.
      iMod ("H2i" with "Hκ''0") as "[$ ?]".
      (* Idea before I forget: maybe we can get *arbitrarily close* to the fraction we want,
         but never reach it... this would almost certainly suffice for what I need, and it
         might be possible by repeated iteration of the thing we're doing.  This seems more
         likely to be transitive / closed under expansion compared to a fixed fraction, but
         it also gives far more useful guarantees than "there exists some q". *)
      iMod ("Hclose'" with "Hκ1'") as "Hκ1'".
      rewrite -(lft_tok_sep _ κ).
      iDestruct "Hκ1'" as "[Hκ1' Hκ1'']".
      iMod ("H1"  with "Hκ1'") as "> [Hκ'0 Hclose']".
      (* power_theory *)
      (* https://coq.inria.fr/library/Coq.setoid_ring.Ring_polynom.html#PEeval *)
      (* Coq.setoid_ring.Ring_polynom.Pphi_pow *)
      (* ∀ n, ∃ q', (1/2)^n + q' = q / 2^n *)
      iMod ("Hκ1'" with "$").
      iMod ("H2" with "Hκ''0") as "> [Hκ2 Hclose2]".
      iMod ("H1"  with "Hκ'").
      iIntros "[$ Hκ']".
      rewrite -assoc.
      rewrite -lft_tok_sep.
      rewrite assoc.
      rewrite -lft_tok_sep.
      iIntros "[$ [Hκ' Hκ''0]]".
      iMod ("H1i" with "Hκ'") as "[Hκ' Hclose]".
      iCombine "Hκ' Hκ''0" as "Hκ''".
      (* iCombine "Hκ' Hκ''0" as "Hκ''". *)
      rewrite {1}lft_tok_sep.
      iMod ("H2i" with "Hκ''") as "[$ Hclose']".
      iIntros "!> Hκ''".
      rewrite -(lft_tok_sep _ κ' _).
      iMod ("Hclose'" with "Hκ''") as "[Hκ' $]".
      by iApply "Hclose".

      (* iIntros "Hκ'".
      iMod ("H1i" with "Hκ'") as "[Hκ' Hclose']".
      rewrite -lft_tok_sep.
      iDestruct "Hκ'" as "[Hκ Hκ''0]".
      iMod ("H1" with "Hκ") as "> [Hκ'2 Hclose']".
      iMod ("H2" with "Hκ''0") as "> [Hκ' Hclose'']".
      iMod ("H2'" with "Hκ''0") as "[Hκ' Hclose]".
      iMod ("H1" with "Hκ") as "> [Hκ'2 Hclose']".
      iCombine "Hκ' Hκ''0" as "Hκ''".
      rewrite {1}lft_tok_sep.
      iMod ("H2i" with "Hκ'").
      iMod ("H1" with "Hκ") as "> [Hκ' Hclose']".
      iMod 
      iMod ("H2" with "Hκ'0") as "> [Hκ'0 Hclose']".
      iMod ("H1i" with "Hκ'") as "[Hκ' Hclose]".
      iMod ("H2" with "Hκ'") as "> [Hκ' Hclose']".
      rewrite -lft_tok_sep.

      iCombine "Hκ' Hκ''0" as "Hκ''".
      rewrite {1}lft_tok_sep.
      iDestruct ("H2i" with "Hκ''") as "[$ Hclose']".
      iIntros "Hκ''".
      rewrite -(lft_tok_sep _ κ' _).
      iDestruct ("Hclose'" with "Hκ''") as "[Hκ' $]".
      by iApply "Hclose".
      iIntros 
      rewrite assoc.
      rewrite -lft_tok_sep.
      by iIntros "[$ $] $".*) }
    iSplitL.
    { iIntros (q).
      rewrite -lft_tok_sep.
      iIntros "[Hκ'0 $]".
      admit.
      (* iMod ("H1'" with "Hκ'0") as "[$ Hcloseκ]".
      iIntros "!> Hκ".
      by iApply "Hcloseκ". *)
      (* iMod ("Hcloseκ" with "Hκ") as "$".
      iMod ("H2'" with "Hκ''0") as "[Hκ' Hcloseκ']". *)
    }
    (* iIntros (q) "Hκ".
    destruct (decide (κ = static)) as [->|Hκ].
    { iDestruct (lft_incl_strong_valid κ' with "Hκκ'") as "[%|#>[]]"; rename H3 into Hκ'. 
      simplify_eq/=.
      iDestruct (lft_incl_strong_valid κ'' with "Hκ'κ''") as "[%|#>[]]"; rename H3 into Hκ''.
      simplify_eq/=.
      rewrite !left_id.
      iFrame "Hκ".
      case_bool_decide; last done.
      iApply step_fupd_intro; first solve_ndisj.
      by iIntros "!> !> $". }
    destruct (bool_decide_reflect (κ' ⊓ κ'' = static)) as [->|Hκ'κ''].
    { iFrame "Hκ".
      iApply step_fupd_intro; first solve_ndisj.
      iSplitR; first by iApply lft_tok_static.
      by iIntros "!> !> _". }
    case_bool_decide as Hκ_; first done; clear Hκ_.
    destruct (bool_decide_reflect (κ'0 = static)) as [->|Hκ'].
    { (* iFrame "Hκ". *)
      admit. }
    iMod ("H1" with "Hκ") as "> [Hκ'0 Hclose]".
    iFrame

      by iIntros "!> _".
        destruct (bool_decide_reflect (κ = static)) as [->|Hκ].

      admit.

    destruct (bool_decide_reflect (κ = static)) as [->|Hκ].
    { iDestruct (lft_incl_strong_valid κ' with "[Hκκ']") as "?".
      { iAlways.
        iFrame "Hκκ'".

      iMod ("H1" iFrame "Hκ".
      iApply step_fupd_intro; first solve_ndisj.
      iSplitR; first by iApply lft_tok_static.
      by iIntros "!> !> _". }

    destruct (bool_decide_reflect (κ' = static)) as [->|Hκ'].
    { rewrite !left_id. 
      iFrame "Hκ".
      iApply step_fupd_intro; first solve_ndisj.
      iSplitR; first by iApply lft_tok_static.
      iDestruct ("H1i" with "Hκ") as "[Hκ' Hclose]".
      destruct (bool_decide_reflect (κ''0 = static)) as [->|Hκ''0].
      { contradiction Hκ'0κ''0. by rewrite right_id. }
      iMod ("H2" with "Hκ'") as "> [Hκ'' Hclose']".
      iFrame "Hκ''".
      iApply fupd_intro_mask; first solve_ndisj.
      iIntros "!> Hκ''".
      destruct (bool_decide_reflect (κ' = static)) as [->|Hκ'].
      { iApply "Hclose". by iApply lft_tok_static. }
      iMod ("Hclose'" with "Hκ''") as "Hκ'".
      by iApply "Hclose". }

    (* iExists (κ'0 ⊓ κ''0).
    iSplitL. *) *)
    (* { iIntros (q).
      admit.
      (* rewrite assoc.
      rewrite -lft_tok_sep.
      iIntros "[Hκ' Hκ''0]".
      iDestruct ("H1i" with "Hκ'") as "[Hκ' Hclose]".
      iCombine "Hκ' Hκ''0" as "Hκ''".
      rewrite {1}lft_tok_sep.
      iDestruct ("H2i" with "Hκ''") as "[$ Hclose']".
      iIntros "Hκ''".
      rewrite -(lft_tok_sep _ κ' _).
      iDestruct ("Hclose'" with "Hκ''") as "[Hκ' $]".
      by iApply "Hclose". *) }
    iSplitL.
    { iIntros (q).
      (* rewrite -lft_tok_sep. *)
      iIntros "Hκ'0".
      (* iIntros "[Hκ'0 $]". *)
      iMod ("H1'" with "Hκ'0") as "[$ Hcloseκ]".
      iIntros "!> Hκ".
      by iApply "Hcloseκ".
      (* iMod ("Hcloseκ" with "Hκ") as "$".
      iMod ("H2'" with "Hκ''0") as "[Hκ' Hcloseκ']". *)
    } *)
    iIntros (q) "Hκ".
    (* destruct (bool_decide_reflect (κ'0 = static)) as [->|Hκ'0].
    { iFrame "Hκ".
      iApply step_fupd_intro; first solve_ndisj.
      iSplitR; first by iApply lft_tok_static.
      by iIntros "!> !> _". } *)
    destruct (bool_decide_reflect (κ'0 ⊓ κ''0 = static)) as [->|Hκ'0κ''0].
    { iFrame "Hκ".
      iApply step_fupd_intro; first solve_ndisj.
      iSplitR; first by iApply lft_tok_static.
      by iIntros "!> !> _". }
    admit.
    (* destruct (bool_decide_reflect (κ'0 = static)) as [->|Hκ'0].
    { rewrite right_id left_id.
      iMod ("H1i" with "Hκ") as "[Hκ' Hclose]".
      destruct (bool_decide_reflect (κ''0 = static)) as [->|Hκ''0].
      { contradiction Hκ'0κ''0. by rewrite right_id. }
      iMod ("H2" with "Hκ'") as "> [Hκ'' Hclose']".
      iFrame "Hκ''".
      iApply fupd_intro_mask; first solve_ndisj.
      iIntros "!> Hκ''".
      destruct (bool_decide_reflect (κ' = static)) as [->|Hκ'].
      { iApply "Hclose". by iApply lft_tok_static. }
      iMod ("Hclose'" with "Hκ''") as "Hκ'".
      by iApply "Hclose". }
    destruct (bool_decide_reflect (κ''0 = static)) as [->|Hκ''0].
    { rewrite !right_id.
      simpl.
      admit. }
    destruct (bool_decide_reflect (κ = static)) as [->|Hκ].
    { admit. }
    destruct (bool_decide_reflect (κ' = static)) as [->|Hκ'].
    { admit. }
    simpl.
    iMod ("H1" with "Hκ") as (*(q')*) "> [$ Hclose]".
    iMod ("H1" with "Hκ") as (*(q')*) "> [$ Hclose]".
    iApply fupd_intro_mask; first solve_ndisj.
    iIntros "Hκ'0".
    by iApply "Hclose".
    
    (* (* (* iMod ("H2'" with "Hκ'") as (*(q')*) "> [Hκ' Hclose]".

    iMod ("H1" with "Hκ") as (*(q')*) "> [Hκ' Hclose]".
    iApply fupd_mono.
    iMod ("H2" with "Hκ'") as (*(q')*) "> [Hκ'' Hclose]".
    iDestruct "Hκ" as "[Hκ1 Hκ2]".
    iMod ("H1" with "Hκ1") as (*(q')*) "> [Hκ' Hclose]".
    iCombine "Hκ2 Hκ'" as "Hκ'".
    rewrite {1}lft_tok_sep.
    iDestruct ("H1i" with "Hκ'") as "[Hκ' Hclose']".
    iMod ("H2" with "Hκ'") as (*(q')*) "> [Hκ'' Hclose'']".
    rewrite -{1}lft_tok_sep.
    iFrame.
    iMod ("H2" with "Hκ'") as (*(q')*) "[Hκ' Hclose']".
    iMod ("H2" with "Hκ'") as (*(q')*) "> [Hκ' Hclose]".
    iMod ("H1" with "Hκ") as (*(q')*) "> [Hκ' Hclose]".

    iMod (lft_
      iMod (
      rewrite right_id.
      iSplitR; first by iApply lft_tok_static.
      by iIntros "!> !> _".


      rewrite lft_intersect_static_L.
        cinv_alloc_strongby pose proof (lft_intersect_static_L _ _ Hκ2κ1); subst. 
    first by apply lft_intersect_incl_l.
    destruct (bool_decide_reflect (κ'' = static)) as [->|].
    { iMod ("H1" with "Hκ") as "?".
      iFrame "Hκ".
      iApply fupd_intro_mask; first solve_ndisj.
      iSplitR; first by iApply lft_tok_static.
      by iIntros "!> !> _".
      iDestruct (lft_incl_strong_valid with "[Hκ'κ'']") as "?".
      iAlways.
      iApply "Hκ'κ''".
        as "#[%|#>%]"; last done; simplify_eq/=.
      iDestruct (lft_incl_strong_valid with "Hκ'κ''") as "#H1v".
      iFrame "Hκ".
      iApply step_fupd_intro; first solve_ndisj.
      iSplitR; first by iApply lft_tok_static.
      by iIntros "!> !> _". } *)
    destruct (bool_decide_reflect (κ' = static)) as [->|].
    { iPoseProof (lft_tok_static (1 + q)%Qp) as "Hκ'".
      iDestruct (lft_incl_strong_valid κ' with "[$Hκκ']") as "?".

      iDestruct ("H2v" with "Hκ'") as "[[#% [%|#>%]]|%]"; try done; last rename H3 into Hκ''.
      setoid_rewrite frac_valid' in Hκ''.
        by apply Qp_not_plus_q_ge_1 in Hκ''. } *)
    iDestruct ("H1v" with "Hκ") as "[[#-> [%|#>%]]|%]"; rename H3 into Hκ'; [done..|].
    iMod ("H1" with "Hκ") as (*(q')*) "> [Hκ' Hclose]".
    iMod ("H2" with "Hκ'") as (*(q')*) "> [Hκ'' Hclose']".
    iApply fupd_intro_mask; first solve_ndisj.
    iIntros "{$Hκ''} !> Hκ''".
    iMod ("Hclose'" with "Hκ''") as "Hκ'". by iApply "Hclose". *) *)
  - iIntros "H†". iMod ("H2†" with "H†"). admit. (* by iApply "H1†". *)
Abort.
(* Qed. *)

(* Definition elctx_elt_interp' κ κ' : iProp Σ := 
    (□ ((∀ q : Qp, ⌜(q %Qp ≤ 1%Qp)%Qc⌝ -∗ (q).[κ] ={↑lftN}=∗ (*∃ q' : Qp, *)((q / 2)(* * (q/2)*))%Qp(*'*).[κ'] ∗ (((q(*'*) / 2)(* * (q / 2)*))%Qp.[κ'] ={↑lftN,∅}▷=∗ (q).[κ]))
     ∗ ([†κ'] ={↑lftN}=∗ [†κ])))%I. *)

  (* Lemma type_equivalize_lft'' (*p*) E L C (T : (*type*)tctx) (*(κ : lft)*) κ1 κ2 κs qκs e :
    ((*κ2 ⊑ κ1 -∗ *)typed_body ((κ1 ⊑ₑ κ2) :: (κ2 ⊑ₑ κ1) :: E) L C (*(&shr{κ} T)%T*)(*[p ◁ &uniq{κ2} T]*)T e) →
    typed_body E (((κ1,(qκs,κs)) ⊑ₗ [κ2]) :: L) C (*(&shr{κ} T)%T*)(*[p ◁ &uniq{κ2} T]*)T e.
  Proof.
    iIntros (He tid) "#LFT #HE Htl [Hκ HL] HC HT".
lft_intersect_list κs
    iMod (lctx_equalize_lft with "LFT Hκ") as "[#Hκ1 #Hκ2]".
    iMod (lctx_equalize_lft with "LFT Hκ'") as "[#Hκ3 #Hκ4]".
    rewrite /=.
    iApply (He with "Hκ2 LFT [Hκ1 HE] Htl HL HC HT").
    rewrite /elctx_interp /=. iFrame "∗#".
  Qed.*)
(* lft_intersect_list κs ⊓ κ *)
  Lemma lctx_equalize_lft' (*qL*) κ1 κ2 `{!frac_borG Σ} :
    lft_ctx -∗ llctx_elt_interp ((κ2 ⊓ κ1,(1%Qp,static)) ⊑ₗ [κ2]%list) (*qL*)1%Qp
    -∗ (□ ((1).[κ2] ={↑lftN,∅}▷=∗ [†κ2]))
    ={(*↑lftN*)⊤(*⊤ ∖ ↑lftN, ⊤*)}▷=∗
      elctx_elt_interp' (κ2 ⊓ κ1 ⊑ₑ κ2) ∗ elctx_elt_interp' (κ2(* ⊓ κ2*) ⊑ₑ κ2 ⊓ κ1).
  Proof.
(* From iris.base_logic.lib Require Import viewshifts . *)

    (*
     iIntros "#LFT". iDestruct 1 as (κ) "(% & Hκ & _)"; simplify_eq/=.
     iMod (lft_eternalize with "Hκ") as "#Hincl".
     iModIntro. iSplit.
     - iApply lft_incl_trans; iApply lft_intersect_incl_l.
     - iApply (lft_incl_glb with "[]"); first iApply (lft_incl_glb with "[]").
       + iApply lft_incl_refl
       + iApply lft_incl_static.
       + iApply lft_incl_trans; last done. iApply lft_incl_static.
    *)
    iIntros "#LFT". iDestruct 1 as (κ) "(% & Hκ & Hq & #Hdead)"; simplify_eq/=. (*iDestruct 1 as (κ) "(% & Hκ & _)"; simplify_eq/=.*)
    iIntros "#Hdead2".
    rewrite !lft_intersect_right_id in H3.
    eapply (inj (lft_intersect κ2)) in H3.
    subst κ.
    rewrite /elctx_elt_interp /=.
    iAssert (elctx_elt_interp' (κ2 ⊓ κ1 ⊑ₑ κ2))%I as "$".
    { iApply lft_incl_syntactic_strong.
      by apply lft_intersect_incl_syntactic_l. }
    destruct (decide (κ2 = static)) as [->|Hκ2].
    { rewrite lft_dead_static.
      rewrite step_fupd_plain.
      iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first done.
      iPoseProof (lft_tok_static 1%Qp) as "Hκ'".
      iMod ("Hdead2" with "Hκ'") as "Hcontra".
      iMod "Hclose" as "_".
      iIntros "!> !>".
      iDestruct "Hcontra" as "> []". }
    (* iAssert (⌜κ2 ⊓ κ1 ⊑₀ κ2⌝)%I as "$"
      first by (iPureIntro; apply lft_intersect_incl_syntactic_l). *)
    set (κ' := κ2 ⊓ κ1(* ⊓ κ*)(*static*)(*κ2*)).
    set (κ := κ2(* ⊓ κ2*)(* ⊓*)(*κ1*)).
    (* iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose". set_solver.
    iMod (bor_create (↑lftN) κ2 with "LFT Hκ") as "[Hbor Hdead']"; first done.
    iMod "Hclose" as "_".
    iMod (bor_acc_atomic_strong with "LFT Hbor") as "[H|[#Hκ2† Hclose]]"; first done; last first.
    { iMod "Hclose".
      subst κ κ'.
    { iD
    iMod (bor_acc  *)
    iMod (cinv_alloc_strong ∅ _ ((lftN .@ "a"))) as (γ) "[_ [Hown Hinv']]".
    (* iMod (inv_alloc (lftN *)
    (* if q = 1, own whole invariant. *)
    iMod (inv_alloc (lftN .@ "b") _
          (1.[κ1](*cinv_own γ 1*) ∨
          1.[κ2] ∨
           ∃ q' q'', ⌜(q' + q'')%Qp = 1%Qp⌝ ∗ (*cinv_own γ q''*)(q'')%Qp.[κ1] ∗ (q')%Qp.[κ2](*(q'')%Qp.[κ1] ∗ cinv_own γ q'*)
         )%I with "[$Hκ]" (*"[$Hown]"*)) as "#Hinv".
    (* iMod ("Hinv'" (*inv_alloc (lftN .@ "b") _*) $!
          (1.[κ1](*cinv_own γ 1*) ∨
           ∃ q' q'', ⌜(q' + q'')%Qp = 1%Qp⌝ ∗ (q'')%Qp.[κ1] ∗ cinv_own γ q'(*cinv_own γ q'' ∗ (q')%Qp.[κ1]*)
         )%I with "[$Hκ]" )as "#Hinv'". *)
    (* iMod (inv_alloc lftN (*.@ κ*) _
                    ((*[†κ1] ∨ *)1.[κ1] ∗ cinv_own γ 1 ∨
                     (*1.[κ2] ∨ *)∃ q' q'', ⌜(q' + q'')%Qp = 1%Qp(* ∧
                     (*(q' ≤ (1/2)%Qp)%Qc*)True*)⌝ ∗ (q'')%Qp.[κ1] ∗ cinv_own γ q'(*(q' / 2)%Qp.[κ2]*))%I with "[Hκ Hown]" ) as "#Hinv". *)
    (* { iLeft.
      by iFrame. } *)
    (* iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose". set_solver. *)
    rewrite /elctx_elt_interp'.
    iApply step_fupd_intro. done.
    iIntros "!> !>".
    simpl.
    iSplitL.
    - subst κ κ'.
      iExists κ1.
      iSplitL.
      { rewrite lft_intersect_comm.
        by iIntros (q) "$ !> $".
      }
      iSplitL.
      { admit. }
      iIntros (q) "Hκ".
      iDestruct (lft_tok_valid with "Hκ") as "%".
      rename H3 into Hq.
      setoid_rewrite leibniz_equiv_iff in Hq.
      destruct Hq as [->|Hq]; first done.
      (* { iClear "Hκ".
        rewrite lft_dead_static.
        rewrite step_fupd_plain.
        iAssert (□ (|={↑lftN}=> ▷ ◇ False))%I as "#Hdie".
        { iAlways.
          iApply "Hdead2".
          iApply lft_tok_static. } *)
      setoid_rewrite frac_valid' in Hq.
      case_bool_decide; rename H3 into Hκ2κ1; subst.
      { iFrame "Hκ". 
        iApply step_fupd_intro; first solve_ndisj.
        iSplitL; first by iApply lft_tok_static.
        by iIntros "!> !> _". }
      (* { by pose proof (lft_intersect_static_L _ _ Hκ2κ1); subst. } *)
      simpl.
      case_bool_decide; first done; clear H3.
      simpl.
      (* iApply (fupd_elim _ (↑lftN)). done.
      iApply fupd_mask_mono. *)
      destruct (Qcanon.Qcle_lt_or_eq q 1%Qp) as [Hq'|Hq']; first done.
      { apply Qp_lt_sum in Hq'.
        destruct Hq' as [q' Hq'].
        rewrite {3 4 5}Hq'.
        (* rewrite -{1}lft_tok_sep. *)
        iInv (lftN.@"b") as "> [[Hκ'1 Hκ'2]|[H|H]]" "Hclose".
        { iIntros "{$Hκ'1}".
          iMod ("Hclose" with "[Hκ Hκ'2]") as "_".
          { do 2 iRight.
            iExists q, q'.
            by iFrame. }
          iApply fupd_intro_mask; first solve_ndisj.
          iIntros "Hκ1".
          rewrite -{1}Hq'.
          iInv (lftN.@"b") as "> [Hcontra|[[Hκ'1 Hκ'2]|H]]" "Hclose".
          { iCombine "Hcontra Hκ1" as "Hcontra".
            iDestruct (lft_tok_valid with "Hcontra") as "[%|%]"; first done.
            rename H3 into Hcontra.
            setoid_rewrite frac_valid' in Hcontra.
              by apply Qp_not_plus_q_ge_1 in Hcontra. }
          { iFrame "Hκ'1".
            iApply ("Hclose" with "[Hκ1 Hκ'2]").
            { do 2 iRight.
              iExists q', q.
              rewrite Qp_plus_comm.
              by iFrame. } }
          { iDestruct "H" as (q0' q0'') "(% & Hq0'' & Hq0')".
            assert (Qcanon.Qclt (q' / 2)%Qp (1/2)%Qp)%Qc.
            { admit. }
            apply Qp_lt_sum in H4.
            destruct H4 as [q'0 Hq'0].
            destruct H3 as [H3 H3''].
            assert ((q' + q'')%Qp = 1%Qp) as H3' by done.
            rewrite -Qp_half_half {2}Hq'0 in H3.
            assert ((q' / 2 + q'')%Qp = (1/2 + q'0)%Qp).

            destruct (Qp_lower_bound ) as (qq & q0 & q'0 & Hq0 & ->).
            destruct (Qcanon.Qcle_lt_or_eq q 1%Qp) as [Hq'|Hq']; first done; clear Hq.

            iDestruct (lft_tok_valid with "Hcontra") as "[%|%]"; first done.
            rename H3 into Hcontra.
            setoid_rewrite frac_valid' in Hcontra.

1          subst.
            iDestruct "H" as "[Hκ2|H]".

            iInv (lftN.@"b") as "> [[Hκ'1 Hκ'2]|[H|H]]" "Hclose".

              


            iDestruct (lft_v
            iDestruct ("H2v" with "Hκ'") as "[[#% [%|#>%]]|%]"; try done; last rename H3 into Hκ''.
      setoid_rewrite frac_valid' in Hκ''.
        by apply Qp_not_plus_q_ge_1 in Hκ''.
            iCombine "Hκ1 Hκ'3" as "Hκ1".

            iMod ("Hκ1" 


        (* rewrite {3 5 6}Hq'.
        (* rewrite -{1}lft_tok_sep. *)
        iInv (lftN.@"b") as "> [[Hown1 Hown2]|H]" "Hclose".
        { iInv (lftN.@"a") with "Hown2" as "[> [[Hκ1 Hκ1']|H'] Hown2]" "Hclose'".
          { clear H4.
            (* iIntros "{$Hκ1 $Hκ}". *)
            iIntros "{$Hκ1}".
            iMod ("Hclose'" with "[Hκ1' Hown1]") as "_".
            { iRight.
              iExists q, q'.
              by iFrame. }
            rewrite -(fupd_trans ∅ (↑lftN ∖ ↑lftN.@"b") (↑lftN)).
            iApply fupd_intro_mask; first solve_ndisj.
            iMod ("Hclose" with "[Hκ Hown2]") as "_".
            { iRight.
              iExists q, q'.
              by iFrame. }
            iInv (lftN.@"b") as "> [[Hown1 Hown2]|H]" "Hclose".
            { iInv (lftN.@"a") with "Hown2" as "[> [[Hκ1 Hκ1']|H'] Hown2]" "Hclose'".
              { clear H4.
            iMod ("Hclose'" with "[Hκ1' Hown1]") as "_".
            { iRight.
              iExists q, q'.
              by iFrame. }
            rewrite -(fupd_trans ∅ (↑lftN ∖ ↑lftN.@"b") (↑lftN)). *)


            iIntros "!> Hκ1".
            iInv (lftN.@"a") with "Hown2" as "[> [[Hκ1 Hκ1']|H'] Hown2]" "Hclose'".

            iMod "Hinv".
            


        rewrite {3 4 5}Hq'.
        iInv lftN as "> [[[Hκ1 Hκ1'] [Hown1 Hown2]]|H]" "Hclose".
        { (* iDestruct "Hκ2" as "[$ Hκ2]". *)
          iIntros "{$Hκ1 $Hκ}".
          (* iDestruct "Hown" as "[Hown1 Hown2]". *)
          iMod ("Hclose" with "[Hκ1' Hown1]") as "_".
          { iRight.
            iExists q, q'.
            by iFrame. }
          rewrite -lft_tok_sep.
          iApply fupd_intro_mask; first solve_ndisj.
          iIntros "[Hκ2 Hκ1]".
          iFrame "Hκ2".
          by iFrame. }
        { admit. }
      }
      { apply Qp_eq in Hq'; subst q.
        rewrite -{1}lft_tok_sep.
        (* iApply fupd_mask_same; first set_solver.
        iIntros "!>". *)
        rewrite -lft_tok_sep.
        rewrite (comm bi_sep ((1).[κ2])%I).
        rewrite -bi.wand_curry.
        simpl.
        (* iAssert ((1).[κ2] ={↑lftN}=∗ (1).[κ2])%I as "$"; first by iIntros. *)
        rewrite (comm bi_sep ((1).[κ1])%I ((1).[κ2])%I).
        rewrite -{1}assoc.
        iInv lftN as "> [[Hκ2 Hown]|H]" "Hclose"; last first.
        { iDestruct "H" as (q' q'') "([% _] & Hκ' & Hown)".
          subst.
          iDestruct (q' q'') 
        { iDestruct "Hκ2" as "[$ Hκ2]".
          iFrame "Hκ".
          iDestruct "Hown" as "[Hown1 Hown2]".
          iMod ("Hclose" with "[Hκ2 Hown1]") as "_".
          { iRight.
            iExists q, q'.
            by iFrame. }
          rewrite -lft_tok_sep.
          iApply fupd_intro_mask; first solve_ndisj.
          iIntros "[Hκ2 Hκ1]".
          iFrame "Hκ2".
          by iFrame. }

        rewrite bi.wand_curry.
        rewrite bi.wand_curry.
        rewrite -bi_sep.
        rewrite fupd_plain_keep_l.
        rewrite -fupd_plain_keep_r.
        iAssert (((1).[κ1] -∗ True))
        rewrite -plainly_True_alt.
        setoid_rewrite (vs_reflexive (↑lftN) ((1).[κ2])%I).
        iFrame "Hκ Hκ2".
        iAssert (((1).[κ1] -∗ (1).[κ2] ={↑lftN}=∗ (1).[κ2]) -∗ (1).[κ1] ∗ (1).[κ2] ={↑lftN}=∗ (1).[κ2])%I as "?".
        { iIntros "Ha Hb".
          iSplit "[Ha Hb]".
          iApply ("Ha".
          iApply (bi.wand_elim_r' with "Hb").
          iApply (bi.wand_elim_r' (|={∅,↑lftN}=> (1.[κ2]))%I).
        { iExact (). }
        |={(1).[κ2] ={↑lftN}=∗ (1).[κ2]
        rewrite bi.wand_elim_r'.
        iApply (bi.wand_trans (|={∅,↑lftN}=> (1.[κ2]))%I).
        iApply (bi.wand_intro_l ((1).[κ2])%I).
        rewrite -wand_fupd_alt.
        iApply bi.
        rewrite bi.wand_elim.
        rewrite -wand_fupd_alt.
        iApply fupd_frame_l.
        
        rewrite -fupd_trans_frame.
        iApply fupd_wand_alt.
        
        iAssert (|={∅,↑lftN}=> (1).[κ2] ={↑lftN}=∗ (1).[κ2])%I
          with "[Hown Hclose]" as "$".
        { by iIntros "[$ ?]". }
        done.
        iApply fupd_plain_mask.
        rewrite fupd_plain_mask.

        iIntros "!>".
        iMod "Hclose" 
        iSplit; first done.
          iFrame.
          iSplit; first by rewrite Qp_plus_comm.

        (* apply Qp_eq in Hq'. subst q'. *)
        sub
        rewrite Hq'.
        simplify_eq/=.
        iDestruct (lft_tok_valid with "Hκ2") as "%".
        rename H3 into Hq'.
        setoid_rewrite leibniz_equiv_iff in Hq'.
        destruct (decide (κ1 = static)).

        iDestruct (lft_tok_valid with "Hκ2") as "%".

        rename H3 into Hq.
        setoid_rewrite leibniz_equiv_iff in Hq.

        destruct (Qp_lower_bound 1%Qp q) as (qq & q0 & q'0 & Hq0 & ->).
        rewrite {5}Hq0.

      rewrite -lft_tok_sep.
      
      
        done.
        rewrite lft_intersect_comm in Hκ2κ1.
        done.
        pose proof (lft_intersect_static_L _ _ Hκ2κ1); subst.
        done.
        clear Hκ2κ1.
        done.
        iIntros "!>".
        by iIntros.
        iIntros "!>".
        iFrame "Hκ".
        i
      clear H3.
      rewrite -lft_tok_sep.
      setoid_rewrite frac_valid' in Hq.
      iInv lftN as "> [Hκ2|H]" "Hclose".
      + iDestruct (lft_tok_valid with "Hκ2") as "%".
        rename H3 into Hq'.
        setoid_rewrite leibniz_equiv_iff in Hq'.
        destruct (decide (κ1 = static)).

        iDestruct (lft_tok_valid with "Hκ2") as "%".

        rename H3 into Hq.
        setoid_rewrite leibniz_equiv_iff in Hq.

        destruct (Qp_lower_bound 1%Qp q) as (qq & q0 & q'0 & Hq0 & ->).
        rewrite {5}Hq0.



      iFrame.
      iIntros "!>".
      rewrite "Hκ".
      simpl.
      iMod "Hdie".
        rewrite left_id.
        iInv lftN as "> H" "Hclose".
        iDestruct "H" as "[Hκ2|H]".
        - iDestruct (lft_tok_valid with "Hκ2") as "%".
          rename H3 into Hq.
          setoid_rewrite leibniz_equiv_iff in Hq.

          destruct (Qp_lower_bound 1%Qp q) as (qq & q0 & q'0 & Hq0 & ->).
          rewrite {5}Hq0.

          

        iMod ("Hdead2" with "Hκ"). iFrame "Hκ".
        iSplitL; last by iIntros "!> !> _".
        iIntros "!>". }



      iDestruct 
      iPoseProof (lft_incl_strong_valid with "Hκ") as "Hvalid".

    iAssert (□ ((∀ q : Qp, ⌜(q %Qp ≤ 1%Qp)%Qc⌝ -∗ (q).[κ] ={↑lftN}=∗ (*∃ q' : Qp, *)((q / 2)(* * (q/2)*))%Qp(*'*).[κ'] ∗ (((q(*'*) / 2)(* * (q / 2)*))%Qp.[κ'] ={↑lftN,∅}▷=∗ (q).[κ]))
     ∗ ([†κ'] ={↑lftN}=∗ [†κ])))%I as "#H1".
    { iAlways.
      iSplitL.
      - iIntros (q) "% Hκ'".
        iDestruct "Hκ'" as "[Hκ'1 Hκ'2]".
        rename a into Hq.
        iInv "Hinv" as "Hκ" "Hclose".
        destruct (Qcanon.Qcle_lt_or_eq q 1%Qp) as [Hq'|Hq']; first done; clear Hq.
        { admit. }
        apply Qp_eq in Hq'. subst q.
        iDestruct "Hκ" as "> [Hκ|Hκ]".
        { subst κ κ'.
          rewrite -{1}lft_tok_sep.
          iDestruct "Hκ" as "[Hκ1 $]".
          iFrame "Hκ'1".
          iDestruct "Hκ'2" as "[Hκ'1 Hκ'2]".
          iMod ("Hclose" with "[Hκ1 Hκ'2]") as "_".
          { iRight.
            iExists (1/2)%Qp, (1/2)%Qp.
            iSplit; first by rewrite (*Qp_three_quarter_quarter. *)Qp_half_half.
            by iFrame. }
          rewrite -lft_tok_sep.
          iIntros "!> [Hκ1 Hκ2]".
          iInv "Hinv" as "> [Hκ'|Hκ']" "Hclose".
          { iSpecialize ("Hdead" with "Hκ'").
          iDestruct "Hκ1" as "[Hκ1 Hκ'2]".
            iMod ("Hclose" with "[Hκ1 Hκ2]") as "_".
            { iRight. iExists (1/2)%Qp, (1/2)%Qp.
              iSplit; first by rewrite Qp_half_half.
              by iFrame. }
            iMod "Hdead".
            iIntros "!> !>".
            iMod "Hdead".
            iInv "Hinv" as "> [Hκ'|Hκ']" "Hclose".
            { iDestruct (lft_tok_dead with "Hκ' Hdead") as "[]". }
            { iDestruct "Hκ'" as (q' q'') "(% & Hκ' & _)".
              iDestruct (lft_tok_dead with "Hκ' Hdead") as "[]". } }
          { iDestruct "Hκ'" as (q' q'') "(% & Hκ'2 & Hκ'3)".
            assert (Qcanon.Qclt (q' / 2)%Qp (1/2)%Qp)%Qc.
            { admit. }
            apply Qp_lt_sum in H4.
            destruct H4 as [q'0 Hq'0].
            destruct H3 as [H3 H3''].
            assert ((q' + q'')%Qp = 1%Qp) as H3' by done.
            rewrite -Qp_half_half {2}Hq'0 in H3.
            assert ((q' / 2 + q'')%Qp = (1/2 + q'0)%Qp).
            { admit. }
            rewrite Hq'0 in H4.
            assert (q'' = (q'0 + q'0)%Qp).
            { admit. }
            subst q''.
            assert (q' + q'0 = 1 / 2 + q' / 2)%Qp.
            { admit. }
            iCombine "Hκ1 Hκ'3" as "Hκ1".
            rewrite -H5.
            destruct (decide (Qcanon.Qclt q' (1 / 2)%Qp)) as [Hq'|Hq'].
            { apply Qp_lt_sum in Hq'.
              destruct Hq' as [q'' Hq''].
              rewrite Hq'' in H5.
              assert (q'0 = q'' + q' / 2)%Qp.
              { admit. }
              rewrite {2}Hq''.
              iDestruct "Hκ2" as "[Hκ2 Hκ3]".
              iCombine "Hκ2 Hκ'2" as "Hκ2".
              iDestruct "Hκ1" as "[[Hκ1 Hκ1''] Hκ1']".
              iCombine "Hκ1'' Hκ1'" as "Hκ1''".
              rewrite H3'.
              rewrite -Hq'0.
              iMod ("Hclose" with "[Hκ3 Hκ'1 Hκ1]") as "_".
              { iRight.
                iExists (*((1/2 + (q' + q'0) + (q' + q'0)))%Qp*)(q' + q'' + q')%Qp, (q'')%Qp.
                rewrite -{5}H3'.
                iFrame "Hκ3".
                rewrite -Qp_plus_assoc.
                rewrite -Hq''.
                rewrite Qp_half_half.
                assert (1 / 2 / 2 + q' / 2 = (1 / 2 + q') /2 )%Qp.
                { admit. }
                rewrite -H7.
                rewrite H3'.
                iFrame.
                iSplit; first done.
                done.
                  
                  
                (* subst q'0. *)
                (*by iFrame.*) }
              iMod ("Hdead" with "Hκ2") as "Hκ2".
              iIntros "!> !>".
              iMod "Hκ2" as "#Hdead'".
            iInv "Hinv" as "> [Hκ'|Hκ']" "Hclose".
            { iDestruct (lft_tok_dead with "Hκ' Hdead'") as "[]". }
            { iDestruct "Hκ'" as (? ?) "(% & Hκ' & _)".
              iDestruct (lft_tok_dead with "Hκ' Hdead'") as "[]". } }
          (*{ 

              iMod "Hinv".
                rewrite Qp
                rewrite {2}Hq''.
                rewrite {2 3}H5.
                rewrite -(Qp_plus_assoc q').
                rewrite -Hq''.

                
                
              rewrite {1}H6.
              rewrite {2}(Qp_plus_comm q'' (q' / 2)%Qp).
              rewrite H6.
              rewrite -Qp_plus_assoc.
              rewrite (Qp_plus_assoc (q' / 2)%Qp _ _).
              rewrite Qp_div_2.
              rewrite -H3'.
              
              rewrite H5.

              subst 
            } *)
            { apply Qcanon.Qcnot_lt_le in Hq'.
              destruct (Qcanon.Qcle_lt_or_eq (1/2)%Qp q') as [Hq''|Hq'']; first done; clear Hq'.
              { apply Qp_lt_sum in Hq''.
                destruct Hq'' as [q'' Hq''].
                subst q'.
                exfalso.
                (* Hq'0 is a contradiction. *)
                admit.
              }
              { apply Qp_eq in Hq''. subst q'.
                iDestruct "Hκ1" as "[$ Hκ1]".
                iCombine ("Hκ'1 Hκ1") as "Hκ1".
                rewrite -Hq'0.
                iFrame "Hκ1".
                assert (q'0 = 1 / 2 / 2)%Qp.
                { admit. }
                subst q'0.
                rewrite Qp_div_2.
                iCombine "Hκ2 Hκ'2" as "Hκ".
                iMod ("Hclose" with "[$Hκ]") as "_".
                  by iMod (fupd_intro_mask' _ ∅) as "Hclose"; first solve_ndisj. } } } }
        { subst κ κ'.
          iDestruct "Hκ" as (q' q'') "(% & Hκ1 & Hκ2)".
          destruct H3 as [Hq _].
          destruct (decide ((1/2)%Qp ≤ q'')%Qc).
          { destruct (Qcanon.Qcle_lt_or_eq (1/2)%Qp q'') as [Hq''|Hq'']; first done.
            { admit. }
            { apply Qp_eq in Hq''. subst q''.
              rewrite -{1}lft_tok_sep.
              assert (q' = (1/2)%Qp).
              { admit. }
              subst q'.
              iFrame "Hκ'1 Hκ1".
              iCombine "Hκ2 Hκ'2" as "Hκ2".
              iMod ("Hclose" with "[Hκ2 Hκ'2]").
              { iRight.
                iExists _, _.
                iFrame "Hκ2".
                iFrame "Hκ'2".
              
          destruct (Qp_lower_bound q'' (1/2)%Qp) as (qq & q0 & q'0 & ? & ?).
          subst q''.
          rewrite H4.
          iMod ("Hclose" with "[Hκ1 Hκ2]").
          { iRight.
            iExists q''%Qp, q'%Qp.
            iFrame "Hκ1 Hκ2".


                iIntros "!>".
                done.
$                i
                done.

              destruct (decide (Qcanon.Qcnot_lt_le in Hq'.
            iCombine "Hκ1 Hκ'3" as "Hκ1".
            rewrite -H5.

            iFrame "Hκ1 Hκ'1".
            apply Qp
            
            rewrite -{10}Qp_half_half.
            iApply fupd_mask_same. set_solver.
            iModIntro.
            assert (q' / 2 + q'' / 2 = (q' + q'') / 2)%Qp.
            { admit. }
            rewrite H4 H3.
            iFrame "Hκ1 Hκ'1".
            iMod ("Hclose" with "[Hκ2 Hκ'2]") as "_".
            { iRight. iExists (1/2)%Qp, (1/2)%Qp.
              iSplit; first by rewrite Qp_half_half.
              rewrite Qp_div_2.
              by iFrame. }

            iMod 


            
            iFrame "Hκ2".
          subst κ.
          

            

          destruct (Qp_lower_bound q 1%Qp) as (qq & q0 & q'0 & -> & ->).
          

        iDestruct "Hκ" as 
        (* (7/8/2)*(7/8/2)+7/8 *)
        (* x^2 + x = 1
        x^2 + x - 1 = 0
        x  = (1 +/- sqrt(5)) / 2 *)

    (* iSplit.
    eapply (inj (Inj := lft_intersect_inj_2 κ2) _ _ _) in H3.

    eapply (inj (Inj := lft_intersect_inj_1) _ _ _) in H3.
    rewrite (inj (Inj := lft_intersect_inj_1) _ _ _) in H3.
    apply inj in H3.
    rewrite /elctx_elt_interp /=.
    rename κ into κ1. *)
    (* iMod (inv_alloc ((*lftN (*.@ κ*)*)∅) _ ((*[†κ1] ∨ *)1.[κ1] ∨ (1.[κ2] ∗ (1.[κ1] ={↑lftN}=∗ 1.[κ2])) ∨
                         ∃ q' q'', ⌜(q' + q'')%Qp = 1%Qp⌝%Qp ∗ q'.[κ1] ∗ q''.[κ2])%I
         with "[Hκ]") as "#Hinv".
    { iFrame "Hκ". }
    iInv "Hinv" as "?" "Hclose".
    rewrite /up_close /nclose /=.
    rewrite /coPset_suffixes
    rewrite /upclose.
    ↑*)

    (* iMod (lft_create with "LFT") as (α) "[Hα #Hαdead]"; first done. *)
    iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose". set_solver.
    iMod (bor_create (↑lftN) (*κ1*)κ2 with "LFT [Hκ]") as "[Hbor Hdead']"; first done.
    { iIntros "!>".
      iAssert ((1).[κ1] ∨ (1).[κ2] ∨ ∃ q' q'', ⌜(q' + q'')%Qp = 1%Qp⌝%Qp ∗ (*(q''.[κ1])*)q'.[κ1] ∗ q''.[κ2])%I with "[$Hκ]" as "H"; last by iExact "H". }
    iMod (inv_alloc lftN with "Hdead'") as "#Hinv".
    (* iMod (bor_create (↑lftN) κ2 with "LFT Hdead'") as "[Hbor' Hdead']"; first done. *)
    iMod (bor_share_lftN with "Hbor") as "#Hat"; first done.
    (* iMod (bor_share_lftN with "Hbor'") as "#Hat'"; first done. *)
    iMod "Hclose" as "_".
    (* iMod (inv_alloc ((*lftN (*.@ κ*)*)lftN) _ ([†κ2] ∨ (*[†κ1] ∨ *)1.[α] ∗ (1.[κ1] ∨ (1.[κ2] (*∗ (1.[κ1] ={↑lftN}=∗ 1.[κ2])*)) ∨
                         ∃ q' q'', ⌜(q' + q'')%Qp = 1%Qp⌝%Qp ∗ (*(q''.[κ1])*)q'.[κ1] ∗ q''.[κ2]))%I
         with "[Hκ Hα]") as "#Hinv".
    { iRight. iFrame "Hα". by iFrame "Hκ". } *)
    set (κ' := κ1(* ⊓ κ*)(*static*)(*κ2*)).
    set (κ := κ2(* ⊓ κ2*)(* ⊓*)(*κ1*)).
    (* iMod ("Hdead" with "Hκ") as "H†". *)
    (* iIntros "!> !>".
      iMod "H†" as "#H†".
*)
    iAssert (□ ((∀ q : Qp, ⌜(q %Qp ≤ 1%Qp)%Qc⌝ -∗ (q).[κ] ={↑lftN,∅}▷=∗ (*∃ q' : Qp, *)(q(*'*)).[κ'] ∗ ((q(*'*)).[κ'] ={↑lftN}=∗ (q).[κ]))
     ∗ ([†κ'] ={↑lftN}=∗ [†κ])))%I as "#H1".
      { iAlways.
        iSplitL.
        - iIntros (q) "% Hκ'".
          rename a into Hq.
          destruct (Qcanon.Qcle_lt_or_eq q 1%Qp) as [Hq'|Hq']; first done; clear Hq.
          { admit. }
          { apply Qp_eq in Hq'. subst q.
            iAssert (□ ((1).[κ] ∗ (∃ q, (q).[κ]) -∗ |={↑lftN,∅}▷=> False))%I with "[Hκ']" as "#Hplain".
            { iAlways.
              iIntros "[Hκ' Hκ]".
              iMod ("Hdead2" with "Hκ'") as "Hκ'".
              iIntros "!> !>".
              iMod "Hκ'".
              iDestruct "Hκ" as (q) "Hκ".
              iDestruct (lft_tok_dead with "Hκ Hκ'") as "[]". }
              (* rewrite step_fupd_plain. *)
            (* rewrite -step_fupd_plain_forall.
            rewrite fupd_plain_
              iMod ("Hdead2" with "Hκ'") as "Hκ'". *)
            iMod (at_bor_acc_lftN with "LFT Hat") as "[[Hκ Hclose]|[#Hκ Hclose]]"; first done.
            { iDestruct "Hκ" as "> [Hκ|[Hκ|Hκ]]".
              - iFrame "Hκ".
                iMod ("Hclose" with "[$Hκ']") as "_".
                iMod (fupd_intro_mask' _ ∅) as "Hclose". set_solver.
                iIntros "!> !>".
                iMod "Hclose" as "_".
                iIntros "!> Hκ'".
                iMod (at_bor_acc_lftN with "LFT Hat") as "[[Hκ Hclose]|[#Hκ Hclose]]"; first done.
                { iDestruct "Hκ" as "> [Hκ|[Hκ|Hκ]]".
                  - admit.
                  - iFrame "Hκ".
                    iMod ("Hclose" with "[$Hκ']") as "_".
                    done.
                  - iDestruct "Hκ" as (q' q'') "(% & Hq'κ' & Hq''κ)".
                    rename H3 into Hq.
                    admit. }
                (* iDestruct (lft_tok_dead with "Hκ' Hκ") as "[]". *)
                admit.
              - admit.
              - iDestruct "Hκ" as (q' q'') "(% & Hq'κ' & Hq''κ)".
                rename H3 into Hq.
                iDestruct ("Hplain" with "[$Hκ' Hq''κ]") as "Hplain'".
                { eauto. }
                iMod "Hclose" with "[Hq'κ".

                iDestruct "Hclose".
                iDestruct ("Hdead2" with "Hκ'") as "H†".
                iAssert ((q').[κ] → False)%I as "?".
                { iIntros.
                  iApply "H"
                  iFrame.
                iAssert (|={↑lftN,∅}=> ▷ ((q').[κ] -∗ (|={∅,↑lftN}=> False) ∗ (q').[κ]))%I with "[H†]" as "Hcontra".
                rewrite step_fupd_plain.
                rewrite step_fupd_plain.
                  iMod "H†".
                iIntros "!> !>".
                iIntros "Hq''κ".
                iApply fupd_plain_keep_l.
                  by iDestruct (lft_tok_dead with "Hq''κ H†") as "$". }
From iris.base_logic.lib Require Import viewshifts .
                rewrite {10}/fupd /=.
                iMod (fupd_plain_keep_l with "Hcontra").
              rewrite step_fupd_plain.
              rewrite step_fupd_mask_mono.
              rewrite -step_fupd_fupd.
              rewrite step_fupd_intro.

                iAssert ().
                admit. }
            { iDestruct (lft_tok_dead with "Hκ' Hκ") as "[]".
              (*
              iMod "Hclose" as "_".
              iMod ("Hat" with "Hκ").
              iInv lftN as "Hκ''" "Hclose".
              iSpecialize ("Hκ''" with "[$Hκ]").
              iApply fupd_mask_same; first set_solver.
              iModIntro.
              iModIntro.
              iAssert (|={↑lftN}=> ▷ (1).[κ] ∨ ▷ False)%I with "[Hκ'']" as "Hκ''".
              {
              iDestruct "Hκ''" as "> > [Hκ''|[Hκ''|Hκ'']]".
                - iDestruct (lft_tok_dead with "Hκ'' Hκ") as "[]".
                - by iFrame. (*iDestruct (lft_tok_dead with "Hκ'' Hκ'") as "[]".*)
                - iDestruct "Hκ''" as (q' q'') "(% & Hq'κ' & Hq''κ)".
                  iDestruct (lft_tok_dead with "Hq'κ' Hκ") as "[]". }
              iMod ("Hclose" with "[$Hκ']").
              iMod ("Hdead2" with "Hκ'") as "Hκ'".
              iModIntro.
              iModIntro.
              iMod "Hκ'".
              iMod (at_bor_acc_lftN with "LFT Hat") as "[[Hκ'' Hclose]|[#Hκ'' Hclose]]"; first done.
              { iDestruct "Hκ''" as "> [Hκ''|[Hκ''|Hκ'']]".
                - iDestruct (lft_tok_dead with "Hκ'' Hκ") as "[]".
                - iDestruct (lft_tok_dead with "Hκ'' Hκ'") as "[]".
                - iDestruct "Hκ''" as (q' q'') "(% & Hq'κ' & Hq''κ)".
                  iDestruct (lft_tok_dead with "Hq'κ' Hκ") as "[]". }
              { 
              
              iMod (at_bor_acc_lftN with "LFT Hat'") as "[[Hκ'' Hclose]|[#Hκ'' Hclose]]"; first done.
              { iApply fupd_mask_same; first set_solver.
                iIntros "!> !>".
                iSpecialize ("Hκ''" with "Hκ").
                iMod (fupd_intro_mask' _ (↑lftN ∖ ↑lftN)) as "_". set_solver.
                iMod ("Hclose" with "[$Hκ']") as "_"; first by iIntros "!> _".
                iMod "Hκ''".
                iDestruct "Hκ" as "> [Hκ|[Hκ|Hκ]]".
                iD
                iFrame.
                

              iMod ("Hat'" _ ∅).
              iMod (fupd_intro_mask' _ ∅) as "Hclose". set_solver.
              iIntros "!> !>".
              iMod "Hclose" as "_".
              iMod
                iDestruct "Hκ" as "> [Hκ|[Hκ|Hκ]]".

                i

            iInv lftN as "Hκ" "Hclose".
            iDestruct "Hκ" as "> [Hκ|[Hα [Hκ|[Hκ|Hκ]]]]".
            - iDestruct (lft_tok_dead with "Hκ' Hκ") as "[]".
            - iFrame "Hκ".
              iMod ("Hclose" with "[Hα Hκ']") as "_".
              { iRight. by iFrame. }
              iMod (fupd_intro_mask' _ ∅) as "Hclose". set_solver.
              iIntros "!> !>".
              iMod "Hclose" as "_".
              admit.
            - iDestruct ("Hdead2" with "Hκ") as "H†".
              iMod ("Hclose" with "[Hκ']").
              iAssert (|={↑lftN,∅}▷=> False)%I with "[Hκ' H†]" as "Hcontra".
              { iMod "H†".
                iIntros "!> !>".
                iMod "H†".
                  by iDestruct (lft_tok_dead with "Hκ' H†") as "$". }
              rewrite step_fupd_plain.
              iApply fupd_mask_same; first set_solver.
              iIntros "!> !>".

              iMod ("Hdead2" with "Hκ'") as "H†".
            iIntros "!> !>".
            iMod "H†".
            iInv lftN as "Hκ" "Hclose".
            iDestruct "Hκ" as "> [Hκ|[Hκ|Hκ]]".
            - subst κ κ'.
              iFrame "Hκ".
              admit.
            - subst κ κ'.
              iDestruct (lft_tok_dead with "Hκ H†") as "[]".
            - subst κ κ'.
              iDestruct "Hκ" as (? ?) "(% & Hκ & Hκ')".
              iDestruct (lft_tok_dead with "Hκ' H†") as "[]".*) }
            }
              iMod (lft_tok_dead
              iDestruct ("Hdead2" with "Hκ'") as "H†".

            iMod (lft
            (* iAssert (|={↑lftN ∖ ↑lftN,∅,↑lftN}▷=> (1).[κ'])%I with "[Hclose Hκ Hκ']" as "> _". *)
            { iDestruct "Hκ" as "> [Hκ|[Hκ|[Hκ|Hκ]]]".
              - iDestruct (lft_tok_dead with "Hκ' Hκ") as "[]".
              - subst κ κ'.
                iApply fupd_mask_same; first set_solver.
                iIntros "!> !>".
                iMod (fupd_intro_mask' _ (↑lftN ∖ ↑lftN)) as "_". set_solver.
                iMod ("Hclose" with "[$Hκ']") as "_".
                iModIntro.
                iSplitL "Hκ"; first by iFrame.
                iIntros "Hκ".
                admit.
                (* iDestruct "Hκ'" as "[Hκ1 Hκ2]".
                iFrame "Hκ".
                iMod ("Hclose" with "[Hκ1]") as "_".
                { iRight. iLeft.
                  iRight.
                  iExists (1/2)%Qp, (1/2)%Qp.
                  iSplit; first by rewrite Qp_half_half.
                  iFrame.
                  iSplitR.
                  iSplit; first by (iIntros "!>"; iPureIntro; simpl).
                  iLeft.
                  iFrame "Hκ'".
                by iFrame. *)
              - subst κ κ'.
                iDestruct ("Hdead2" with "Hκ'") as "H†".
                iMod ("Hclose" with "[$Hκ]") as "_".

                iMod "H†".
                iIntros "!> !>".
                iMod "H†".
                iInv lftN as ">[Hκ|[Hκ|Hκ]]" "Hclose".
                + (*iMod "Hclose" iFrame "Hκ".*)
                  admit.
                + iDestruct (lft_tok_dead with "Hκ H†") as "[]".
                + iDestruct "Hκ" as (q' q'') "Hκ".
                  iDestruct (lft_tok_dead with "Hκ H†") as "[]".

                  iDestruct (lft_tok_dead with "H

                iInv "lftN" as ""Hinv".
              - subst κ κ'.
                by iApply ("Hclose" with "[$Hκ]").
            }
            iIntros "!>".
            iFrame "Hκ'".
            iInv lftN as ">Hκ" "Hclose".

                iFr
              iFrame "Hκ".
              iMod ("Hclose" with "[$Hκ']") as "_".
              iIntros "!>".
              iIntros "!> Hκ'".
              rewrite -lft_tok_sep.
              iFrame "Hκ".
              iFrame "Hκ'".
              iAssert ().
              iMod ("Hclose" with "[$Hκ']") as "_".
              
              iIntros "!> Hκ'".
              iInv lftN as ">Hκ" "Hclose".
              iDestruct "Hκ" as "[Hκ|[Hκ|Hκ]]".
              - iDestruct ("Hdead" with "Hκ'") as "H†".
                iMod ("Hclose" with "[$Hκ]") as "_".
                iMod "H†".



              

            iDestruct
            iFrame.
          
          iDestruct "Hκ" as "[Hκ|[Hκ|Hκ]]".
          + 

            destruct (decide (q ≤ 1%Qp)%Qc) as [Hq|Hq]; last first.
            { apply Qcanon.Qcnot_le_lt in Hq.
              apply Qp_lt_sum in Hq.
              destruct Hq as [q' Hq].
              rewrite Hq.
              subst κ κ'.
            rewrite -lft_tok_sep.
            iDestruct "Hκ'" as "[$ $]".
            iMod ("Hclose" with "[$Hκ]") as "_".
            by iIntros "!> $".

              subst κ κ'.
              rewrite -lft_tok_sep.
              iDestruct "Hκ'" as "[$ $]".
              iMod ("Hclose" with "[$Hκ]") as "_".
              by iIntros "!> $". }
            { subst κ κ'.
              rewrite -lft_tok_sep.
              iDestruct "Hκ'" as "[$ $]".
              iMod ("Hclose" with "[$Hκ]") as "_".
              by iIntros "!> $".
              iMod "Hclose" with "Hκ"
              iDestruct 
              destruct (Qcanon.Qcle_lt_or_eq q 1) as [Hq|Hq]; first done.

              i
              iFrame 
              

              
            { 
            iDestruct (lft_tok_dead with "Hκ]").

          iDestruct "Hκ" as (q'') "Hκ".
subst κ κ'.
          
          iMod (inv_open with "Hinv").

          (* rewrite -lft_tok_sep. *)
          iFrame "$".
          (* iDestruct "Hκ" as "[? Hκ]". *)
          iDestruct (lft_tok_dead with "Hκ H†") as "[]".
        - subst κ.
          rewrite -lft_dead_or.
          iFrame "H†".
          by iIntros.
      }
      iSplitR; first by (iPureIntro; apply lft_intersect_incl_syntactic_l).
      assert (κ ⊑₀ κ') by admit.
      subst κ κ'.
      iPureIntro.
      eapply lft_incl_syntactic_trans.

      eapply lft_incl_syntactic_trans; last apply lft_incl_syntactic_refl.
      subst κ'.
      assert (lft_
      
      
      assert (κ2 ⊓ κ ⊑₀ (κ2 ⊓ κ)).
      eapply lft_incl_syntactic_trans.
      
      last by apply H3.
      eapply (lft_incl_syntactic_trans ().

      eapply (lft_incl_syntactic_trans _ κ).
    iApply (step_fupd_mask_mono (↑lftN) (↑lftN) _ (↑lftN)); [solve_ndisj..|].
    iApply 
    iSplit.
    rewrite lft_intersect_incl_syntactic_l.
    rewrite lft_intersect_incl_l.

    rewrite 
      set (κ' := κ2 ⊓ κ).
      iMod ("Hdead" with "Hκ") as "H†".
      iModIntro.
      (* iApply (step_fupd_mask_mono ⊤ ⊤ _ ⊤); [done..|].  *)
      iIntros "!>".
      iMod "H†" as "#H†".
      iAssert (□ ((∀ q : Qp, (q).[κ] ={↑lftN}=∗ (*∃ q' : Qp, *)(q(*'*)).[κ'] ∗ ((q(*'*)).[κ'] ={↑lftN}=∗ (q).[κ]))
     ∗ ([†κ'] ={↑lftN}=∗ [†κ])))%I as "H1".
      { iAlways.
        iSplitL.
        - iIntros (q) "Hκ".
          iDestruct (lft_tok_dead with "Hκ H†") as "[]".
        -  by iIntros.
      }


        iFrame.
        iMod "H"
        iMod "Hκ"


      iMod "H
      iMod "h
      iDestruct ("Hdead" with "Hκ") as "H†".
      iMod "H†".
      iMod "H†" as "Hclose".

    rewrite step_fupd_plain.
      iMod (fupd_intro_mask' _ (⊤ ∖ ↑lftN)) as "Hclose'". solve_ndisj.
    iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose'". solve_ndisj.

      iMod "H†".
    iMod (fupd_intro_mask' _ (⊤ ∖ ↑lftN)) as "Hclose'". solve_ndisj.
    i
      iMod "H†".
      iMod (
    iMod "Hclose'" as "_".
    iMod (fupd_intro_mask' _ (E ∖ ↑ghostcellN)) as "Hclose'". solve_ndisj.

    iAssert (|={↑lftN,∅}▷=> False)%I with "[Hq H†1]" as "Hcontra".
    { iMod "H†1".
      iIntros "!> !>".
      iMod "H†1".
      by iDestruct (lft_tok_dead with "Hq H†1") as "$". }
    rewrite step_fupd_plain.
    iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose'". solve_ndisj.
      iMod ("Hdead" with "Hκ") as "H†".
      iMod "Hclose" as "_".

      iAssert (|={⊤,∅}=> ▷ □ ((∀ q : Qp, (q).[κ] ={↑lftN}=∗ (*∃ q' : Qp, *)(q(*'*)).[κ'] ∗ ((q(*'*)).[κ'] ={↑lftN}=∗ (q).[κ]))
     ∗ ([†κ'] ={↑lftN}=∗ [†κ])))%I with "[Hκ]" as "> ?".
      {
        (* iMod (inv_alloc (lftN (*.@ κ*)) _ ([†κ] ∨ 1.[κ] ∨ 1.[κ'] ∨
                                ∃ q' q'', ⌜(q' + q'')%Qp = 1%Qp⌝%Qp ∗ q'.[κ] ∗ q''.[κ'])%I
                with "[$Hκ]") as "#Hnv". *)
        iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first solve_ndisj.
        iMod ("Hdead" with "Hκ") as "H†".
        (* iApply (step_fupd_mask_mono ⊤ ⊤ _ ⊤); [done..|].  *)
        iModIntro.
        iModIntro.
        iModIntro.
        iMod (inv_alloc (lftN (*.@ κ*)) _ ([†κ] ∨ 1.[κ] ∨ 1.[κ'] ∨
                                ∃ q' q'', ⌜(q' + q'')%Qp = 1%Qp⌝%Qp ∗ q'.[κ] ∗ q''.[κ'])%I
                with "[$Hκ]") as "#Hnv".
        iInv "H†"
        iMod "H†" as "#H†".
        iMod "Hclose" as "_".
        iModIntro.
        iAlways.
        iSplitL.
        - iIntros (q) "Hκ".
          iDestruct (lft_tok_dead with "Hκ H†") as "[]".
        - by iIntros. }
      
          iModIntro.
      rewrite /elctx_elt_interp.
      iSplit
      simpl.
          iFrame "Hdead".
          iFrame.
          iMod "H†".
          iIntros "$".
        iIntros "!>".
        done.

        first solve_ndisj.
        iMod "Hclose".
        iIntros "!> !>".
        iAssert (|={↑lftN,∅}▷=> False)%I with "[Hκ' H†]" as "Hcontra".
    { iMod "H†".
      iIntros "!> !>".
      iMod "H†".
      by iDestruct (lft_tok_dead with "Hκ' H†") as "$". }

        iMod ("Hdead" with "Hκ").
  destruct (decide (κ = κ')).
  { rewrite e. 
    clear e.
    iIntros "!> !> !> !#".
    iSplitL.
    - iIntros (q) "$".
      (* iMod (fupd_intro_mask' _ ∅) as "Hclose"; first solve_ndisj.
      iMod "Hclose" as "_".*) iIntros "!> $ //".
    - by iIntros "$". }
  iIntros "!> !#". iSplitL.
  - iIntros (q) "Hκ'". iInv (lftN(*.@κ*)) as ">Hκ" "Hclose".
    iDestruct "Hκ" as "[Hκ|[Hκ|[Hκ|Hκ]]]".
    + iDestruct (lft_tok_dead with "Hκ' Hκ") as "[]".
    + 
     iApply fupd_mask_same; first set_solver.
      iMod "H"
      
      iDestruct ("Hdead" with "Hκ") as "H†".
      iAssert (|={↑lftN,∅}▷=> False)%I with "[Hκ' H†]" as "Hcontra".
    { iMod "H†".
      iIntros "!> !>".
      iMod "H†".
      by iDestruct (lft_tok_dead with "Hκ' H†") as "$". }
      rewrite step_fupd_plain.
    iApply fupd_mask_same; first set_solver.
    iIntros "!> !>".
    iMod (fupd_intro_mask' _ ∅) as "Hclose'". iFrame.
    iMod "Hclose" 
    iMod "Hcontra".
    iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose'". iFrame.

    iMod (fupd_intro_mask' _ (↑lftN.@κ)) as "Hclose'". solve_ndisj.

    iMod ("Hclose" with "[Hcontra]").
    { iModIntro.

      iModIntro. iSpecialize ("Hdead" with "Hκ").
      iDestruct (q).κ.
    iDestruct "Hκ" as (q'') "[Hκ1 Hκ2]".
    iMod ("Hclose" with "[Hκ2]") as "_". { iExists _. done. }
    iModIntro. iExists _. iFrame. iIntros "_". done.
  - iIntros "H†". iInv lftN as ">Hκ" "_". iDestruct "Hκ" as (q'') "Hκ".
    iDestruct (lft_tok_dead with "Hκ H†") as "[]". }
O        
    iModIntro. iSplit.
    - rewrite /elctx_elt_interp /=.
      rewrite !lft_intersect_right_id.
      iPureIntro.
      apply lft_intersect_incl_syntactic_l.
    - rewrite /elctx_elt_interp /=.
      rewrite lft_intersect_right_id.
      rewrite lft_intersect_right_id.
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

      iAssert (□ ((∀ q : Qp, (q).[κ] ={↑lftN}=∗ ∃ q' : Qp, (q').[κ'] ∗ ((q').[κ'] ={↑lftN}=∗ (q).[κ])) as "?".

      iPureIntro.
      apply (lft_incl_syntactic_glb); first apply (lft_incl_syntactic_glb).
      + apply lft_incl_syntactic_refl.
      + apply lft_incl_syntactic_static.
      + rewrite !/lft_incl_syntactic.
        simpl.
        eapply (lft_incl_syntactic_trans). rewrite  eauto.
        last apply lft_incl_syntactic_refl. apply lft_incl_syntactic_static.
    - 
    iAssert (□ ((∀ q : Qp, (q).[κ] ={↑lftN}=∗ ∃ q' : Qp, (q').[κ'] ∗ ((q').[κ'] ={↑lftN}=∗ (q).[κ]))
     ∗ ([†κ'] ={↑lftN}=∗ [†κ])) -∗ κ ⊑ κ')%I as "?".
    iMod (lft_eternalize with "Hκ") as "#Hincl".
    rewrite /elctx_elt_interp.
    simpl.
    (*rewrite lft_incl_syntactic_static.*)
    iModIntro. iSplit.
    - iPureIntro.
      eapply lft_incl_syntactic_trans.
      rewrite /lft_incl_syntactic; eauto.
      
      eauto.

      apply lft_intersect_incl_syntactic_l.
      (*eapply lft_incl_syntactic_trans; eapply lft_intersect_incl_l.*)
    - rewrite /lft_incl_syntactic /=.
      rewrite {1}lft_intersect_assoc.
      rewrite lft_incl_syntactic_static.
      rewrite idemp.
      rewrite -(lft_intersect_right_id κ2).
      
      f_equal.
      
      rewrite lft_incl_syntactic_assoc.
    iModIntro.
    
    iRewrite -"Hincl".
    iAssert ().
    iRewrite "Hincl".
    setoid_rewrite -> (lft_incl_syntactic_semantic _ κ2).
    iModIntro. iSplit.
    
    - iPureIntro.
      eapply lft_incl_syntactic_trans; apply lft_intersect_incl_syntactic_l.
      (*eapply lft_incl_syntactic_trans; eapply lft_intersect_incl_l.*)
    - rewrite /elctx_elt_interp /=.
      rewrite lft_intersect_right_id.
      apply 
      rewrite /lft
      /lft_incl_syntactic.
      iPureIntro.
      apply (lft_incl_syntactic_glb); first apply (lft_incl_syntactic_glb).
      + apply lft_incl_syntactic_refl.
      + apply lft_incl_syntactic_static.
      + rewrite !/lft_incl_syntactic.
        simpl.
        eapply (lft_incl_syntactic_trans). rewrite  eauto.
        last apply lft_incl_syntactic_refl. apply lft_incl_syntactic_static.
  Qed. *)


  (* Lemma type_equivalize_lft E L C T κ1 κ2 e :
    typed_body ((κ1 ⊑ₑ κ2) :: (κ2 ⊑ₑ κ1) :: E) L C T e →
    typed_body E ((κ1 ⊑ₗ [κ2]) :: L) C T e.
  Proof.
    iIntros (He tid) "#LFT #HE Htl [Hκ HL] HC HT".
    iMod (lctx_equalize_lft with "LFT Hκ") as "[Hκ1 Hκ2]".
    iApply (He with "LFT [Hκ1 Hκ2 HE] Htl HL HC HT").
    rewrite /elctx_interp /=. by iFrame.
  Qed.

  Hint Resolve ghostset'_mono' : lrust_typing.*)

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
  
(* From iris.algebra Require Import auth csum frac agree.
From iris.proofmode Require Import tactics.
From lrust.lang.lib Require Import memcpy.
From lrust.lifetime Require Import na_borrow.
From iris.bi Require Import fractional.
From lrust.typing Require Export type.
From lrust.typing Require Import typing.
Set Default Proof Using "Type".

Definition ghostset_stR :=
  optionUR (prodR
             (agreeR (prodO lftC (optionO (leibnizO loc))))
             fracR).
Class ghostsetG Σ :=
  GhostSetG :> inG Σ (authR ghostset_stR).
Definition ghostsetΣ : gFunctors := #[GFunctor (authR ghostset_stR)].
Instance subG_ghostsetΣ {Σ} : subG ghostsetΣ Σ → ghostsetG Σ.
Proof. solve_inG. Qed.

Definition ghostset_st := option ((lft * Datatypes.option loc) * frac).
Definition ghostset_st_to_R (st : ghostset_st) : ghostset_stR :=
  match st with
  | None => None
  | Some (x, q) => Some (to_agree x, q)
  end.
Coercion ghostset_st_to_R : ghostset_st >-> ucmra_car.

Definition reading_stR (q : frac) (ν : lft) : ghostset_stR :=
  ghostset_st_to_R $ Some (ν, None, q).
Definition writing_stR (q : frac) (ν : lft) (l :loc) : ghostset_stR :=
  ghostset_st_to_R $ Some (ν, Some l, q).

Definition ghostcellN := lrustN .@ "ghostcell".
Definition ghostcell_invN := ghostcellN .@ "inv".

Section ghostcell_inv.
  Context `{typeG Σ, ghostsetG Σ}.

  Definition ghostcell_inv tid (l : loc) (γ : gname) (α : lft) ty : iProp Σ :=
    (∃ st, own γ (● (ghostset_st_to_R st)) ∗
      match st return _ with
      | None =>
        (* Not borrowed. *)
        &{α}(l ↦∗: ty.(ty_own) tid)
      | Some (ν, rw, q) =>
        (1.[ν] ={↑lftN,∅}▷=∗ &{α}(l ↦∗: ty.(ty_own) tid)) ∗
        (∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν]) ∗
        match rw with
        | Some l' => (* Mutably borrowed. *)
          if decide (l = l') then &{α ⊓ ν}(l ↦∗: ty.(ty_own) tid) (* l is borrowed *)
          else True (* l is not borrowed *)
        | None => ty.(ty_shr) (α ⊓ ν) tid l (* Immutably borrowed. *)
        end
      end)%I.

  Global Instance ghostcell_inv_type_ne n tid l γ α :
    Proper (type_dist2 n ==> dist n) (ghostcell_inv tid l γ α).
  Proof.
    solve_proper_core
      ltac:(fun _ => exact: type_dist2_S || f_type_equiv || f_contractive || f_equiv).
  Qed.

  Global Instance ghostcell_inv_ne tid l γ α : NonExpansive (ghostcell_inv tid l γ α).
  Proof.
    intros n ???. (* TODO: f_equiv takes forever here, what is going on? *)
    eapply ghostcell_inv_type_ne, type_dist_dist2. done.
  Qed.

  Lemma ghostcell_inv_proper E L ty1 ty2 q :
    eqtype E L ty1 ty2 →
    llctx_interp L q -∗ ∀ tid l γ α, □ (elctx_interp E -∗
    ghostcell_inv tid l γ α ty1 -∗ ghostcell_inv tid l γ α ty2).
  Proof.
    (* TODO : this proof is essentially [solve_proper], but within the logic. *)
    (*             It would easily gain from some automation. *)
    rewrite eqtype_unfold. iIntros (Hty) "HL".
    iDestruct (Hty with "HL") as "#Hty". iIntros "* !# #HE H".
    iDestruct ("Hty" with "HE") as "(% & #Hown & #Hshr)".
    iAssert (∀ α, □ (&{α}(l ↦∗: ty_own ty1 tid) -∗
                  &{α}(l ↦∗: ty_own ty2 tid)))%I as "#Hb".
    { iIntros "% !# H". iApply bor_iff; last done.
      iNext; iAlways; iSplit; iIntros "H"; iDestruct "H" as (vl) "[Hf H]"; iExists vl;
      iFrame; by iApply "Hown". }
    iDestruct "H" as (st) "H"; iExists st;
      iDestruct "H" as "($&H)"; destruct st as [[[ν rw] q' ]|]; try done;
      last by iApply "Hb".
    iDestruct "H" as "(Hh & $ & H)". iSplitL "Hh".
    { iIntros "Hν". iMod ("Hh" with "Hν") as "Hh". iModIntro. iNext.
      iMod "Hh". by iApply "Hb". }
    destruct rw; last by iApply "Hshr".
    destruct (decide (l = l0)); try done; by iApply "Hb".
  Qed.

 End ghostcell_inv.

(*  Program Definition ref (α : lft) (ty : type) :=
    tc_opaque
    {| ty_size := 2;
       ty_own tid vl :=
         match vl return _ with
         | [ #(LitLoc lv);  #(LitLoc lrc) ] =>
           ∃ ν q γ β ty', ty.(ty_shr) (α ⊓ ν) tid lv ∗
             α ⊑ β ∗ &na{β, tid, refcell_invN}(refcell_inv tid lrc γ β ty') ∗
             q.[ν] ∗ own γ (◯ reading_stR q ν)
         | _ => False
         end;
       ty_shr κ tid l :=
          ∃ ν q γ β ty' (lv lrc : loc),
             κ ⊑ ν ∗ &frac{κ} (λ q, l↦∗{q} [ #lv; #lrc]) ∗
             ▷ ty.(ty_shr) (α ⊓ ν) tid lv ∗
             ▷ (α ⊑ β) ∗ ▷ &na{β, tid, refcell_invN}(refcell_inv tid lrc γ β ty') ∗
             &na{κ, tid, refcell_refN}(own γ (◯ reading_stR q ν)) |}%I.*)

(*
  Program Definition refmut (α : lft) (ty : type) :=
    tc_opaque
    {| ty_size := 2;
       ty_own tid vl :=
         match vl return _ with
         | [ #(LitLoc lv);  #(LitLoc lrc) ] =>
           ∃ ν q γ β ty', &{α ⊓ ν}(lv ↦∗: ty.(ty_own) tid) ∗
             α ⊑ β ∗ &na{β, tid, refcell_invN}(refcell_inv tid lrc γ β ty') ∗
             q.[ν] ∗ own γ (◯ writing_stR q ν)
         | _ => False
         end;
       ty_shr κ tid l :=
         ∃ (lv lrc : loc),
           &frac{κ} (λ q, l↦∗{q} [ #lv; #lrc]) ∗
           □ ∀ F q, ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ q.[α ⊓ κ]
             ={F, F∖↑shrN}▷=∗ ty.(ty_shr) (α ⊓ κ) tid lv ∗ q.[α ⊓ κ] |}%I.
*)

Section ghostcell.
  Context `{typeG Σ, ghostsetG Σ}.

  Program Definition ghostcell (α: lft) (ty: type) :=
    {| ty_size := ty.(ty_size);
       ty_own := ty.(ty_own);
       ty_shr κ tid l :=
         ∃ q γ v, ty.(ty_shr) (κ ⊓ α) tid v ∗
           &frac{κ} (λ q, l↦∗{q} v)
            κ ⊑ α ∗ &frac{κ} (λ q, l↦∗{q} v) ∗
            (*κ ⊑ α ∗ &frac{κ} (λ q, l↦∗{q} [ #lv; #lrc]) ∗*)
            (*▷ ty.(ty_shr) (α ⊓ ν) tid lv ∗*)
            ▷ (α ⊑ κ) ∗ ▷ &na{α, tid, ghostcell_invN}(ghostcell_inv tid l γ κ ty) ∗
            &na{κ, tid, ghostcellN}(own γ (◯ reading_stR q κ)) |}%I.
  (*
           ▷ (κ ⊑ β) ∗ ▷ &na{β, tid, ghostset_invN}(ghostset_inv tid lrc γ β ty') ∗
             &na{κ, tid, refcell_refN}(own γ (◯ reading_stR q ν)) |}%I.*)
(*         (&na{α, tid, shrN.@l}(l ↦∗: ty.(ty_own) tid))%I *
                         (&na{κ, tid, shrN.@l}(l ↦∗: ty.(ty_own) tid))%I |}.*)
  Next Obligation. iIntros (α). apply ty_size_eq. Qed.
  Next Obligation.
    iIntros (ty E κ l tid q ?) "#LFT Hown $". by iApply (bor_na with "Hown").
  Qed.
  Next Obligation.
    iIntros (ty ?? tid l) "#H⊑ H". by iApply (na_bor_shorten with "H⊑").
  Qed.

  Global Instance cell_wf ty `{!TyWf ty} : TyWf (cell ty) :=
    { ty_lfts := ty.(ty_lfts); ty_wf_E := ty.(ty_wf_E) }.

  Global Instance cell_type_ne : TypeNonExpansive cell.
  Proof. solve_type_proper. Qed.

  Global Instance cell_ne : NonExpansive cell.
  Proof.
    constructor;
      solve_proper_core ltac:(fun _ => (eapply ty_size_ne; try reflexivity) || f_equiv).
  Qed.

  Global Instance cell_mono E L : Proper (eqtype E L ==> subtype E L) cell.
  Proof.
    move=>?? /eqtype_unfold EQ. iIntros (?) "HL".
    iDestruct (EQ with "HL") as "#EQ". iIntros "!# #HE".
    iDestruct ("EQ" with "HE") as "(% & #Hown & #Hshr)".
    iSplit; [done|iSplit; iIntros "!# * H"].
    - iApply ("Hown" with "H").
    - iApply na_bor_iff; last done. iNext; iAlways; iSplit; iIntros "H";
      iDestruct "H" as (vl) "[??]"; iExists vl; iFrame; by iApply "Hown".
  Qed.
  Lemma cell_mono' E L ty1 ty2 : eqtype E L ty1 ty2 → subtype E L (cell ty1) (cell ty2).
  Proof. eapply cell_mono. Qed.
  Global Instance cell_proper E L : Proper (eqtype E L ==> eqtype E L) cell.
  Proof. by split; apply cell_mono. Qed.
  Lemma cell_proper' E L ty1 ty2 : eqtype E L ty1 ty2 → eqtype E L (cell ty1) (cell ty2).
  Proof. eapply cell_proper. Qed.

  Global Instance cell_copy :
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
      iIntros (_ ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=. done.
  Qed.

  (* The other direction: getting ownership out of a cell. *)
  Definition cell_into_inner : val := funrec: <> ["x"] := return: ["x"].

  Lemma cell_into_inner_type ty `{!TyWf ty} :
    typed_val cell_into_inner (fn(∅; cell ty) → ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (_ ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=. done.
  Qed.

  Definition cell_get_mut : val :=
    funrec: <> ["x"] := return: ["x"].

  Lemma cell_get_mut_type ty `{!TyWf ty} :
    typed_val cell_get_mut (fn(∀ α, ∅; &uniq{α} (cell ty)) → &uniq{α} ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=. done.
  Qed.

  Definition cell_from_mut : val :=
    funrec: <> ["x"] := return: ["x"].

  Lemma cell_from_mut_type ty `{!TyWf ty} :
    typed_val cell_from_mut (fn(∀ α, ∅; &uniq{α} ty) → &uniq{α} (cell ty)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=. done.
  Qed.

  Definition cell_into_box : val :=
    funrec: <> ["x"] := return: ["x"].

  Lemma cell_into_box_type ty `{!TyWf ty} :
    typed_val cell_into_box (fn(∅;box (cell ty)) → box ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply type_jump; [solve_typing..|].
    iIntros (??) "#LFT _ $ Hty". rewrite !tctx_interp_singleton /=. done.
  Qed.

  Definition cell_from_box : val :=
    funrec: <> ["x"] := return: ["x"].

  Lemma cell_from_box_type ty `{!TyWf ty} :
    typed_val cell_from_box (fn(∅; box ty) → box (cell ty)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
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
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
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
      iIntros (α ϝ ret arg). inv_vec arg=>c x. simpl_subst.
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
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk HT".
    rewrite tctx_interp_singleton tctx_hasty_val.
    iApply (type_type _ _ _ [ x ◁ box (&uniq{α}(cell ty)) ]
            with "[] LFT HE Hna HL Hk [HT]"); last first.
    { by rewrite tctx_interp_singleton tctx_hasty_val. }
    iApply type_deref; [solve_typing..|]. iIntros (x'). simpl_subst.
    iApply (type_letalloc_1 (&shr{α}(cell ty))); [solve_typing..|]. iIntros (r). simpl_subst.
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.
End typing.

Hint Resolve cell_mono' cell_proper' : lrust_typing.
