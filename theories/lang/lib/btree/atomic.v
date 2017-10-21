(* Logically atomic triple *)

From iris.base_logic Require Export fancy_updates.
From iris.program_logic Require Export hoare weakestpre.
From iris.proofmode Require Import tactics.
From stdpp Require Import hlist.
Import uPred.

Definition mono {M X} (F : (X → uPred M) → (X → uPred M)) := ∀ P Q, (∀ (x : X), P x ⊢ Q x) → (∀ (x : X), F P x ⊢ F Q x).

Definition Fix {M X} (F : (X → uPred M) → (X → uPred M)) : X → uPred M :=
  (λ x, ∃ P (_ : ∀ x, P x ⊢ F P x), P x)%I.

Lemma Fix_implies_F_Fix {M X} F :
  @mono M X F
  → ∀ x, Fix F x ⊢ F (Fix F) x.
Proof.
  iIntros (Hmono x) "HFix".
  iDestruct "HFix" as (P Hincl) "HP".
  pose proof (Hmono P (Fix F)).
  rewrite -(impl_elim_r (F P x) (F (Fix F) x)).
  iSplit. by iApply Hincl.
  rewrite -H. iIntros "{HP}". auto.
  iIntros (x') "HP".
  iExists P, Hincl. eauto.
Qed.

Lemma F_Fix_implies_Fix {M X} F :
  @mono M X F
  → ∀ x, F (Fix F) x ⊢ Fix F x.
Proof.
  iIntros (H x) "HF".
  iExists (F (Fix F)).
  rewrite -exist_intro; first done.
  apply H.
  intros x'.
  by rewrite Fix_implies_F_Fix.
Qed.

Corollary Fix_unfold {M X} F :
  @mono M X F
  → ∀ x, Fix F x ≡ F (Fix F) x.
Proof.
  iIntros.
  iSplit.
  - rewrite -Fix_implies_F_Fix //; auto.
  - rewrite F_Fix_implies_Fix //; auto.
Qed.

Lemma Fix_coind {M X} (F : (X → uPred M) → (X → uPred M)) :
  ∀ (P : X → uPred M), (∀ x, P x ⊢ F P x) →
    (∀ x, P x ⊢ Fix F x).
Proof.
  iIntros.
  by iExists P, H.
Qed.

Fixpoint incl {M Tl} : relation (himpl Tl (uPred M)) :=
  match Tl with
  | tnil => λ P Q, P -∗ Q
  | tcons T' Tl => λ P Q, ∀ (x: T'), incl (P x) (Q x)
  end.

Definition mono' {M Tl} F := ∀ P Q, @incl M Tl P Q → @incl M Tl (F P) (F Q).

Definition Fix' {M Tl} (F : himpl Tl (uPred M) → himpl Tl (uPred M)) :=
  huncurry (Fix (λ P, hcurry (F (huncurry P)))).

Lemma incl_curry_impl {M Tl} P Q :
  @incl M Tl P Q ↔ (∀ x, hcurry P x ⊢ hcurry Q x).
Proof.
  split.
  - intros. induction x; simpl in *.
    + rewrite /incl in H. apply H.
    + by apply IHx.
  - induction Tl; simpl in *; intros.
    + apply (H hnil).
    + apply IHTl. intros x'. apply (H (hcons _ _)).
Qed.

Lemma incl_uncurry_impl {M Tl} P Q :
  @incl M Tl (huncurry P) (huncurry Q) ↔ (∀ x, P x ⊢ Q x).
Proof.
  split.
  - intros. induction x; simpl in *.
    + rewrite /incl in H. apply H.
    + apply (IHx (λ l, P (hcons a l)) (λ l, Q (hcons a l))).
      apply (H a).
  - induction Tl; simpl in *; intros.
    + apply (H hnil).
    + apply IHTl. intros x'. apply (H (hcons _ _)).
Qed.

Lemma mono'_curry_mono {M Tl} F :
  @mono' M Tl F → mono (λ P, hcurry (F (huncurry P))).
Proof.
  rewrite /mono /mono' /=.
  intros.
  setoid_rewrite incl_curry_impl in H.
  apply H.
  intros.
  by rewrite ->! hcurry_uncurry.
Qed.

Lemma Fix'_implies_F_Fix' {M Tl} F :
  @mono' M Tl F
  → incl (Fix' F) (F (Fix' F)).
Proof.
  intros.
  apply mono'_curry_mono in H.
  rewrite incl_curry_impl.
  intros.
  eapply Fix_implies_F_Fix in H.
  setoid_rewrite <- hcurry_uncurry at 1 in H.
  apply H.
Qed.

Lemma F_Fix'_implies_Fix' {M Tl} F :
  @mono' M Tl F
  → incl (F (Fix' F)) (Fix' F).
Proof.
  intros.
  apply mono'_curry_mono in H.
  rewrite incl_curry_impl.
  intros.
  eapply F_Fix_implies_Fix in H.
  setoid_rewrite <- hcurry_uncurry at 2 in H.
  apply H.
Qed.

Fixpoint hequiv {M Tl} {struct Tl} : Equiv (himpl Tl (uPred M)) :=
  match Tl with
  | tnil => λ P Q, @equiv (uPred M) _ P Q
  | tcons T' Tl => λ P Q, ∀ (x: T'), P x ≡ Q x
  end.

Existing Instance hequiv.

Lemma double_hincl_hequiv {M Tl} P Q:
  @incl M Tl P Q → incl Q P → P ≡ Q.
Proof.
  intros.
  induction Tl.
  - apply equiv_spec.
    auto.
  - intros x.
    by apply IHTl.
Qed.

Corollary Fix'_unfold {M Tl} F :
  @mono' M Tl F
  → Fix' F ≡ F (Fix' F).
Proof.
  intros.
  apply double_hincl_hequiv.
  { by apply Fix'_implies_F_Fix'. }
  by apply F_Fix'_implies_Fix'.
Qed.

Lemma Fix'_coind {M Tl} (F : himpl Tl (uPred M) → himpl Tl (uPred M)) :
  mono' F →
  ∀ (P : himpl Tl (uPred M)), incl P (F P) →
    incl P (Fix' F).
Proof.
  intros.
  rewrite incl_curry_impl.
  intros.
  rewrite /Fix'.
  rewrite -> hcurry_uncurry.
  apply Fix_coind.
  intros x'.
  eapply incl_curry_impl in H0.
  rewrite -> H0.
  apply incl_curry_impl.
  simpl in *.
  apply H.
  apply incl_curry_impl.
  intros.
  by setoid_rewrite hcurry_uncurry.
Qed.

Section atomic.
  Context `{irisG Λ Σ} {A: Type}
    (α: A → iProp Σ) (* atomic pre-condition *)
    (β: A → val Λ → iProp Σ) (* atomic post-condition *)
    (Ei Eo: coPset) (* inside/outside masks *)
    .

Definition atomic_shift'_pre (Φ : val Λ → iProp Σ) (F : iProp Σ) : iProp Σ :=
  (|={Eo,Ei}=> ∃ x : A,
        α x ∗ ((α x ={Ei,Eo}=∗ F) ∧ ∀ y, β x y ={Ei,Eo}=∗ Φ y))%I.

Lemma atomic_shift'_pre_mono' (Φ : val Λ → iProp Σ) :
  mono' (Tl := tnil) (atomic_shift'_pre Φ).
Proof.
  unfold mono'.
  simpl.
  intros.
  rewrite /atomic_shift'_pre.
  by setoid_rewrite <- H.
Qed.

Definition atomic_shift (Φ : val Λ → iProp Σ) :=
  Fix' (Tl := tnil) (atomic_shift'_pre Φ).

Lemma atomic_shift_unfold (Φ : val Λ → iProp Σ) :
  atomic_shift Φ ≡
  (|={Eo,Ei}=> ∃ x : A,
     α x ∗ ((α x ={Ei,Eo}=∗ atomic_shift Φ) ∧ ∀ y, β x y ={Ei,Eo}=∗ Φ y))%I.
Proof.
  rewrite {1}/atomic_shift.
  by rewrite (Fix'_unfold _ (atomic_shift'_pre_mono' Φ)).
Qed.

Lemma atomic_shift_unfold_coind (Φ : val Λ → iProp Σ) (P : himpl tnil (uPred (iResUR Σ))) :
  incl P (atomic_shift'_pre Φ P) → incl P (atomic_shift Φ).
Proof.
  intros H.
  rewrite /atomic_shift.
  by apply (Fix'_coind (Tl := tnil) _ (atomic_shift'_pre_mono' Φ)).
Qed.

  (* TODO RJ: IMHO it would make more sense to have the outer mask first, after all, that's what the shifts "starts" with. *)
  (* logically atomic wp: <x, α> e @ E_i, E_o <v, β x v> *)
  Definition atomic_wp
             (e: expr _) : iProp Σ :=
    (∀ Φ, atomic_shift Φ -∗ WP e @ Eo {{ Φ }})%I.
End atomic.

Arguments atomic_shift_unfold_coind {_ _ _ _ _ _ _ _ _} _ _.
