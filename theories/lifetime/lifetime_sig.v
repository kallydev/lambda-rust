From iris.algebra Require Import frac.
From stdpp Require Export gmultiset strings.
From iris.base_logic.lib Require Export invariants.
From iris.base_logic.lib Require Import fractional.
Set Default Proof Using "Type".

Definition lftN : namespace := nroot .@ "lft".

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
Class SemiLattice (A : Type) `{SqSubsetEq A, Join A, Empty A} : Prop := {
  semilattice_order :> PartialOrder (⊑);
  semilattice_bottom X : ∅ ⊑ X;
  semilattice_join_le_l X Y : X ⊑ X ⊔ Y;
  semilattice_join_le_r X Y : Y ⊑ X ⊔ Y;
  semilattice_join_lub X Y Z : X ⊑ Z → Y ⊑ Z → X ⊔ Y ⊑ Z
}.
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
Instance semilattice_join_empty_rightid `{SemiLattice A} : RightId (=) ∅ join.
Proof.
  intros ?; apply (anti_symm _), semilattice_join_le_l.
  apply semilattice_join_lub, semilattice_bottom=>//.
Qed.
Instance semilattice_join_empty_lightid `{SemiLattice A} : LeftId (=) ∅ join.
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
  view_empty : Empty view_ty;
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

Definition obj {View Σ} (P : vProp View Σ) : iProp Σ := (∃ V, P V)%I.

Module Type lifetime_sig.

  (** CMRAs needed by the lifetime logic  *)
  (* We can't instantie the module parameters with inductive types, so we
     have aliases here. *)
  Parameter lftG' : ∀ View, gFunctors → Set.
  Global Notation lftG := lftG'.
  Existing Class lftG'.
  Parameter lftPreG' : ∀ View, gFunctors → Set.
  Global Notation lftPreG := lftPreG'.
  Existing Class lftPreG'.

  (** Definitions *)
  Parameter lft : Type.
  Parameter static : lft.
  Global Declare Instance lft_intersect : Meet lft.

  Parameter lft_ctx : ∀ `{invG Σ, lftG View Σ}, iProp Σ.

  Parameter lft_tok : ∀ {Σ} {View} `{lftG View Σ} (q : Qp) (κ : lft), vProp View Σ.
  Parameter lft_dead : ∀ {Σ} {View} `{lftG View Σ} (κ : lft), vProp View Σ.

  Parameter lft_incl : ∀ `{invG Σ, lftG View Σ} (κ κ' : lft), iProp Σ.
  Parameter bor : ∀ `{invG Σ, lftG View Σ} (κ : lft) (P : vProp View Σ), vProp View Σ.

  Parameter bor_idx : Type.
  Parameter idx_bor_own :
    ∀ {Σ} {View} `{lftG View Σ} (q : frac) (i : bor_idx), vProp View Σ.
  Parameter idx_bor :
    ∀ `{invG Σ, lftG View Σ} (κ : lft) (i : bor_idx) (P : vProp View Σ), vProp View Σ.

  (** Notation *)
  Notation "q .[ κ ]" := (lft_tok q κ) (format "q .[ κ ]", at level 0) : uPred_scope.
  Notation "[† κ ]" := (lft_dead κ) (format "[† κ ]"): uPred_scope.

  Notation "&{ κ }" := (bor κ) (format "&{ κ }") : uPred_scope.
  Notation "&{ κ , i }" := (idx_bor κ i) (format "&{ κ , i }") : uPred_scope.

  Infix "⊑" := lft_incl (at level 70) : uPred_scope.

  Section properties.
  Context `{invG Σ, lftG View Σ}.
  Notation vProp := (vProp View Σ).

  (** Instances *)
  Global Declare Instance lft_inhabited : Inhabited lft.
  Global Declare Instance bor_idx_inhabited : Inhabited bor_idx.

  Global Declare Instance lft_intersect_comm : Comm eq lft_intersect.
  Global Declare Instance lft_intersect_assoc : Assoc eq lft_intersect.
  Global Declare Instance lft_intersect_inj_1 κ : Inj eq eq (lft_intersect κ).
  Global Declare Instance lft_intersect_inj_2 κ : Inj eq eq (λ κ', lft_intersect κ' κ).
  Global Declare Instance lft_intersect_left_id : LeftId eq static lft_intersect.
  Global Declare Instance lft_intersect_right_id : RightId eq static lft_intersect.

  Global Declare Instance lft_ctx_persistent : PersistentP lft_ctx.
  Global Declare Instance lft_dead_persistent κ V : PersistentP ([†κ] V).
  Global Declare Instance lft_incl_persistent κ κ' : PersistentP (κ ⊑ κ').
  Global Declare Instance idx_bor_persistent κ i P V : PersistentP (&{κ,i}P V).

  Global Declare Instance lft_tok_timeless q κ V : TimelessP (q.[κ] V).
  Global Declare Instance lft_dead_timeless κ V : TimelessP ([†κ] V).
  Global Declare Instance idx_bor_own_timeless q i V :
    TimelessP (idx_bor_own q i V).

  Global Instance idx_bor_params : Params (@idx_bor) 6.
  Global Instance bor_params : Params (@bor) 5.

  Global Declare Instance bor_ne κ n : Proper (dist n ==> dist n) (bor κ).
  Global Declare Instance bor_contractive κ : Contractive (bor κ).
  Global Declare Instance bor_proper κ : Proper ((≡) ==> (≡)) (bor κ).
  Global Declare Instance idx_bor_ne κ i n : Proper (dist n ==> dist n) (idx_bor κ i).
  Global Declare Instance idx_bor_contractive κ i : Contractive (idx_bor κ i).
  Global Declare Instance idx_bor_proper κ i : Proper ((≡) ==> (≡)) (idx_bor κ i).

  Global Declare Instance lft_tok_fractional κ V : Fractional (λ q, q.[κ] V)%I.
  Global Declare Instance lft_tok_as_fractional κ q V :
    AsFractional (q.[κ] V) (λ q, q.[κ] V)%I q.
  Global Declare Instance idx_bor_own_fractional i V :
    Fractional (λ q, idx_bor_own q i V)%I.
  Global Declare Instance idx_bor_own_as_fractional i q V :
    AsFractional (idx_bor_own q i V) (λ q, idx_bor_own q i V)%I q.

  (** Laws *)
  Parameter lft_tok_sep : ∀ q κ1 κ2 V, q.[κ1] V ∗ q.[κ2] V ⊣⊢ q.[κ1 ⊓ κ2] V.
  Parameter lft_tok_split_emp : ∀ q1 q2 κ V, (q1 + q2).[κ] V -∗ q1.[κ] V ∗ q2.[κ] ∅.
  Parameter lft_dead_or : ∀ κ1 κ2 V, [†κ1] V ∨ [†κ2] V ⊣⊢ [† κ1 ⊓ κ2] V.
  Parameter lft_tok_dead : ∀ q κ V, q.[κ] V -∗ obj [† κ] -∗ False.
  Parameter lft_tok_static : ∀ q V, (q.[static] V)%I.
  Parameter lft_dead_static : ∀ V, [† static] V -∗ False.

  Parameter lft_create : ∀ E V, ↑lftN ⊆ E →
    lft_ctx ={E}=∗ ∃ κ, 1.[κ] V ∗ □ (∀ V', ⌜V ⊑ V'⌝ -∗ 1.[κ] V' ={↑lftN,∅}▷=∗ [†κ] V').
  Parameter bor_create : ∀ E κ (P : vProp) V,
    ↑lftN ⊆ E → lft_ctx -∗ ▷ P V ={E}=∗ (&{κ}P) V ∗
      (∀ V', ⌜V ⊑ V'⌝ -∗ [†κ] V' ={E}=∗ ▷ P V').
  Parameter bor_fake : ∀ E κ P V,
    ↑lftN ⊆ E → lft_ctx -∗ obj [†κ] ={E}=∗ (&{κ}P) V.

  Parameter bor_iff : ∀ κ (P P' : vProp) V,
    ▷ □ (∀ V', ⌜V ⊑ V'⌝ -∗ P V' ↔ P' V') -∗ (&{κ}P)V -∗ (&{κ}P')V.
  Parameter bor_shorten : ∀ κ κ' P V, κ ⊑ κ' -∗ (&{κ'}P) V -∗ (&{κ}P) V.

  Parameter bor_sep : ∀ E κ P Q V, ↑lftN ⊆ E → lft_ctx -∗
    (&{κ}(vProp_sep P Q)) V ={E}=∗ vProp_sep (&{κ}P) (&{κ}Q) V.
  Parameter bor_combine : ∀ E κ P Q V,
    ↑lftN ⊆ E → lft_ctx -∗ (&{κ}P) V -∗ (&{κ}Q) V ={E}=∗ (&{κ}vProp_sep P Q) V.

  Parameter bor_unfold_idx : ∀ κ P,
      (&{κ}P)%I ≡ vProp_exist (λ i, vProp_sep (&{κ,i}P)%I (idx_bor_own 1 i)).

  Parameter idx_bor_shorten : ∀ κ κ' i P V, κ ⊑ κ' -∗ (&{κ',i}P) V -∗ (&{κ,i}P) V.
  Parameter idx_bor_iff : ∀ κ i (P P' : vProp) V,
      ▷ □ (∀ V', ⌜V ⊑ V'⌝ -∗ P V' ↔ P' V') -∗ (&{κ,i}P)V -∗ (&{κ,i}P')V.

  Parameter idx_bor_unnest : ∀ E κ κ' i P V,
    ↑lftN ⊆ E → lft_ctx -∗ &{κ,i}P V -∗ &{κ'}(idx_bor_own 1 i) V
                ={E}=∗ (&{κ ⊓ κ'} P)V.

  Parameter idx_bor_acc : ∀ E q κ i P V, ↑lftN ⊆ E →
    lft_ctx -∗ (&{κ,i}P)V -∗ idx_bor_own 1 i V -∗ q.[κ] V ={E}=∗
      ▷ P V ∗ (∀ V', ⌜V ⊑ V'⌝ -∗ ▷ P V' ={E}=∗ idx_bor_own 1 i V' ∗ q.[κ] V').
  Parameter idx_bor_atomic_acc : ∀ E q κ i P V, ↑lftN ⊆ E →
    lft_ctx -∗ (&{κ,i}P)V -∗ idx_bor_own q i V ={E,E∖↑lftN}=∗
      (∃ P', ▷ (P' ∧ P V) ∗ (▷ P' ={E∖↑lftN,E}=∗ idx_bor_own q i V)) ∨
      (obj [†κ] ∗ |={E∖↑lftN,E}=> idx_bor_own q i V).
  Parameter bor_acc_strong : ∀ E q κ P V, ↑lftN ⊆ E →
    lft_ctx -∗ (&{κ}P)V -∗ q.[κ] V ={E}=∗ ∃ κ', κ ⊑ κ' ∗ ▷ P V ∗
      ∀ (Q : vProp) V', ⌜V ⊑ V'⌝ -∗
         ▷ (∀ V'', ⌜V' ⊑ V''⌝ -∗ ▷ Q V'' -∗ obj [†κ'] ={∅}=∗ ▷ P V'') -∗ ▷ Q V'
         ={E}=∗ (&{κ'}Q)V' ∗ q.[κ] V'.
  Parameter bor_acc_atomic_strong : ∀ E κ P V, ↑lftN ⊆ E →
    lft_ctx -∗ (&{κ}P)V ={E,E∖↑lftN}=∗
      (∃ P' κ', κ ⊑ κ' ∗ ▷ (P' ∧ P V) ∗
         ∀ (Q : vProp) V', ⌜V ⊑ V'⌝ -∗
           ▷ (∀ V'', ⌜V' ⊑ V''⌝ -∗ ▷ Q V'' -∗ obj [†κ'] ={∅}=∗ ▷ P V'') -∗
           ▷ (P' ∧ Q V')
           ={E∖↑lftN,E}=∗ (&{κ'}Q)V') ∨
      (obj [†κ] ∗ |={E∖↑lftN,E}=> True).

  (* Because Coq's module system is horrible, we have to repeat
     properties of lft_incl here unless we want to prove them twice
     (both here and in model.primitive) *)
  Parameter lft_intersect_acc : ∀ κ κ' q q' V, q.[κ] V -∗ q'.[κ'] V -∗
    ∃ q'', q''.[κ ⊓ κ'] V ∗ (∀ V', ⌜V ⊑ V'⌝ -∗ q''.[κ ⊓ κ'] V' -∗ q.[κ] V' ∗ q'.[κ'] V').
  Parameter lft_intersect_incl_l : ∀ κ κ', (κ ⊓ κ' ⊑ κ)%I.
  Parameter lft_intersect_incl_r : ∀ κ κ', (κ ⊓ κ' ⊑ κ')%I.
  Parameter lft_incl_refl : ∀ κ, (κ ⊑ κ)%I.
  Parameter lft_incl_trans : ∀ κ κ' κ'', κ ⊑ κ' -∗ κ' ⊑ κ'' -∗ κ ⊑ κ''.
  Parameter lft_incl_glb : ∀ κ κ' κ'', κ ⊑ κ' -∗ κ ⊑ κ'' -∗ κ ⊑ κ' ⊓ κ''.
  Parameter lft_intersect_mono : ∀ κ1 κ1' κ2 κ2',
    κ1 ⊑ κ1' -∗ κ2 ⊑ κ2' -∗ κ1 ⊓ κ2 ⊑ κ1' ⊓ κ2'.
  Parameter lft_incl_acc : ∀ E κ κ' q V,
    ↑lftN ⊆ E → κ ⊑ κ' -∗ q.[κ] V ={E}=∗
        ∃ q', q'.[κ'] V ∗ (∀ V', ⌜V ⊑ V'⌝ -∗ q'.[κ'] V' ={E}=∗ q.[κ] V').
  (* TODO JH : I am not able to make the inclusion VS for dead tokens
     return dead tokens at the same view, even if this should hold
     morally. Fortunately, it turns out we do never need it to use the
     same view, so we keep this weaker version that trade objective dead tokens.

     TODO : figure a way to get the right view. *)
  Parameter lft_incl_dead :
    ∀ E κ κ', ↑lftN ⊆ E → κ ⊑ κ' -∗ obj [†κ'] ={E}=∗ obj [†κ].
  Parameter lft_incl_intro : ∀ κ κ',
    □ ((∀ q V, q.[κ] V ={↑lftN}=∗ ∃ q', q'.[κ'] V ∗
              (∀ V', ⌜V ⊑ V'⌝ -∗ q'.[κ'] V' ={↑lftN}=∗ q.[κ] V')) ∗
       (obj [†κ'] ={↑lftN}=∗ obj [†κ])) -∗ κ ⊑ κ'.

  End properties.

  Parameter lftΣ : viewT → gFunctors.
  Global Declare Instance subG_lftPreG View Σ : subG (lftΣ View) Σ → lftPreG View Σ.

  Parameter lft_init : ∀ `{invG Σ, !lftPreG View Σ} E, ↑lftN ⊆ E →
    True ={E}=∗ ∃ _ : lftG View Σ, lft_ctx.
End lifetime_sig.
