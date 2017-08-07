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

Class Lattice (A : Type) `{Equiv A, SqSubsetEq A, Join A} : Prop := {
  lattice_order :> PreOrder (⊑);
  lattice_order_equiv X Y : X ⊑ Y ∧ Y ⊑ X ↔ X ≡ Y;
  join_le_l X Y : X ⊑ X ⊔ Y;
  join_le_r X Y : Y ⊑ X ⊔ Y;
  join_lub X Y Z : X ⊑ Z → Y ⊑ Z → X ⊔ Y ⊑ Z
}.
Instance lattice_equiv_equivalence `{Lattice A} : Equivalence (≡).
Proof.
  split=>?; setoid_rewrite <-lattice_order_equiv; intros; try naive_solver.
  split; etrans; naive_solver.
Qed.
Instance lattice_antisymm `{Lattice A} : AntiSymm (≡) (⊑).
Proof. intros ????. by apply lattice_order_equiv. Qed.
Instance lattice_order_proper `{Lattice A} : Proper ((≡) ==> (≡) ==> iff) (⊑).
Proof.
  unfold Proper, respectful. setoid_rewrite <-lattice_order_equiv=>??[??]??[??].
  split; etrans; first done; etrans; last done; done.
Qed.
Instance lattice_join_proper `{Lattice A} : Proper ((≡) ==> (≡) ==> (≡)) (join).
Proof.
  intros ??????. apply lattice_order_equiv.
  split; apply join_lub; setoid_subst; (apply join_le_l || apply join_le_r).
Qed.
Instance lattice_join_assoc `{Lattice A} : Assoc (≡) join.
Proof.
  intros ???; apply lattice_order_equiv; split; (repeat apply join_lub);
    (apply join_le_l || apply join_le_r ||
     etrans; (apply join_le_l + apply join_le_r)).
Qed.
Instance lattice_join_comm `{Lattice A} : Comm (≡) join.
Proof.
  intros ??; apply lattice_order_equiv; split; (repeat apply join_lub);
    (apply join_le_l || apply join_le_r).
Qed.

Record viewT : Type := {
  view_ofeT :> ofeT;
  view_discrete : Discrete view_ofeT;
  view_order : SqSubsetEq view_ofeT;
  view_join : Join view_ofeT;
  view_lattice : Lattice view_ofeT
}.
Existing Instances view_discrete view_order view_join view_lattice.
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
  Proper ((≡) ==> (≡) ==> (≡)) (@vProp_proj View Σ).
Proof.
  move=>?? EQ ?? /lattice_order_equiv [Hle1 Hle2]. apply uPred.equiv_spec. split.
  - rewrite Hle1. apply uPred.equiv_entails. apply EQ.
  - rewrite Hle2. apply uPred.equiv_entails_sym. apply EQ.
Qed.
Instance vProp_proj_ne {View Σ} : NonExpansive2 (@vProp_proj View Σ).
Proof. move=>??? EQ ?? /timeless_iff ->. apply EQ. Qed.

Program Definition vProp_const {View Σ} (P : iProp Σ) : vProp View Σ := λ _, P.
Lemma vProp_const_unfold {View Σ} P V : @vProp_const View Σ P V ≡ P.
Proof. done. Qed.

Instance vProp_inhabited View Σ : Inhabited (vProp View Σ).
Proof. exact (populate (vProp_const True%I)). Qed.

Program Definition vProp_sep {View Σ} (P Q : vProp View Σ) : vProp View Σ :=
  λ V, (P V ∗ Q V)%I.
Next Obligation. solve_proper. Qed.
Lemma vProp_sep_unfold {View Σ} P Q V : @vProp_sep View Σ P Q V ≡ (P V ∗ Q V)%I.
Proof. done. Qed.
Instance vProp_sep_ne {View Σ} : NonExpansive2 (@vProp_sep View Σ).
Proof. move=>??? H1 ?? H2 ? /=. f_equiv. apply H1. apply H2. Qed.
Instance vProp_sep_proper {View Σ} : Proper ((≡) ==> (≡) ==> (≡)) (@vProp_sep View Σ).
Proof. apply ne_proper_2, _. Qed.
Instance vProp_sep_assoc {View Σ} : Assoc (≡) (@vProp_sep View Σ).
Proof. intros ????. by rewrite /= assoc. Qed.
Instance vProp_sep_comm {View Σ} : Comm (≡) (@vProp_sep View Σ).
Proof. intros ???. by rewrite /= comm. Qed.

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

  Parameter lft_ctx : ∀ View `{invG Σ, lftG View Σ}, iProp Σ.

  Parameter lft_tok : ∀ `{invG Σ, lftG View Σ} (q : Qp) (κ : lft), vProp View Σ.
  Parameter lft_dead : ∀ `{invG Σ, lftG View Σ} (κ : lft), vProp View Σ.

  Parameter lft_incl : ∀ `{invG Σ, lftG View Σ} (κ κ' : lft), iProp Σ.
  Parameter bor : ∀ `{invG Σ, lftG View Σ} (κ : lft) (P : vProp View Σ), vProp View Σ.

  Parameter bor_idx : Type.
  Parameter idx_bor_own : ∀ `{invG Σ, lftG View Σ} (q : frac) (i : bor_idx), vProp View Σ.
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

  (** Instances *)
  Global Declare Instance lft_inhabited : Inhabited lft.
  Global Declare Instance bor_idx_inhabited : Inhabited bor_idx.

  Global Declare Instance lft_intersect_comm : Comm eq lft_intersect.
  Global Declare Instance lft_intersect_assoc : Assoc eq lft_intersect.
  Global Declare Instance lft_intersect_inj_1 κ : Inj eq eq (lft_intersect κ).
  Global Declare Instance lft_intersect_inj_2 κ : Inj eq eq (λ κ', lft_intersect κ' κ).
  Global Declare Instance lft_intersect_left_id : LeftId eq static lft_intersect.
  Global Declare Instance lft_intersect_right_id : RightId eq static lft_intersect.

  Global Declare Instance lft_ctx_persistent : PersistentP (lft_ctx View).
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
  Parameter lft_dead_or : ∀ κ1 κ2 V, [†κ1] V ∨ [†κ2] V ⊣⊢ [† κ1 ⊓ κ2] V.
  Parameter lft_tok_dead : ∀ q κ V, q.[κ] V -∗ [† κ] V -∗ False.
  Parameter lft_tok_static : ∀ q V, (q.[static] V)%I.
  Parameter lft_dead_static : ∀ V, [† static] V -∗ False.

  Parameter lft_create : ∀ E V, ↑lftN ⊆ E →
    lft_ctx View ={E}=∗ ∃ κ, 1.[κ] V ∗ □ (∀ V', ⌜V ⊑ V'⌝ -∗ 1.[κ] V' ={↑lftN,∅}▷=∗ [†κ] V').
  Parameter bor_create : ∀ E κ (P : vProp View Σ) V,
    ↑lftN ⊆ E → lft_ctx View -∗ ▷ P V ={E}=∗ (&{κ}P) V ∗
      (∀ V', ⌜V ⊑ V'⌝ -∗ [†κ] V' ={E}=∗ ▷ P V').
  Parameter bor_fake : ∀ E κ P V V',
    ↑lftN ⊆ E → lft_ctx View -∗ [†κ] V ={E}=∗ (&{κ}P) V'.

  Parameter bor_iff : ∀ κ (P P' : vProp View Σ) V,
    ▷ □ (∀ V', ⌜V ⊑ V'⌝ -∗ P V' ↔ P' V') -∗ (&{κ}P)V -∗ (&{κ}P')V.
  Parameter bor_shorten : ∀ κ κ' P V, κ ⊑ κ' -∗ (&{κ'}P) V -∗ (&{κ}P) V.

  Parameter bor_sep : ∀ E κ P Q V, ↑lftN ⊆ E → lft_ctx View -∗
    (&{κ}(vProp_sep P Q)) V ={E}=∗ vProp_sep (&{κ}P) (&{κ}Q) V.
  Parameter bor_combine : ∀ E κ P Q V,
    ↑lftN ⊆ E → lft_ctx View -∗ (&{κ}P) V -∗ (&{κ}Q) V ={E}=∗ (&{κ}(vProp_sep P Q)) V.

  Parameter bor_unfold_idx : ∀ κ P V, (&{κ}P)V ⊣⊢ ∃ i, (&{κ,i}P) V ∗ idx_bor_own 1 i V.

  Parameter idx_bor_shorten : ∀ κ κ' i P V, κ ⊑ κ' -∗ (&{κ',i}P) V -∗ (&{κ,i}P) V.
  Parameter idx_bor_iff : ∀ κ i (P P' : vProp View Σ) V,
      ▷ □ (∀ V', ⌜V ⊑ V'⌝ -∗ P V' ↔ P' V') -∗ (&{κ,i}P)V -∗ (&{κ,i}P')V.

  Parameter idx_bor_unnest : ∀ E κ κ' i P V,
    ↑lftN ⊆ E → lft_ctx View -∗ &{κ,i}P V -∗ &{κ'}(idx_bor_own 1 i) V
                ={E}=∗ (&{κ ⊓ κ'} P)V.

  Parameter idx_bor_acc : ∀ E q κ i P V, ↑lftN ⊆ E →
    lft_ctx View -∗ (&{κ,i}P)V -∗ idx_bor_own 1 i V -∗ q.[κ] V ={E}=∗
      ▷ P V ∗ (∀ V', ⌜V ⊑ V'⌝ -∗ ▷ P V' ={E}=∗ idx_bor_own 1 i V' ∗ q.[κ] V').
  Parameter idx_bor_atomic_acc : ∀ E q κ i P V, ↑lftN ⊆ E →
    lft_ctx View -∗ (&{κ,i}P)V -∗ idx_bor_own q i V ={E,E∖↑lftN}=∗
      (∃ V', ⌜V' ⊑ V⌝ ∗ ▷ P V' ∗ (▷ P V' ={E∖↑lftN,E}=∗ idx_bor_own q i V)) ∨
                (∃ V', [†κ] V' ∗ |={E∖↑lftN,E}=> idx_bor_own q i V).
  Parameter bor_acc_strong : ∀ E q κ P V, ↑lftN ⊆ E →
    lft_ctx View -∗ (&{κ}P)V -∗ q.[κ] V ={E}=∗ ∃ κ', κ ⊑ κ' ∗ ▷ P V ∗
      ∀ (Q : vProp _ _) V', ⌜V ⊑ V'⌝ -∗
         ▷ (∀ V'', ▷ Q V'' -∗ [†κ'] V'' ={∅}=∗ ▷ P V'') -∗ ▷ Q V'
         ={E}=∗ (&{κ'}Q)V' ∗ q.[κ] V'.
  Parameter bor_acc_atomic_strong : ∀ E κ P V, ↑lftN ⊆ E →
    lft_ctx View -∗ (&{κ}P)V ={E,E∖↑lftN}=∗
      (∃ V' κ', ⌜V' ⊑ V⌝ ∗ κ ⊑ κ' ∗ ▷ P V' ∗
         ∀ (Q : vProp _ _), ▷ (∀ V'', ▷ Q V''  -∗ [†κ'] V'' ={∅}=∗ ▷ P V'') -∗
           ▷ Q V' ={E∖↑lftN,E}=∗ (&{κ'}Q)V') ∨
      (∃ V', [†κ] V' ∗ |={E∖↑lftN,E}=> True).

  (* Because Coq's module system is horrible, we have to repeat
     properties of lft_incl here unless we want to prove them twice
     (both here and in model.primitive) *)
  Parameter lft_intersect_acc : ∀ κ κ' q q' V, q.[κ] V -∗ q'.[κ'] V -∗
    ∃ q'', q''.[κ ⊓ κ'] V ∗ (∀ V', ⌜V' ⊑ V⌝ -∗ q''.[κ ⊓ κ'] V' -∗ q.[κ] V' ∗ q'.[κ'] V').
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
     same view, so we keep this weaker version.

     TODO : figure a way to get the right view. *)
  Parameter lft_incl_dead :
    ∀ E κ κ' V, ↑lftN ⊆ E → κ ⊑ κ' -∗ [†κ'] V ={E}=∗ ∃ V', [†κ] V'.
  Parameter lft_incl_intro : ∀ κ κ',
    □ ((∀ q V, q.[κ] V ={↑lftN}=∗ ∃ q', q'.[κ'] V ∗
              (∀ V', ⌜V ⊑ V'⌝ -∗ q'.[κ'] V' ={↑lftN}=∗ q.[κ] V')) ∗
       (∀ V, [†κ'] V ={↑lftN}=∗ ∃ V', [†κ] V')) -∗ κ ⊑ κ'.

  End properties.

  Parameter lftΣ : gFunctors.
  Global Declare Instance subG_lftPreG View Σ : subG lftΣ Σ → lftPreG View Σ.

  Parameter lft_init : ∀ `{invG Σ, !lftPreG View Σ} E, ↑lftN ⊆ E →
    True ={E}=∗ ∃ _ : lftG View Σ, lft_ctx View.
End lifetime_sig.
