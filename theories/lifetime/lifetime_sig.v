From iris.algebra Require Import frac.
From stdpp Require Export gmultiset strings.
From iris.base_logic.lib Require Export invariants.
From iris.base_logic.lib Require Import fractional.
From lrust.lifetime Require Export infra.
Set Default Proof Using "Type".

Definition lftN : namespace := nroot .@ "lft".
Implicit Types View : viewT.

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

  Parameter lft_incl : ∀ `{invG Σ, lftG View Σ} (κ κ' : lft), vProp View Σ.
  Parameter bor : ∀ `{invG Σ, lftG View Σ} (κ : lft) (P : vProp View Σ), vProp View Σ.

  Parameter bor_idx : Type.
  Parameter idx_bor_own : ∀ {Σ} {View} `{lftG View Σ} (i : bor_idx), vProp View Σ.
  Parameter idx_bor :
    ∀ `{invG Σ, lftG View Σ} (κ : lft) (i : bor_idx) (P : vProp View Σ), vProp View Σ.

  Parameter inat_bor : ∀ `{invG Σ, lftG View Σ} (κ : lft) (P : vProp View Σ), vProp View Σ.

  (** Notation *)
  Notation "q .[ κ ]" := (lft_tok q κ) (format "q .[ κ ]", at level 0) : uPred_scope.
  Notation "[† κ ]" := (lft_dead κ) (format "[† κ ]"): uPred_scope.

  Notation "&{ κ }" := (bor κ) (format "&{ κ }") : uPred_scope.
  Notation "&{ κ , i }" := (idx_bor κ i) (format "&{ κ , i }") : uPred_scope.
  Notation "&inat{ κ }" := (inat_bor κ) (format "&inat{ κ }") : uPred_scope.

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
  Global Declare Instance lft_incl_persistent κ κ' V : PersistentP ((κ ⊑ κ') V).
  Global Declare Instance idx_bor_persistent κ i P V : PersistentP (&{κ, i}P V).
  Global Declare Instance inat_bor_persistent V : PersistentP (&inat{κ}P V).

  Global Declare Instance lft_tok_timeless q κ V : TimelessP (q.[κ] V).
  Global Declare Instance lft_dead_timeless κ V : TimelessP ([†κ] V).
  Global Declare Instance idx_bor_own_timeless i V : TimelessP (idx_bor_own i V).

  Global Declare Instance idx_bor_params : Params (@idx_bor) 6.
  Global Declare Instance bor_params : Params (@bor) 5.
  Global Declare Instance inat_bor_params : Params (@inat_bor) 5.

  Global Declare Instance bor_ne κ n : Proper (dist n ==> dist n) (bor κ).
  Global Declare Instance bor_contractive κ : Contractive (bor κ).
  Global Declare Instance bor_proper κ : Proper ((≡) ==> (≡)) (bor κ).
  Global Declare Instance idx_bor_ne κ i n : Proper (dist n ==> dist n) (idx_bor κ i).
  Global Declare Instance idx_bor_contractive κ i : Contractive (idx_bor κ i).
  Global Declare Instance idx_bor_proper κ i : Proper ((≡) ==> (≡)) (idx_bor κ i).
  Global Declare Instance inat_bor_ne κ n : Proper (dist n ==> dist n) (inat_bor κ).
  Global Declare Instance inat_bor_contractive κ : Contractive (inat_bor κ).
  Global Declare Instance inat_bor_proper : Proper ((≡) ==> (≡)) (inat_bor κ).

  Global Declare Instance lft_tok_fractional κ V : Fractional (λ q, q.[κ] V)%I.
  Global Declare Instance lft_tok_as_fractional κ q V :
    AsFractional (q.[κ] V) (λ q, q.[κ] V)%I q.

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
    ↑lftN ⊆ E → lft_ctx -∗ ▷ P V ={E}=∗ &{κ}P V ∗
      (∀ V', ⌜V ⊑ V'⌝ -∗ [†κ] V' ={E}=∗ ▷ P V').
  Parameter bor_fake : ∀ E κ P V,
    ↑lftN ⊆ E → lft_ctx -∗ obj [†κ] ={E}=∗ &{κ}P V.

  Parameter bor_iff : ∀ κ (P P' : vProp) V,
    ▷ □ (∀ V', ⌜V ⊑ V'⌝ -∗ P V' ↔ P' V') -∗ &{κ}P V -∗ &{κ}P' V.
  Parameter bor_shorten : ∀ κ κ' P V, (κ ⊑ κ') V -∗ &{κ'}P V -∗ &{κ}P V.

  Parameter bor_sep : ∀ E κ P Q V, ↑lftN ⊆ E → lft_ctx -∗
    &{κ}(vProp_sep P Q) V ={E}=∗ vProp_sep (&{κ}P) (&{κ}Q) V.
  Parameter bor_combine : ∀ E κ P Q V,
    ↑lftN ⊆ E → lft_ctx -∗ &{κ}P V -∗ &{κ}Q V ={E}=∗ &{κ}(vProp_sep P Q) V.

  Parameter bor_unfold_idx : ∀ κ P,
      (&{κ}P)%I ≡ vProp_exist (λ i, vProp_sep (&{κ,i}P)%I (idx_bor_own i)).

  Parameter idx_bor_shorten : ∀ κ κ' i P V, (κ ⊑ κ') V -∗ &{κ',i}P V -∗ &{κ,i}P V.
  Parameter idx_bor_iff : ∀ κ i (P P' : vProp) V,
      ▷ □ (∀ V', ⌜V ⊑ V'⌝ -∗ P V' ↔ P' V') -∗ &{κ,i}P V -∗ &{κ,i}P' V.

  Parameter idx_bor_unnest : ∀ E κ κ' i P V,
    ↑lftN ⊆ E → lft_ctx -∗ &{κ,i}P V -∗ &{κ'}(idx_bor_own i) V
                ={E}=∗ &{κ ⊓ κ'}P V.
  Parameter inat_bor_shorten : ∀ κ κ' P V,
    (κ ⊑ κ') V -∗ &inat{κ'}P V -∗ &inat{κ}P V.

  Parameter inat_bor_iff : ∀ κ (P P' : vProp) V,
    ▷ □ (∀ V', ⌜V ⊑ V'⌝ -∗ P V' ↔ P' V') -∗ &inat{κ}P V -∗ &inat{κ}P' V.
  Parameter inat_bor_share : ∀ E κ P V, &{κ}P V ={E}=∗ &inat{κ}P V.

  Parameter idx_bor_acc_weaksync : ∀ E q κ i P Vtok Vbor, ↑lftN ⊆ E →
    lft_ctx -∗ &{κ,i}P Vtok -∗ idx_bor_own i Vbor -∗ q.[κ] Vtok ={E}=∗
      ∃ V, ⌜V ⊑ Vbor ⊔ Vtok⌝ ∗ ▷ P V ∗
        (∀ Vtok', ⌜Vtok ⊑ Vtok'⌝ -∗ ▷ P (Vtok' ⊔ V)
                  ={E}=∗ idx_bor_own i (Vtok' ⊔ V) ∗ q.[κ] Vtok').
  Parameter idx_bor_atomic_acc : ∀ E κ i P V, ↑lftN ⊆ E →
    lft_ctx -∗ &{κ,i}P V -∗ idx_bor_own i V ={E,E∖↑lftN}=∗
      (∃ P', ▷ (P' ∧ P V) ∗ (▷ P' ={E∖↑lftN,E}=∗ idx_bor_own i V)) ∨
      (obj [†κ] ∗ |={E∖↑lftN,E}=> idx_bor_own i V).
  Parameter bor_acc_strong : ∀ E q κ P V, ↑lftN ⊆ E →
    lft_ctx -∗ &{κ}P V -∗ q.[κ] V ={E}=∗ ∃ κ', (κ ⊑ κ') V ∗ ▷ P V ∗
      ∀ (Q : vProp) V', ⌜V ⊑ V'⌝ -∗
         ▷ (∀ V'', ⌜V' ⊑ V''⌝ -∗ ▷ Q V'' -∗ obj [†κ'] ={∅}=∗ ▷ P V'') -∗ ▷ Q V'
         ={E}=∗ &{κ'}Q V' ∗ q.[κ] V'.
  Parameter bor_acc_atomic_strong : ∀ E κ P V, ↑lftN ⊆ E →
    lft_ctx -∗ &{κ}P V ={E,E∖↑lftN}=∗
      (∃ P' κ', (κ ⊑ κ') V ∗ ▷ (P' ∧ P V) ∗
         ∀ (Q : vProp) V', ⌜V ⊑ V'⌝ -∗
           ▷ (∀ V'', ⌜V' ⊑ V''⌝ -∗ ▷ Q V'' -∗ obj [†κ'] ={∅}=∗ ▷ P V'') -∗
           ▷ (P' ∧ Q V')
           ={E∖↑lftN,E}=∗ &{κ'}Q V') ∨
      (obj [†κ] ∗ |={E∖↑lftN,E}=> True).
  Parameter inat_bor_acc : ∀ E q κ P Vtok, ↑lftN ⊆ E →
    lft_ctx -∗ &inat{κ}P Vtok -∗ q.[κ] Vtok ={E,E∖↑lftN}=∗ ∃ Vb, ▷ P Vb ∗
      (∀ Vtok', ⌜Vtok ⊑ Vtok'⌝ -∗ ▷ P (Vtok' ⊔ Vb) ={E∖↑lftN,E}=∗ q.[κ] Vtok').
  Parameter inat_bor_acc_notok : ∀ E κ P V, ↑lftN ⊆ E →
    lft_ctx -∗ &inat{κ}P V ={E,E∖↑lftN}=∗
      (∃ P' Vb, ▷(P' ∧ P Vb) ∗ (▷P' ={E∖↑lftN,E}=∗ True)) ∨
      (obj [†κ] ∗ |={E∖↑lftN,E}=> True).

  (* Because Coq's module system is horrible, we have to repeat
     properties of lft_incl here unless we want to prove them twice
     (both here and in model.primitive) *)
  Parameter lft_intersect_acc : ∀ κ κ' q q' V, q.[κ] V -∗ q'.[κ'] V -∗
    ∃ q'', q''.[κ ⊓ κ'] V ∗ (∀ V', ⌜V ⊑ V'⌝ -∗ q''.[κ ⊓ κ'] V' -∗ q.[κ] V' ∗ q'.[κ'] V').
  Parameter lft_intersect_incl_l : ∀ κ κ' V, (κ ⊓ κ' ⊑ κ)%I V.
  Parameter lft_intersect_incl_r : ∀ κ κ' V, (κ ⊓ κ' ⊑ κ')%I V.
  Parameter lft_incl_refl : ∀ κ V, (κ ⊑ κ)%I V.
  Parameter lft_incl_trans : ∀ κ κ' κ'' V, (κ ⊑ κ') V -∗ (κ' ⊑ κ'') V -∗ (κ ⊑ κ'') V.
  Parameter lft_incl_glb : ∀ κ κ' κ'' V, (κ ⊑ κ') V -∗ (κ ⊑ κ'') V -∗ (κ ⊑ κ' ⊓ κ'') V.
  Parameter lft_intersect_mono : ∀ κ1 κ1' κ2 κ2' V,
    (κ1 ⊑ κ1') V -∗ (κ2 ⊑ κ2') V -∗ (κ1 ⊓ κ2 ⊑ κ1' ⊓ κ2') V.
  Parameter lft_incl_acc : ∀ E κ κ' q V,
    ↑lftN ⊆ E → (κ ⊑ κ') V -∗ q.[κ] V ={E}=∗
        ∃ q', q'.[κ'] V ∗ (∀ V', ⌜V ⊑ V'⌝ -∗ q'.[κ'] V' ={E}=∗ q.[κ] V').
  (* TODO JH : I am not able to make the inclusion VS for dead tokens
     return dead tokens at the same view, even if this should hold
     morally. Fortunately, it turns out we do never need it to use the
     same view, so we keep this weaker version that trade objective dead tokens.

     TODO : figure a way to get the right view. *)
  Parameter lft_incl_dead :
    ∀ E κ κ' V, ↑lftN ⊆ E → (κ ⊑ κ') V -∗ obj [†κ'] ={E}=∗ obj [†κ].
  Parameter lft_incl_intro : ∀ κ κ' V,
    □ ((∀ q V', ⌜V ⊑ V'⌝ -∗ q.[κ] V' ={↑lftN}=∗ ∃ q', q'.[κ'] V' ∗
              (∀ V'', ⌜V' ⊑ V''⌝ -∗ q'.[κ'] V'' ={↑lftN}=∗ q.[κ] V'')) ∗
       (obj [†κ'] ={↑lftN}=∗ obj [†κ])) -∗ (κ ⊑ κ') V.
  End properties.

  Parameter lftΣ : viewT → gFunctors.
  Global Declare Instance subG_lftPreG View Σ : subG (lftΣ View) Σ → lftPreG View Σ.

  Parameter lft_init : ∀ `{invG Σ, !lftPreG View Σ} E, ↑lftN ⊆ E →
    True ={E}=∗ ∃ _ : lftG View Σ, lft_ctx.
End lifetime_sig.
