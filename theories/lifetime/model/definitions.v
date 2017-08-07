From iris.algebra Require Import csum auth frac gmap agree gset.
From iris.base_logic Require Import big_op.
From lrust.lifetime.model Require Import boxes view_cmra.
From lrust.lifetime Require Export lifetime_sig.
Set Default Proof Using "Type".
Import uPred.
Implicit Types View : viewT.

Definition borN : namespace := lftN .@ "bor".
Definition inhN : namespace := lftN .@ "inh".
Definition mgmtN : namespace := lftN .@ "mgmt".

Definition atomic_lft := positive.
(* HACK : We need to make sure this is not in the top-level context,
   so that it does not conflict with the *definition* of [lft] that we
   use in lifetime.v. *)
Module Export lft_notation.
  Notation lft := (gmultiset atomic_lft).
End lft_notation.

Definition static : lft := (∅ : gmultiset _).
Instance lft_intersect : Meet lft := union.

Section bor_state.
  Context {View} {Σ : gFunctors}.

  Inductive bor_state :=
    | Bor_in (V : View)
    | Bor_open (q : frac) (V : View)
    | Bor_rebor (κ : lft).
  Inductive bor_state_equiv : Equiv bor_state :=
    | Bor_in_equiv (V1 V2 : View) : V1 ≡ V2 → Bor_in V1 ≡ Bor_in V2
    | Bor_open_equiv q (V1 V2 : View) : V1 ≡ V2 → Bor_open q V1 ≡ Bor_open q V2
    | Bor_rebor_equiv κ : Bor_rebor κ ≡ Bor_rebor κ.
  Existing Instance bor_state_equiv.

  Global Instance Bor_in_proper: Proper ((≡) ==> (≡)) Bor_in.
  Proof. by constructor. Qed.
  Global Instance Bor_open_proper κ: Proper ((≡) ==> (≡)) (Bor_open κ).
  Proof. by constructor. Qed.
  Instance bor_state_equivalence : @Equivalence bor_state (≡).
  Proof.
    constructor.
    - intros []; by constructor.
    - intros ??[]; by constructor.
    - intros ???[]H23; inversion_clear H23; constructor; by etrans.
  Qed.
  Canonical bor_stateC := discreteC bor_state.
End bor_state.

Arguments bor_state : clear implicits.
Arguments bor_stateC : clear implicits.

Record lft_names := LftNames {
  bor_name : gname;
  cnt_name : gname;
  inh_name : gname
}.
Canonical lft_namesC := leibnizC lft_names.

Definition lft_stateR View := csumR (prodR fracR (viewR View)) (agreeR View).
Definition alftUR View := gmapUR atomic_lft (lft_stateR View).
Definition ilftUR := gmapUR lft (agreeR lft_namesC).
Definition borUR View := gmapUR slice_name (prodR fracR (agreeR (bor_stateC View))).
Definition inhUR := gset_disjUR slice_name.

Class lftG View Σ := LftG {
  lft_box :> boxG View Σ;
  alft_inG :> inG Σ (authR (alftUR View));
  alft_name : gname;
  ilft_inG :> inG Σ (authR ilftUR);
  ilft_name : gname;
  lft_bor_inG :> inG Σ (authR (borUR View));
  lft_cnt_inG :> inG Σ (authR natUR);
  lft_inh_inG :> inG Σ (authR inhUR);
}.
Definition lftG' := lftG.

Class lftPreG View Σ := LftPreG {
  lft_preG_box :> boxG View Σ;
  alft_preG_inG :> inG Σ (authR (alftUR View));
  ilft_preG_inG :> inG Σ (authR ilftUR);
  lft_preG_bor_inG :> inG Σ (authR (borUR View));
  lft_preG_cnt_inG :> inG Σ (authR natUR);
  lft_preG_inh_inG :> inG Σ (authR inhUR);
}.
Definition lftPreG' := lftPreG.

Definition lftΣ View : gFunctors :=
  #[ boxΣ View; GFunctor (authR (alftUR View)); GFunctor (authR ilftUR);
     GFunctor (authR (borUR View)); GFunctor (authR natUR); GFunctor (authR inhUR) ].
Instance subG_lftPreG :
  subG (lftΣ View) Σ → lftPreG View Σ.
Proof. solve_inG. Qed.

Definition bor_filled {View} (s : bor_state View) : option View :=
  match s with Bor_in V => Some V | _ => None end.

Definition to_lft_stateR {View} (bV : bool * View) : lft_stateR View :=
  if bV.1 then Cinl (1%Qp, bV.2) else Cinr $ to_agree $ bV.2.
Definition to_alftUR {View} : gmap atomic_lft (bool * View) → alftUR View :=
  fmap to_lft_stateR.
Definition to_ilftUR : gmap lft lft_names → ilftUR := fmap to_agree.
Definition to_borUR {View} : gmap slice_name (bor_state View) → borUR View :=
  fmap ((1%Qp,) ∘ to_agree).

Section defs.
  Context `{invG Σ, lftG View Σ}.

  Local Notation vProp := (vProp View Σ).
  Local Notation iProp := (iProp Σ).

  Program Definition lft_tok (q : Qp) (κ : lft) : vProp := λ V,
    (∃ V', ⌜V' ⊑ V⌝ ∗ [∗ mset] Λ ∈ κ, own alft_name (◯ {[ Λ := Cinl (q, V') ]}))%I.
  Next Obligation. solve_proper. Qed.

  Program Definition lft_dead (κ : lft) : vProp := λ V,
    (∃ V', ⌜V' ⊑ V⌝ ∗ ∃ Λ, ⌜Λ ∈ κ⌝ ∗ own alft_name (◯ {[ Λ := Cinr (to_agree V') ]}))%I.
  Next Obligation. solve_proper. Qed.

  Definition own_alft_auth (A : gmap atomic_lft (bool * View)) : iProp :=
    own alft_name (● to_alftUR A).
  Definition own_ilft_auth (I : gmap lft lft_names) : iProp :=
    own ilft_name (● to_ilftUR I).

  Definition own_bor (κ : lft) (x : authR (borUR View)) : iProp :=
    (∃ γs,
      own ilft_name (◯ {[ κ := to_agree γs ]}) ∗
      own (bor_name γs) x)%I.

  Definition own_cnt (κ : lft) (x : authR natUR) : iProp :=
    (∃ γs,
      own ilft_name (◯ {[ κ := to_agree γs ]}) ∗
      own (cnt_name γs) x)%I.

  Definition own_inh (κ : lft) (x : authR inhUR) : iProp :=
    (∃ γs,
      own ilft_name (◯ {[ κ := to_agree γs ]}) ∗
      own (inh_name γs) x)%I.

  Definition bor_cnt (κ : lft) (Vκ : View) (s : bor_state View) : iProp :=
    match s with
    | Bor_in V => ⌜V ⊑ Vκ⌝
    | Bor_open q V => lft_tok q κ V
    | Bor_rebor κ' => ⌜κ ⊂ κ'⌝ ∗ own_cnt κ' (◯ 1)
    end%I.

  Definition lft_bor_alive (κ : lft) (Vκ : View) (Pi : vProp) : iProp :=
    (∃ B : gmap slice_name (bor_state View),
      box borN (bor_filled <$> B) Pi ∗
      own_bor κ (● to_borUR B) ∗
      [∗ map] s ∈ B, bor_cnt κ Vκ s)%I.

  Definition lft_bor_dead (κ : lft) : iProp :=
    (∃ (B: gmap slice_name View) (Pb : vProp),
       own_bor κ (● ((λ V, (1%Qp, to_agree (Bor_in V))) <$> B)) ∗
       box borN (const None <$> B) Pb)%I.

   Definition lft_inh (κ : lft) (s : option View) (Pi : vProp) : iProp :=
     (∃ E : gset slice_name,
       own_inh κ (● GSet E) ∗
       box inhN (to_gmap s E) Pi)%I.

   (* FIXME : I know the view are wrong here. I need to go in the
      proofs to see what should be used.  *)
   Definition lft_vs_inv_go (κ : lft) (lft_inv_alive : ∀ κ', κ' ⊂ κ → View → iProp)
       (V : View) (I : gmap lft lft_names) : iProp :=
     (lft_bor_dead κ ∗
       own_ilft_auth I ∗
       [∗ set] κ' ∈ dom _ I, ∀ Hκ : κ' ⊂ κ, lft_inv_alive κ' Hκ V)%I.

   Definition lft_vs_go (κ : lft) (lft_inv_alive : ∀ κ', κ' ⊂ κ → View → iProp)
              (Vκ : View) (Pb Pi : vProp) : iProp :=
     (∃ n : nat,
       own_cnt κ (● n) ∗
       ∀ (I : gmap lft lft_names) (V : View), ⌜Vκ ⊑ V⌝ -∗
         lft_vs_inv_go κ lft_inv_alive V I -∗ ▷ Pb V -∗ lft_dead κ V
           ={↑borN}=∗
         lft_vs_inv_go κ lft_inv_alive V I ∗ ▷ Pi V ∗ own_cnt κ (◯ n))%I.

  Definition lft_inv_alive_go (κ : lft) (lft_inv_alive : ∀ κ', κ' ⊂ κ → View → iProp)
             (Vκ : View) : iProp :=
    (∃ Pb Pi,
      lft_bor_alive κ Vκ Pb ∗
      lft_vs_go κ lft_inv_alive Vκ Pb Pi ∗
      lft_inh κ None Pi)%I.

  Definition lft_inv_alive (κ : lft) (Vκ : View) : iProp :=
    Fix_F _ lft_inv_alive_go (gmultiset_wf κ) Vκ.
  Definition lft_vs_inv (κ : lft) (V : View) (I : gmap lft lft_names) : iProp :=
    lft_vs_inv_go κ (λ κ' _, lft_inv_alive κ') V I.
  Definition lft_vs (κ : lft) (Vκ : View) (Pb Pi : vProp) : iProp :=
    lft_vs_go κ (λ κ' _, lft_inv_alive κ') Vκ Pb Pi.

  Definition lft_inv_dead (κ : lft) (Vκ : View) : iProp :=
    (∃ Pi,
      lft_bor_dead κ ∗
      own_cnt κ (● 0) ∗
      lft_inh κ (Some Vκ) Pi)%I.

  Definition lft_has_view (A : gmap atomic_lft (bool * View)) (κ : lft) (Vκ : View) :=
    ∀ Λ : atomic_lft, Λ ∈ κ → from_option ((Vκ ⊑) ∘ snd) False (A !! Λ).
  Definition lft_alive_in (A : gmap atomic_lft (bool * View)) (κ : lft) : Prop :=
    ∀ Λ : atomic_lft, Λ ∈ κ → from_option (Is_true ∘ fst) False (A !! Λ).
  Definition lft_dead_in (A : gmap atomic_lft (bool * View)) (κ : lft) : Prop :=
    ∃ (Λ : atomic_lft) V, Λ ∈ κ ∧ A !! Λ = Some (false, V).

  Definition lft_inv (A : gmap atomic_lft (bool * View)) (κ : lft) : iProp :=
    (∃ Vκ, ⌜lft_has_view A κ Vκ⌝ ∗
       (lft_inv_alive κ Vκ ∗ ⌜lft_alive_in A κ⌝ ∨
        lft_inv_dead κ Vκ ∗ ⌜lft_dead_in A κ⌝))%I.

  Definition lfts_inv : iProp :=
    (∃ (A : gmap atomic_lft (bool * View)) (I : gmap lft lft_names),
      own_alft_auth A ∗
      own_ilft_auth I ∗
      [∗ set] κ ∈ dom _ I, lft_inv A κ)%I.

  Definition lft_ctx : iProp := inv mgmtN lfts_inv.

  Definition lft_incl (κ κ' : lft) : iProp :=
    (□ ((∀ q V, lft_tok q κ V ={↑lftN}=∗ ∃ q',
       lft_tok q' κ' V ∗ (∀ V', ⌜V ⊑ V'⌝ -∗ lft_tok q' κ' V' ={↑lftN}=∗ lft_tok q κ V')) ∗
        (∀ V, lft_dead κ' V ={↑lftN}=∗ lft_dead κ V)))%I.

  Definition bor_idx := (lft * slice_name)%type.

  Program Definition idx_bor_own (q : frac) (i : bor_idx) : vProp := λ V,
    (∃ V', ⌜V' ⊑ V⌝ ∗ own_bor (i.1) (◯ {[ i.2 := (q, to_agree (Bor_in V')) ]}))%I.
  Next Obligation. solve_proper. Qed.

  Program Definition idx_bor (κ : lft) (i : bor_idx) (P : vProp) : vProp :=
    λ V, (lft_incl κ (i.1) ∗
      ∃ (P' : vProp), ▷ □ (∀ V', ⌜V ⊑ V'⌝ -∗ P' V' ↔ P V') ∗ slice borN (i.2) P')%I.
  Next Obligation. solve_proper. Qed.

  Program Definition raw_bor (κ : lft) (P : vProp) : vProp := λ V,
    (∃ s : slice_name, idx_bor_own 1 (κ, s) V ∗
       ∃ (P' : vProp), ▷ □ (∀ V', ⌜V ⊑ V'⌝ -∗ P' V' ↔ P V') ∗ slice borN s P')%I.
  Next Obligation. solve_proper. Qed.

  Program Definition bor (κ : lft) (P : vProp) : vProp := λ V,
    (∃ κ', lft_incl κ κ' ∗ raw_bor κ' P V)%I.
  Next Obligation. solve_proper. Qed.
End defs.

Instance: Params (@lft_bor_alive) 5.
Instance: Params (@lft_inh) 6.
Instance: Params (@lft_vs) 5.
Instance: Params (@idx_bor) 6.
Instance: Params (@raw_bor) 5.
Instance: Params (@bor) 5.

Notation "q .[ κ ]" := (lft_tok q κ)
    (format "q .[ κ ]", at level 0) : uPred_scope.
Notation "[† κ ]" := (lft_dead κ) (format "[† κ ]"): uPred_scope.

Notation "&{ κ }" := (bor κ) (format "&{ κ }") : uPred_scope.
Notation "&{ κ , i }" := (idx_bor κ i) (format "&{ κ , i }") : uPred_scope.

Infix "⊑" := lft_incl (at level 70) : uPred_scope.

(* TODO: Making all these things opaque is rather annoying, we should
   find a way to avoid it, or *at least*, to avoid having to manually unfold
   this because iDestruct et al don't look through these names any more. *)
Typeclasses Opaque lft_tok lft_dead bor_cnt lft_bor_alive lft_bor_dead
  lft_inh lft_inv_alive lft_vs_inv lft_vs lft_inv_dead lft_inv lft_incl
  idx_bor_own idx_bor raw_bor bor.

Section basic_properties.
Context `{invG Σ, lftG View Σ}.
Implicit Types κ : lft.

(* Unfolding lemmas *)
Lemma lft_vs_inv_go_ne κ (f f' : ∀ κ', κ' ⊂ κ → View → iProp Σ) V I n :
  (∀ κ' (Hκ : κ' ⊂ κ) V, f κ' Hκ V ≡{n}≡ f' κ' Hκ V) →
  lft_vs_inv_go κ f V I ≡{n}≡ lft_vs_inv_go κ f' V I.
Proof.
  intros Hf. apply sep_ne, sep_ne, big_opS_ne=> // κ'.
  by apply forall_ne=> Hκ.
Qed.

Lemma lft_vs_go_ne κ (f f' : ∀ κ', κ' ⊂ κ → View → iProp Σ) V Pb Pb' Pi Pi' n :
  (∀ κ' (Hκ : κ' ⊂ κ) V, f κ' Hκ V ≡{n}≡ f' κ' Hκ V) →
  Pb ≡{n}≡ Pb' → Pi ≡{n}≡ Pi' →
  lft_vs_go κ f V Pb Pi ≡{n}≡ lft_vs_go κ f' V Pb' Pi'.
Proof.
  intros Hf HPb HPi. unfold lft_vs_go.
  by repeat (rewrite lft_vs_inv_go_ne // || f_equiv).
Qed.

Lemma lft_inv_alive_go_ne κ (f f' : ∀ κ', κ' ⊂ κ → View → iProp Σ) n V :
  (∀ κ' (Hκ : κ' ⊂ κ) V, f κ' Hκ V ≡{n}≡ f' κ' Hκ V) →
  lft_inv_alive_go κ f V ≡{n}≡ lft_inv_alive_go κ f' V.
Proof.
  intros Hf. apply exist_ne=> Pb; apply exist_ne=> Pi. by rewrite lft_vs_go_ne.
Qed.

Lemma lft_inv_alive_unfold κ V :
  lft_inv_alive κ V ⊣⊢ ∃ Pb Pi,
    lft_bor_alive κ V Pb ∗ lft_vs κ V Pb Pi ∗ lft_inh κ None Pi.
Proof.
  apply equiv_dist=> n. rewrite /lft_inv_alive -Fix_F_eq.
  apply lft_inv_alive_go_ne=> κ' Hκ V'.
  apply (Fix_F_proper _ (λ _, pointwise_relation _ (dist n))).
  unfold pointwise_relation. auto using lft_inv_alive_go_ne.
Qed.
Lemma lft_vs_inv_unfold κ (I : gmap lft lft_names) V :
  lft_vs_inv κ V I ⊣⊢ lft_bor_dead κ ∗
    own_ilft_auth I ∗
    [∗ set] κ' ∈ dom _ I, ⌜κ' ⊂ κ⌝ → lft_inv_alive κ' V.
Proof.
  rewrite /lft_vs_inv /lft_vs_inv_go. by setoid_rewrite pure_impl_forall.
Qed.
Lemma lft_vs_unfold κ Vκ Pb Pi :
  lft_vs κ Vκ Pb Pi ⊣⊢ ∃ n : nat,
    own_cnt κ (● n) ∗
    ∀ (I : gmap lft lft_names) V, ⌜Vκ ⊑ V⌝ -∗
      lft_vs_inv κ V I -∗ ▷ Pb V -∗ lft_dead κ V ={↑borN}=∗
      lft_vs_inv κ V I ∗ ▷ Pi V ∗ own_cnt κ (◯ n).
Proof. done. Qed.

Global Instance own_bor_proper κ : Proper ((≡) ==> (≡)) (own_bor κ).
Proof. solve_proper. Qed.
Global Instance own_cnt_proper κ : Proper ((≡) ==> (≡)) (own_cnt κ).
Proof. solve_proper. Qed.
Global Instance own_inh_proper κ : Proper ((≡) ==> (≡)) (own_inh κ).
Proof. solve_proper. Qed.

Global Instance bor_cnt_ne κ : NonExpansive2 (bor_cnt κ).
Proof.
  unfold bor_cnt. move=>??? /timeless_iff EQ ???.
  f_equiv; rewrite H1; by solve_proper.
Qed.
Global Instance bor_cnt_proper κ : Proper ((≡) ==> (≡) ==> (≡)) (bor_cnt κ).
Proof. apply ne_proper_2, _. Qed.

Global Instance lft_bor_alive_ne κ : NonExpansive2 (lft_bor_alive κ).
Proof. solve_proper. Qed.
Global Instance lft_bor_alive_proper κ : Proper ((≡) ==> (≡) ==> (≡)) (lft_bor_alive κ).
Proof. apply ne_proper_2, _. Qed.

Global Instance lft_inh_ne κ s : NonExpansive (lft_inh κ s).
Proof. solve_proper. Qed.
Global Instance lft_inh_proper κ s : Proper ((≡) ==> (≡)) (lft_inh κ s).
Proof. apply (ne_proper _). Qed.

Global Instance lft_vs_ne κ n :
  Proper ((≡) ==> dist n ==> dist n ==> dist n) (lft_vs κ).
Proof. intros P P' HP Q Q' HQ ???. by apply lft_vs_go_ne. Qed.
Global Instance lft_vs_proper κ : Proper ((≡) ==> (≡) ==> (≡)) (lft_vs κ).
Proof. apply (ne_proper_2 _). Qed.

Global Instance idx_bor_ne κ i n : Proper (dist n ==> dist n) (idx_bor κ i).
Proof. solve_proper. Qed.
Global Instance idx_bor_contractive κ i : Contractive (idx_bor κ i).
Proof. solve_contractive. Qed.
Global Instance idx_bor_proper κ i : Proper ((≡) ==> (≡)) (idx_bor κ i).
Proof. apply (ne_proper _). Qed.

Global Instance raw_bor_ne i n : Proper (dist n ==> dist n) (raw_bor i).
Proof. solve_proper. Qed.
Global Instance raw_bor_contractive i : Contractive (raw_bor i).
Proof. solve_contractive. Qed.
Global Instance raw_bor_proper i : Proper ((≡) ==> (≡)) (raw_bor i).
Proof. apply (ne_proper _). Qed.

Global Instance bor_ne κ n : Proper (dist n ==> dist n) (bor κ).
Proof. solve_proper. Qed.
Global Instance bor_contractive κ : Contractive (bor κ).
Proof. solve_contractive. Qed.
Global Instance bor_proper κ : Proper ((≡) ==> (≡)) (bor κ).
Proof. apply (ne_proper _). Qed.

(*** PersistentP and TimelessP and instances  *)
Global Instance lft_tok_timeless q κ : TimelessP q.[κ].
Proof. rewrite /lft_tok. apply _. Qed.

Global Instance lft_dead_persistent κ : PersistentP [†κ].
Proof. rewrite /lft_dead. apply _. Qed.
Global Instance lft_dead_timeless κ : TimelessP [†κ].
Proof. rewrite /lft_dead. apply _. Qed.

Global Instance lft_incl_persistent κ κ' : PersistentP (κ ⊑ κ').
Proof. rewrite /lft_incl. apply _. Qed.

Global Instance idx_bor_persistent κ i P : PersistentP (&{κ,i} P).
Proof. rewrite /idx_bor. apply _. Qed.
Global Instance idx_bor_own_timeless q i : TimelessP (idx_bor_own q i).
Proof. rewrite /idx_bor_own. apply _. Qed.

Global Instance lft_ctx_persistent : PersistentP lft_ctx.
Proof. rewrite /lft_ctx. apply _. Qed.
End basic_properties.
