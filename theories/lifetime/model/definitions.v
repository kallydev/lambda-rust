From iris.algebra Require Import csum auth frac gmap agree gset.
From iris.algebra Require Import csum auth frac agree gset.
From iris.base_logic Require Import big_op.
From iris.base_logic.lib Require Import boxes.
From lrust.lifetime Require Export lifetime_sig.
Set Default Proof Using "Type".
Import uPred.

Inductive bor_state :=
  | Bor_in
  | Bor_open (q : frac)
  | Bor_rebor (κ : lft).
Instance bor_state_eq_dec : EqDecision bor_state.
Proof. solve_decision. Defined.
Canonical bor_stateC := leibnizC bor_state.

Record lft_names := LftNames {
  bor_name : gname;
  cnt_name : gname;
  inh_name : gname
}.
Instance lft_names_eq_dec : EqDecision lft_names.
Proof. solve_decision. Defined.
Canonical lft_namesC := leibnizC lft_names.
Canonical coPsetC := leibnizC coPset.

Definition lft_stateR := prodR (optionR (csumR fracR unitR)) (agreeR coPsetC).
Definition alftUR := gmapUR atomic_lft lft_stateR.
Definition ilftUR := gmapUR lft (agreeR lft_namesC).
Definition borUR := gmapUR slice_name (prodR fracR (agreeR bor_stateC)).
Definition inhUR := gset_disjUR slice_name.

Class lftG Σ := LftG {
  lft_box :> boxG Σ;
  alft_inG :> inG Σ (authR alftUR);
  alft_name : gname;
  ilft_inG :> inG Σ (authR ilftUR);
  ilft_name : gname;
  lft_bor_inG :> inG Σ (authR borUR);
  lft_cnt_inG :> inG Σ (authR natUR);
  lft_inh_inG :> inG Σ (authR inhUR);
}.
Definition lftG' := lftG.

Class lftPreG Σ := LftPreG {
  lft_preG_box :> boxG Σ;
  alft_preG_inG :> inG Σ (authR alftUR);
  ilft_preG_inG :> inG Σ (authR ilftUR);
  lft_preG_bor_inG :> inG Σ (authR borUR);
  lft_preG_cnt_inG :> inG Σ (authR natUR);
  lft_preG_inh_inG :> inG Σ (authR inhUR);
}.
Definition lftPreG' := lftPreG.

Definition lftΣ : gFunctors :=
  #[ boxΣ; GFunctor (authR alftUR); GFunctor (authR ilftUR);
     GFunctor (authR borUR); GFunctor (authR natUR); GFunctor (authR inhUR) ].
Instance subG_lftPreG Σ :
  subG lftΣ Σ → lftPreG Σ.
Proof. solve_inG. Qed.

Definition bor_filled (s : bor_state) : bool :=
  match s with Bor_in => true | _ => false end.

Definition to_lft_stateR (x : bool * coPset) : lft_stateR :=
  (Some (if x.1 then Cinl 1%Qp else Cinr ()), to_agree (x.2)).
Definition to_alftUR : gmap atomic_lft (bool * coPset) → alftUR :=
  fmap to_lft_stateR.
Definition to_ilftUR : gmap lft lft_names → ilftUR := fmap to_agree.
Definition to_borUR : gmap slice_name bor_state → borUR :=
  fmap ((1%Qp,) ∘ to_agree).

Section defs.
  Context `{invG Σ, lftG Σ}.

  Definition lft_tok (q : Qp) (κ : lft) (E : coPset) : iProp Σ :=
    (⌜E ⊥ ↑lftN⌝ ∗
     [∗ mset] Λ ∈ κ,
         ∃ E', ⌜E ⊆ E'⌝ ∗
                own alft_name (◯ {[ Λ := (Some (Cinl q), to_agree E') ]}))%I.

  Definition lft_dead (κ : lft) : iProp Σ :=
    (∃ Λ E, ⌜Λ ∈ κ⌝ ∗ own alft_name (◯ {[ Λ := (Some (Cinr ()), to_agree E) ]}))%I.

  Definition own_alft_auth (A : gmap atomic_lft (bool * coPset)) : iProp Σ :=
    own alft_name (● to_alftUR A).
  Definition own_ilft_auth (I : gmap lft lft_names) : iProp Σ :=
    own ilft_name (● to_ilftUR I).

  Definition own_bor (κ : lft)
      (x : authR borUR) : iProp Σ :=
    (∃ γs,
      own ilft_name (◯ {[ κ := to_agree γs ]}) ∗
      own (bor_name γs) x)%I.

  Definition own_cnt (κ : lft) (x : authR natUR) : iProp Σ :=
    (∃ γs,
      own ilft_name (◯ {[ κ := to_agree γs ]}) ∗
      own (cnt_name γs) x)%I.

  Definition own_inh (κ : lft) (x : authR inhUR) : iProp Σ :=
    (∃ γs,
      own ilft_name (◯ {[ κ := to_agree γs ]}) ∗
      own (inh_name γs) x)%I.

  Definition bor_cnt (κ : lft) (s : bor_state) : iProp Σ :=
    match s with
    | Bor_in => True
    | Bor_open q => lft_tok q κ ∅
    | Bor_rebor κ' => ⌜κ ⊂ κ'⌝ ∗ own_cnt κ' (◯ 1)
    end%I.

  Definition lft_bor_alive (κ : lft) (Pi : iProp Σ) : iProp Σ :=
    (∃ B : gmap slice_name bor_state,
      box borN (bor_filled <$> B) Pi ∗
      own_bor κ (● to_borUR B) ∗
      [∗ map] s ∈ B, bor_cnt κ s)%I.

  Definition lft_bor_dead (κ : lft) : iProp Σ :=
     (∃ (B: gset slice_name) (Pb : iProp Σ),
       own_bor κ (● to_gmap (1%Qp, to_agree Bor_in) B) ∗
       box borN (to_gmap false B) Pb)%I.

   Definition lft_inh (κ : lft) (s : bool) (Pi : iProp Σ) : iProp Σ :=
     (∃ E : gset slice_name,
       own_inh κ (● GSet E) ∗
       box inhN (to_gmap s E) Pi)%I.

   Section lft_inv_alive.
     Context (A : gmap atomic_lft (bool * coPset))
             (κ : lft) (lft_inv_alive : ∀ κ', κ' ⊂ κ → iProp Σ).

     Definition lft_vs_inv_go (I : gmap lft lft_names) : iProp Σ :=
       (lft_bor_dead κ ∗
         own_ilft_auth I ∗
         [∗ set] κ' ∈ dom _ I, ∀ Hκ : κ' ⊂ κ, lft_inv_alive κ' Hκ)%I.

     Definition lft_vs_go (Pb Pi : iProp Σ) : iProp Σ :=
       (∃ n : nat,
         own_cnt κ (● n) ∗
         ∀ (I : gmap lft lft_names) E,
           ⌜∀ E', (∀ Λ b EΛ, Λ ∈ κ → A !! Λ = Some (b, EΛ) → E' ⊆ EΛ) → E' ⊆ E⌝ -∗
           lft_vs_inv_go I -∗ ▷ Pb -∗ lft_dead κ
             ={E ∪ ↑borN}=∗
           lft_vs_inv_go I ∗ ▷ Pi ∗ own_cnt κ (◯ n))%I.

     Definition lft_inv_alive_go : iProp Σ :=
       (∃ Pb Pi,
         lft_bor_alive κ Pb ∗
         lft_vs_go Pb Pi ∗
         lft_inh κ false Pi)%I.
  End lft_inv_alive.

  Definition lft_inv_alive (A : gmap atomic_lft (bool * coPset)) (κ : lft) : iProp Σ :=
    Fix_F _ (lft_inv_alive_go A) (gmultiset_wf κ).
  Definition lft_vs_inv (A : gmap atomic_lft (bool * coPset)) (κ : lft)
                        (I : gmap lft lft_names) : iProp Σ :=
    lft_vs_inv_go κ (λ κ' _, lft_inv_alive A κ') I.
  Definition lft_vs (A : gmap atomic_lft (bool * coPset)) (κ : lft)
                    (Pb Pi : iProp Σ) : iProp Σ :=
    lft_vs_go A κ (λ κ' _, lft_inv_alive A κ') Pb Pi.

  Definition lft_inv_dead (κ : lft) : iProp Σ :=
    (∃ Pi,
      lft_bor_dead κ ∗
      own_cnt κ (● 0) ∗
      lft_inh κ true Pi)%I.

  Definition lft_alive_in (A : gmap atomic_lft (bool * coPset)) (κ : lft) : Prop :=
    ∀ Λ : atomic_lft, Λ ∈ κ → ∃ E, A !! Λ = Some (true, E).
  Definition lft_dead_in (A : gmap atomic_lft (bool * coPset)) (κ : lft) : Prop :=
    ∃ (Λ : atomic_lft) (E : coPset), Λ ∈ κ ∧ A !! Λ = Some (false, E).

  Definition lft_inv (A : gmap atomic_lft (bool * coPset)) (κ : lft) : iProp Σ :=
    (lft_inv_alive A κ ∗ ⌜lft_alive_in A κ⌝ ∨
     lft_inv_dead κ ∗ ⌜lft_dead_in A κ⌝)%I.

  Definition lfts_inv : iProp Σ :=
    (∃ (A : gmap atomic_lft (bool * coPset)) (I : gmap lft lft_names),
      own_alft_auth A ∗
      own_ilft_auth I ∗
      [∗ set] κ ∈ dom _ I, lft_inv A κ)%I.

  Definition lft_ctx : iProp Σ := inv mgmtN lfts_inv.

  Definition lft_incl (κ κ' : lft) : iProp Σ :=
    (□ ((∀ q E, lft_tok q κ E ={↑lftN}=∗ ∃ q',
                 lft_tok q' κ' E ∗ (lft_tok q' κ' E ={↑lftN}=∗ lft_tok q κ E)) ∗
        (lft_dead κ' ={↑lftN}=∗ lft_dead κ)))%I.

  Definition bor_idx := (lft * slice_name)%type.

  Definition idx_bor_own (q : frac) (i : bor_idx) : iProp Σ :=
    own_bor (i.1) (◯ {[ i.2 := (q, to_agree Bor_in) ]}).
  Definition idx_bor (κ : lft) (i : bor_idx) (P : iProp Σ) : iProp Σ :=
    (lft_incl κ (i.1) ∗ ∃ P', ▷ □ (P' ↔ P) ∗ slice borN (i.2) P')%I.
  Definition raw_bor (κ : lft) (P : iProp Σ) : iProp Σ :=
    (∃ s : slice_name, idx_bor_own 1 (κ, s) ∗ ∃ P', ▷ □ (P' ↔ P) ∗ slice borN s P')%I.
  Definition bor (κ : lft) (P : iProp Σ) : iProp Σ :=
    (∃ κ', lft_incl κ κ' ∗ raw_bor κ' P)%I.
End defs.

Instance: Params (@lft_bor_alive) 4.
Instance: Params (@lft_inh) 5.
Instance: Params (@lft_vs) 4.
Instance idx_bor_params : Params (@idx_bor) 5.
Instance raw_bor_params : Params (@raw_bor) 4.
Instance bor_params : Params (@bor) 4.

Notation "q .[ κ , E ]" := (lft_tok q κ E)
    (format "q .[ κ , E ]", at level 0) : uPred_scope.
Notation "[† κ ]" := (lft_dead κ) (format "[† κ ]"): uPred_scope.

Notation "&{ κ } P" := (bor κ P)
  (format "&{ κ }  P", at level 20, right associativity) : uPred_scope.
Notation "&{ κ , i } P" := (idx_bor κ i P)
  (format "&{ κ , i }  P", at level 20, right associativity) : uPred_scope.

Infix "⊑" := lft_incl (at level 70) : uPred_scope.

(* TODO: Making all these things opaque is rather annoying, we should
   find a way to avoid it, or *at least*, to avoid having to manually unfold
   this because iDestruct et al don't look through these names any more. *)
Typeclasses Opaque lft_tok lft_dead bor_cnt lft_bor_alive lft_bor_dead
  lft_inh lft_inv_alive lft_vs_inv lft_vs lft_inv_dead lft_inv lft_incl
  idx_bor_own idx_bor raw_bor bor.

Section basic_properties.
Context `{invG Σ, lftG Σ}.
Implicit Types κ : lft.

(* Unfolding lemmas *)
Lemma lft_vs_inv_go_ne κ f f' I n :
  (∀ κ' (Hκ : κ' ⊂ κ), f κ' Hκ ≡{n}≡ f' κ' Hκ) →
  lft_vs_inv_go κ f I ≡{n}≡ lft_vs_inv_go κ f' I.
Proof.
  intros Hf. apply sep_ne, sep_ne, big_opS_ne=> // κ'.
  by apply forall_ne=> Hκ.
Qed.

Lemma lft_vs_go_ne κ f f' A A' Pb Pb' Pi Pi' n :
  (∀ κ' (Hκ : κ' ⊂ κ), f κ' Hκ ≡{n}≡ f' κ' Hκ) →
  (∀ Λ, Λ ∈ κ → A !! Λ = A' !! Λ) →
  Pb ≡{n}≡ Pb' → Pi ≡{n}≡ Pi' →
  lft_vs_go A κ f Pb Pi ≡{n}≡ lft_vs_go A' κ f' Pb' Pi'.
Proof.
  intros Hf HA HPb HPi. apply exist_ne=> n'.
  apply sep_ne, forall_ne=> // I. apply forall_ne=> E.
  apply wand_ne; last (rewrite lft_vs_inv_go_ne //; solve_proper).
  apply equiv_dist, pure_iff, base.forall_proper=>E'. split; intros HE HE';
  apply HE; intros; eapply HE'; rewrite // -?HA // HA //.
Qed.

Lemma lft_inv_alive_go_ne κ f f' A A' n :
  (∀ κ' (Hκ : κ' ⊂ κ), f κ' Hκ ≡{n}≡ f' κ' Hκ) →
  (∀ Λ, Λ ∈ κ → A !! Λ = A' !! Λ) →
  lft_inv_alive_go A κ f ≡{n}≡ lft_inv_alive_go A' κ f'.
Proof.
  intros Hf HA. apply exist_ne=> Pb; apply exist_ne=> Pi. by rewrite lft_vs_go_ne.
Qed.

Lemma lft_inv_alive_unfold A κ :
  lft_inv_alive A κ ⊣⊢ ∃ Pb Pi,
    lft_bor_alive κ Pb ∗ lft_vs A κ Pb Pi ∗ lft_inh κ false Pi.
Proof.
  apply equiv_dist=> n. rewrite /lft_inv_alive -Fix_F_eq.
  eapply lft_inv_alive_go_ne=> // κ' Hκ.
  apply (Fix_F_proper _ (λ _, dist n)). eauto using lft_inv_alive_go_ne.
Qed.
Lemma lft_vs_inv_unfold A κ (I : gmap lft lft_names) :
  lft_vs_inv A κ I ⊣⊢ lft_bor_dead κ ∗
    own_ilft_auth I ∗
    [∗ set] κ' ∈ dom _ I, ⌜κ' ⊂ κ⌝ → lft_inv_alive A κ'.
Proof.
  rewrite /lft_vs_inv /lft_vs_inv_go. by setoid_rewrite pure_impl_forall.
Qed.
Lemma lft_vs_unfold A κ Pb Pi :
  lft_vs A κ Pb Pi ⊣⊢ ∃ n : nat,
    own_cnt κ (● n) ∗
    ∀ (I : gmap lft lft_names) (E : coPset),
      ⌜∀ E', (∀ Λ b EΛ, Λ ∈ κ → A !! Λ = Some (b, EΛ) → E' ⊆ EΛ) → E' ⊆ E⌝ -∗
      lft_vs_inv A κ I -∗ ▷ Pb -∗ lft_dead κ ={E ∪ ↑borN}=∗
      lft_vs_inv A κ I ∗ ▷ Pi ∗ own_cnt κ (◯ n).
Proof. done. Qed.

Lemma lft_inv_alive_A_proper A A' κ :
  (∀ Λ, Λ ∈ κ → A !! Λ = A' !! Λ) → lft_inv_alive A κ ≡ lft_inv_alive A' κ.
Proof.
  intros HA. apply equiv_dist=>n. unfold lft_inv_alive.
  generalize (gmultiset_wf κ). revert κ HA. fix IH 3. intros ?? []. simpl.
  apply lft_inv_alive_go_ne, HA. intros κ' [Hκ ?]. apply IH.
  intros. by eapply HA, gmultiset_elem_of_subseteq.
Qed.

Global Instance lft_tok_mono q κ : Proper (flip (⊆) ==> (⊢)) (lft_tok q κ).
Proof.
  intros E E' ?. rewrite /lft_tok. do 2 f_equiv; intros ?; first set_solver.
  apply exist_mono=>F. (do 2 f_equiv)=>?. set_solver.
Qed.

Global Instance lft_tok_mono_flip q κ : Proper ((⊆) ==> flip (⊢)) (lft_tok q κ).
Proof. intros ??. apply lft_tok_mono. Qed.

Global Instance own_bor_proper κ : Proper ((≡) ==> (≡)) (own_bor κ).
Proof. solve_proper. Qed.
Global Instance own_cnt_proper κ : Proper ((≡) ==> (≡)) (own_cnt κ).
Proof. solve_proper. Qed.
Global Instance own_inh_proper κ : Proper ((≡) ==> (≡)) (own_inh κ).
Proof. solve_proper. Qed.

Global Instance lft_bor_alive_ne κ n : Proper (dist n ==> dist n) (lft_bor_alive κ).
Proof. solve_proper. Qed.
Global Instance lft_bor_alive_proper κ : Proper ((≡) ==> (≡)) (lft_bor_alive κ).
Proof. apply (ne_proper _). Qed.

Global Instance lft_inh_ne κ s n : Proper (dist n ==> dist n) (lft_inh κ s).
Proof. solve_proper. Qed.
Global Instance lft_inh_proper κ s : Proper ((≡) ==> (≡)) (lft_inh κ s).
Proof. apply (ne_proper _). Qed.

Global Instance lft_vs_ne A κ n :
  Proper (dist n ==> dist n ==> dist n) (lft_vs A κ).
Proof. intros P P' HP Q Q' HQ. by apply lft_vs_go_ne. Qed.
Global Instance lft_vs_proper κ A : Proper ((≡) ==> (≡) ==> (≡)) (lft_vs A κ).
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
Global Instance lft_tok_timeless q κ E : TimelessP q.[κ,E].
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
