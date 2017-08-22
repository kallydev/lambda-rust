From lrust.lifetime.model Require Export definitions boxes view_cmra.
From iris.algebra Require Import csum auth frac gmap agree gset.
From iris.base_logic Require Import big_op.
From iris.base_logic.lib Require Import fractional.
From iris.proofmode Require Import tactics.
Set Default Proof Using "Type".
Import uPred.

Section primitive.
Context `{invG Σ, lftG View Σ}.
Implicit Types κ : lft.

Lemma to_borUR_included (B : gmap slice_name (bor_state View)) i s q :
  {[i := (q%Qp, to_agree s)]} ≼ to_borUR B → B !! i = Some s.
Proof.
  rewrite singleton_included=> -[qs []]. unfold_leibniz.
  rewrite lookup_fmap fmap_Some_equiv=> -[s' [-> ->]].
  by move=> /Some_pair_included [_] /Some_included_total /to_agree_included=>->.
Qed.

Lemma lft_init `{!lftPreG View Σ} E :
  ↑lftN ⊆ E → (|={E}=> ∃ _ : lftG View Σ, lft_ctx)%I.
Proof.
  iIntros (?). rewrite /lft_ctx.
  iMod (own_alloc (● ∅ : authR (alftUR View))) as (γa) "Ha"; first done.
  iMod (own_alloc (● ∅ : authR ilftUR)) as (γi) "Hi"; first done.
  set (HlftG := LftG _ _ _ _ γa _ γi _ _ _). iExists HlftG.
  iMod (inv_alloc _ _ lfts_inv with "[Ha Hi]") as "$"; last done.
  iModIntro. rewrite /lfts_inv /own_alft_auth /own_ilft_auth. iExists ∅, ∅.
  rewrite /to_alftUR /to_ilftUR !fmap_empty. iFrame.
  rewrite dom_empty_L big_sepS_empty. done.
Qed.

(** Ownership *)
Lemma own_ilft_auth_agree (I : gmap lft lft_names) κ γs :
  own_ilft_auth I -∗
    own ilft_name (◯ {[κ := to_agree γs]}) -∗ ⌜κ ∈ dom (gset _) I⌝.
Proof.
  iIntros "HI Hκ". iDestruct (own_valid_2 with "HI Hκ")
    as %[[? [Hl ?]]%singleton_included _]%auth_valid_discrete_2.
  iPureIntro. apply elem_of_dom. unfold to_ilftUR in *. simplify_map_eq.
  destruct (fmap_Some_equiv_1 _ _ _ Hl) as (?&?&?). eauto.
Qed.

Lemma own_alft_auth_agree (A : gmap atomic_lft (bool * View)) Λ bV :
  own_alft_auth A -∗
    own alft_name (◯ {[Λ := to_lft_stateR bV]}) -∗ ⌜A !! Λ = Some bV⌝.
Proof.
  iIntros "HA HΛ".
  iDestruct (own_valid_2 with "HA HΛ") as %[HA _]%auth_valid_discrete_2.
  iPureIntro. move: HA=> /singleton_included [qs []].
  rewrite lookup_fmap fmap_Some_equiv=> -[bV' [-> ->]] /Some_included [EQ|/csum_included].
  - destruct bV as [[]?], bV' as [[]?]; inversion_clear EQ. naive_solver.
    do 2 f_equiv. by apply leibniz_equiv, (inj to_agree).
  - destruct bV as [[]?], bV' as [[]?];
    intros [[=]|[(?&?&[=<-]&[=<-]&Hincl)|(?&?&[=<-]&[=<-]&Hincl)]].
    + move:Hincl=>/prod_included [/frac_included /Qcanon.Qclt_not_eq ? _] //.
    + move:Hincl=>/to_agree_included /leibniz_equiv_iff -> //.
Qed.

Lemma own_bor_auth I κ x : own_ilft_auth I -∗ own_bor κ x -∗ ⌜κ ∈ dom (gset _) I⌝.
Proof.
  iIntros "HI"; iDestruct 1 as (γs) "[? _]".
  by iApply (own_ilft_auth_agree with "HI").
Qed.

Lemma own_bor_op κ x y : own_bor κ (x ⋅ y) ⊣⊢ own_bor κ x ∗ own_bor κ y.
Proof.
  iSplit.
  { iDestruct 1 as (γs) "[#? [Hx Hy]]"; iSplitL "Hx"; iExists γs; eauto. }
  iIntros "[Hx Hy]".
  iDestruct "Hx" as (γs) "[Hγs Hx]"; iDestruct "Hy" as (γs') "[Hγs' Hy]".
  iDestruct (own_valid_2 with "Hγs Hγs'") as %Hγs%auth_own_valid.
  move: Hγs; rewrite /= op_singleton singleton_valid=> /agree_op_invL' <-.
  iExists γs. iSplit. done. rewrite own_op; iFrame.
Qed.
Global Instance own_bor_into_op κ x x1 x2 :
  IsOp x x1 x2 → IntoAnd false (own_bor κ x) (own_bor κ x1) (own_bor κ x2).
Proof.
  rewrite /IsOp /IntoAnd=>->. by rewrite -own_bor_op.
Qed.
Lemma own_bor_valid κ x : own_bor κ x -∗ ✓ x.
Proof. iDestruct 1 as (γs) "[#? Hx]". by iApply own_valid. Qed.
Lemma own_bor_valid_2 κ x y : own_bor κ x -∗ own_bor κ y -∗ ✓ (x ⋅ y).
Proof. apply wand_intro_r. rewrite -own_bor_op. apply own_bor_valid. Qed.
Lemma own_bor_update κ x y : x ~~> y → own_bor κ x ==∗ own_bor κ y.
Proof.
  iDestruct 1 as (γs) "[#Hκ Hx]"; iExists γs. iFrame "Hκ". by iApply own_update.
Qed.
Lemma own_bor_update_2 κ x1 x2 y :
  x1 ⋅ x2 ~~> y → own_bor κ x1 ⊢ own_bor κ x2 ==∗ own_bor κ y.
Proof.
  intros. apply wand_intro_r. rewrite -own_bor_op. by apply own_bor_update.
Qed.

Lemma own_cnt_auth I κ x : own_ilft_auth I -∗ own_cnt κ x -∗ ⌜κ ∈ dom (gset _) I⌝.
Proof.
  iIntros "HI"; iDestruct 1 as (γs) "[? _]".
  by iApply (own_ilft_auth_agree with "HI").
Qed.
Lemma own_cnt_op κ x y : own_cnt κ (x ⋅ y) ⊣⊢ own_cnt κ x ∗ own_cnt κ y.
Proof.
  iSplit.
  { iDestruct 1 as (γs) "[#? [Hx Hy]]"; iSplitL "Hx"; iExists γs; eauto. }
  iIntros "[Hx Hy]".
  iDestruct "Hx" as (γs) "[Hγs Hx]"; iDestruct "Hy" as (γs') "[Hγs' Hy]".
  iDestruct (own_valid_2 with "Hγs Hγs'") as %Hγs%auth_own_valid.
  move: Hγs; rewrite /= op_singleton singleton_valid=> /agree_op_invL'=> <-.
  iExists γs. iSplit; first done. rewrite own_op; iFrame.
Qed.
Global Instance own_cnt_into_op κ x x1 x2 :
  IsOp x x1 x2 → IntoAnd false (own_cnt κ x) (own_cnt κ x1) (own_cnt κ x2).
Proof.
  rewrite /IsOp /IntoAnd=> /leibniz_equiv_iff->. by rewrite -own_cnt_op.
Qed.
Lemma own_cnt_valid κ x : own_cnt κ x -∗ ✓ x.
Proof. iDestruct 1 as (γs) "[#? Hx]". by iApply own_valid. Qed.
Lemma own_cnt_valid_2 κ x y : own_cnt κ x -∗ own_cnt κ y -∗ ✓ (x ⋅ y).
Proof. apply wand_intro_r. rewrite -own_cnt_op. apply own_cnt_valid. Qed.
Lemma own_cnt_update κ x y : x ~~> y → own_cnt κ x ==∗ own_cnt κ y.
Proof.
  iDestruct 1 as (γs) "[#Hκ Hx]"; iExists γs. iFrame "Hκ". by iApply own_update.
Qed.
Lemma own_cnt_update_2 κ x1 x2 y :
  x1 ⋅ x2 ~~> y → own_cnt κ x1 -∗ own_cnt κ x2 ==∗ own_cnt κ y.
Proof.
  intros. apply wand_intro_r. rewrite -own_cnt_op. by apply own_cnt_update.
Qed.

Lemma own_inh_auth I κ x : own_ilft_auth I -∗ own_inh κ x -∗ ⌜κ ∈ dom (gset _) I⌝.
Proof.
  iIntros "HI"; iDestruct 1 as (γs) "[? _]".
  by iApply (own_ilft_auth_agree with "HI").
Qed.
Lemma own_inh_op κ x y : own_inh κ (x ⋅ y) ⊣⊢ own_inh κ x ∗ own_inh κ y.
Proof.
  iSplit.
  { iDestruct 1 as (γs) "[#? [Hx Hy]]"; iSplitL "Hx"; iExists γs; eauto. }
  iIntros "[Hx Hy]".
  iDestruct "Hx" as (γs) "[Hγs Hx]"; iDestruct "Hy" as (γs') "[Hγs' Hy]".
  iDestruct (own_valid_2 with "Hγs Hγs'") as %Hγs%auth_own_valid.
  move: Hγs; rewrite /= op_singleton singleton_valid=> /agree_op_invL' <-.
  iExists γs. iSplit. done. rewrite own_op; iFrame.
Qed.
Global Instance own_inh_into_op κ x x1 x2 :
  IsOp x x1 x2 → IntoAnd false (own_inh κ x) (own_inh κ x1) (own_inh κ x2).
Proof.
  rewrite /IsOp /IntoAnd=> /leibniz_equiv_iff->. by rewrite -own_inh_op.
Qed.
Lemma own_inh_valid κ x : own_inh κ x -∗ ✓ x.
Proof. iDestruct 1 as (γs) "[#? Hx]". by iApply own_valid. Qed.
Lemma own_inh_valid_2 κ x y : own_inh κ x -∗ own_inh κ y -∗ ✓ (x ⋅ y).
Proof. apply wand_intro_r. rewrite -own_inh_op. apply own_inh_valid. Qed.
Lemma own_inh_update κ x y : x ~~> y → own_inh κ x ==∗ own_inh κ y.
Proof.
  iDestruct 1 as (γs) "[#Hκ Hx]"; iExists γs. iFrame "Hκ". by iApply own_update.
Qed.
Lemma own_inh_update_2 κ x1 x2 y :
  x1 ⋅ x2 ~~> y → own_inh κ x1 ⊢ own_inh κ x2 ==∗ own_inh κ y.
Proof.
  intros. apply wand_intro_r. rewrite -own_inh_op. by apply own_inh_update.
Qed.

(** Alive and dead *)
Section Amap.
Context (A : gmap atomic_lft (bool * View)).

Global Instance lft_alive_in_dec κ : Decision (lft_alive_in A κ).
Proof.
  refine (cast_if (decide (set_Forall (λ Λ, fst <$> A !! Λ = Some true)
                  (dom (gset atomic_lft) κ))));
    rewrite /lft_alive_in;
 by setoid_rewrite <-gmultiset_elem_of_dom.
Qed.
Global Instance lft_dead_in_dec κ : Decision (lft_dead_in A κ).
Proof.
  refine (cast_if (decide (set_Exists (λ Λ, fst <$> A !! Λ = Some false)
                  (dom (gset atomic_lft) κ))));
      rewrite /lft_dead_in; by setoid_rewrite <-gmultiset_elem_of_dom.
Qed.

Lemma lft_alive_or_dead_in κ :
  (∃ Λ, Λ ∈ κ ∧ A !! Λ = None) ∨ (lft_alive_in A κ ∨ lft_dead_in A κ).
Proof.
  rewrite /lft_alive_in /lft_dead_in.
  destruct (decide (set_Exists (λ Λ, A !! Λ = None) (dom (gset _) κ)))
    as [(Λ & ?%gmultiset_elem_of_dom & HAΛ)|HA%(not_set_Exists_Forall _)]; first eauto.
  destruct (decide (set_Exists (λ Λ, fst <$> A !! Λ = Some false) (dom (gset _) κ)))
    as [(Λ & HΛ%gmultiset_elem_of_dom & ?)|HA'%(not_set_Exists_Forall _)]; first eauto.
  right; left. intros Λ HΛ%gmultiset_elem_of_dom.
  move: (HA _ HΛ) (HA' _ HΛ)=> /=. case: (A !! Λ)=>[[[]]|]; naive_solver.
Qed.
Lemma lft_alive_and_dead_in κ : lft_alive_in A κ → lft_dead_in A κ → False.
Proof. intros Halive (Λ&HΛ&?). generalize (Halive _ HΛ). naive_solver. Qed.

Lemma lft_alive_in_subseteq κ κ' :
  lft_alive_in A κ → κ' ⊆ κ → lft_alive_in A κ'.
Proof. intros Halive ? Λ ?. by eapply Halive, gmultiset_elem_of_subseteq. Qed.

Lemma lft_alive_in_insert κ Λ b :
  A !! Λ = None → lft_alive_in A κ → lft_alive_in (<[Λ:=b]> A) κ.
Proof.
  intros HΛ Halive Λ' HΛ'.
  assert (Λ ≠ Λ') by (intros ->; move:(Halive _ HΛ'); by rewrite HΛ).
  rewrite lookup_insert_ne; eauto.
Qed.
Lemma lft_alive_in_insert_false κ Λ b :
  Λ ∉ κ → lft_alive_in A κ → lft_alive_in (<[Λ:=b]> A) κ.
Proof.
  intros HΛ Halive Λ' HΛ'.
  rewrite lookup_insert_ne; last (by intros ->); auto.
Qed.

Lemma lft_dead_in_insert κ Λ b :
  A !! Λ = None → lft_dead_in A κ → lft_dead_in (<[Λ:=b]> A) κ.
Proof.
  intros HΛ (Λ'&?&HΛ').
  assert (Λ ≠ Λ') by (intros ->; move:HΛ'; by rewrite HΛ).
  exists Λ'. by rewrite lookup_insert_ne.
Qed.
Lemma lft_dead_in_insert_false κ Λ V :
  lft_dead_in A κ → lft_dead_in (<[Λ:=(false, V)]> A) κ.
Proof.
  intros (Λ'&?&HΛ'). destruct (decide (Λ = Λ')) as [<-|].
  - exists Λ. by rewrite lookup_insert.
  - exists Λ'. by rewrite lookup_insert_ne.
Qed.
Lemma lft_dead_in_insert_false' κ Λ V :
  Λ ∈ κ → lft_dead_in (<[Λ:=(false, V)]> A) κ.
Proof. exists Λ. by rewrite lookup_insert. Qed.
Lemma lft_dead_in_alive_in_union κ κ' :
  lft_dead_in A (κ ⊓ κ') → lft_alive_in A κ → lft_dead_in A κ'.
Proof.
  intros (Λ & [Hin|Hin]%elem_of_union & HΛ) Halive.
  - contradict HΛ. rewrite (Halive _ Hin). done.
  - exists Λ. auto.
Qed.

Lemma lft_dead_in_tok κ:
  lft_dead_in A κ →
  own_alft_auth A ==∗ own_alft_auth A ∗ obj [†κ].
Proof.
  iIntros ((Λ & HΛκ & EQΛ0)) "HA". unfold own_alft_auth, lft_dead. revert EQΛ0.
  destruct (A !! Λ) as [[? V]|] eqn:EQΛ; intros [= ->].
  assert (({[Λ := Cinr (to_agree V)]} ⋅ to_alftUR A) ≡ to_alftUR A) as HAinsert.
  { move=>Λ'. destruct (decide (Λ = Λ')) as [<-|Hne].
    + rewrite lookup_op lookup_fmap EQΛ lookup_singleton -Some_op Cinr_op agree_idemp //.
    + rewrite lookup_op lookup_fmap !lookup_insert_ne // lookup_empty left_id -lookup_fmap //. }
  iMod (own_update _ ((● to_alftUR A)) with "HA") as "HA".
  { eapply (auth_update_alloc _ _ ({[Λ := Cinr (to_agree V)]}⋅∅)), op_local_update_discrete.
    by rewrite HAinsert. }
  rewrite right_id HAinsert /= /obj /=. iDestruct "HA" as "[$ HΛ]". auto 10.
Qed.
End Amap.

Lemma lft_inv_alive_in A κ :
  lft_alive_in A κ → lft_inv A κ -∗ ∃ Vκ, ⌜lft_has_view A κ Vκ⌝ ∗ lft_inv_alive κ Vκ.
Proof.
  rewrite /lft_inv. iIntros (?) "H". iDestruct "H" as (Vκ) "[%[[??]|[_ %]]]";
  [by auto|by destruct (lft_alive_and_dead_in A κ)].
Qed.
Lemma lft_inv_dead_in A κ :
  lft_dead_in A κ → lft_inv A κ -∗ ∃ Vκ, ⌜lft_has_view A κ Vκ⌝ ∗ lft_inv_dead κ Vκ.
Proof.
  rewrite /lft_inv. iIntros (?) "H". iDestruct "H" as (Vκ) "[%[[_ %]|[??]]]";
  [by destruct (lft_alive_and_dead_in A κ)|by auto].
Qed.

(** Basic rules about lifetimes  *)
Instance lft_inhabited : Inhabited lft := _.
Instance bor_idx_inhabited : Inhabited bor_idx := _.
Instance lft_intersect_comm : Comm eq lft_intersect := _.
Instance lft_intersect_assoc : Assoc eq lft_intersect := _.
Instance lft_intersect_inj_1 κ : Inj eq eq (lft_intersect κ) := _.
Instance lft_intersect_inj_2 κ : Inj eq eq (λ κ', lft_intersect κ' κ) := _.
Instance lft_intersect_left_id : LeftId eq static lft_intersect := _.
Instance lft_intersect_right_id : RightId eq static lft_intersect := _.

Lemma lft_tok_sep q κ1 κ2 V : q.[κ1] V ∗ q.[κ2] V ⊣⊢ q.[κ1 ⊓ κ2] V.
Proof. by rewrite /lft_tok -big_sepMS_union. Qed.

Lemma lft_dead_or κ1 κ2 V : [†κ1] V ∨ [†κ2] V ⊣⊢ [† κ1 ⊓ κ2] V.
Proof.
  rewrite /lft_dead -or_exist. apply exist_proper=> Λ.
  rewrite -or_exist. apply exist_proper=> V'.
  rewrite -sep_or_r -pure_or. do 2 f_equiv. set_solver.
Qed.

Lemma lft_tok_dead q κ V : q.[κ] V -∗ obj [† κ] -∗ False.
Proof.
  rewrite /lft_tok /lft_dead /obj /=. iIntros "H"; iDestruct 1 as (V0 Λ' V') "[[%%] H']".
  iDestruct (big_sepMS_elem_of _ _ Λ' with "H") as "H"=> //.
  iDestruct "H" as (V'') "[% H]". iDestruct (own_valid_2 with "H H'") as %Hvalid.
  move: Hvalid=> /auth_own_valid /=; by rewrite op_singleton singleton_valid.
Qed.

Lemma lft_tok_static q V : q.[static]%I V.
Proof. by rewrite /lft_tok /= big_sepMS_empty. Qed.

Lemma lft_dead_static V : [† static] V -∗ False.
Proof. rewrite /lft_dead. iDestruct 1 as (Λ V') "[% H']". set_solver. Qed.

(* Fractional and AsFractional instances *)
Global Instance lft_tok_fractional κ V : Fractional (λ q, q.[κ] V)%I.
Proof.
  intros p q. rewrite /lft_tok -big_sepMS_sepMS. apply big_sepMS_proper=>Λ ?.
  iSplit.
  - iIntros "H". iDestruct "H" as (V') "[% H]".
    rewrite -(view_op_idem V') -pair_op -Cinl_op -op_singleton.
    iDestruct "H" as "[Hp Hq]". iSplitL "Hp"; auto.
  - iIntros "[Hp Hq]".
    iDestruct "Hp" as (Vp') "[% Hp]". iDestruct "Hq" as (Vq') "[% Hq]".
    iExists (_ ⋅ _). rewrite -pair_op -Cinl_op -op_singleton auth_frag_op own_op.
    iFrame. iPureIntro. by apply semilattice_join_lub.
Qed.
Global Instance lft_tok_as_fractional κ q V :
  AsFractional (q.[κ] V) (λ q, q.[κ] V)%I q.
Proof. split. done. apply _. Qed.
Lemma lft_tok_split_emp q1 q2 κ V : (q1 + q2).[κ] V -∗ q1.[κ] V ∗ q2.[κ] ∅.
Proof.
  rewrite /lft_tok -big_sepMS_sepMS. apply big_sepMS_mono=>// Λ ?.
  iDestruct 1 as (V') "[% H]".
  rewrite -(right_id ∅ op V') -pair_op -Cinl_op -op_singleton.
  iDestruct "H" as "[Hp Hq]". iSplitL "Hp"; auto.
Qed.

Global Instance idx_bor_own_fractional i V : Fractional (λ q, idx_bor_own q i V)%I.
Proof.
  intros p q. rewrite /idx_bor_own /=. iSplit.
  - iIntros "H". iDestruct "H" as (V') "[% H]".
    (* FIXME : `rewrite -agree_idemp` does not work for strange Proper
       typeclasses inference problems.  *)
    assert (own_bor (i.1) (◯ {[i.2 := ((p + q)%Qp, to_agree (Bor_in V'))]}) ≡
            own_bor (i.1) (◯ {[i.2 := (p, to_agree (Bor_in V')) ⋅
                                      (q, to_agree (Bor_in V'))]})) as ->.
    { do 2 f_equiv. apply (singleton_proper (A:=_ * _) (i.2)).
      by rewrite pair_op agree_idemp. }
    rewrite -op_singleton. iDestruct "H" as "[Hp Hq]". iSplitL "Hp"; auto.
  - iIntros "[Hp Hq]".
    iDestruct "Hp" as (Vp) "[% Hp]". iDestruct "Hq" as (Vq) "[% Hq]".
    iCombine "Hp" "Hq" as "H".
    rewrite -own_bor_op -auth_frag_op op_singleton pair_op.
    iDestruct (own_bor_valid with "H") as
        %[_ [= ->]%agree_op_inv']%auth_own_valid%singleton_valid.
    rewrite agree_idemp. auto.
Qed.
Global Instance idx_bor_own_as_fractional i q V :
  AsFractional (idx_bor_own q i V) (λ q, idx_bor_own q i V)%I q.
Proof. split. done. apply _. Qed.

(** Lifetime inclusion *)
Lemma lft_incl_acc E κ κ' q V :
  ↑lftN ⊆ E →
  κ ⊑ κ' -∗ q.[κ] V ={E}=∗ ∃ q', q'.[κ'] V ∗ (∀ V', ⌜V ⊑ V'⌝ -∗ q'.[κ'] V' ={E}=∗ q.[κ] V').
Proof.
  rewrite /lft_incl. iIntros (?) "#[H _] Hq". iApply fupd_mask_mono; first done.
  iMod ("H" with "Hq") as (q') "[Hq' Hclose]". iExists q'. iFrame. iModIntro.
  iIntros (V' HV'). iSpecialize ("Hclose" $! V' with "[//]"). iIntros "Hκ'".
  iApply fupd_mask_mono; first done. by iApply "Hclose".
Qed.

Lemma lft_incl_dead E κ κ' : ↑lftN ⊆ E → κ ⊑ κ' -∗ obj [†κ'] ={E}=∗ obj [†κ].
Proof.
  rewrite /lft_incl.
  iIntros (?) "#[_ H] Hq". iApply fupd_mask_mono; first done. by iApply "H".
Qed.

Lemma lft_incl_intro κ κ' :
  □ ((∀ q V, q.[κ] V ={↑lftN}=∗ ∃ q', q'.[κ'] V ∗
              (∀ V', ⌜V ⊑ V'⌝ -∗ q'.[κ'] V' ={↑lftN}=∗ q.[κ] V')) ∗
       (obj [†κ'] ={↑lftN}=∗ obj [†κ])) -∗ κ ⊑ κ'.
Proof. reflexivity. Qed.

Lemma lft_intersect_incl_l κ κ': (κ ⊓ κ' ⊑ κ)%I.
Proof.
  iIntros "!#". iSplitR.
  - iIntros (q V). rewrite <-lft_tok_sep. iIntros "[H Hf]". iExists q. iFrame.
    iModIntro. iIntros (V' ->) "Hf'". rewrite <-lft_tok_sep. by iFrame.
  - unfold obj. iDestruct 1 as (V) "?". iExists V. iApply lft_dead_or. auto.
Qed.

Lemma lft_intersect_incl_r κ κ': (κ ⊓ κ' ⊑ κ')%I.
Proof. rewrite comm. apply lft_intersect_incl_l. Qed.

Lemma lft_incl_refl κ : (κ ⊑ κ)%I.
Proof. iIntros "!#"; iSplitR; auto 10 with iFrame. Qed.

Lemma lft_incl_trans κ κ' κ'': κ ⊑ κ' -∗ κ' ⊑ κ'' -∗ κ ⊑ κ''.
Proof.
  rewrite /lft_incl. iIntros "#[H1 H1†] #[H2 H2†] !#". iSplitR.
  - iIntros (q V) "Hκ".
    iMod ("H1" with "Hκ") as (q') "[Hκ' Hclose]".
    iMod ("H2" with "Hκ'") as (q'') "[Hκ'' Hclose']".
    iExists q''. iFrame. iModIntro. iIntros (V' HV') "Hκ''".
    iMod ("Hclose'" with "[//] Hκ''") as "Hκ'". by iApply "Hclose".
  - iIntros "H†". iMod ("H2†" with "H†") as "H†". by iApply "H1†".
Qed.

Lemma lft_intersect_acc κ κ' q q' V :
  q.[κ] V -∗ q'.[κ'] V -∗ ∃ q'', q''.[κ ⊓ κ'] V ∗
     (∀ V', ⌜V ⊑ V'⌝ -∗ q''.[κ ⊓ κ'] V' -∗ q.[κ] V' ∗ q'.[κ'] V').
Proof.
  iIntros "Hκ Hκ'". destruct (Qp_lower_bound q q') as (qq & q0 & q'0 & -> & ->).
  iExists qq. rewrite -lft_tok_sep.
  iDestruct "Hκ" as "[$ Hκ]". iDestruct "Hκ'" as "[$ Hκ']". iIntros (V' ->) "H".
  iFrame. by rewrite lft_tok_sep.
Qed.

Lemma lft_incl_glb κ κ' κ'' : κ ⊑ κ' -∗ κ ⊑ κ'' -∗ κ ⊑ κ' ⊓ κ''.
Proof.
  rewrite /lft_incl. iIntros "#[H1 H1†] #[H2 H2†]!#". iSplitR.
  - iIntros (q V) "[Hκ'1 Hκ'2]".
    iMod ("H1" with "Hκ'1") as (q') "[Hκ' Hclose']".
    iMod ("H2" with "Hκ'2") as (q'') "[Hκ'' Hclose'']".
    iDestruct (lft_intersect_acc with "Hκ' Hκ''") as (qq) "[Hqq Hclose]".
    iExists qq. iFrame. iModIntro. iIntros (V' HV') "Hqq".
    iDestruct ("Hclose" with "[//] Hqq") as "[Hκ' Hκ'']".
    iMod ("Hclose'" with "[//] Hκ'") as "$". by iApply "Hclose''".
  - iDestruct 1 as (V) "H†". rewrite -lft_dead_or /obj.
    iDestruct "H†" as "[H†|H†]". by iApply "H1†"; auto. by iApply "H2†"; auto.
Qed.

Lemma lft_intersect_mono κ1 κ1' κ2 κ2' :
  κ1 ⊑ κ1' -∗ κ2 ⊑ κ2' -∗ κ1 ⊓ κ2 ⊑ κ1' ⊓ κ2'.
Proof.
  iIntros "#H1 #H2". iApply (lft_incl_glb with "[]").
  - iApply (lft_incl_trans with "[] H1"). iApply lft_intersect_incl_l.
  - iApply (lft_incl_trans with "[] H2"). iApply lft_intersect_incl_r.
Qed.

(** Basic rules about borrows *)
Lemma raw_bor_iff i (P P' : vProp _ _) V :
  ▷ □ (∀ V', ⌜V ⊑ V'⌝ -∗ P V' ↔ P' V') -∗ raw_bor i P V -∗ raw_bor i P' V.
Proof.
  iIntros "#HPP' HP". unfold raw_bor. iDestruct "HP" as (s) "[HiP HP]".
  iExists s. iFrame. iDestruct "HP" as (P0) "[#Hiff ?]". iExists P0. iFrame.
  iNext. iAlways. iIntros (V' HV').
  iSpecialize ("HPP'" with "[#//]"). iSpecialize ("Hiff" with "[#//]").
  iSplit; iIntros. by iApply "HPP'"; iApply "Hiff". by iApply "Hiff"; iApply "HPP'".
Qed.

Lemma idx_bor_iff κ i (P P' : vProp _ _) V :
  ▷ □ (∀ V', ⌜V ⊑ V'⌝ -∗ P V' ↔ P' V') -∗ (&{κ,i}P)V -∗ (&{κ,i}P')V.
Proof.
  unfold idx_bor. iIntros "#HPP' [$ HP]". iDestruct "HP" as (P0) "[#HP0P Hs]".
  iExists P0. iFrame. iNext. iAlways. iIntros (V' HV').
  iSpecialize ("HPP'" with "[#//]"). iSpecialize ("HP0P" with "[#//]").
  iSplit; iIntros. by iApply "HPP'"; iApply "HP0P". by iApply "HP0P"; iApply "HPP'".
Qed.

Lemma bor_unfold_idx κ P :
  (&{κ}P)%I ≡ vProp_exist (λ i, vProp_sep (&{κ,i}P)%I (idx_bor_own 1 i)).
Proof.
  rewrite /bor /raw_bor /idx_bor /bor_idx /=. move=> ? /=. iSplit.
  - iDestruct 1 as (κ') "[? Hraw]". iDestruct "Hraw" as (s) "[??]".
    iExists (κ', s). by iFrame.
  - iDestruct 1 as ([κ' s]) "[[??]?]".
    iExists κ'. iFrame. iExists s. by iFrame.
Qed.

Lemma bor_iff κ (P P' : vProp _ _) V :
  ▷ □ (∀ V', ⌜V ⊑ V'⌝ -∗ P V' ↔ P' V') -∗ (&{κ}P)V -∗ (&{κ}P')V.
Proof.
  rewrite !bor_unfold_idx. iIntros "#HPP' HP". iDestruct "HP" as (i) "[??]".
  iExists i. iFrame. by iApply (idx_bor_iff with "HPP'").
Qed.

Lemma bor_shorten κ κ' P V : κ ⊑ κ' -∗ (&{κ'}P)V -∗ (&{κ}P)V.
Proof.
  rewrite /bor. iIntros "#Hκκ'". iDestruct 1 as (i) "[#? ?]".
  iExists i. iFrame. by iApply (lft_incl_trans with "Hκκ'").
Qed.

Lemma idx_bor_shorten κ κ' i P V : κ ⊑ κ' -∗ (&{κ',i}P)V -∗ (&{κ,i}P)V.
Proof.
  rewrite /idx_bor. iIntros "#Hκκ' [#? $]". by iApply (lft_incl_trans with "Hκκ'").
Qed.

Lemma raw_bor_inI I κ P V :
  own_ilft_auth I -∗ raw_bor κ P V -∗ ⌜κ ∈ dom (gset _) I⌝.
Proof.
  iIntros "HI Hbor". rewrite /raw_bor /idx_bor_own /=.
  iDestruct "Hbor" as (?) "[Hbor _]". iDestruct "Hbor" as (V') "[_ Hbor]".
  iApply (own_bor_auth with "HI Hbor").
Qed.

(* Inheritance *)
Lemma lft_inh_extend E κ P Q :
  ↑inhN ⊆ E →
  ▷ lft_inh κ None Q ={E}=∗ ▷ lft_inh κ None (vProp_sep P Q) ∗
     (* This states that κ will henceforth always be allocated.
        That's not at all related to extending the inheritance,
        but it's useful to have it here. *)
     (∀ I, own_ilft_auth I -∗ ⌜κ ∈ dom (gset _) I⌝) ∗
     (* This is the extraction: Always in the future, we can get
        ▷ P from whatever lft_inh is at the time. *)
     (∀ V Q', ▷ lft_inh κ (Some V) Q' ={E}=∗ ∃ Q'',
            ▷ ▷ (Q' ≡ vProp_sep P Q'') ∗ ▷ P V ∗ ▷ lft_inh κ (Some V) Q'').
Proof.
  rewrite {1}/lft_inh. iDestruct 1 as (PE) "[>HE Hbox]".
  iMod (slice_insert_empty _ _ true _ P with "Hbox")
    as (γE) "(% & #Hslice & Hbox)".
  iMod (own_inh_update with "HE") as "[HE HE◯]".
  { by eapply auth_update_alloc, (gset_disj_alloc_empty_local_update _ {[γE]}),
      disjoint_singleton_l, lookup_to_gmap_None. }
  iModIntro. iSplitL "Hbox HE".
  { iNext. rewrite /lft_inh. iExists ({[γE]} ∪ PE).
    rewrite to_gmap_union_singleton. iFrame. }
  clear dependent PE. rewrite -(left_id_L ε op (◯ GSet {[γE]})).
  iDestruct "HE◯" as "[HE◯' HE◯]". iSplitL "HE◯'".
  { iIntros (I) "HI". iApply (own_inh_auth with "HI HE◯'"). }
  iIntros (Q'). rewrite {1}/lft_inh. iDestruct 1 as (PE) "[>HE Hbox]".
  iDestruct (own_inh_valid_2 with "HE HE◯")
    as %[Hle%gset_disj_included _]%auth_valid_discrete_2.
  iMod (own_inh_update_2 with "HE HE◯") as "HE".
  { apply auth_update_dealloc, gset_disj_dealloc_local_update. }
  iMod (slice_delete_full _ _ true with "Hslice Hbox")
    as (Q'') "($ & #? & Hbox)"; first by solve_ndisj.
  { rewrite lookup_to_gmap_Some. set_solver. }
  iModIntro. iExists Q''. iSplit; first done.
  iNext. rewrite /lft_inh. iExists (PE ∖ {[γE]}). iFrame "HE".
  rewrite {1}(union_difference_L {[ γE ]} PE); last set_solver.
  rewrite to_gmap_union_singleton delete_insert // lookup_to_gmap_None.
  set_solver.
Qed.

Lemma lft_inh_kill E κ Q V :
  ↑inhN ⊆ E →
  lft_inh κ None Q ∗ ▷ Q V ={E}=∗ lft_inh κ (Some V) Q.
Proof.
  rewrite /lft_inh. iIntros (?) "[Hinh HQ]".
  iDestruct "Hinh" as (E') "[Hinh Hbox]".
  iMod (box_fill with "Hbox HQ") as "?"=>//.
  rewrite fmap_to_gmap. iModIntro. iExists E'. by iFrame.
Qed.

(* View shifts *)
Lemma lft_vs_frame κ Pb Pi P V :
  lft_vs κ V Pb Pi -∗ lft_vs κ V (vProp_sep P Pb) (vProp_sep P Pi).
Proof.
  rewrite !lft_vs_unfold. iDestruct 1 as (n) "[Hcnt Hvs]".
  iExists n. iFrame "Hcnt". iIntros (I'' Vs HVVs HVs) "Hinv [$ HPb] H†".
  iApply ("Hvs" $! I'' Vs with "[//] [//] Hinv HPb H†").
Qed.

Lemma lft_vs_cons κ (Pb Pb' : vProp _ _) Pi V :
  (∀ V', ⌜V ⊑ V'⌝ -∗ lft_bor_dead κ -∗ ▷ Pb' V' -∗ obj [†κ]
          ={↑borN}=∗ lft_bor_dead κ ∗ ▷ Pb V') -∗
  lft_vs κ V Pb Pi -∗ lft_vs κ V Pb' Pi.
Proof.
  iIntros "Hcons Hvs". rewrite !lft_vs_unfold.
  iDestruct "Hvs" as (n) "[Hn● Hvs]". iExists n. iFrame "Hn●".
  iIntros (I Vs HVVs HVs). rewrite {1}lft_vs_inv_unfold.
  iIntros "(Hdead & Hinv & Hκs) HPb #Hκ†".
  iAssert ⌜κ ∈ dom (gset _) I⌝%I as "%".
  { rewrite /lft_bor_dead. iDestruct "Hdead" as (??) "[? _]".
    iApply (own_bor_auth with "Hinv Hdead"). }
  iMod ("Hcons" with "[] Hdead HPb Hκ†") as "[Hdead HPb]"; [by auto|].
  iApply ("Hvs" $! I Vs with "[//] [//] [Hdead Hinv Hκs] HPb Hκ†").
  rewrite lft_vs_inv_unfold. by iFrame.
Qed.
End primitive.
