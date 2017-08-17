From lrust.lifetime Require Export primitive.
From lrust.lifetime Require Import faking.
From iris.algebra Require Import csum auth frac gmap agree gset.
From iris.base_logic Require Import big_op.
From iris.proofmode Require Import tactics.
Set Default Proof Using "Type".

Section creation.
Context `{invG Σ, lftG View Σ}.
Implicit Types κ : lft.

Lemma lft_kill (I : gmap lft lft_names) (K K' : gset lft) (κ : lft) (Vs : lft → View) :
  (∀ κ', is_Some (I !! κ') → κ' ⊆ κ → Vs κ ⊑ Vs κ') →
  let Iinv := (
    own_ilft_auth I ∗
    ([∗ set] κ' ∈ K, lft_inv_dead κ' (Vs κ')) ∗
    ([∗ set] κ' ∈ K', lft_inv_alive κ' (Vs κ')))%I in
  (∀ κ', is_Some (I !! κ') → κ ⊂ κ' → κ' ∈ K) →
  (∀ κ', is_Some (I !! κ') → κ' ⊂ κ → κ' ∈ K') →
  Iinv -∗ lft_inv_alive κ (Vs κ) -∗ obj [†κ]
  ={↑borN ∪ ↑inhN}=∗ Iinv ∗ lft_inv_dead κ (Vs κ).
Proof.
  iIntros (HVs Iinv HK HK') "(HI & Hdead & Halive) Hlalive Hκ".
  rewrite lft_inv_alive_unfold;
    iDestruct "Hlalive" as (P Q) "(Hbor & Hvs & Hinh)".
  rewrite /lft_bor_alive; iDestruct "Hbor" as (B) "(Hbox & Hbor & HB)".
  iAssert ⌜∀ i s, B !! i = Some s → ∃ V, s = Bor_in V ∧ V ⊑ (Vs κ)⌝%I with "[#]" as %HB.
  { iIntros (i s HBI).
    iDestruct (big_sepM_lookup _ B with "HB") as "HB"=> //.
    destruct s as [V|q|κ']; rewrite /bor_cnt; [iExists _; by iSplit| |].
    { iDestruct (lft_tok_dead with "HB Hκ") as "[]". }
    iDestruct "HB" as "[% Hcnt]".
    iDestruct (own_cnt_auth with "HI Hcnt") as %?.
    iDestruct (@big_sepS_elem_of with "Hdead") as "Hdead"; first by eauto.
    rewrite /lft_inv_dead; iDestruct "Hdead" as (R Vinh) "(_ & _ & Hcnt' & _)".
    iDestruct (own_cnt_valid_2 with "Hcnt' Hcnt")
      as %[?%nat_included _]%auth_valid_discrete_2; omega. }
  iMod (box_empty with "Hbox") as "[HP Hbox]"=>//; first set_solver.
  { intros i s. by rewrite lookup_fmap fmap_Some=>-[? [/HB [?[-> ?]] ->]] /=. }
  rewrite lft_vs_unfold; iDestruct "Hvs" as (n) "[Hcnt Hvs]".
  iDestruct (big_sepS_filter_acc (⊂ κ) _ _ (dom _ I) with "Halive")
    as "[Halive Halive']".
  { intros κ'. rewrite elem_of_dom. eauto. }
  iApply fupd_trans. iApply fupd_mask_mono; first by apply union_subseteq_l.
  iMod ("Hvs" $! I Vs with "[//] [HI Halive Hbox Hbor] HP Hκ") as "(Hinv & HQ & Hcnt')".
  { rewrite lft_vs_inv_unfold. iFrame. rewrite /lft_bor_dead.
    iExists ((λ s, match s with Bor_in V => V | _ => ∅ end) <$> B), P.
    rewrite -!map_fmap_compose. iFrame. erewrite map_fmap_ext; [done|].
    by move=>i x /HB [?[-> _]]. }
  rewrite lft_vs_inv_unfold; iDestruct "Hinv" as "(?&HI&Halive)".
  iSpecialize ("Halive'" with "Halive").
  iMod (own_cnt_update_2 with "Hcnt Hcnt'") as "?".
  { apply auth_update_dealloc, (nat_local_update _ _ 0 0); omega. }
  rewrite /Iinv. iFrame "Hdead Halive' HI".
  iModIntro. iMod (lft_inh_kill with "[$Hinh $HQ]"); first set_solver+.
  iModIntro. rewrite /lft_inv_dead. iExists Q, (Vs κ). by iFrame.
Qed.

Lemma lfts_kill A (I : gmap lft lft_names) (K K' : gset lft) (Vs : lft → View) :
  let Iinv K' := (own_ilft_auth I ∗ [∗ set] κ' ∈ K', lft_inv_alive κ' (Vs κ'))%I in
  (∀ κ κ', κ ∈ K → is_Some (I !! κ') → κ' ⊆ κ → Vs κ ⊑ Vs κ') →
  K ⊥ K' →
  (∀ κ κ', κ ∈ K → is_Some (I !! κ') → κ ⊆ κ' → κ' ∈ K) →
  (∀ κ, lft_alive_in A κ → is_Some (I !! κ) → κ ∉ K → κ ∈ K') →
  Iinv K' -∗ ([∗ set] κ ∈ K, obj [†κ] ∗
    (lft_inv_alive κ (Vs κ) ∗ ⌜@lft_alive_in View A κ⌝ ∨
     lft_inv_dead κ (Vs κ) ∗ ⌜lft_dead_in A κ⌝))
    ={↑borN ∪ ↑inhN}=∗ Iinv K' ∗ [∗ set] κ ∈ K, lft_inv_dead κ (Vs κ).
Proof.
  intros Iinv HVs. revert K'.
  induction (collection_wf K) as [K _ IH]=> K' HKK' HK HK'.
  iIntros "[HI Halive] HK".
  pose (Kalive := filter (lft_alive_in A) K).
  destruct (decide (Kalive = ∅)) as [HKalive|].
  { iModIntro. rewrite /Iinv. iFrame.
    iApply (@big_sepS_impl with "[$HK]"); iAlways.
    rewrite /lft_inv. iIntros (κ Hκ) "[_ [[_ %]|[$ _]]]". set_solver. }
  destruct (minimal_exists_L (⊂) Kalive)
    as (κ & [Hκalive HκK]%elem_of_filter & Hκmin); first done.
  iDestruct (@big_sepS_delete with "HK") as "[[Hκ Hκinv] HK]"; first done.
  iDestruct "Hκinv" as "[[Hκalive _]|[_ %]]"; last first.
  { by destruct (lft_alive_and_dead_in A κ). }
  assert (κ ∉ K') as HκK' by set_solver +HκK HKK'.
  specialize (IH (K ∖ {[ κ ]})). feed specialize IH; [set_solver +HκK|set_solver +HVs|].
  iMod (IH ({[ κ ]} ∪ K') with "[HI Halive Hκalive] HK") as "[[HI Halive] Hdead]".
  { set_solver +HKK'. }
  { intros κ' κ''.
    rewrite !elem_of_difference !elem_of_singleton=> -[? Hneq] ??.
    split; [by eauto|]; intros ->.
    eapply (minimal_strict_1 _ _ κ' Hκmin), strict_spec_alt; eauto.
    apply elem_of_filter; eauto using lft_alive_in_subseteq. }
  { intros κ' Hκ'. destruct (decide (κ' = κ)) as [->|Hκκ']; [set_solver +|].
    specialize (HK' _ Hκ'). set_solver +Hκκ' HK'. }
  { rewrite /Iinv big_sepS_insert //. iFrame. }
  iDestruct (@big_sepS_insert with "Halive") as "[Hκalive Halive]"; first done.
  iMod (lft_kill with "[$HI $Halive $Hdead] Hκalive Hκ")
    as "[(HI&Halive&Hdead) Hκdead]".
  { auto. }
  { intros κ' ? [??]%strict_spec_alt.
    rewrite elem_of_difference elem_of_singleton; eauto. }
  { intros κ' ??. eapply HK'; [|done|].
    - by eapply lft_alive_in_subseteq, gmultiset_subset_subseteq.
    - intros ?. eapply (minimal_strict_1 _ _ _ Hκmin); eauto.
      apply elem_of_filter; split; last done.
      eapply lft_alive_in_subseteq, gmultiset_subset_subseteq; eauto. }
  iModIntro. rewrite /Iinv (big_sepS_delete _ K) //. iFrame.
Qed.

Definition kill_set (I : gmap lft lft_names) (Λ : atomic_lft) : gset lft :=
  filter (Λ ∈) (dom (gset lft) I).

Lemma elem_of_kill_set I Λ κ : κ ∈ kill_set I Λ ↔ Λ ∈ κ ∧ is_Some (I !! κ).
Proof. by rewrite /kill_set elem_of_filter elem_of_dom. Qed.

Lemma exists_Vs A (K : gset lft) :
  ([∗ set] κ ∈ K, lft_inv A κ) -∗
  ∃ Vs,
    ⌜(∀ κ, κ ∈ K → lft_has_view A κ (Vs κ))⌝ ∗
    ⌜(∀ κ κ', κ ∈ K → κ' ∈ K → κ' ⊆ κ → Vs κ ⊑ Vs κ')⌝ ∗
    ([∗ set] κ ∈ K, lft_inv_alive κ (Vs κ) ∗ ⌜lft_alive_in A κ⌝ ∨
                    lft_inv_dead κ (Vs κ) ∗ ⌜lft_dead_in A κ⌝).
Proof.
  induction (collection_wf K) as [K _ IH]. iIntros "HK".
  destruct (decide (K = ∅)) as [->|].
  { iExists (λ _, ∅). repeat (iSplit; [by auto|]). by rewrite !big_sepS_empty. }
  destruct (minimal_exists_L (⊂) K) as (κ & HκK & Hκmin); first done.
  rewrite big_sepS_delete //. iDestruct "HK" as "[Hinv HK]".
  iDestruct (IH with "HK") as (Vs) "(Hhv0 & Hmono & HK)". set_solver +HκK.
  iDestruct "Hmono" as %Hmono.
  rewrite /lft_inv. iDestruct "Hinv" as (Vκ) "[Hhv Hinv]".
  iDestruct "Hhv" as %Hhv. iDestruct "Hhv0" as %Hhv0.
  iExists (<[κ := Vκ ⊔ foldr join ∅ (Vs <$> elements (filter (κ ⊂) K))]>Vs).
  repeat iSplit.
  - iPureIntro. intros κ' Hκ'K Λ HΛ. destruct (decide (κ = κ')) as [<-|].
    + rewrite functions.fn_lookup_insert. specialize (Hhv Λ HΛ).
      destruct (A !! Λ) as [[b VΛ]|] eqn:EQVΛ=>//=.
      apply semilattice_join_lub; [done|].
      assert (HFA : Forall (λ κ', Vs κ' ⊑ VΛ) (elements (filter (κ ⊂) K))).
      { apply set_Forall_elements. intros κ'. rewrite elem_of_filter=>-[Hκκ' Hκ'K'].
        specialize (λ H, Hhv0 κ' H Λ). rewrite EQVΛ in Hhv0. apply Hhv0.
        - rewrite elem_of_difference elem_of_singleton. split; [done|intros ->].
            by eapply strict_ne.
        - eapply gmultiset_elem_of_subseteq; [done|]. apply Hκκ'. }
      clear -HFA. induction elements as [|?? IH]=>//=; [apply semilattice_bottom|].
      inversion_clear HFA. apply semilattice_join_lub; auto.
    + rewrite functions.fn_lookup_insert_ne //. apply Hhv0, HΛ.
      rewrite elem_of_difference elem_of_singleton. auto.
  - iPureIntro. intros κ1 κ2 Hκ1 Hκ2 Hκ1κ2.
    destruct (decide (κ1 = κ)) as [->|], (decide (κ2 = κ)) as [->|];
      rewrite ?functions.fn_lookup_insert ?functions.fn_lookup_insert_ne //.
    + destruct (Hκmin κ2) as [_ []]=>//. apply strict_spec_alt. auto.
    + etrans; [|apply semilattice_join_le_r].
      assert (Hκ1K : κ1 ∈ elements (filter (κ ⊂) K)).
      { apply elem_of_elements. rewrite elem_of_filter.
        split; [|done]. apply strict_spec_alt. auto. }
      clear -Hκ1K. induction Hκ1K; [by apply semilattice_join_le_l|].
      etrans; [done|apply semilattice_join_le_r].
    + apply Hmono=>//; rewrite elem_of_difference elem_of_singleton; auto.
  - rewrite (big_sepS_delete _ K) //. iSplitL "Hinv".
    + by rewrite functions.fn_lookup_insert -semilattice_join_le_l.
    + iApply (@big_sepS_impl with "[$HK]"). iAlways. iIntros (κ').
      rewrite elem_of_difference elem_of_singleton. iIntros ([??]) "H".
        rewrite functions.fn_lookup_insert_ne //.
Qed.

Lemma lft_create E V :
  ↑lftN ⊆ E →
  lft_ctx ={E}=∗ ∃ κ, 1.[κ] V ∗ □ (∀ V', ⌜V ⊑ V'⌝ -∗ 1.[κ] V' ={↑lftN,∅}▷=∗ [†κ] V').
Proof.
  iIntros (?) "#LFT".
  iInv mgmtN as (A I) "(>HA & >HI & Hinv)" "Hclose".
  destruct (exist_fresh (dom (gset _) A)) as [Λ HΛ%not_elem_of_dom].
  iMod (own_update with "HA") as "[HA HΛ]".
  { apply auth_update_alloc, (alloc_singleton_local_update _ Λ (Cinl (1%Qp, V)))=>//.
    by rewrite lookup_fmap HΛ. }
  iMod ("Hclose" with "[HA HI Hinv]") as "_".
  { iNext. rewrite /lfts_inv /own_alft_auth.
    iExists (<[Λ:=(true, V)]>A), I. rewrite /to_alftUR fmap_insert; iFrame.
    iApply (@big_sepS_impl with "[$Hinv]").
    iAlways. rewrite /lft_inv. iIntros (κ ?) "H". iDestruct "H" as (Vκ) "[Hhv H]".
    iDestruct "Hhv" as %Hhv. iExists Vκ. iSplit.
    - iPureIntro. intros Λ' HΛ'. specialize (Hhv Λ' HΛ').
      rewrite lookup_insert_ne //. intros <-. by rewrite HΛ in Hhv.
    - iDestruct "H" as "[[Hκ %]|[Hκ %]]".
      + iLeft. iFrame "Hκ". iPureIntro. by apply lft_alive_in_insert.
      + iRight. iFrame "Hκ". iPureIntro. by apply lft_dead_in_insert. }
  iModIntro; iExists {[ Λ ]}. iSplitL.
  { rewrite /= big_sepMS_singleton. auto. }
  clear I A HΛ. iAlways. iIntros (V' _) "HΛ".
  iApply (step_fupd_mask_mono (↑lftN) _ _ (↑lftN∖↑mgmtN));  [set_solver..|].
  iInv mgmtN as (A I) "(>HA & >HI & Hinv)" "Hclose".
  iMod (ilft_create _ _ {[Λ]} with "HA HI Hinv") as "H". clear A I.
  iDestruct "H" as (A I) "(% & HA & HI & Hinv)".
  rewrite /lft_tok /= big_sepMS_singleton. iDestruct "HΛ" as (V'0) "[% HΛ]".
  iDestruct (own_valid_2 with "HA HΛ")
    as %[[s [Hs Hincl%Some_included]]%singleton_included Hv]%auth_valid_discrete_2.
  destruct Hincl; last first.
  { destruct (exclusive_included (Cinl (1%Qp, V'0)) s)=>//. move: (Hv Λ). by rewrite Hs. }
  setoid_subst. revert Hs.
  case Eqs : (to_alftUR A !! Λ)=>[[[]| |]|];
    (try by inversion 1); intros EQ%(inj Some); try by inversion EQ.
  apply (inj Cinl), (inj2 pair) in EQ. destruct EQ. setoid_subst.
  assert (EQAΛ : A !! Λ = Some (true, V'0)).
  { rewrite lookup_fmap in Eqs. revert Eqs. by case: (A!!Λ)=>[[[]?]|]; intros [=->]. }
  iDestruct (exists_Vs with "Hinv") as (Vs) "(>% & >% & Hinv)".
  iMod (own_update_2 with "HA HΛ") as "[HA HΛ]".
  { by eapply auth_update, singleton_local_update,
       (exclusive_local_update _ (Cinr (to_agree (Vs {[Λ]})))). }
  iDestruct "HΛ" as "#HΛ". iModIntro; iNext.
  pose (K := kill_set I Λ).
  pose (K' := filter (lft_alive_in A) (dom (gset lft) I) ∖ K).
  destruct (proj1 (subseteq_disjoint_union_L (K ∪ K') (dom (gset lft) I))) as (K''&HI&HK'').
  { set_solver+. }
  assert (K ⊥ K') by set_solver+.
  rewrite HI !big_sepS_union //. iDestruct "Hinv" as "[[HinvK HinvD] Hinv]".
  iApply fupd_trans. iApply (fupd_mask_mono (↑borN ∪ ↑inhN));
                       first by apply union_least; solve_ndisj.
  iMod (lfts_kill A I K K' Vs with "[$HI HinvD] [HinvK]") as "[[HI HinvD] HinvK]".
  { intros κ κ' [_ ?%elem_of_dom]%elem_of_kill_set Hκ'%elem_of_dom Hκ'κ. auto. }
  { done. }
  { intros κ κ' [??]%elem_of_kill_set ??. apply elem_of_kill_set.
    split; last done. by eapply gmultiset_elem_of_subseteq. }
  { intros κ ???. rewrite elem_of_difference elem_of_filter elem_of_dom. auto. }
  { iApply (@big_sepS_impl with "[$HinvD]"); iIntros "!#".
    iIntros (κ [[Hκ _]%elem_of_filter _]%elem_of_difference) "[[$ _]|[_ %]]".
    by edestruct @lft_alive_and_dead_in. }
  { iApply (@big_sepS_impl with "[$HinvK]"); iIntros "!#".
    iIntros (κ [? ?%elem_of_dom]%elem_of_kill_set) "$". rewrite /lft_dead /=.
    iExists _, _, _. iIntros "{$HΛ} !%". by split. }
  iModIntro. iMod ("Hclose" with "[-]") as "_"; last first.
  { iModIntro. iExists Λ, _. iIntros "{$HΛ} !%".
    rewrite elem_of_singleton. split; [done|]. etrans; [|done].
    assert (Hhv : lft_has_view A {[Λ]} (Vs {[Λ]})).
    { assert ({[Λ]} ∈ dom (gset lft) I) by by apply elem_of_dom. auto. }
    move: (Hhv Λ). rewrite EQAΛ elem_of_singleton /=. auto. }
  set (A' := <[Λ:=(false, Vs {[Λ]})]>A).
  assert (Hhv : ∀ κ, κ ∈ dom (gset _) I → lft_has_view A' κ (Vs κ)).
  { intros κ Hκ Λ' HΛ'. assert (Hhv : lft_has_view A κ (Vs κ)) by auto.
    specialize (Hhv Λ' HΛ').
    destruct (decide (Λ = Λ')) as [<-|]; rewrite ?lookup_insert ?lookup_insert_ne //=.
    assert ({[Λ]} ∈ dom (gset lft) I) by by apply elem_of_dom.
    assert ({[Λ]} ⊆ κ) by by apply gmultiset_elem_of_singleton_subseteq. auto. }
  iNext. iExists A', I. rewrite /own_alft_auth /to_alftUR fmap_insert. iFrame "HA HI".
  rewrite HI !big_sepS_union //. iSplitL "HinvK HinvD"; first iSplitL "HinvK".
  - iApply (@big_sepS_impl with "[$HinvK]"); iIntros "!#".
    iIntros (κ [? HκK%elem_of_dom]%elem_of_kill_set) "Hdead".
    rewrite /lft_inv. iExists (Vs κ). iSplitR; [by auto|].
    iRight. iFrame. iPureIntro. by apply lft_dead_in_insert_false'.
  - iApply (@big_sepS_impl with "[$HinvD]"); iIntros "!#".
    iIntros (κ [[Hκ HκI]%elem_of_filter HκK]%elem_of_difference) "Halive".
    rewrite /lft_inv. iExists (Vs κ). iSplitR; [by auto|].
    iLeft. iFrame "Halive". iPureIntro. apply lft_alive_in_insert_false; last done.
    move: HκK. rewrite elem_of_kill_set -elem_of_dom. set_solver +HκI.
  - iApply (@big_sepS_impl with "[$Hinv]"); iIntros "!#".
    rewrite /lft_inv. iIntros (κ Hκ) "Hinv". iExists (Vs κ). iSplit.
    { iPureIntro. apply Hhv. set_solver +HI Hκ. }
    iDestruct "Hinv" as "[[? %]|[? %]]".
    + iLeft. iFrame. iPureIntro.
      apply lft_alive_in_insert_false; last done. intros ?.
      assert (κ ∈ K) by (rewrite elem_of_kill_set -elem_of_dom HI elem_of_union; auto).
      eapply HK'', Hκ. rewrite elem_of_union. auto.
    + iRight. iFrame. iPureIntro. by apply lft_dead_in_insert_false.
Qed.
End creation.
