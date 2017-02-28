From lrust.lifetime Require Export primitive.
From lrust.lifetime Require Import faking.
From iris.algebra Require Import csum auth frac gmap agree gset.
From iris.base_logic Require Import big_op.
From iris.base_logic.lib Require Import boxes.
From iris.proofmode Require Import tactics.
Set Default Proof Using "Type".

Section creation.
Context `{invG Σ, lftG Σ}.
Implicit Types κ : lft.

Lemma lft_kill (I : gmap lft lft_names) (A : gmap atomic_lft (bool * coPset))
               (K K' : gset lft) (κ : lft) (E : coPset):
  let Iinv := (
    own_ilft_auth I ∗
    ([∗ set] κ' ∈ K, lft_inv_alive A κ') ∗
    ([∗ set] κ' ∈ K', lft_inv_dead κ'))%I in
  (∀ E', (∀ Λ b EΛ, Λ ∈ κ → A !! Λ = Some (b, EΛ) → E' ⊆ EΛ) → E' ⊆ E) →
  (∀ κ', is_Some (I !! κ') → κ' ⊂ κ → κ' ∈ K) →
  (∀ κ', is_Some (I !! κ') → κ ⊂ κ' → κ' ∈ K') →
  Iinv -∗ lft_inv_alive A κ -∗ [†κ] ={E ∪ ↑borN ∪ ↑inhN}=∗ Iinv ∗ lft_inv_dead κ.
Proof.
  iIntros (Iinv HE HK HK') "(HI & Halive & Hdead) Hlalive Hκ".
  rewrite lft_inv_alive_unfold;
    iDestruct "Hlalive" as (P Q) "(Hbor & Hvs & Hinh)".
  rewrite /lft_bor_alive; iDestruct "Hbor" as (B) "(Hbox & Hbor & HB)".
  iAssert ⌜∀ i s, B !! i = Some s → s = Bor_in⌝%I with "[#]" as %HB.
  { iIntros (i s HBI).
    iDestruct (big_sepM_lookup _ B with "HB") as "HB"=> //.
    destruct s as [|q|κ']; rewrite /bor_cnt //.
    { iDestruct (lft_tok_dead with "HB Hκ") as "[]". }
    iDestruct "HB" as "[% Hcnt]".
    iDestruct (own_cnt_auth with "HI Hcnt") as %?.
    iDestruct (@big_sepS_elem_of with "Hdead") as "Hdead"; first by eauto.
    rewrite /lft_inv_dead; iDestruct "Hdead" as (R) "(_ & Hcnt' & _)".
    iDestruct (own_cnt_valid_2 with "Hcnt' Hcnt")
      as %[?%nat_included _]%auth_valid_discrete_2; omega. }
  iMod (box_empty with "Hbox") as "[HP Hbox]"=>//; first set_solver.
  { intros i s. by rewrite lookup_fmap fmap_Some=> -[? [/HB -> ->]]. }
  rewrite lft_vs_unfold; iDestruct "Hvs" as (n) "[Hcnt Hvs]".
  iDestruct (big_sepS_filter_acc (⊂ κ) _ _ (dom _ I) with "Halive")
    as "[Halive Halive']".
  { intros κ'. rewrite elem_of_dom. eauto. }
  iApply fupd_trans. iApply fupd_mask_mono; first apply union_subseteq_l.
  iMod ("Hvs" $! I E with "[] [HI Halive Hbox Hbor] HP Hκ")
    as "(Hinv & HQ & Hcnt')"; first done.
  { rewrite lft_vs_inv_unfold. iFrame. rewrite /lft_bor_dead.
    iExists (dom _ B), P. rewrite !to_gmap_dom -map_fmap_compose.
    rewrite (map_fmap_ext _ ((1%Qp,) ∘ to_agree) B); last naive_solver.
    iFrame. }
  rewrite lft_vs_inv_unfold; iDestruct "Hinv" as "(?&HI&Halive)".
  iModIntro. iSpecialize ("Halive'" with "Halive").
  iMod (own_cnt_update_2 with "Hcnt Hcnt'") as "?".
  { apply auth_update_dealloc, (nat_local_update _ _ 0 0); omega. }
  rewrite /Iinv. iFrame "Hdead Halive' HI".
  iMod (lft_inh_kill with "[$Hinh $HQ]"); first set_solver+.
  iModIntro. rewrite /lft_inv_dead. iExists Q. by iFrame.
Qed.

Lemma lfts_kill A (I : gmap lft lft_names) (K K' : gset lft) (E : coPset):
  let Iinv K' := (own_ilft_auth I ∗ [∗ set] κ' ∈ K', lft_inv_alive A κ')%I in
  (∀ E' κ, κ ∈ K → (∀ Λ b EΛ, Λ ∈ κ → A !! Λ = Some (b, EΛ) → E' ⊆ EΛ) → E' ⊆ E) →
  (∀ κ κ', κ ∈ K → is_Some (I !! κ') → κ ⊆ κ' → κ' ∈ K) →
  (∀ κ κ', κ ∈ K → lft_alive_in A κ → is_Some (I !! κ') →
    κ' ∉ K → κ' ⊂ κ → κ' ∈ K') →
  Iinv K' -∗ ([∗ set] κ ∈ K, lft_inv A κ ∗ [†κ])
    ={E ∪ ↑borN ∪ ↑inhN}=∗ Iinv K' ∗ [∗ set] κ ∈ K, lft_inv_dead κ.
Proof.
  intros Iinv. revert K'.
  induction (collection_wf K) as [K _ IH]=> K' HE HK HK'.
  iIntros "[HI Halive] HK".
  pose (Kalive := filter (lft_alive_in A) K).
  destruct (decide (Kalive = ∅)) as [HKalive|].
  { iModIntro. rewrite /Iinv. iFrame.
    iApply (@big_sepS_impl with "[$HK]"); iAlways.
    rewrite /lft_inv. iIntros (κ Hκ) "[[[_ %]|[$ _]] _]". set_solver. }
  destruct (minimal_exists_L (⊂) Kalive)
    as (κ & [Hκalive HκK]%elem_of_filter & Hκmin); first done.
  iDestruct (@big_sepS_delete with "HK") as "[[Hκinv Hκ] HK]"; first done.
  iDestruct (lft_inv_alive_in with "Hκinv") as "Hκalive"; first done.
  iAssert ⌜κ ∉ K'⌝%I with "[#]" as %HκK'.
  { iIntros (Hκ). iApply (lft_inv_alive_twice A κ with "Hκalive").
    by iApply (@big_sepS_elem_of with "Halive"). }
  specialize (IH (K ∖ {[ κ ]})). feed specialize IH; [set_solver +HκK|].
  iMod (IH ({[ κ ]} ∪ K') with "[HI Halive Hκalive] HK") as "[[HI Halive] Hdead]".
  { intros ?? Hκ ?. eapply HE; last done. set_solver+Hκ. }
  { intros κ' κ''.
    rewrite !elem_of_difference !elem_of_singleton=> -[? Hneq] ??.
    split; [by eauto|]; intros ->.
    eapply (minimal_strict_1 _ _ κ' Hκmin), strict_spec_alt; eauto.
    apply elem_of_filter; eauto using lft_alive_in_subseteq. }
  { intros κ' κ'' Hκ' ? [γs'' ?].
    destruct (decide (κ'' = κ)) as [->|]; [set_solver +|].
    move: Hκ'; rewrite not_elem_of_difference elem_of_difference
       elem_of_union not_elem_of_singleton elem_of_singleton.
    intros [??] [?|?]; eauto. }
  { rewrite /Iinv big_sepS_insert //. iFrame. }
  iDestruct (@big_sepS_insert with "Halive") as "[Hκalive Halive]"; first done.
  iMod (lft_kill with "[$HI $Halive $Hdead] Hκalive Hκ")
    as "[(HI&Halive&Hdead) Hκdead]"; first by eauto.
  { intros κ' ??. eapply (HK' κ); eauto.
    intros ?. eapply (minimal_strict_1 _ _ _ Hκmin); eauto.
    apply elem_of_filter; split; last done.
    eapply lft_alive_in_subseteq, gmultiset_subset_subseteq; eauto. }
  { intros κ' ? [??]%strict_spec_alt.
    rewrite elem_of_difference elem_of_singleton; eauto. }
  iModIntro. rewrite /Iinv (big_sepS_delete _ K) //. iFrame.
Qed.

Definition kill_set (I : gmap lft lft_names) (Λ : atomic_lft) : gset lft :=
  filter (Λ ∈) (dom (gset lft) I).

Lemma elem_of_kill_set I Λ κ : κ ∈ kill_set I Λ ↔ Λ ∈ κ ∧ is_Some (I !! κ).
Proof. by rewrite /kill_set elem_of_filter elem_of_dom. Qed.
Lemma kill_set_subseteq I Λ : kill_set I Λ ⊆ dom (gset lft) I.
Proof. intros κ [??]%elem_of_kill_set. by apply elem_of_dom. Qed.

Definition down_close (A : gmap atomic_lft (bool * coPset))
    (I : gmap lft lft_names) (K : gset lft) : gset lft :=
  filter (λ κ, κ ∉ K ∧
    set_Exists (λ κ', κ ⊂ κ' ∧ lft_alive_in A κ') K) (dom (gset lft) I).
Lemma elem_of_down_close A I K κ :
  κ ∈ down_close A I K ↔
    is_Some (I !! κ) ∧ κ ∉ K ∧ ∃ κ', κ' ∈ K ∧ κ ⊂ κ' ∧ lft_alive_in A κ'.
Proof. rewrite /down_close elem_of_filter elem_of_dom /set_Exists. tauto. Qed.

Lemma down_close_lft_alive_in A I K κ : κ ∈ down_close A I K → lft_alive_in A κ.
Proof.
  rewrite elem_of_down_close; intros (?&?&?&?&?&?).
  eapply lft_alive_in_subseteq, gmultiset_subset_subseteq; eauto.
Qed.
Lemma down_close_disjoint A I K : K ⊥ down_close A I K.
Proof. intros κ. rewrite elem_of_down_close. naive_solver. Qed.
Lemma down_close_subseteq A I K :
  down_close A I K ⊆ dom (gset lft) I.
Proof. intros κ [??]%elem_of_down_close. by apply elem_of_dom. Qed.

Lemma lft_create E F :
  ↑lftN ⊆ E → ↑lftN ⊆ F →
  lft_ctx ={F}=∗ ∃ κ, 1.[κ,E∖↑lftN] ∗ □ (∀ E', 1.[κ,E'] ={E,E∖↑lftN}▷=∗ [†κ]).
Proof.
  iIntros (??) "#LFT".
  iInv mgmtN as (A I) "(>HA & >HI & Hinv)" "Hclose".
  destruct (exist_fresh (dom (gset _) A)) as [Λ HΛ%not_elem_of_dom].
  iMod (own_update with "HA") as "[HA HΛ]".
  { apply auth_update_alloc,
          (alloc_singleton_local_update _ Λ (Some (Cinl 1%Qp), to_agree (E∖↑lftN)))=>//.
    by rewrite lookup_fmap HΛ. }
  iMod ("Hclose" with "[HA HI Hinv]") as "_".
  { iNext. rewrite /lfts_inv /own_alft_auth.
    iExists (<[Λ:=(true, _)]>A), I. rewrite /to_alftUR fmap_insert; iFrame.
    iApply (@big_sepS_impl with "[$Hinv]").
    iAlways. rewrite /lft_inv. iIntros (κ ?) "[[Hκ %]|[Hκ %]]".
    - iLeft. rewrite lft_inv_alive_insert //. iFrame "Hκ".
      iPureIntro. by apply lft_alive_in_insert.
    - iRight. iFrame "Hκ". iPureIntro. by apply lft_dead_in_insert. }
  iAssert (own alft_name (◯ {[Λ := (None, to_agree (E∖↑lftN))]})) as "#HE".
  { rewrite -{1}(agree_idemp (to_agree _)) -(right_id None _ (Some _)) -pair_op
            -op_singleton auth_frag_op own_op.
    iDestruct "HΛ" as "[_ $]". }
  iModIntro; iExists {[ Λ ]}. iSplitL.
  { rewrite {1}/lft_tok big_sepMS_singleton. iSplit; first by iPureIntro; set_solver.
    iExists _. iIntros "{$HΛ} !%". set_solver. }
  clear I A HΛ. rewrite /lft_tok. iIntros "!# * [_ HΛ]".
  iApply (step_fupd_mask_mono E _ _ (E∖↑mgmtN)); [solve_ndisj..|].
  iInv mgmtN as (A I) "(>HA & >HI & Hinv)" "Hclose".
  rewrite big_sepMS_singleton. iDestruct "HΛ" as (E'') "[% HΛ]".
  iDestruct (own_valid_2 with "HA HΛ")
    as %[[s [Hs Hincl]]%singleton_included Hv]%auth_valid_discrete_2.
  specialize (Hv Λ). revert Hs Hv.
  case EQs' : (to_alftUR A !! Λ) => [[]|]; inversion_clear 1=>-[/= _ Hv]. setoid_subst.
  move: Hincl => /Some_included_total /prod_included /= [/option_included Hincl1 Hincl2].
  destruct Hincl1 as [[=]|(?&?&[=?]&?&?)]. subst.
  apply to_agree_uninj in Hv. destruct Hv as [? EQag]. rewrite <-EQag in Hincl2.
  apply to_agree_included, leibniz_equiv in Hincl2. subst x.
  iDestruct (own_valid_2 with "HE HΛ") as %Hv. rewrite -auth_frag_op op_singleton in Hv.
  apply singleton_valid, proj2, to_agree_comp_valid, leibniz_equiv in Hv. subst.
  iMod (own_update_2 with "HA HΛ") as "[HA HΛ]".
  { by eapply auth_update, singleton_local_update, prod_local_update_1,
              option_local_update, (exclusive_local_update _ (Cinr ())). }
  iDestruct "HΛ" as "#HΛ". iModIntro; iNext.
  pose (K := kill_set I Λ); pose (K' := down_close A I K).
  assert (K ⊥ K') by (by apply down_close_disjoint).
  destruct (proj1 (subseteq_disjoint_union_L (K ∪ K') (dom (gset lft) I))) as (K''&HI&HK'').
  { apply union_least. apply kill_set_subseteq. apply down_close_subseteq. }
  rewrite HI !big_sepS_union //. iDestruct "Hinv" as "[[HinvK HinvD] Hinv]".
  iAssert ([∗ set] κ ∈ K', lft_inv_alive A κ)%I with "[HinvD]" as "HinvD".
  { iApply (@big_sepS_impl with "[$HinvD]"); iIntros "!#".
    iIntros (κ Hκ) "?". iApply lft_inv_alive_in; last done.
    eauto using down_close_lft_alive_in. }
  iAssert ([∗ set] κ ∈ K, lft_inv A κ ∗ [† κ])%I with "[HinvK]" as "HinvK".
  { iApply (@big_sepS_impl with "[$HinvK]"); iIntros "!#".
    iIntros (κ [? _]%elem_of_kill_set) "$". rewrite /lft_dead. eauto. }
  iApply fupd_trans. iApply (fupd_mask_mono ((E ∖ ↑lftN) ∪ ↑borN ∪ ↑inhN)).
  { repeat apply union_least; solve_ndisj. }
  iMod (lfts_kill A I K K' with "[$HI $HinvD] HinvK") as "[[HI HinvD] HinvK]".
  { intros F' κ Hκ HF'. specialize (HF' Λ).
    rewrite lookup_fmap in EQs'. destruct (A!!Λ) as [[]|]; try done.
    injection EQs'=>? ?. subst. apply (inj to_agree), leibniz_equiv in EQag. subst.
    by eapply HF'; first eapply elem_of_kill_set. }
  { intros κ κ' [??]%elem_of_kill_set ??. apply elem_of_kill_set.
    split; last done. by eapply gmultiset_elem_of_subseteq. }
  { intros κ κ' ?????. apply elem_of_down_close; eauto 10. }
  iModIntro. iMod ("Hclose" with "[-]") as "_"; last first.
  { iModIntro. rewrite /lft_dead. iExists Λ, _.
    rewrite elem_of_singleton. auto. }
  iNext. iExists (<[Λ:=(false, _)]>A), I.
  rewrite /own_alft_auth /to_alftUR fmap_insert -EQag. iFrame "HA HI".
  rewrite HI !big_sepS_union //.
  iSplitL "HinvK HinvD"; first iSplitL "HinvK".
  - iApply (@big_sepS_impl with "[$HinvK]"); iIntros "!#".
    iIntros (κ [? _]%elem_of_kill_set) "Hdead". rewrite /lft_inv.
    iRight. iFrame. iPureIntro. by apply lft_dead_in_insert_None'.
  - iApply (@big_sepS_impl with "[$HinvD]"); iIntros "!#".
    iIntros (κ Hκ) "Halive". rewrite /lft_inv.
    assert (Λ ∉ κ).
    { apply elem_of_down_close in Hκ as (?&HFOO&_).
      move: HFOO. rewrite elem_of_kill_set. tauto. }
    iLeft. rewrite lft_inv_alive_insert_notin //. iFrame "Halive". iPureIntro.
    assert (lft_alive_in A κ) as Halive by (by eapply down_close_lft_alive_in).
    by apply lft_alive_in_insert_notin.
  - iApply (@big_sepS_impl with "[$Hinv]"); iIntros "!#".
    rewrite /lft_inv. iIntros (κ Hκ) "[[? %]|[? %]]".
    + assert (Λ ∉ κ).
      { have:(κ ∉ K). { intros HK. eapply HK''; [rewrite elem_of_union|]; eauto. }
        rewrite elem_of_kill_set not_and_l. intros [|HΛ]; first done.
        contradict HΛ. apply elem_of_dom. set_solver +HI Hκ. }
      iLeft. rewrite lft_inv_alive_insert_notin //. iFrame. iPureIntro.
      by apply lft_alive_in_insert_notin.
    + iRight. iFrame. iPureIntro. by apply lft_dead_in_insert_None.
Qed.
End creation.
