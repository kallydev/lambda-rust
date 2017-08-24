From lrust.lifetime Require Export primitive.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import csum auth frac gmap agree gset.
From iris.base_logic Require Import big_op.
Set Default Proof Using "Type".

Section accessors.
Context `{invG Σ, lftG View Σ}.
Implicit Types κ : lft.

(* Internal helper lemmas *)
Lemma bor_open_internal E P κ s Pb q Vκ Vbor Vtok :
  ↑borN ⊆ E →
  slice borN s P -∗ ▷ lft_bor_alive κ Vκ Pb -∗
  idx_bor_own (κ, s) Vbor -∗ (q).[κ] Vtok ={E}=∗
    ∃ V, ⌜V ⊑ Vbor⌝ ∗ ▷ lft_bor_alive κ Vκ Pb ∗
         own_bor κ (◯ {[s := Excl (Bor_open q Vtok V)]}) ∗ ▷ P V.
Proof.
  iIntros (?) "Hslice Halive Hbor Htok". rewrite /lft_bor_alive /idx_bor_own.
  iDestruct "Halive" as (B) "(Hbox & >Hown & HB)".
  iDestruct "Hbor" as (V') "(HVV' & Hbor)". iDestruct "HVV'" as %HVV'.
  iDestruct (own_bor_valid_2 with "Hown Hbor")
    as %[EQB%to_borUR_included _]%auth_valid_discrete_2.
  iMod (slice_empty _ _ true with "Hslice Hbox") as "[HP Hbox]".
    solve_ndisj. by rewrite lookup_fmap EQB.
  rewrite -(fmap_insert bor_filled _ _ (Bor_open q Vtok V')).
  iMod (own_bor_update_2 with "Hown Hbor") as "[Hown Hbor]". apply auth_update.
  { eapply singleton_local_update. by rewrite lookup_fmap EQB.
    by apply (exclusive_local_update _ (Excl (Bor_open q Vtok V'))). }
  iExists V'. rewrite -fmap_insert. iFrame "∗%". iExists _. iFrame.
  rewrite -insert_delete big_sepM_insert ?lookup_delete // big_sepM_delete //=.
  simpl. by iDestruct "HB" as "[$$]".
Qed.

Lemma bor_close_internal E P κ s Pb q Vκ V Vtok Vtok' :
  ↑borN ⊆ E → Vtok ⊑ Vtok' →
  slice borN s P -∗ ▷ lft_bor_alive κ Vκ Pb -∗
  own_bor κ (◯ {[s := Excl (Bor_open q Vtok V)]}) -∗ ▷ P (Vtok' ⊔ V) ={E}=∗
    ▷ lft_bor_alive κ (Vtok' ⊔ Vκ) Pb ∗ idx_bor_own (κ, s) (Vtok' ⊔ V) ∗ (q).[κ] Vtok'.
Proof.
  iIntros (? HVV') "Hslice Halive Hbor HP". unfold lft_bor_alive, idx_bor_own.
  iDestruct "Halive" as (B) "(Hbox & >Hown & HB)".
  iDestruct (own_bor_valid_2 with "Hown Hbor")
    as %[EQB%to_borUR_included _]%auth_valid_discrete_2.
  iMod (slice_fill _ _ true with "Hslice HP Hbox") as "Hbox".
    solve_ndisj. by rewrite lookup_fmap EQB.
  rewrite -(fmap_insert bor_filled _ _ (Bor_in (Vtok' ⊔ V))).
  iMod (own_bor_update_2 with "Hown Hbor") as "Hbor". apply auth_update.
  { eapply singleton_local_update. by rewrite lookup_fmap EQB.
    by apply (exclusive_local_update _ (Excl (Bor_in (Vtok' ⊔ V)))). }
  rewrite own_bor_op -fmap_insert /= -(uPred.exist_intro (Vtok' ⊔ V)) uPred.pure_True //.
  iDestruct "Hbor" as "[Hown $]".
  rewrite big_sepM_delete //. simpl. setoid_rewrite HVV'. iDestruct "HB" as "[>[% $] HB]".
  iExists _. iFrame "Hbox Hown".
  rewrite -insert_delete big_sepM_insert ?lookup_delete //=. iModIntro. iNext. iSplit.
  - iPureIntro. by f_equiv.
  - iApply (@big_sepM_mono with "[$HB]")=>// ???. by rewrite -semilattice_join_le_r.
Qed.

Record atomic_map_extension (A A' : gmap atomic_lft (bool * View)) κ V : Prop :=
  { ame_lookup_fst Λ : fst <$> A' !! Λ = fst <$> A !! Λ;
    ame_hv κ Vκ : lft_has_view A κ Vκ → lft_has_view A' κ Vκ;
    ame_hv_κ Vκ : lft_has_view A κ Vκ → @lft_has_view View A' κ (V ⊔ Vκ) }.

Lemma extend_lft_view A κ q V :
  (q).[κ] V -∗ own_alft_auth A ==∗
  ∃ A', (q).[κ] V ∗ own_alft_auth A' ∗ ⌜atomic_map_extension A A' κ V⌝.
Proof.
  iIntros "Htok HA". rewrite /lft_tok /=.
  iDestruct (big_opMS_forall
    (λ P Q, ∀ A, P -∗ own_alft_auth A ==∗
         ∃ A', own_alft_auth A' ∗ Q ∗ ⌜∀ Λ, fst <$> A' !! Λ = fst <$> A !! Λ⌝ ∗
                    ⌜∀ κ Vκ, lft_has_view A κ Vκ → lft_has_view A' κ Vκ⌝)
    _ (λ Λ, own alft_name (◯ {[Λ := Cinl (q, V)]}))%I with "Htok") as "Htok".
  - intros ?. auto with iFrame.
  - clear. iIntros (P1 P2 HP Q1 Q2 HQ A) "[HP1 HQ1] HA".
    iMod (HP with "HP1 HA") as (A') "(HA & HP2 & H)". iDestruct "H" as %[Hf1 Hhv1].
    iMod (HQ with "HQ1 HA") as (A'') "(HA & HQ2 & H)". iDestruct "H" as %[Hf2 Hhv2].
    iModIntro. iExists _. iFrame. iSplit; iIntros "!% **";
    [by rewrite Hf2 Hf1|by apply Hhv2, Hhv1].
  - clear. iIntros (Λ HΛ A) "Htok HA". iDestruct "Htok" as (V') "[% Htok]".
    iDestruct (own_valid_2 with "HA Htok") as
        %[(s0 & Hv & Hincl)%singleton_included _]%auth_valid_discrete_2.
    revert Hv Hincl. rewrite lookup_fmap. case HA: (A!!Λ)=>[[b V'']|]; [|by inversion 1].
    move=> <- /Some_included Hincl. destruct b; last first.
    { case Hincl=>[|/csum_included]; [by inversion 1|]. naive_solver. }
    iExists (<[Λ:=(true, V ⊔ V'')]>A).
    iMod (own_update_2 with "HA Htok") as "[$$]".
    { rewrite /to_alftUR fmap_insert. eapply auth_update, singleton_local_update.
      { by rewrite lookup_fmap HA. }
      apply csum_local_update_l, prod_local_update=>//=.
      etrans. apply (op_local_update_discrete _ _ V)=>//.
      by rewrite ->(semilattice_le_join_l V V'). }
    iPureIntro; split.
    + intros Λ'. destruct (decide (Λ' = Λ)) as [->|?].
       by rewrite lookup_insert HA. by rewrite lookup_insert_ne.
    + intros κ' Vκ' Hκ' Λ' HΛ'. destruct (decide (Λ' = Λ)) as [->|?].
      * rewrite lookup_insert /=. etrans; last apply semilattice_join_le_r.
        specialize (Hκ' Λ HΛ'). by rewrite HA in Hκ'.
      * rewrite lookup_insert_ne //. by apply Hκ'.
  - iMod ("Htok" with "HA") as (A') "(HA' & Htok & % &#Hhv)". iExists A'.
    iDestruct "Hhv" as %Hhv.
    iAssert (⌜lft_has_view A' κ V⌝)%I as %HA'V.
    { iIntros (Λ HΛ). iDestruct (@big_sepMS_elem_of with "Htok") as "Htok"=>//.
      iDestruct (own_valid_2 with "HA' Htok")
        as %[(s & HA' & [Hs|Hs]%Some_included)%singleton_included _]%auth_valid_discrete_2.
      - setoid_subst. rewrite lookup_fmap /to_lft_stateR in HA'.
        destruct (A'!!Λ) as [[[] V']|]=>/=.
        + apply (inj Some), (inj Cinl), (inj2 pair), proj2, leibniz_equiv in HA'=>//.
          auto with subst.
        + apply (inj Some) in HA'. inversion HA'.
        + inversion HA'.
      - rewrite lookup_fmap in HA'. destruct (A'!!Λ) as [[]|]; [|by inversion HA'].
        apply (inj Some) in HA'. setoid_subst. apply csum_included in Hs.
        destruct b, Hs as [[=]|[(?&?&[=]&[=]&[_?]%prod_included)|(?&?&[=]&?)]].
        iPureIntro. apply view_included. auto with subst. }
    iFrame "∗". iModIntro. iSplit.
    + iApply (@big_sepMS_mono with "Htok")=>//=. auto.
    + iPureIntro. split=>// Vκ HVκ Λ HΛ. specialize (Hhv κ Vκ HVκ Λ HΛ).
      specialize (HA'V Λ HΛ). destruct (A' !! Λ)=>//. by apply semilattice_join_lub.
Qed.

Lemma ame_lft_alive_in A A' κ V κ' :
  atomic_map_extension A A' κ V → lft_alive_in A κ' → lft_alive_in A' κ'.
Proof. intros ????. erewrite (ame_lookup_fst A A')=>//. auto. Qed.
Lemma ame_lft_dead_in A A' κ V κ' :
  atomic_map_extension A A' κ V → lft_dead_in A κ' → lft_dead_in A' κ'.
Proof. intros ?(?&?&?). eexists _. erewrite (ame_lookup_fst A A')=>//. Qed.
Lemma ame_lft_inv A A' κ V κ' :
  atomic_map_extension A A' κ V → lft_inv A κ' -∗ lft_inv A' κ'.
Proof.
  intros ?. unfold lft_inv. iDestruct 1 as (Vκ') "[% H]". iExists Vκ'.
  iSplit; [by eauto using ame_hv|].
  iDestruct "H" as "[[?%]|[?%]]"; [iLeft|iRight]; iFrame; iPureIntro.
    by eapply ame_lft_alive_in. by eapply ame_lft_dead_in.
Qed.

(** Internal accessors *)
Lemma internal_idx_bor_acc E q κ s P Vbor Vtok :
  ↑borN ⊆ E → ↑mgmtN ⊆ E →
  lft_ctx -∗ slice borN s P -∗ idx_bor_own (κ, s) Vbor -∗ q.[κ] Vtok ={E}=∗
    ∃ V, ⌜V ⊑ Vbor⌝ ∗ ▷ P V ∗
      (∀ Vtok', ⌜Vtok ⊑ Vtok'⌝ -∗ ▷ P (Vtok' ⊔ V) ={E}=∗
                   idx_bor_own (κ, s) (Vtok' ⊔ V) ∗ q.[κ] Vtok').
Proof.
  iIntros (HE1 HE2) "#LFT #Hs Hbor Htok".
  iInv mgmtN as (A I) "(>HA & >HI & Hinv)" "Hclose".
  iAssert ⌜κ ∈ dom (gset _) I⌝%I as %Hκ'.
  { unfold idx_bor_own. iDestruct "Hbor" as (Vb) "[% Hbor]".
    iApply (own_bor_auth with "HI Hbor"). }
  rewrite big_sepS_later big_sepS_elem_of_acc //. rewrite [lft_inv _ κ]/lft_inv.
  iDestruct "Hinv" as "[Hinv Hclose']".
  iDestruct "Hinv" as (Vκ) "[>% [[Hinv >%]|[Hinv >%]]]"; last first.
  { iMod (lft_dead_in_tok with "HA") as "[_ H†]". done.
    iDestruct (lft_tok_dead with "Htok H†") as "[]". }
  rewrite lft_inv_alive_unfold. iDestruct "Hinv" as (Pb Pi) "(Halive & Hvs & Hinh)".
  iMod (bor_open_internal with "Hs Halive Hbor Htok") as (V) "(% & Halive & Hf & HP)".
    solve_ndisj.
  iExists V. iFrame "HP %".
  iMod ("Hclose" with "[-Hf]") as "_".
  { iExists _, _. iFrame. rewrite big_sepS_later. iApply "Hclose'".
    iExists Vκ. iSplit; [done|]. iLeft. iFrame "%". rewrite lft_inv_alive_unfold.
    iExists _, _. iFrame. }
  iModIntro. iIntros (Vtok' HVtok') "HP".
  clear -HE1 HE2 HVtok'. iInv mgmtN as (A I) "(>HA & >HI & Hinv)" "Hclose".
  iDestruct (own_bor_auth with "HI Hf") as %Hκ'.
  rewrite big_sepS_later big_sepS_delete //.
  rewrite [lft_inv _ κ]/lft_inv /lft_inv_dead /lft_bor_dead.
  iDestruct "Hinv" as "[Hinv Hclose']".
  iDestruct "Hinv" as (Vκ) "[>% [[Hinv >%]|[Hinv >%]]]"; last first.
  { iDestruct "Hinv" as (??) "(_ & Hinv & _)". iDestruct "Hinv" as (B ?) "[>Hinv _]".
    iDestruct (own_bor_valid_2 with "Hinv Hf")
      as %[(_ & <- & INCL%option_included)%singleton_included _]%auth_valid_discrete_2.
    exfalso. destruct INCL as [[=]|(? & ? & [=<-] & Hi & Ho)].
    rewrite lookup_fmap in Hi. destruct (B !! s); inversion Hi; subst; clear Hi.
    by destruct Ho as [?%(inj Excl)|?%(exclusive_included _)]. }
  rewrite lft_inv_alive_unfold.
  iDestruct "Hinv" as (Pb Pi) "(Halive & Hvs & Hinh)".
  iMod (bor_close_internal with "Hs Halive Hf HP") as "(Halive & $ & Htok)".
    solve_ndisj. done.
  iMod (extend_lft_view with "Htok HA") as (A') "($ & HA' & %)".
  iApply "Hclose". iExists _, _. iFrame.
  rewrite big_sepS_later (big_sepS_delete _ (dom _ I)) //. iSplitR "Hclose'".
  - unfold lft_inv. iExists (Vtok' ⊔ Vκ). iSplit; [by eauto using ame_hv_κ|]. iLeft. iSplit.
    + rewrite lft_inv_alive_unfold. iExists _, _. iFrame.
        by rewrite -semilattice_join_le_r.
    + eauto using ame_lft_alive_in.
  - iApply (@big_sepS_impl with "[$Hclose']"). iIntros "!# * % ?". by iApply ame_lft_inv.
Qed.

Lemma internal_idx_bor_atomic_acc E κ s P V :
  ↑borN ⊆ E → ↑mgmtN ⊆ E →
  lft_ctx -∗ slice borN s P -∗ idx_bor_own (κ, s) V ={E,E∖↑mgmtN}=∗
    (∃ V', ⌜V' ⊑ V⌝ ∗ ▷ P V' ∗ (▷ P V' ={E∖↑mgmtN,E}=∗ idx_bor_own (κ, s) V)) ∨
    (obj [†κ] ∗ |={E∖↑mgmtN,E}=> idx_bor_own (κ, s) V).
Proof.
  unfold idx_bor, idx_bor_own. iIntros (HE1 HE2) "#LFT #Hs Hbor /=".
  iDestruct "Hbor" as (Vb) "[% Hbor]".
  iInv mgmtN as (A I) "(>HA & >HI & Hinv)" "Hclose".
  iDestruct (own_bor_auth with "HI Hbor") as %Hκ'.
  rewrite big_sepS_later big_sepS_elem_of_acc //. rewrite [lft_inv _ κ]/lft_inv.
  iDestruct "Hinv" as "[Hinv Hclose']".
  iDestruct "Hinv" as (Vκ) "[>% [[Hinv >%]|[Hinv >%]]]"; last first.
  { iRight. iMod (lft_dead_in_tok with "HA") as "[HA $]". done.
    iMod ("Hclose" with "[-Hbor]") as "_".
    - iExists _, _. iFrame. rewrite big_sepS_later. iApply "Hclose'". eauto 10.
    - iApply fupd_intro_mask. set_solver. auto. }
  iLeft. rewrite lft_inv_alive_unfold.
  iDestruct "Hinv" as (Pb Pi) "(Halive & Hvs & Hinh)". unfold lft_bor_alive.
  iDestruct "Halive" as (B) "(Hbox & >Hown & HB)".
  iDestruct (own_bor_valid_2 with "Hown Hbor")
    as %[EQB%to_borUR_included _]%auth_valid_discrete_2.
  iMod (slice_empty _ _ true with "Hs Hbox") as "[HP Hbox]".
    solve_ndisj. by rewrite lookup_fmap EQB.
  iModIntro. iExists Vb. iIntros "{$HP $%} HP".
  iMod (slice_fill _ _ true with "Hs HP Hbox") as "Hbox".
    solve_ndisj. by rewrite lookup_insert.
  iExists _. iFrame "∗%".
  iApply "Hclose". iExists _, _. iFrame. rewrite big_sepS_later.
  iApply "Hclose'". iExists (Vκ). iFrame "%". iLeft. rewrite lft_inv_alive_unfold.
  iExists _, _. iFrame. unfold lft_bor_alive. iExists _. iFrame.
  rewrite insert_insert -(fmap_insert _ _ _ (Bor_in _)) insert_id //.
Qed.

(** Indexed borrow *)
Lemma idx_bor_acc_weaksync E q κ i P Vtok Vbor:
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ,i}P Vtok -∗ idx_bor_own i Vbor -∗ q.[κ] Vtok ={E}=∗
    ∃ V, ⌜V ⊑ Vbor ⊔ Vtok⌝ ∗ ▷ P V ∗
          (∀ Vtok', ⌜Vtok ⊑ Vtok'⌝ -∗ ▷ P (Vtok' ⊔ V)
                    ={E}=∗ idx_bor_own i (Vtok' ⊔ V) ∗ q.[κ] Vtok').
Proof.
  unfold idx_bor. iIntros (HE) "#LFT [#Hle #Hs] Hbor Htok".
  iDestruct "Hs" as (P') "[#HPP' Hs]". destruct i as [κ' s].
  iMod (lft_incl_acc with "Hle Htok") as (q') "[Htok Hclose]". solve_ndisj.
  iMod (internal_idx_bor_acc with "LFT Hs Hbor Htok") as (V) "(% & HP & Hclose')".
    solve_ndisj. solve_ndisj.
  iExists (V ⊔ Vtok). iSplitR; [by iPureIntro; f_equiv|]. iModIntro. iSplitL "HP".
  - iNext. iApply "HPP'". iPureIntro. apply semilattice_join_le_r.
    by rewrite -semilattice_join_le_l.
  - iIntros (Vtok' ?) "HP".
    rewrite (comm_L _ V) (assoc_L join) (semilattice_le_join_l Vtok') //.
    iMod ("Hclose'" with "[//] [HP]") as "[$ Htok]".
    + iApply "HPP'"; [|done]. by rewrite -semilattice_join_le_l.
    + by iApply "Hclose".
Qed.

Lemma idx_bor_atomic_acc E κ i P V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ,i}P V -∗ idx_bor_own i V ={E,E∖↑lftN}=∗
     (∃ P', ▷ (P' ∧ P V) ∗ (▷ P' ={E∖↑lftN,E}=∗ idx_bor_own i V)) ∨
     (obj [†κ] ∗ |={E∖↑lftN,E}=> idx_bor_own i V).
Proof.
  unfold idx_bor. iIntros (HE) "#LFT [#Hle #Hs] Hbor".
  iDestruct "Hs" as (P') "[#HPP' Hs]". destruct i as [κ' s].
  iMod (internal_idx_bor_atomic_acc with "LFT Hs Hbor") as "[H|[H† H]]".
    solve_ndisj. solve_ndisj.
  - iLeft. iDestruct "H" as (V') "(% & HP & Hclose)". iExists (P' V').
    iMod fupd_intro_mask' as "Hclose'"; last iModIntro. solve_ndisj.
    iSplitL "HP".
    + iNext; iSplit; [done|iApply ("HPP'" with "[//]")]. by assert (V' ⊑ V) as ->.
    + iIntros "HP". iMod "Hclose'" as "_". by iApply "Hclose".
  - iRight. iMod "H" as "$". iMod (lft_incl_dead with "Hle H†") as "$". done.
    iApply fupd_intro_mask'. solve_ndisj.
Qed.

(** Basic borrows  *)
Lemma add_vs (Pb Pb' P Q Pi : vProp _ _) κ Vκ :
  ▷ (Pb ≡ vProp_sep P Pb') -∗ lft_vs κ Vκ Pb Pi -∗
    (∀ Vκ', ⌜Vκ ⊑ Vκ'⌝ -∗ ▷ Q Vκ' -∗ obj [†κ] ={∅}=∗ ▷ P Vκ') -∗
  lft_vs κ Vκ (vProp_sep Q Pb') Pi.
Proof.
  iIntros "#HEQ Hvs HvsQ". iApply (lft_vs_cons with "[-Hvs] Hvs").
  iIntros (Vκ' HVκ') "$ [HQ HPb'] #H†".
  iApply fupd_mask_mono; last iMod ("HvsQ" $! Vκ' with "[//] HQ H†") as "HP". set_solver.
  iModIntro. iNext. iRewrite "HEQ". iFrame.
Qed.


(* TODO : the dead tokens that we get in the closing VS are under the
   objective modality. This is because we have to execute the VS at a
   view which is smaller that all the views of the atomic liftimes of
   κ. But such a dead token does not necessarily exist.

   Actually, we could make this to work by havng a CMRA that maintain
   a view per lifetime for dead tokens (as opposed to a view per
   atomic lifetimes for alive tokens). But this CMRA would be
   significantly complex, because it would need to maintain the
   monotonicity of this map wrt static inclusion, and, moreover,
   the backward direction of lft_dead_or would break. *)

Lemma bor_acc_strong E q κ P V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}P V -∗ q.[κ] V ={E}=∗ ∃ κ', (κ ⊑ κ') V ∗ ▷ P V ∗
    ∀ (Q : vProp _ _) V', ⌜V ⊑ V'⌝ -∗
      ▷ (∀ V'', ⌜V' ⊑ V''⌝ -∗ ▷ Q V'' -∗ obj [†κ'] ={∅}=∗ ▷ P V'') -∗ ▷ Q V'
      ={E}=∗ &{κ'}Q V' ∗ q.[κ] V'.
Proof.
  unfold bor, raw_bor. iIntros (HE) "#LFT Hbor Htok".
  iDestruct "Hbor" as (κ'') "(#Hle & Htmp)". iDestruct "Htmp" as (s'') "(Hbor & #Hs)".
  iDestruct "Hs" as (P') "[#HPP' Hs]".
  iMod (lft_incl_acc with "Hle Htok") as (q') "[Htok Hclose]". solve_ndisj.
  iInv mgmtN as (A I) "(>HA & >HI & Hinv)" "Hclose'".
  iAssert (⌜κ'' ∈ dom (gset _) I⌝)%I as %Hκ'.
  { unfold idx_bor_own. iDestruct "Hbor" as (Vb) "[% Hbor]".
    iApply (own_bor_auth with "HI Hbor"). }
  rewrite big_sepS_later big_sepS_elem_of_acc //. rewrite [lft_inv _ κ'']/lft_inv.
  iDestruct "Hinv" as "[Hinv Hclose'']".
  iDestruct "Hinv" as (Vκ) "[>% [[Hinv >%]|[Hinv >%]]]"; last first.
  { iMod (lft_dead_in_tok with "HA") as "[_ H†]". done.
    iDestruct (lft_tok_dead with "Htok H†") as "[]". }
  rewrite lft_inv_alive_unfold. iDestruct "Hinv" as (Pb Pi) "(Halive & Hvs & Hinh)".
  iMod (bor_open_internal with "Hs Halive Hbor Htok")
    as (V0) "(HV0 & Halive & Hbor & HP')". solve_ndisj.
  iDestruct "HV0" as %HV0. rewrite [in P' V0]HV0.
  iDestruct ("HPP'" with "[//] HP'") as "$".
  iMod ("Hclose'" with "[-Hbor Hclose]") as "_".
  { iExists _, _. iFrame. rewrite big_sepS_later. iApply "Hclose''".
    iExists _. iFrame "%". iLeft. rewrite lft_inv_alive_unfold. iExists _, _. iFrame. }
  iExists κ''. iFrame "#". iModIntro. iIntros (Q V' HV') "HvsQ HQ". clear -HE HV' HV0.
  iInv mgmtN as (A I) "(>HA & >HI & Hinv)" "Hclose'".
  iDestruct (own_bor_auth with "HI Hbor") as %Hκ'.
  rewrite big_sepS_later big_sepS_delete //.
  rewrite [lft_inv _ κ'']/lft_inv /lft_inv_dead /lft_bor_dead.
  iDestruct "Hinv" as "[Hinv Hclose'']".
  iDestruct "Hinv" as (Vκ) "[>% [[Hinv >%]|[Hinv >%]]]"; last first.
  { iDestruct "Hinv" as (??) "(_ & Hinv & _)". iDestruct "Hinv" as (B ?) "[>Hinv _]".
    iDestruct (own_bor_valid_2 with "Hinv Hbor")
      as %[(_ & <- & INCL%option_included)%singleton_included _]%auth_valid_discrete_2.
    exfalso. destruct INCL as [[=]|(? & ? & [=<-] & Hi & Ho)].
    rewrite lookup_fmap /= in Hi. destruct (B !! s''); inversion Hi; subst; clear Hi.
    by destruct Ho as [?%(inj Excl)|?%(exclusive_included _)]. }
  rewrite lft_inv_alive_unfold /lft_bor_alive.
  iDestruct "Hinv" as (Pb Pi) "(Halive & Hvs & Hinh)".
  iDestruct "Halive" as (B) "(Hbox & >Hown & HB)".
  iDestruct (own_bor_valid_2 with "Hown Hbor")
    as %[EQB%to_borUR_included _]%auth_valid_discrete_2.
  iDestruct (slice_delete_empty _ true with "Hs Hbox") as (Pb') "[EQ Hbox]".
    by rewrite lookup_fmap EQB.
  iMod (slice_insert_empty _ _ true with "Hbox") as (j) "(% & #Hs' & Hbox)".
  iMod (own_bor_update_2 with "Hown Hbor") as "Hown".
  { apply auth_update. etrans.
    - apply delete_singleton_local_update, _.
    - apply (alloc_singleton_local_update _ j (Excl (Bor_open q' V V0))); last done.
      rewrite -fmap_delete lookup_fmap fmap_None
              -fmap_None -lookup_fmap fmap_delete //. }
  iDestruct "Hown" as "[Hown Hbor]".
  iMod (bor_close_internal with "Hs' [Hbox Hown HB] Hbor [HQ]")
    as "(Halive & Hbor & Htok)". solve_ndisj. done.
  { rewrite -!fmap_delete -fmap_insert -(fmap_insert _ _ _ (Bor_open q' V V0))
            /lft_bor_alive. iExists _. iFrame "Hbox Hown".
    rewrite big_sepM_insert. by rewrite big_sepM_delete.
    by rewrite -fmap_None -lookup_fmap fmap_delete. }
  { rewrite -semilattice_join_le_l. iApply "HQ". }
  iMod (extend_lft_view with "Htok HA") as (A') "(Htok & HA' & %)".
  rewrite [X in lft_vs _ X _](semilattice_join_le_r V' Vκ).
  iDestruct (add_vs with "EQ Hvs [HvsQ]") as "Hvs".
  { iNext. iIntros "%% HQ H†". iApply "HPP'"; last iApply ("HvsQ" with "[] HQ H†").
    - iPureIntro. etrans. apply HV'. etrans; last done. apply semilattice_join_le_l.
    - iPureIntro. etrans; last done. apply semilattice_join_le_l. }
  iMod ("Hclose'" with "[-Hbor Htok Hclose]") as "_".
  { iExists _, _. iFrame.
    rewrite big_sepS_later /lft_bor_alive (big_sepS_delete _ (dom _ I)) //.
    iSplitR "Hclose''".
    - unfold lft_inv. iExists (V' ⊔ Vκ). iSplit; [by eauto using ame_hv_κ|]. iLeft. iSplit.
      + rewrite lft_inv_alive_unfold /lft_bor_alive. auto with iFrame.
      + eauto using ame_lft_alive_in.
    - iApply (@big_sepS_impl with "[$Hclose'']"). iIntros "!# * % ?".
        by iApply ame_lft_inv. }
  iMod ("Hclose" with "[//] Htok") as "$". iExists κ''. iModIntro.
  iSplit; first by iApply lft_incl_refl. iExists j.
  rewrite semilattice_le_join_l. by eauto 10 using uPred.iff_refl with iFrame.
  by etrans.
Qed.

Lemma bor_acc_atomic_strong E κ P V:
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}P V ={E,E∖↑lftN}=∗
    (∃ P' κ', (κ ⊑ κ') V ∗ ▷ (P' ∧ P V) ∗
       ∀ (Q : vProp _ _) V', ⌜V ⊑ V'⌝ -∗
         ▷ (∀ V'', ⌜V' ⊑ V''⌝ -∗ ▷ Q V'' -∗ obj [†κ'] ={∅}=∗ ▷ P V'') -∗
         ▷ (P' ∧ Q V')
         ={E∖↑lftN,E}=∗ &{κ'}Q V') ∨
    (obj [†κ] ∗ |={E∖↑lftN,E}=> True).
Proof.
  iIntros (HE) "#LFT Hbor". rewrite bor_unfold_idx /idx_bor.
  iDestruct "Hbor" as (i) "((#Hle & #Hs) & Hbor)".
  iDestruct "Hs" as (P') "[#HPP' Hs]".
  iInv mgmtN as (A I) "(>HA & >HI & Hinv)" "Hclose'".
  iAssert (⌜i.1 ∈ dom (gset _) I⌝)%I as %Hκ'.
  { unfold idx_bor_own. iDestruct "Hbor" as (Vb) "[% Hbor]".
    iApply (own_bor_auth with "HI Hbor"). }
  rewrite big_sepS_later big_sepS_elem_of_acc //. rewrite [lft_inv _ (i.1)]/lft_inv.
  iDestruct "Hinv" as "[Hinv Hclose'']".
  iDestruct "Hinv" as (Vκ) "[>% [[Hinv >%]|[Hinv >%]]]"; last first.
  { iRight. iMod (lft_dead_in_tok with "HA") as "[HA #H†]". done.
    iMod ("Hclose'" with "[-Hbor]") as "_".
    - iExists _, _. iFrame. rewrite big_sepS_later. iApply "Hclose''". eauto 10.
    - iMod (lft_incl_dead with "Hle H†") as "$". done.
      iApply fupd_intro_mask'. solve_ndisj. }
  iLeft. unfold lft_bor_alive, idx_bor_own. iDestruct "Hbor" as (Vb) "[% Hbor]".
  iExists (P' Vb), (i.1). iFrame "#". rewrite lft_inv_alive_unfold /lft_bor_alive.
  iDestruct "Hinv" as (Pb Pi) "(Halive & Hvs & Hinh)".
  iDestruct "Halive" as (B) "(Hbox & >Hown & HB)".
  iDestruct (own_bor_valid_2 with "Hown Hbor")
      as %[EQB%to_borUR_included _]%auth_valid_discrete_2.
  iMod (slice_delete_full _ _ true with "Hs Hbox") as (Pb') "(HP' & EQ & Hbox)".
    solve_ndisj. by rewrite lookup_fmap EQB.
  iApply fupd_frame_l. iSplitL "HP'".
  { iSplit; [done|]. iApply "HPP'"; [done|]. by assert (Vb ⊑ V) as ->. }
  iMod fupd_intro_mask' as "Hclose"; last iIntros "!>* % HvsQ HQ". solve_ndisj.
  iMod "Hclose" as "_".
  set (Q' := vProp_and (vProp_or (vProp_older V') (vProp_const (P' Vb)))
                       (vProp_restrict Q V')).
  iAssert (▷⌜Vb ⊑ Vκ⌝)%I as "#>%".
  { iDestruct (big_sepM_lookup _ _ _ _ EQB with "HB") as "HB". by simpl. }
  iDestruct (add_vs _ _ _ Q' with "EQ Hvs [HvsQ]") as "Hvs".
  { iNext. iIntros (Vκ') "% HQ H†". rewrite /Q' /= uPred.and_or_r.
    iDestruct "HQ" as "[[>% HQ]|[HP' _]]".
    - iApply "HPP'"; [by iPureIntro; etrans|]. rewrite semilattice_le_join_r //.
      iApply ("HvsQ" with "[//] HQ H†").
    - by assert (Vb ⊑ Vκ') as <- by by etrans. }
  iMod (slice_insert_full _ _ true _ _ Q' Vb with "[HQ] Hbox")
    as (j) "(% & #Hs' & Hbox)". solve_ndisj.
  { rewrite /Q' /=. iSplit.
    - iDestruct "HQ" as "[? _]". auto.
    - iDestruct "HQ" as "[_ ?]". rewrite -(semilattice_join_le_l V' Vb). by etrans. }
  iMod (own_bor_update_2 with "Hown Hbor") as "Hown".
  { apply auth_update. etrans.
    - apply delete_singleton_local_update, _.
    - apply (alloc_singleton_local_update _ j (Excl (Bor_in Vb))); last done.
      rewrite -fmap_delete lookup_fmap fmap_None
              -fmap_None -lookup_fmap fmap_delete //. }
  rewrite own_bor_op. iDestruct "Hown" as "[H● H◯]".
  iMod ("Hclose'" with "[- H◯]") as "_"; last first.
  { iModIntro. unfold bor, raw_bor, idx_bor_own.
    iExists (i.1). iSplit; first by iApply lft_incl_refl.
    iExists j. iSplitL "H◯"; [by iExists _; iFrame; iPureIntro; transitivity V|].
    iExists _. iFrame "#". iIntros "!>!# **". iSplit; iIntros "H /=".
    - rewrite semilattice_le_join_r //. iDestruct "H" as "[_ $]".
    - iSplit; [by auto|]. by rewrite -semilattice_join_le_r. }
  iExists _, _. iFrame. rewrite big_sepS_later. iApply "Hclose''".
  iExists _. iFrame "%". iLeft. rewrite lft_inv_alive_unfold. iExists _, _.
  iFrame. iNext. rewrite -!fmap_delete -fmap_insert -(fmap_insert _ _ _ (Bor_in Vb)).
  rewrite /lft_bor_alive. iExists _. iFrame "Hbox H●".
  rewrite big_sepM_insert. by rewrite big_sepM_delete.
    by rewrite -fmap_None -lookup_fmap fmap_delete.
Qed.
End accessors.
