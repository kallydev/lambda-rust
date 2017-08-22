From lrust.lifetime Require Import borrow accessors.
From iris.algebra Require Import csum auth frac gmap agree gset.
From iris.base_logic Require Import big_op.
From iris.proofmode Require Import tactics.
Set Default Proof Using "Type".

Section reborrow.
Context `{invG Σ, lftG View Σ}.
Implicit Types κ : lft.

Lemma and_extract_ownM σ (P : iProp Σ) :
  uPred_ownM σ ∧ P -∗ uPred_ownM σ ∗ (uPred_ownM σ -∗ P).
Proof.
  uPred.unseal. split=>?? Hv[[σ' Hσ']]. revert Hv. move:Hσ'=>->. exists σ, σ'.
  split; [done|split].
  - exists ∅. by rewrite right_id.
  - intros ????[σ'' ->]. eapply uPred_mono; [by eapply uPred_closed, cmra_validN_le|].
    rewrite assoc (comm op σ' σ). by exists σ''.
Qed.

Lemma and_extract_own γ σ (P : iProp Σ) :
  own γ σ ∧ P -∗ own γ σ ∗ (own γ σ -∗ P).
Proof. rewrite own_eq. apply and_extract_ownM. Qed.

Lemma and_extract_own_bor κ σ (P : iProp Σ) :
  own_bor κ σ ∧ P -∗ own_bor κ σ ∗ (own_bor κ σ -∗ P).
Proof.
  rewrite /own_bor uPred.and_exist_r uPred.exist_elim=>// γ.
  rewrite -uPred.always_and_sep_l -(assoc uPred_and) and_extract_own.
  iIntros "(#Hag & Hσ & Hclose)". iSplitL "Hσ"; [by auto|]. iIntros "H".
  iApply "Hclose". iDestruct "H" as (γ') "[#Hag' H]".
  iDestruct (own_valid_2 with "Hag Hag'") as %Hγs%auth_own_valid.
  move: Hγs; rewrite /= op_singleton singleton_valid=> /agree_op_invL' <- //.
Qed.

(* Notice that taking lft_inv for both κ and κ' already implies
   κ ≠ κ'.  Still, it is probably more instructing to require
   κ ⊂ κ' in this lemma (as opposed to just κ ⊆ κ'), and it
   should not increase the burden on the user. *)
Lemma raw_bor_unnest Vκ' V V' E A I Pb Pi P κ i (Q : vProp _ _) κ' :
  ↑borN ⊆ E → V' ⊑ Vκ' → V' ⊑ V →
  let Iinv := (own_ilft_auth I ∗ ▷ lft_inv A κ)%I in
  κ ⊂ κ' →
  lft_alive_in A κ' →
  ▷ □ (∀ V'', ⌜V ⊑ V''⌝ -∗ Q V'' ↔ idx_bor_own 1 (κ, i) V'') -∗
  Iinv -∗ ▷ Q V' -∗ slice borN i P -∗ ▷ lft_bor_alive κ' Vκ' Pb -∗
  ▷ lft_vs κ' Vκ' (vProp_sep Q Pb) Pi ={E}=∗ ∃ Pb',
    Iinv ∗ raw_bor κ' P V ∗ ▷ lft_bor_alive κ' Vκ' Pb' ∗ ▷ lft_vs κ' Vκ' Pb' Pi.
Proof.
  iIntros (? HV'κ' HV'V Iinv Hκκ' Haliveκ') "#HQ (HI & Hκ) HQV' #Hislice Hκalive' Hvs".
  rewrite lft_vs_unfold. iDestruct "Hvs" as (n) "[>Hn● Hvs]".
  iMod (own_cnt_update with "Hn●") as "[Hn● H◯]".
  { apply auth_update_alloc, (nat_local_update _ 0 (S n) 1); omega. }
  iAssert (idx_bor_own 1 (κ, i) V ∧ ▷ Q V')%I with "[>HQV']" as "Hi".
  { iApply fupd_except_0. iModIntro. iSplit; [|done]. iApply timelessP.
    rewrite HV'V. iApply "HQ"; auto. }
  rewrite {1}/raw_bor /idx_bor_own /= uPred.and_exist_r.
  iDestruct "Hi" as (V0) "Hi".
  rewrite -uPred.always_and_sep_l -(assoc uPred_and) and_extract_own_bor.
  iDestruct "Hi" as "(% & Hi & HcloseQ)".
  iDestruct (own_bor_auth with "HI Hi") as %?.
  assert (κ ⊆ κ') by (by apply strict_include).
  iDestruct (lft_inv_alive_in with "Hκ") as (Vκ) "[>% Hκ]";
    first by eauto using lft_alive_in_subseteq.
  rewrite lft_inv_alive_unfold;
    iDestruct "Hκ" as (Pb' Pi') "(Hκalive&Hvs'&Hinh')".
  rewrite {2}/lft_bor_alive; iDestruct "Hκalive" as (B) "(Hbox & >HB● & HB)".
  iDestruct (own_bor_valid_2 with "HB● Hi")
    as %[HB%to_borUR_included _]%auth_valid_discrete_2.
  iMod (slice_empty _ _ true with "Hislice Hbox") as "[HP Hbox]"; first done.
  { by rewrite lookup_fmap HB. }
  iMod (own_bor_update_2 with "HB● Hi") as "[HB● Hi]".
  { eapply auth_update, singleton_local_update; last eapply
     (exclusive_local_update _ (1%Qp, to_agree (Bor_rebor κ' V0))); last done.
    rewrite /to_borUR lookup_fmap. by rewrite HB. }
  iAssert (▷ lft_inv A κ)%I with "[H◯ HB● HB Hvs' Hinh' Hbox]" as "Hκ".
  { iNext. rewrite /lft_inv. iExists Vκ. iSplit; [done|]. iLeft.
    iSplit; last by eauto using lft_alive_in_subseteq.
    rewrite lft_inv_alive_unfold. iExists Pb', Pi'. iFrame "Hvs' Hinh'".
    rewrite /lft_bor_alive. iExists (<[i:=Bor_rebor κ' V0]>B).
    rewrite /to_borUR !fmap_insert. iFrame "Hbox HB●".
    iDestruct (@big_sepM_delete with "HB") as "[HV0 HB]"; first done.
    rewrite (big_sepM_delete _ (<[_:=_]>_) i); last by rewrite lookup_insert.
    rewrite -insert_delete delete_insert ?lookup_delete //=. auto with iFrame. }
  clear B HB Pb' Pi'.
  rewrite {1}/lft_bor_alive. iDestruct "Hκalive'" as (B) "(Hbox & >HB● & HB)".
  simple refine (let P' : vProp _ _ :=
    (λ V', ((⌜V ⊑ V'⌝ ∨ P V0) ∧ P (V0 ⊔ V'))%I) ↾ _ in _); try apply _. solve_proper.
  iMod (slice_insert_full _ _ true _ _ P' ∅ with "[HP] Hbox")
    as (j) "(HBj & #Hjslice & Hbox)"; [done|by iSplit; rewrite ?right_id; auto|].
  iDestruct "HBj" as %HBj; move: HBj; rewrite lookup_fmap fmap_None=> HBj.
  iMod (own_bor_update with "HB●") as "[HB● Hj]".
  { apply auth_update_alloc,
     (alloc_singleton_local_update _ j (1%Qp, to_agree (Bor_in ∅))); last done.
    rewrite /to_borUR lookup_fmap. by rewrite HBj. }
  iModIntro. iExists (vProp_sep P' Pb). rewrite /Iinv. iFrame "HI Hκ". iSplitL "Hj".
  { iExists j. iSplit; [by iExists ∅; auto using semilattice_bottom|].
    iExists P'. iIntros "{$#} !> !# * %". rewrite /P' /= semilattice_le_join_r;
       [iSplit; [iIntros "[_ $]"|by auto]|by etrans]. }
  iSplitL "Hbox HB● HB".
  { rewrite /lft_bor_alive. iNext. iExists (<[j:=(Bor_in ∅)]> B).
    rewrite /to_borUR !fmap_insert big_sepM_insert //. iFrame.
    simpl. auto using semilattice_bottom. }
  clear dependent Iinv I.
  iNext. rewrite lft_vs_unfold. iExists (S n). iFrame "Hn●".
  iIntros (I Vs) "% % Hinv [HP HPb] #Hκ†".
  rewrite {1}lft_vs_inv_unfold; iDestruct "Hinv" as "(Hκ'dead & HI & Hinv)".
  iDestruct (own_bor_auth with "HI Hi") as %?.
  iAssert ⌜κ' ∈ dom (gset _) I⌝%I as "%".
  { rewrite /lft_bor_dead. iDestruct "Hκ'dead" as (??) "[H _]".
    iApply (own_bor_auth with "HI H"). }
  iDestruct (big_sepS_delete _ _ κ with "Hinv") as "[Hκalive Hinv]"; first done.
  rewrite lft_inv_alive_unfold.
  iDestruct ("Hκalive" with "[//]") as (Pb' Pi') "(Hκalive & Hvs' & Hinh)".
  rewrite /lft_bor_alive; iDestruct "Hκalive" as (B') "(Hbox & HB● & HB)".
  iDestruct (own_bor_valid_2 with "HB● Hi")
    as %[HB%to_borUR_included _]%auth_valid_discrete_2.
  iAssert ⌜V0 ⊑ Vs κ⌝%I with "[#]" as "%".
  { iDestruct (big_sepM_lookup _ _ _ _ HB with "HB") as "HB". simpl.
    iDestruct "HB" as "[$  _]". }
  iAssert (∃ VP, ⌜VP ⊑ Vs κ⌝ ∗ ▷ Q (Vs κ') ∗ ▷ P VP ∗
                 own_bor κ (● to_borUR (<[i:=Bor_in VP]>B')))%I
    with "[> HP Hi HcloseQ HB●]" as (VP) "(% & Hi & HP & HB●)".
  { rewrite /P' /= uPred.and_or_r. iDestruct "HP" as "[[>% HP]|[HP _]]".
    - iExists (Vs κ'). rewrite semilattice_le_join_r; [|by transitivity V].
      iFrame. iMod (own_bor_update_2 with "HB● Hi") as "[HB● Hi]".
      { eapply auth_update, singleton_local_update,
        (exclusive_local_update _ (1%Qp, to_agree (Bor_in (Vs κ')))); last done.
        rewrite /to_borUR lookup_fmap. by rewrite HB. }
      rewrite /to_borUR fmap_insert. iFrame. iSplitR; [by auto|].
      iApply ("HQ" $! (Vs κ') with "[//]"). eauto with iFrame.
    - iExists V0. iFrame. iMod (own_bor_update_2 with "HB● Hi") as "[HB● Hi]".
      { eapply auth_update, singleton_local_update,
        (exclusive_local_update _ (1%Qp, to_agree (Bor_in V0))); last done.
        rewrite /to_borUR lookup_fmap. by rewrite HB. }
      rewrite /to_borUR fmap_insert. iFrame "∗%".
      assert (V' ⊑ Vs κ') as <- by (transitivity Vκ'; auto). by iApply "HcloseQ". }
  iMod (slice_fill _ _ false with "Hislice HP Hbox") as "Hbox"; first by solve_ndisj.
  { by rewrite lookup_fmap HB. }
  iDestruct (@big_sepM_delete with "HB") as "[Hcnt HB]"; first done.
  rewrite /=. iDestruct "Hcnt" as "(% & _ & H1◯)".
  iMod ("Hvs" $! I Vs with "[//] [//] [Hκ'dead HI Hinv Hvs' Hinh HB● Hbox HB]
                         [$HPb $Hi] Hκ†") as "($ & $ & Hcnt')".
  { rewrite lft_vs_inv_unfold. iFrame "Hκ'dead HI".
    iApply (big_sepS_delete _ (dom (gset lft) I) with "[- $Hinv]"); first done.
    iIntros (_). rewrite lft_inv_alive_unfold.
    iExists Pb', Pi'. iFrame "Hvs' Hinh". rewrite /lft_bor_alive.
    iExists (<[i:=Bor_in VP]>B'). rewrite /to_borUR !fmap_insert. iFrame.
    rewrite -insert_delete big_sepM_insert ?lookup_delete //=. iFrame. auto. }
  iModIntro. rewrite -[S n]Nat.add_1_l -nat_op_plus auth_frag_op own_cnt_op. by iFrame.
Qed.

Lemma raw_idx_bor_unnest E κ κ' i P V :
  ↑lftN ⊆ E → κ ⊂ κ' →
  lft_ctx -∗ slice borN i P -∗ raw_bor κ' (idx_bor_own 1 (κ, i)) V
  ={E}=∗ raw_bor κ' P V.
Proof.
  iIntros (? Hκκ') "#LFT #Hs Hraw".
  iInv mgmtN as (A I) "(>HA & >HI & Hinv)" "Hclose".
  iDestruct (raw_bor_inI with "HI Hraw") as %HI'.
  rewrite (big_sepS_delete _ _ κ') // [_ A κ']/lft_inv. iDestruct "Hinv" as "[H Hinv]".
  iDestruct "H" as (Vκ) "[>% [[Hinvκ >%]|[Hinvκ >%]]]"; last first.
  { rewrite /lft_inv_dead. iDestruct "Hinvκ" as (Pi V0) "(>% & Hbordead & H)".
    iMod (raw_bor_fake with "Hbordead") as "[Hbordead $]"; first solve_ndisj.
    iApply "Hclose". iExists _, _. iFrame.
    rewrite (big_opS_delete _ (dom _ _) κ') // /lft_inv /lft_inv_dead.
    auto 10 with iFrame. }
  rewrite {1}/raw_bor. iDestruct "Hraw" as (i') "[Hbor H]".
  iDestruct "H" as (P') "[#HP' #Hs']".
  rewrite lft_inv_alive_unfold /lft_bor_alive.
  iDestruct "Hinvκ" as (Pb Pi) "(Halive & Hvs & Hinh)".
  iDestruct "Halive" as (B) "(Hbox & >H● & HB)". rewrite [_ (κ', i')]/idx_bor_own.
  iDestruct "Hbor" as (V') "[HV'V Hbor]". iDestruct "HV'V" as %HV'V.
  iDestruct (own_bor_valid_2 with "H● Hbor")
    as %[EQB%to_borUR_included _]%auth_valid_discrete_2.
  iMod (slice_empty _ _ true with "Hs' Hbox") as "[Hidx Hbox]".
    solve_ndisj. by rewrite lookup_fmap EQB.
  iAssert (▷ ⌜κ ∈ dom (gset lft) I⌝)%I with "[#]" as ">%".
  { iNext. iDestruct ("HP'" $! V with "[//]") as "[H _]".
    rewrite [in P' _]HV'V /idx_bor_own.
    iDestruct ("H" with "Hidx") as (V'') "[% H]". by iApply (own_bor_auth with "HI"). }
  iDestruct (big_sepS_elem_of_acc _ _ κ with "Hinv") as "[Hinvκ Hclose']";
    [by rewrite elem_of_difference not_elem_of_singleton; eauto using strict_ne|].
  iDestruct (slice_delete_empty with "Hs' Hbox") as (Pb') "[#HeqPb' Hbox]";
    [by apply lookup_insert|].
  iMod (own_bor_update_2 with "H● Hbor") as "H●".
  { apply auth_update_dealloc, delete_singleton_local_update. apply _. }
  iAssert (▷ ⌜V' ⊑ Vκ⌝)%I with "[#]" as ">%".
  { iNext. iDestruct (@big_sepM_lookup with "HB") as "H"; [done|]. by simpl. }
  iMod (raw_bor_unnest Vκ with "[//] [$HI $Hinvκ] Hidx Hs [Hbox H● HB] [Hvs]")
    as (Pb'') "HH"; [solve_ndisj|try done..|].
  { rewrite /lft_bor_alive (big_sepM_delete _ B i') //. iDestruct "HB" as "[_ HB]".
    iExists (delete i' B). rewrite -fmap_delete. iFrame.
    rewrite fmap_delete -insert_delete delete_insert ?lookup_delete //=. }
  { iNext. iApply (lft_vs_cons with "[] Hvs"). iIntros (?) "% $ [??] _ !>".
    iNext. iRewrite "HeqPb'". iFrame. }
  iDestruct "HH" as "([HI Hinvκ] & $ & Halive & Hvs)".
  iApply "Hclose". iExists _, _. iFrame. rewrite (big_opS_delete _ (dom _ _) κ') //.
  iDestruct ("Hclose'" with "Hinvκ") as "$".
  rewrite /lft_inv. iExists Vκ. iSplit; [done|].
  rewrite lft_inv_alive_unfold. auto 10 with iFrame.
Qed.

Lemma raw_bor_shorten E κ κ' P V :
  ↑lftN ⊆ E → κ ⊆ κ' →
  lft_ctx -∗ raw_bor κ P V ={E}=∗ raw_bor κ' P V.
Proof.
  iIntros (? Hκκ') "#LFT Hbor".
  destruct (decide (κ = κ')) as [<-|Hκneq]; [by iFrame|].
  assert (κ ⊂ κ') by (by apply strict_spec_alt).
  rewrite [_ κ P]/raw_bor. iDestruct "Hbor" as (s) "[Hbor Hs]".
  iDestruct "Hs" as (P') "[#HP'P #Hs]".
  iMod (raw_bor_create _ κ' with "LFT Hbor") as "[Hbor _]"; [done|].
  iApply (raw_bor_iff with "HP'P"). by iApply raw_idx_bor_unnest.
Qed.

Lemma idx_bor_unnest E κ κ' i P V :
  ↑lftN ⊆ E →
  lft_ctx -∗ (&{κ,i}P)V -∗ (&{κ'}idx_bor_own 1 i)V ={E}=∗ (&{κ ⊓ κ'} P)V.
Proof.
  iIntros (?) "#LFT #HP Hbor".
  rewrite [(&{κ'}_)%I]/bor. iDestruct "Hbor" as (κ'0) "[#Hκ'κ'0 Hbor]".
  destruct (decide (κ'0 = static)) as [->|Hκ'0].
  { iMod (bor_acc_strong with "LFT [Hbor] []") as (?) "(_ & Hbor & _)";
      [done| |iApply (lft_tok_static 1)|].
    - rewrite /bor. iExists static. iFrame. iApply lft_incl_refl.
    - iDestruct "Hbor" as ">Hbor". iApply bor_shorten.
      + iApply lft_intersect_incl_l.
      + rewrite bor_unfold_idx /=. auto. }
  rewrite /idx_bor /bor. destruct i as [κ0 i].
  iDestruct "HP" as "[Hκκ0 HP]". iDestruct "HP" as (P') "[HPP' HP']".
  iMod (raw_bor_shorten _ _ (κ0 ⊓ κ'0) with "LFT Hbor") as "Hbor";
    [done|by apply gmultiset_union_subseteq_r|].
  iMod (raw_idx_bor_unnest with "LFT HP' Hbor") as "Hbor";
    [done|by apply gmultiset_union_subset_l|].
  iExists _. iDestruct (raw_bor_iff with "HPP' Hbor") as "$".
    by iApply lft_intersect_mono.
Qed.
End reborrow.
