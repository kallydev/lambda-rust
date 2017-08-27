From Coq Require Import Qcanon.
From iris.proofmode Require Import tactics.
From iris.base_logic Require Import lib.fractional.
From iris.algebra Require Import frac.
From lrust.lifetime Require Export lifetime.
Set Default Proof Using "Type".

Class frac_borG Σ := frac_borG_inG :> inG Σ fracR.

Program Definition frac_bor `{invG Σ, lftG View Σ, frac_borG Σ} κ
        (φ : Qp → vProp View Σ) : vProp _ _ := λ V,
  (∃ γ κ' V0 (φ' : Qp → vProp View Σ), (κ ⊑ κ') V ∗ ⌜V0 ⊑ V⌝ ∗
    ▷ □ (∀ V' q, ⌜V ⊑ V'⌝ -∗ φ' q V' ↔ φ q V') ∗
    ▷ □ (∀ V' q1 q2, ⌜V0 ⊑ V'⌝ -∗ φ' (q1+q2)%Qp V' ↔ φ' q1 V' ∗ φ' q2 V') ∗
    &inat{κ'} (λ V', ∃ (q : Qp) (q' q'' : Qc),
         ⌜0 ≤ q'⌝%Qc ∗ ⌜0 ≤ q''⌝%Qc ∗ ⌜(q + q' + q'' = 1)%Qc⌝ ∗
         (if decide (0 < q')%Qc is left H return _ then (mk_Qp q' H).[κ'] ∅ else True) ∗
         let qq' := (if decide (0 < q+q'')%Qc is left H return _
                     then mk_Qp _ H else 1%Qp) in
         own γ qq' ∗
         φ' q V0 ∗
         if decide (0 < q'')%Qc is left H return _ then φ' (mk_Qp q'' H) V' else True) V)%I.
Next Obligation. solve_proper. Qed.
Next Obligation. solve_proper. Qed.
Notation "&frac{ κ }" := (frac_bor κ) (format "&frac{ κ }") : uPred_scope.

Section frac_bor.
  Context `{invG Σ, lftG View Σ, frac_borG Σ} (φ : Qp → vProp View Σ).
  Implicit Types E : coPset.

  Global Instance frac_bor_contractive κ n :
    Proper (pointwise_relation _ (dist_later n) ==> dist n) (frac_bor κ).
  Proof. solve_contractive. Qed.
  Global Instance frac_bor_ne κ n :
    Proper (pointwise_relation _ (dist n) ==> dist n) (frac_bor κ).
  Proof. solve_proper. Qed.
  Global Instance frac_bor_proper κ :
    Proper (pointwise_relation _ (≡) ==> (≡)) (frac_bor κ).
  Proof. solve_proper. Qed.

  Lemma frac_bor_iff κ (φ' : Qp → vProp _ _) V :
    ▷ □ (∀ V' q, ⌜V ⊑ V'⌝ -∗ φ q V' ↔ φ' q V') -∗ &frac{κ}φ V -∗ &frac{κ}φ' V.
  Proof.
    iIntros "#Hφφ' H". iDestruct "H" as (γ κ' V0 φ0) "(? & ? & #Hφ0φ & ?)".
    iExists γ, κ', V0, φ0. iFrame. iNext. iAlways. iIntros (V' q HV').
    iSplit; iIntros "H".
    - iApply ("Hφφ'" with "[//]"). by iApply "Hφ0φ".
    - iApply ("Hφ0φ" with "[//]"). by iApply "Hφφ'".
  Qed.

  Global Instance frac_bor_persistent κ V : PersistentP (&frac{κ}φ V) := _.

  (* TODO: fractional typeclass for vProps ? *)
  Lemma bor_fracture E κ V :
    ↑lftN ⊆ E → lft_ctx -∗
      ▷ □ (∀ V' q1 q2, ⌜V ⊑ V'⌝ -∗ φ (q1+q2)%Qp V' ↔ φ q1 V' ∗ φ q2 V') -∗
      &{κ}(φ 1%Qp) V ={E}=∗ &frac{κ}φ V.
  Proof.
    iIntros (?) "#LFT #Hfrac Hφ". iMod (own_alloc 1%Qp) as (γ) "Hown". done.
    iMod (bor_acc_atomic_strong with "LFT Hφ") as "[H|[H† Hclose]]". done.
    - iDestruct "H" as (P' κ') "(#Hκκ' & Hφ & Hclose)".
      iMod ("Hclose" with "[//] [] [-]") as "Hφ"; last first.
      { iExists γ, κ', V, φ. iFrame "#". iSplitR; [done|iSplitR].
        - iIntros "!>!>!#*%". by iApply uPred.iff_refl.
        - iApply (inat_bor_share with "Hφ"); auto. }
      { iSplit. iDestruct "Hφ" as "[$ _]". iExists 1%Qp, 0, 0.
        iDestruct "Hφ" as "[_ Hφ]". repeat (iSplit; [done|]).
        rewrite /= -(proj2 (Qp_eq 1 (mk_Qp (1+0) _))) //. iFrame "Hown". auto. }
      iIntros "!> * % Hφ H† !>". iNext.
      iDestruct "Hφ" as (q q' q'') "(% & % & Hqq'' & Htok & _ & Hφ1 & Hφ2)".
      destruct (decide (0 < q')%Qc).
      { iDestruct (lft_tok_dead with "Htok H†") as "[]". }
      destruct (Qcle_lt_or_eq 0 q') as [|<-]; [done|done|]. rewrite Qcplus_0_r.
      iDestruct "Hqq''" as %Hqq''. destruct (decide (0 < q'')%Qc).
      { iDestruct ("Hfrac" with "[//] [Hφ1 Hφ2]") as "H".
        - iSplitL "Hφ1"; [|done]. by assert (V ⊑ V'') as <-.
        - by rewrite (proj2 (Qp_eq (q + mk_Qp q'' _) 1) Hqq''). }
      destruct (Qcle_lt_or_eq 0 q'') as [|<-]; [done|done|]. rewrite Qcplus_0_r in Hqq''.
      rewrite (proj2 (Qp_eq q 1) Hqq''). by assert (V ⊑ V'') as <-.
    - iMod "Hclose" as "_"; last first.
      iExists γ, κ, V, φ. iSplitR. by iApply lft_incl_refl. iSplitR. done.
      iFrame "Hfrac". iSplitR. 2:by iApply inat_bor_fake. iIntros "!>!>!#**".
      by iApply uPred.iff_refl.
  Qed.

  Lemma frac_bor_atomic_acc E κ V:
    ↑lftN ⊆ E →
    lft_ctx -∗ &frac{κ}φ V
    ={E,E∖↑lftN}=∗ (∃ q P, ▷ (P ∧ φ q V) ∗ (▷ P ={E∖↑lftN,E}=∗ True))
                ∨ obj [†κ] ∗ |={E∖↑lftN,E}=> True.
  Proof.
    iIntros (?) "#LFT #Hφ".
    iDestruct "Hφ" as (γ κ' V0 φ') "(Hκκ' & % & #Hφφ' & Hfrac & Hshr)".
    iMod (inat_bor_acc_notok with "LFT Hshr") as "[H|[H† Hclose]]"; [done| |].
    - iLeft. iDestruct "H" as (P' Vb) "[H Hclose]". rewrite /= uPred.and_exist_l.
      iDestruct "H" as (q) "H". iExists q, P'. iFrame "Hclose". iModIntro.
      iSplit. by iDestruct "H" as "[$ _]". iDestruct "H" as "[_ H]". iNext.
      iApply "Hφφ'"; [done|]. iDestruct "H" as (??) "(_ & _ & _ & _ & _ & ? & _)".
      iClear "Hshr". by assert (V0 ⊑ V) as ->.
    - iRight. iMod "Hclose" as "_". iMod (lft_incl_dead with "Hκκ' H†") as "$". done.
      iApply fupd_intro_mask'. set_solver.
  Qed.

  Lemma frac_bor_acc E q κ V :
    ↑lftN ⊆ E →
    lft_ctx -∗ &frac{κ}φ V -∗ q.[κ] V ={E}=∗ ∃ q', ▷ φ q' V ∗
         (∀ V', ⌜V ⊑ V'⌝ -∗ ▷ φ q' V' ={E}=∗ q.[κ] V').
  Proof.
    assert (Inhabited Qc) by exact (populate 0%Qc).
    iIntros (?) "#LFT Hfrac Hκ".
    iDestruct "Hfrac" as (γ κ' V0 φ') "#(Hκκ' & % & Hφ' & Hfrac & Hshr)".
    iMod (lft_incl_acc with "Hκκ' Hκ") as (qκ') "[Hκ Hclose]". done.
    rewrite -{1}(Qp_div_2 qκ'). rewrite lft_tok_split_emp.
    iDestruct "Hκ" as "[Hκ1 Hκ2]".
    iMod (inat_bor_acc with "LFT Hshr Hκ1") as (Vb) "[H Hclose']"; try done.
    iDestruct "H" as (qφ0 qtok qφ1) "(>% & >% & >% & Htok' & Hown & Hφ0 & Hφ1)".
    destruct (Qp_lower_bound (qκ'/2) (qφ0/2)) as (qq & qκ'0 & qφ0' & Hqκ' & Hqφ).
    iExists qq.
    iAssert (▷ φ qq V ∗ ▷ φ' (qφ0' + qφ0 / 2) V0)%Qp%I with "[Hφ0]" as "[$ Hqφ]".
    { iNext. rewrite -{1}(Qp_div_2 qφ0) {1}Hqφ -assoc_L.
      iDestruct ("Hfrac" $! V0 with "[//] Hφ0") as "[Hφ0 $]". iApply "Hφ'"; [done|].
      iClear "Hshr". by assert (V0 ⊑ V) as ->. }
    set (qq' := if decide (0 < qφ0' + qφ0 / 2 + qφ1)%Qc is left H return _
                then mk_Qp _ H else 1%Qp).
    iAssert (▷ own γ qq ∗ ▷ own γ qq')%I with "[Hown]" as "[>Hown1 >Hown2]".
    { destruct (decide (0 < qφ0 + qφ1)%Qc) as [|[]]; last by apply Qcplus_pos_nonneg.
      iNext. rewrite -own_op. erewrite (proj2 (Qp_eq (qq ⋅ qq') _)); [done|].
      destruct decide as [|[]].
      - apply Qp_eq in Hqφ. simpl in Hqφ.
        rewrite /= !Qcplus_assoc -Hqφ (Qcplus_diag (qφ0/2)) Qcmult_div_r //.
      - apply Qcplus_pos_nonneg; [|done]. by apply Qcplus_pos_pos, (Qp_prf (qφ0 / 2)). }
    rewrite Hqκ'. iDestruct "Hκ2" as "[Hκ2 Hκ2']".
    iMod ("Hclose'" with "[//] [-Hown1 Hclose Hκ2']") as "Hκ1".
    { iExists (qφ0' + qφ0 / 2)%Qp, (qtok + qq)%Qc, qφ1. iFrame.
      iSplit; [|iSplit; [|iSplit; [|iSplitR "Hφ1"]]].
      - iPureIntro. apply Qcplus_nonneg_nonneg, Qclt_le_weak=>//.
      - done.
      - iPureIntro. simpl.
        replace (qφ0' + qφ0 / 2%Z + (qtok + qq))%Qc
          with (qq + qφ0' + qφ0 / 2%Z + qtok)%Qc by ring.
        apply Qp_eq in Hqφ. simpl in Hqφ. rewrite -Hqφ Qcplus_diag Qcmult_div_r //.
      - destruct (decide (0 < qtok)%Qc), (decide (0 < qtok + qq)%Qc)=>//.
        + erewrite (proj2 (Qp_eq (mk_Qp (_ + _) _) (_ + qq))).
          rewrite lft_tok_fractional. iFrame. done.
        + destruct (Qcle_lt_or_eq 0 qtok) as [|<-]=>//.
          erewrite (proj2 (Qp_eq (mk_Qp (_ + _) _) qq)). iFrame.
          simpl. apply Qcplus_0_l.
      - destruct (decide (0 < qφ1)%Qc); [|done]. by rewrite -semilattice_join_le_r. }
    rewrite -Hqκ'. clear dependent qq' qφ0' qtok qφ1 Vb qφ0.
    iIntros "!> * % Hφ". iApply ("Hclose" with "[//] [>-]").
    assert (V ⊑ V') as -> by done. iClear "Hκκ'". clear κ.
    iMod (inat_bor_acc with "LFT Hshr Hκ1") as (Vb) "[H Hclose']"; try done.
    iDestruct "H" as (qφ0 qtok qφ1) "(>% & >% & >% & Htok' & > Hown & Hφ0 & Hφ1)".
    iClear "Hshr". iCombine "Hown1" "Hown" as "Hown".
    iDestruct (own_valid with "Hown") as %Hval.
    assert (qq + qφ0 + qφ1 ≤ 1)%Qc. {
      destruct (decide (0 < qφ0 + qφ1)%Qc) as [|[]]; [|by apply Qcplus_pos_nonneg].
      by rewrite -Qcplus_assoc. }
    assert (0 ≤ qtok - qq)%Qc. {
      replace (qtok - qq)%Qc with ((qφ0 + qtok + qφ1) - (qq + qφ0 + qφ1))%Qc by ring.
      change 0%Qc with (1 - 1)%Qc. apply Qcplus_le_compat.
        by apply reflexive_eq. by apply Qcopp_le_compat. }
    replace qtok with (qtok - qq + qq)%Qc by ring.
    destruct (decide (0 < qtok - qq + qq)%Qc) as [|[]]; last by apply Qcplus_nonneg_pos.
    assert (∀ H,
      (mk_Qp (qtok - qq + qq) H).[κ'] ∅ ⊣⊢
       (if decide (0 < qtok - qq)%Qc is left H return _ then (mk_Qp _ H).[κ'] ∅ else True)
       ∗ qq.[κ'] ∅) as ->.
    { intros ?. destruct (decide (0 < qtok - qq)%Qc) as [|EQ%Qcnot_lt_le%Qcle_antisym]=>//.
      - rewrite -lft_tok_fractional. by erewrite (proj2 (Qp_eq _ _)).
      - erewrite (proj2 (Qp_eq _ _)), (left_id _ _)=>//=. by rewrite -EQ Qcplus_0_l. }
    iDestruct "Htok'" as "[Htok1 >Htok2]". iCombine "Htok2" "Hκ2'" as "Htok2".
    rewrite -Hqκ' [in ((_).[_] _)%I](semilattice_bottom V'). iFrame "Htok2".
    iApply "Hclose'"; [done|]. iExists qφ0, (qtok - qq)%Qc, (qφ1 + qq)%Qc.
    replace (qφ0 + (qtok - qq) + (qφ1 + qq))%Qc with (qφ0 + qtok + qφ1)%Qc by ring.
    iFrame "Htok1 Hφ0 %". iSplit; [|iSplitL "Hown"].
    - iPureIntro. apply Qcplus_nonneg_nonneg, Qclt_le_weak=>//.
    - destruct decide as [|[]]; [destruct decide as [|[]]|].
      + erewrite ->(proj2 (Qp_eq _ _)). iFrame. simpl. ring.
      + apply Qcplus_pos_pos, Qcplus_nonneg_pos=>//.
      + apply Qcplus_pos_nonneg=>//.
    - destruct (decide (0 < qφ1 + qq))%Qc as [|[]]; last by apply Qcplus_nonneg_pos.
      destruct (decide (0 < qφ1)%Qc) as [|<-%Qcnot_lt_le%Qcle_antisym]=>//.
      + erewrite (proj2 (Qp_eq (mk_Qp (_ + _) _) _)).
        * iApply "Hfrac"; [iPureIntro; rewrite -semilattice_join_le_l; by etrans|].
          iSplitL "Hφ"; [rewrite -semilattice_join_le_l; by iApply "Hφ'"|].
          by rewrite -semilattice_join_le_r.
        * simpl. ring.
      + rewrite -semilattice_join_le_l. erewrite (proj2 (Qp_eq (mk_Qp _ _) qq)).
          by iApply "Hφ'". simpl; ring.
  Qed.

  Lemma frac_bor_shorten κ κ' V : (κ ⊑ κ') V -∗ &frac{κ'}φ V -∗ &frac{κ}φ V.
  Proof.
    iIntros "Hκκ' H". iDestruct "H" as (γ κ0 V0 φ') "[H ?]".
    iExists γ, κ0, V0, φ'. iFrame. by iApply (lft_incl_trans with "Hκκ'").
  Qed.
End frac_bor.

Lemma frac_bor_lft_incl `{invG Σ, lftG View Σ, frac_borG Σ} κ κ' q V:
  lft_ctx -∗ &frac{κ}(λ q', (q * q').[κ']) V -∗ (κ ⊑ κ') V.
Proof.
  iIntros "#LFT#Hbor". iApply lft_incl_intro. iAlways. iSplitR.
  - iIntros (q' V' ->) "Hκ'".
    iMod (frac_bor_acc with "LFT Hbor Hκ'") as (q'') "[>? Hclose]". done.
    iExists _. iFrame. iIntros "!> * % Hκ'". by iApply "Hclose".
  - iIntros "H†'".
    iMod (frac_bor_atomic_acc with "LFT Hbor") as "[H|[$ $]]". done.
    iDestruct "H" as (q' P) "[[_ >Hκ'] _]".
    iDestruct (lft_tok_dead with "Hκ' H†'") as "[]".
Qed.

Typeclasses Opaque frac_bor.
