From Coq.QArith Require Import Qcanon.

From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth csum frac agree.
From iris.bi Require Import fractional.

From lrust.lang Require Import memcpy arc arc_cmra.
From lrust.lifetime Require Import at_borrow.
From lrust.typing Require Export type.
From lrust.typing Require Import typing option.

From gpfsl.gps Require Import middleware protocols escrows.

Set Default Proof Using "Type".

Definition arcN := lrustN .@ "arc".
Definition arc_invN := arcN .@ "inv".
Definition arc_shrN := arcN .@ "shr".
Definition arc_endN := arcN .@ "end".

Section arc.
  Context `{!typeG Σ, !arcG Σ}.
  Local Notation vProp := (vProp Σ).

  (* Preliminary definitions. *)
  Let P1 ν q := (q.[ν])%I.
  Instance P1_fractional ν : Fractional (P1 ν).
  Proof. unfold P1. apply _. Qed.
  Let P2 l n := (⎡ † l…(2 + n) ⎤ ∗ (l +ₗ 2) ↦∗: λ vl, ⌜length vl = n⌝)%I.

  Definition arc_persist tid ν (γs γw γsw : gname) (l : loc) (ty : type) : vProp  :=
    (is_arc (P1 ν) (P2 l ty.(ty_size)) arc_invN γs γw γsw l ∗
     (* We use this disjunction, and not simply [ty_shr] here, *)
     (*    because [weak_new] cannot prove ty_shr, even for a dead *)
     (*    lifetime. *)
     (ty.(ty_shr) ν tid (l +ₗ 2) ∨ [†ν]) ∗
     □ (1.[ν] ={↑lftN ∪ ↑histN ∪ ↑arc_endN,↑histN}▷=∗
          [†ν] ∗ ▷ (l +ₗ 2) ↦∗: ty.(ty_own) tid ∗ ⎡ † l…(2 + ty.(ty_size)) ⎤))%I.

  Global Instance arc_persist_ne tid ν γs γw γsw l n :
    Proper (type_dist2 n ==> dist n) (arc_persist tid ν γs γw γsw l).
  Proof.
    unfold arc_persist, P1, P2. move => ???.
    apply bi.sep_ne.
    - apply is_arc_contractive; eauto. done.
      solve_proper_core ltac:(fun _ => f_type_equiv || f_equiv).
    - solve_proper_core ltac:(fun _ => exact: type_dist2_S || exact: type_dist2_dist ||
                                     f_type_equiv || f_contractive || f_equiv).
  Qed.

  Lemma arc_persist_type_incl tid ν γs γw γsw l ty1 ty2:
    type_incl ty1 ty2 -∗ arc_persist tid ν γs γw γsw l ty1 -∗ arc_persist tid ν γs γw γsw l ty2.
  Proof.
    iIntros "#(Heqsz & Hinclo & Hincls) #(?& Hs & Hvs)".
    iDestruct "Heqsz" as %->. iFrame "#". iSplit.
    - iDestruct "Hs" as "[?|?]"; last auto. iLeft. by iApply "Hincls".
    - iIntros "!# Hν". iMod ("Hvs" with "Hν") as "H". iModIntro. iNext.
      iMod "H" as "($ & H & $)". iDestruct "H" as (vl) "[??]". iExists _.
      iFrame. by iApply "Hinclo".
  Qed.

  Lemma arc_persist_send tid tid' ν γs γw γsw l ty `{!Send ty,!Sync ty} :
    arc_persist tid ν γs γw γsw l ty -∗ arc_persist tid' ν γs γw γsw l ty.
  Proof.
    iIntros "#($ & ? & Hvs)". rewrite sync_change_tid. iFrame "#".
    iIntros "!# Hν". iMod ("Hvs" with "Hν") as "H". iModIntro. iNext.
    iMod "H" as "($ & H & $)". iDestruct "H" as (vl) "?". iExists _.
    by rewrite send_change_tid.
  Qed.

  (* Model of arc *)
  (* The ty_own part of the arc type cointains either the
     shared protocol or the full ownership of the
     content. The reason is that get_mut does not have the
     masks to rebuild the invariants. *)
  Definition full_arc_own l ty tid : vProp :=
    (l ↦ #1 ∗ (l +ₗ 1) ↦ #1 ∗ ⎡ † l…(2 + ty.(ty_size)) ⎤ ∗
       ▷ (l +ₗ 2) ↦∗: ty.(ty_own) tid)%I.
  Definition shared_arc_own l ty tid : vProp :=
    (∃ γs γw γsw ν q, arc_persist tid ν γs γw γsw l ty ∗
                       strong_arc q l γs γw γsw ∗ q.[ν])%I.
  Lemma arc_own_share E l ty tid :
    ↑lftN ⊆ E →
    ⎡ lft_ctx ⎤ -∗ full_arc_own l ty tid ={E}=∗ shared_arc_own l ty tid.
  Proof.
    iIntros (?) "#LFT (Hl1 & Hl2 & H† & Hown)".
    iMod (lft_create with "LFT") as (ν) "[Hν #Hν†]"=>//.
    (* TODO: We should consider changing the statement of
       bor_create to dis-entangle the two masks such that this is no
      longer necessary. *)
    iApply fupd_trans. iApply (fupd_mask_mono (↑lftN))=>//.
    iMod (bor_create _ ν with "LFT Hown") as "[HP HPend]"=>//. iModIntro.
    iMod (ty_share with "LFT HP Hν") as "[#? Hν]"; first solve_ndisj.
    iMod (create_strong (P1 ν) (P2 l ty.(ty_size)) arc_invN with "Hl1 Hl2 Hν")
      as (γs γw γsw q') "(#? & ? & ?)".
    iExists _, _, _,_,_. iFrame "∗#". iCombine "H†" "HPend" as "H".
    iDestruct (monPred_in_intro with "H") as (Vc) "[#Inc H]".
    iAssert (⎡ ∃ Vc', [†ν] Vc' ⎤ ∨ ⎡ (⎡ † l … (2 + ty_size ty) ⎤
                    ∗ ([†ν] ={↑lftN}=∗ ▷ (l +ₗ 2) ↦∗{1}: ty_own ty tid)) Vc ⎤)%I
      with "[H]" as "H". { by iRight. }
    iMod (inv_alloc arc_endN with "[H]") as "#INV".
    { rewrite -embed_or. iNext. by iApply "H". }
    iIntros "!> !# Hν".
    iMod (inv_open with "INV") as "[[H†|[>$ Hvs]] Hclose]"; [set_solver|..].
    { iDestruct "H†" as (?) ">H†". iDestruct (lft_tok_dead with "Hν [H†]") as "[]".
      rewrite monPred_subjectively_unfold. by iExists _. }
    iDestruct (monPred_in_elim with "Inc [Hvs]") as "Hvs";
      first by rewrite -monPred_at_later.
    rewrite 2!difference_union_distr_l_L difference_diag_L right_id_L
            difference_disjoint_L; last solve_ndisj.
    rewrite difference_disjoint_L; last solve_ndisj.
    iMod ("Hν†" with "Hν") as "H". iModIntro. iNext. iApply fupd_trans.
    iMod "H" as "#Hν". iSpecialize ("Hvs" with "Hν").
    iMod (fupd_mask_mono _ (↑lftN ∪ ↑histN) with "Hvs") as "$"; [set_solver|].
    iIntros "{$Hν} !>". iMod ("Hclose" with "[Hν]") as "_"; [|done].
    iLeft. iDestruct (monPred_in_intro with "Hν") as (?) "[? ?]".
    iNext. by iExists _.
    Unshelve. by move => ??; iApply lft_tok_split_unit.
  Qed.

  Program Definition arc (ty : type) :=
    {| ty_size := 1;
       ty_own tid vl :=
         match vl return _ with
         | [ #(LitLoc l) ] => full_arc_own l ty tid ∨ shared_arc_own l ty tid
         | _ => False end;
       ty_shr κ tid l :=
         ∃ (l' : loc), &frac{κ} (λ q, l ↦{q} #l') ∗
           □ ∀ F q, ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ q.[κ]
             ={F, F∖↑shrN}▷=∗ q.[κ] ∗ ∃ γs γw γsw ν q', κ ⊑ ν ∗
                arc_persist tid ν γs γw γsw l' ty ∗
                &at{κ, arc_shrN}(strong_arc q' l' γs γw γsw)
    |}%I.
  Next Obligation. by iIntros (ty tid [|[[]|][]]) "H". Qed.
  Next Obligation.
    iIntros (ty E κ l tid q ?) "#LFT Hb Htok".
    iMod (bor_exists with "LFT Hb") as (vl) "Hb"; first done.
    iMod (bor_sep with "LFT Hb") as "[H↦ Hb]"; first done.
    (* Ideally, we'd change ty_shr to say "l ↦{q} #l" in the fractured borrow,
       but that would be additional work here... *)
    iMod (bor_fracture _ (λ q, l ↦∗{q} vl)%I with "LFT H↦") as "#H↦"; first done.
    destruct vl as [|[[|l'|]|][|]];
      try by iMod (bor_persistent with "LFT Hb Htok") as "[>[] _]".
    setoid_rewrite heap_mapsto_vec_singleton.
    iFrame "Htok". iExists _. iFrame "#". rewrite bor_unfold_idx.
    iDestruct "Hb" as (i) "(#Hpb&Hpbown)".
    set (C := (∃ γs γw γsw ν q', κ ⊑ ν ∗ arc_persist tid ν γs γw γsw l' ty ∗ &at{_,_} _)%I).
    iDestruct (monPred_in_intro with "Hpbown") as (Vc) "[#Inc Hpbown]".
    iMod (inv_alloc shrN _ (idx_bor_own i Vc ∨ □ ∃ Vc', (monPred_in Vc → C) Vc')%I
          with "[Hpbown]") as "#Hinv"; first by iLeft; iNext.
    iIntros "!> !# * % Htok".
    iMod (inv_open with "Hinv") as "[INV Hclose1]"; first solve_ndisj.
    iDestruct "INV" as "[>Hbtok|#Hshr]".
    - iAssert (&{κ} _)%I with "[Hbtok]" as "Hb".
      { rewrite bor_unfold_idx. iExists _. iFrame "Hpb".
        iDestruct (monPred_in_elim with "Inc Hbtok") as "$". }
      iClear "H↦ Hinv Hpb".
      iMod (bor_acc_cons with "LFT Hb Htok") as "[HP Hclose2]"; first solve_ndisj.
      iModIntro. iNext. iAssert (shared_arc_own l' ty tid)%I with "[>HP]" as "HX".
      { iDestruct "HP" as "[?|$]"; last done. iApply arc_own_share; solve_ndisj. }
      iDestruct "HX" as (γs γw γsw ν q') "[#Hpersist H]".
      iMod ("Hclose2" with "[] H") as "[HX $]".
      { iNext. iIntros "? !> !>". iRight. iExists _,_,_,_,_. by iFrame. }
      iAssert C with "[>HX]" as "#C".
      { iExists _, _, _, _, _. iFrame "Hpersist".
        iMod (bor_sep with "LFT HX") as "[Hrc Hlft]"; first solve_ndisj.
        iDestruct (frac_bor_lft_incl with "LFT [> Hlft]") as "$".
        { iApply (bor_fracture with "LFT Hlft"); [|solve_ndisj].
          constructor; [by rewrite Qp_mult_1_r|apply _]. }
        iApply (bor_share with "Hrc"); solve_ndisj. } iFrame "C".
      iMod ("Hclose1" with "[]"); [|done]. admit.
    - iMod ("Hclose1" with "[]") as "_"; first by iRight; iNext.
      iApply step_fupd_intro; first solve_ndisj. iNext. iFrame "Htok".
  Qed.
  Next Obligation.
    iIntros (ty κ κ' tid l) "#Hincl H". iDestruct "H" as (l') "[#Hl #Hshr]".
    iExists _. iSplit; first by iApply frac_bor_shorten.
    iAlways. iIntros (F q) "% Htok".
    iMod (lft_incl_acc with "Hincl Htok") as (q'') "[Htok Hclose]"; first solve_ndisj.
    iMod ("Hshr" with "[] Htok") as "Hshr2"; first done.
    iModIntro. iNext. iMod "Hshr2" as "[Htok HX]".
    iMod ("Hclose" with "Htok") as "$". iDestruct "HX" as (? ν ?) "(? & ? & ?)".
    iExists _, _, _. iModIntro. iFrame. iSplit.
    - by iApply lft_incl_trans.
    - by iApply at_bor_shorten.
  Qed.

End arc.