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

  Global Instance arc_persist_persistent:
    Persistent (arc_persist tid ν γs γw γsw l ty) := _.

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
    iDestruct (monPred_in_intro with "Hb") as (V) "[#Hin Hb]".
    iDestruct "Hb" as (i) "(#Hpb&Hpbown)".
    set (C := (∃ γs γw γsw ν q', κ ⊑ ν ∗ arc_persist _ _ _ _ _ _ _ ∗ &at{_,_} _)%I).
    iMod (inv_alloc shrN _ (idx_bor_own i V ∨ C V)%I
          with "[Hpbown]") as "#Hinv"; [by iLeft; iFrame|].
    iIntros "!> !# * % Htok".
    iMod (inv_open with "Hinv") as "[INV Hclose1]"; first solve_ndisj.
    iDestruct "INV" as "[>Hbtok|#Hshr]".
    - iAssert (⎡(&{κ} _) V⎤)%I with "[Hbtok]" as "Hb".
      { rewrite bor_unfold_idx. iExists _. by iFrame. }
      iClear "H↦ Hinv Hpb".
      rewrite -(Qp_div_2 q0). iDestruct (lft_tok_split_unit with "Htok") as "[$ Htok]".
      remember ((full_arc_own _ _ _ ∨ shared_arc_own _ _ _)%I) as X.
      iApply (monPred_in_elim with "Hin"). iModIntro. iSpecialize ("Htok" $! V V).
      iMod (bor_acc_cons with "LFT Hb Htok") as "[HP Hclose2]"; first solve_ndisj.
      iModIntro. iNext. iAssert (shared_arc_own l' ty tid V)%I with "[>HP]" as "HX".
      { rewrite HeqX monPred_at_or. iDestruct "HP" as "[HF|$]"; last done.
        Local Opaque shared_arc_own. iApply (arc_own_share with "LFT HF").
        Local Transparent shared_arc_own. solve_ndisj. }
      iDestruct "HX" as (γs γw γsw ν q') "[#Hpersist H]". subst X.
      iMod ("Hclose2" $! (strong_arc q' l' γs γw γsw ∗ (q').[ν])%I with "[] [$H]")
        as "[HX $]".
      { Local Opaque full_arc_own shared_arc_own.
        iIntros "!>" (V') "-> [??] !> !>". iRight.
        Local Transparent full_arc_own shared_arc_own.
        iExists _,_,_,_,_. by iFrame "#∗". } Local Transparent arc_persist.
      iAssert (C V) with "[>HX]" as "#$".
      { iExists _, _, _, _, _. iFrame "Hpersist".
        iMod (bor_sep with "LFT HX") as "[Hrc Hlft]"; first solve_ndisj.
        iDestruct (frac_bor_lft_incl with "LFT [> Hlft]") as "$".
        { iApply (bor_fracture with "LFT Hlft"); [|solve_ndisj].
          constructor; [by rewrite Qp_mult_1_r|apply _]. }
        iApply (bor_share with "Hrc"); solve_ndisj. }
      iMod ("Hclose1" with "[]"); [|done]. by auto.
    - iMod ("Hclose1" with "[]") as "_"; first by iRight; iNext.
      iApply step_fupd_intro; first solve_ndisj. iFrame.
      iApply (monPred_in_elim with "Hin"). by rewrite monPred_at_later.
  Qed.
  Next Obligation.
    iIntros (ty κ κ' tid l) "#Hincl H". iDestruct "H" as (l') "[#Hl #Hshr]".
    iExists _. iSplit; first by iApply frac_bor_shorten.
    iAlways. iIntros (F q) "% Htok".
    iMod (lft_incl_acc with "Hincl Htok") as (q'') "[Htok Hclose]"; first solve_ndisj.
    iMod ("Hshr" with "[] Htok") as "Hshr2"; first done.
    iModIntro. iNext. iMod "Hshr2" as "[Htok HX]".
    iMod ("Hclose" with "Htok") as "$". iDestruct "HX" as (??? ν ?) "(? & ? & ?)".
    iExists _,_,_, _, _. iModIntro. iFrame. iSplit.
    - by iApply lft_incl_trans.
    - by iApply at_bor_shorten.
  Qed.

  Global Instance arc_wf ty `{!TyWf ty} : TyWf (arc ty) :=
    { ty_lfts := ty.(ty_lfts); ty_wf_E := ty.(ty_wf_E) }.

  Global Instance arc_type_contractive : TypeContractive arc.
  Proof.
    constructor=>/=; unfold arc, full_arc_own, shared_arc_own;
      solve_proper_core ltac:(fun _ => exact: type_dist2_S || exact: type_dist2_dist ||
                                       f_type_equiv || f_contractive || f_equiv).
  Qed.

  Global Instance arc_ne : NonExpansive arc.
  Proof. apply type_contractive_ne, _. Qed.

  Lemma arc_subtype ty1 ty2 :
    type_incl ty1 ty2 -∗ type_incl (arc ty1) (arc ty2).
  Proof.
    iIntros "#Hincl". iPoseProof "Hincl" as "(#Hsz & #Hoincl & #Hsincl)".
    iSplit; first done. iSplit; iAlways.
    - iIntros "* Hvl". destruct vl as [|[[|vl|]|] [|]]; try done.
      iDestruct "Hvl" as "[(Hl1 & Hl2 & H† & Hc) | Hvl]".
      { iLeft. iFrame. iDestruct "Hsz" as %->.
        iFrame. iApply (heap_mapsto_pred_wand with "Hc"). iApply "Hoincl". }
      iDestruct "Hvl" as (??? ν q) "(#Hpersist & Htk & Hν)".
      iRight. iExists _, _ ,_, _, _. iFrame "#∗". by iApply arc_persist_type_incl.
    - iIntros "* #Hshr". iDestruct "Hshr" as (l') "[Hfrac Hshr]". iExists l'.
      iIntros "{$Hfrac} !# * % Htok". iMod ("Hshr" with "[% //] Htok") as "{Hshr} H".
      iModIntro. iNext. iMod "H" as "[$ H]".
      iDestruct "H" as (??? ν q') "(Hlft & Hpersist & Hna)".
      iExists _, _, _, _, _. iFrame. by iApply arc_persist_type_incl.
  Qed.

  Global Instance arc_mono E L :
    Proper (subtype E L ==> subtype E L) arc.
  Proof.
    iIntros (ty1 ty2 Hsub ?) "HL". iDestruct (Hsub with "HL") as "#Hsub".
    iIntros "!# #HE". iApply arc_subtype. by iApply "Hsub".
  Qed.
  Global Instance arc_proper E L :
    Proper (eqtype E L ==> eqtype E L) arc.
  Proof. intros ??[]. by split; apply arc_mono. Qed.

  Global Instance arc_send ty :
    Send ty → Sync ty → Send (arc ty).
  Proof.
    intros Hse Hsy tid tid' vl. destruct vl as [|[[|l|]|] []]=>//=.
    unfold full_arc_own, shared_arc_own.
    repeat (apply send_change_tid || apply bi.exist_mono ||
            (apply arc_persist_send; apply _) || f_equiv || intros ?).
  Qed.

  Global Instance arc_sync ty :
    Send ty → Sync ty → Sync (arc ty).
  Proof.
    intros Hse Hsy ν tid tid' l.
    repeat (apply send_change_tid || apply bi.exist_mono ||
            (apply arc_persist_send; apply _) || f_equiv || intros ?).
  Qed.

  Program Definition weak (ty : type) :=
    {| ty_size := 1;
       ty_own tid vl :=
         match vl return _ with
         | [ #(LitLoc l) ] => ∃ γs γw γsw ν q,
                                  arc_persist tid ν γs γw γsw l ty ∗
                                  weak_arc q l γs γw γsw
         | _ => False end;
       ty_shr κ tid l :=
         ∃ (l' : loc), &frac{κ} (λ q, l ↦{q} #l') ∗
           □ ∀ F q, ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ q.[κ]
             ={F, F∖↑shrN}▷=∗ q.[κ] ∗ ∃ γs γw γsw ν q',
                arc_persist tid ν γs γw γsw l' ty ∗
                &at{κ, arc_shrN}(weak_arc q' l' γs γw γsw)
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
    iDestruct (monPred_in_intro with "Hb") as (V) "[#Hin Hb]".
    iDestruct "Hb" as (i) "(#Hpb&Hpbown)".
    set (C := (∃ γs γw γsw ν q', arc_persist _ _ _ _ _ _ _ ∗ &at{_,_} _)%I).
    iMod (inv_alloc shrN _ (idx_bor_own i V ∨ C V)%I
          with "[Hpbown]") as "#Hinv"; first by iLeft; iFrame.
    iIntros "!> !# * % Htok".
    iMod (inv_open with "Hinv") as "[INV Hclose1]"; first solve_ndisj.
    iDestruct "INV" as "[>Hbtok|#Hshr]".
    - iAssert (⎡(&{κ} _) V⎤)%I with "[Hbtok]" as "Hb".
      { rewrite bor_unfold_idx. iExists _. by iFrame. }
      iClear "H↦ Hinv Hpb".
      rewrite -(Qp_div_2 q0). iDestruct (lft_tok_split_unit with "Htok") as "[$ Htok]".
      iApply (monPred_in_elim with "Hin"). iModIntro. iSpecialize ("Htok" $! V V).
      iMod (bor_acc_cons with "LFT Hb Htok") as "[HP Hclose2]"; first solve_ndisj.
      iDestruct "HP" as (γs γw γsw ν q') "[#Hpersist H]".
      iModIntro. iNext.
      iMod ("Hclose2" with "[] H") as "[HX $]".
      { iIntros "!> % -> ? !> !>". by auto 10. }
      iAssert (C V) with "[>HX]" as "#$".
      { iExists _, _, _, _, q'. iFrame "Hpersist".
        iApply (bor_share with "HX"); solve_ndisj. }
      iApply ("Hclose1" with "[]"). by auto.
    - iMod ("Hclose1" with "[]") as "_"; first by iRight; iNext.
      iApply step_fupd_intro; first solve_ndisj. iFrame.
      iApply (monPred_in_elim with "Hin"). by rewrite monPred_at_later.
  Qed.
  Next Obligation.
    iIntros (ty κ κ' tid l) "#Hincl H". iDestruct "H" as (l') "[#Hl #Hshr]".
    iExists _. iSplit; first by iApply frac_bor_shorten.
    iAlways. iIntros (F q) "% Htok".
    iMod (lft_incl_acc with "Hincl Htok") as (q'') "[Htok Hclose]"; first solve_ndisj.
    iMod ("Hshr" with "[] Htok") as "Hshr2"; first done.
    iModIntro. iNext. iMod "Hshr2" as "[Htok HX]".
    iMod ("Hclose" with "Htok") as "$". iDestruct "HX" as (??? ν ?) "[??]".
    iExists _, _,_,_,_. iModIntro. iFrame. by iApply at_bor_shorten.
  Qed.

  Global Instance weak_wf ty `{!TyWf ty} : TyWf (weak ty) :=
    { ty_lfts := ty.(ty_lfts); ty_wf_E := ty.(ty_wf_E) }.

  Global Instance weak_type_contractive : TypeContractive weak.
  Proof.
    constructor;
      solve_proper_core ltac:(fun _ => exact: type_dist2_S || exact: type_dist2_dist ||
                                       f_type_equiv || f_contractive || f_equiv).
  Qed.

  Global Instance weak_ne : NonExpansive weak.
  Proof. apply type_contractive_ne, _. Qed.

  Lemma weak_subtype ty1 ty2 :
    type_incl ty1 ty2 -∗ type_incl (weak ty1) (weak ty2).
  Proof.
    iIntros "#Hincl". iPoseProof "Hincl" as "(#Hsz & #Hoincl & #Hsincl)".
    iSplit; first done. iSplit; iAlways.
    - iIntros "* Hvl". destruct vl as [|[[|vl|]|] [|]]; try done.
      iDestruct "Hvl" as (??? ν ?) "(#Hpersist & Htk)".
      iExists _, _, _, _, _. iFrame "#∗". by iApply arc_persist_type_incl.
    - iIntros "* #Hshr". iDestruct "Hshr" as (l') "[Hfrac Hshr]". iExists l'.
      iIntros "{$Hfrac} !# * % Htok". iMod ("Hshr" with "[% //] Htok") as "{Hshr} H".
      iModIntro. iNext. iMod "H" as "[$ H]".
      iDestruct "H" as (??? ν ?) "[Hpersist Hna]".
      iExists _, _, _, _, _. iFrame. by iApply arc_persist_type_incl.
  Qed.

  Global Instance weak_mono E L :
    Proper (subtype E L ==> subtype E L) weak.
  Proof.
    iIntros (ty1 ty2 Hsub ?) "HL". iDestruct (Hsub with "HL") as "#Hsub".
    iIntros "!# #HE". iApply weak_subtype. by iApply "Hsub".
  Qed.
  Global Instance weak_proper E L :
    Proper (eqtype E L ==> eqtype E L) weak.
  Proof. intros ??[]. by split; apply weak_mono. Qed.

  Global Instance weak_send ty :
    Send ty → Sync ty → Send (weak ty).
  Proof.
    intros Hse Hsy tid tid' vl. destruct vl as [|[[|l|]|] []]=>//=.
    repeat (apply send_change_tid || apply bi.exist_mono ||
            (apply arc_persist_send; apply _) || f_equiv || intros ?).
  Qed.

  Global Instance weak_sync ty :
    Send ty → Sync ty → Sync (weak ty).
  Proof.
    intros Hse Hsy ν tid tid' l.
    repeat (apply send_change_tid || apply bi.exist_mono ||
            (apply arc_persist_send; apply _) || f_equiv || intros ?).
  Qed.

  (* Code : constructors *)
  Definition arc_new ty : val :=
    funrec: <> ["x"] :=
      let: "arcbox" := new [ #(2 + ty.(ty_size))%nat ] in
      let: "arc" := new [ #1 ] in
      "arcbox" +ₗ #0 <- #1;;
      "arcbox" +ₗ #1 <- #1;;
      "arcbox" +ₗ #2 <-{ty.(ty_size)} !"x";;
      "arc" <- "arcbox";;
      delete [ #ty.(ty_size); "x"];; return: ["arc"].

  Lemma arc_new_type ty `{!TyWf ty} :
    typed_val (arc_new ty) (fn(∅; ty) → arc ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (_ ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply (type_new (2 + ty.(ty_size))); [solve_typing..|]; iIntros (rcbox); simpl_subst.
    iApply (type_new 1); [solve_typing..|]; iIntros (rc); simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk [Hrc [Hrcbox [Hx _]]]".
    rewrite !tctx_hasty_val.
    iDestruct (ownptr_own with "Hx") as (lx vlx) "(% & Hx↦ & Hx & Hx†)". subst x.
    iDestruct (ownptr_uninit_own with "Hrcbox")
      as (lrcbox vlrcbox) "(% & Hrcbox↦ & Hrcbox†)". subst rcbox. inv_vec vlrcbox=>???.
    iDestruct (heap_mapsto_vec_cons with "Hrcbox↦") as "[Hrcbox↦0 Hrcbox↦1]".
    iDestruct (heap_mapsto_vec_cons with "Hrcbox↦1") as "[Hrcbox↦1 Hrcbox↦2]".
    rewrite shift_loc_assoc.
    iDestruct (ownptr_uninit_own with "Hrc") as (lrc vlrc) "(% & Hrc↦ & Hrc†)". subst rc.
    inv_vec vlrc=>?. rewrite heap_mapsto_vec_singleton.
    (* All right, we are done preparing our context. Let's get going. *)
    wp_op. rewrite shift_loc_0. wp_write. wp_op. wp_write.
    wp_op. iDestruct (ty.(ty_size_eq) with "Hx") as %Hsz.
    wp_apply (wp_memcpy with "[$Hrcbox↦2 $Hx↦]"); [by auto using vec_to_list_length..|].
    iIntros "[Hrcbox↦2 Hx↦]". wp_seq. wp_write.
    (* Finish up the proof. *)
    iApply (type_type _ _ _ [ #lx ◁ box (uninit (ty_size ty)); #lrc ◁ box (arc ty)]
        with "[] LFT HE Hna HL Hk [>-]"); last first.
    { rewrite tctx_interp_cons tctx_interp_singleton !tctx_hasty_val' //=. iFrame.
      iSplitL "Hx↦"; first by iExists _; rewrite ->uninit_own; auto.
      iExists [_]. rewrite heap_mapsto_vec_singleton. iFrame. iLeft.
      rewrite freeable_sz_full_S. iFrame. iExists _. by iFrame. }
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.

  Definition weak_new ty : val :=
    funrec: <> [] :=
      let: "arcbox" := new [ #(2 + ty.(ty_size))%nat ] in
      let: "w" := new [ #1 ] in
      "arcbox" +ₗ #0 <- #0;;
      "arcbox" +ₗ #1 <- #1;;
      "w" <- "arcbox";;
      return: ["w"].

  Lemma weak_new_type ty `{!TyWf ty} :
    typed_val (weak_new ty) (fn(∅) → weak ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (_ ϝ ret arg). inv_vec arg. simpl_subst.
    iApply (type_new (2 + ty.(ty_size))); [solve_typing..|]; iIntros (rcbox); simpl_subst.
    iApply (type_new 1); [solve_typing..|]; iIntros (rc); simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk [Hrc [Hrcbox _]]". rewrite !tctx_hasty_val.
    iDestruct (ownptr_uninit_own with "Hrcbox")
      as (lrcbox vlrcbox) "(% & Hrcbox↦ & Hrcbox†)". subst rcbox. inv_vec vlrcbox=>??? /=.
    iDestruct (heap_mapsto_vec_cons with "Hrcbox↦") as "[Hrcbox↦0 Hrcbox↦1]".
    iDestruct (heap_mapsto_vec_cons with "Hrcbox↦1") as "[Hrcbox↦1 Hrcbox↦2]".
    rewrite shift_loc_assoc.
    iDestruct (ownptr_uninit_own with "Hrc") as (lrc vlrc) "(% & Hrc↦ & Hrc†)". subst rc.
    inv_vec vlrc=>?. rewrite heap_mapsto_vec_singleton.
    (* All right, we are done preparing our context. Let's get going. *)
    iMod (lft_create with "LFT") as (ν) "[Hν Hν†]"; first done.
    wp_bind (_ +ₗ _)%E. iSpecialize ("Hν†" with "Hν").
    iApply wp_mask_mono; last iApply (wp_step_fupd with "Hν†");
      [solve_ndisj|done|set_solver|..].
    wp_op. iIntros "#H† !>". rewrite shift_loc_0. wp_write. wp_op. wp_write. wp_write.
    iApply (type_type _ _ _ [ #lrc ◁ box (weak ty)]
            with "[] LFT HE Hna HL Hk [>-]"); last first.
    { rewrite tctx_interp_singleton tctx_hasty_val' //=. iFrame.
      iExists [_]. rewrite heap_mapsto_vec_singleton. iFrame.
      iMod (create_weak (P1 ν) (P2 lrcbox ty.(ty_size))
            with "Hrcbox↦0 Hrcbox↦1 [-]") as (γs γw γsw q) "[Ha Htok]".
      { rewrite freeable_sz_full_S. iFrame. iExists _. iFrame.
        by rewrite vec_to_list_length. }
      iExists γs, γw, γsw, ν, q. iFrame. iSplitL; first by auto. iIntros "!>!>!# Hν".
      iDestruct (lft_tok_dead with "Hν H†") as "[]". }
    iApply type_jump; solve_typing.
  Qed.

  (* Code : deref *)
  Definition arc_deref : val :=
    funrec: <> ["arc"] :=
      let: "x" := new [ #1 ] in
      let: "arc'" := !"arc" in
      "x" <- (!"arc'" +ₗ #2);;
      delete [ #1; "arc" ];; return: ["x"].

  Lemma arc_deref_type ty `{!TyWf ty} :
    typed_val arc_deref (fn(∀ α, ∅; &shr{α}(arc ty)) → &shr{α}ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>rcx. simpl_subst.
    iApply (type_new 1); [solve_typing..|]; iIntros (x); simpl_subst.
    iApply type_deref; [solve_typing..|]; iIntros (rc'); simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk [Hrcx [#Hrc' [Hx _]]]".
    rewrite !tctx_hasty_val [[rcx]]lock.
    iDestruct (ownptr_uninit_own with "Hx") as (lrc2 vlrc2) "(% & Hx & Hx†)".
    subst x. inv_vec vlrc2=>?. rewrite heap_mapsto_vec_singleton.
    destruct rc' as [[|rc'|]|]; try done. simpl of_val.
    iDestruct "Hrc'" as (l') "[Hrc' #Hdelay]".
    (* All right, we are done preparing our context. Let's get going. *)
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "([Hα1 Hα2] & HL & Hclose1)"; [solve_typing..|].
    wp_bind (!_)%E.
    iSpecialize ("Hdelay" with "[] Hα1"); last iApply (wp_step_fupd with "Hdelay"); [done..|].
    iMod (frac_bor_acc with "LFT Hrc' Hα2") as (q') "[Hrc'↦ Hclose2]"; first solve_ndisj.
    iApply wp_fupd. wp_read.
    iMod ("Hclose2" with "[$Hrc'↦]") as "Hα2". iIntros "!> [Hα1 #Hproto] !>".
    iDestruct "Hproto" as (γs γw γsw ν q'') "#(Hαν & Hpersist & _)".
    iDestruct "Hpersist" as "(_ & [Hshr|Hν†] & _)"; last first.
    { iMod (lft_incl_acc with "Hαν Hα1") as (qν) "[Hν _]"; [done|].
      iDestruct (lft_tok_dead with "Hν Hν†") as %[]. }
    wp_op. wp_write. iMod ("Hclose1" with "[$Hα1 $Hα2] HL") as "HL".
    (* Finish up the proof. *)
    iApply (type_type _ _ _ [ rcx ◁ box (&shr{α}(arc ty)); #lrc2 ◁ box (&shr{α}ty)]
        with "[] LFT HE Hna HL Hk [-]"); last first.
    { rewrite tctx_interp_cons tctx_interp_singleton !tctx_hasty_val tctx_hasty_val' //.
      unlock. iFrame "Hrcx". iFrame "Hx†". iExists [_]. rewrite heap_mapsto_vec_singleton.
      iFrame "Hx". by iApply ty_shr_mono. }
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.

  (* Code : getters *)
  Definition arc_strong_count : val :=
    funrec: <> ["arc"] :=
      let: "r" := new [ #1 ] in
      let: "arc'" := !"arc" in
      let: "arc''" := !"arc'" in
      "r" <- strong_count ["arc''"];;
      delete [ #1; "arc" ];; return: ["r"].

  Lemma arc_strong_count_type ty `{!TyWf ty} :
    typed_val arc_strong_count (fn(∀ α, ∅; &shr{α}(arc ty)) → int).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply (type_new 1); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_deref; [solve_typing..|]; iIntros (rc'); simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk [Hx [Hrc' [Hr _]]]".
    rewrite !tctx_hasty_val [[x]]lock [[r]]lock.
    destruct rc' as [[|lrc|]|]; try done. iDestruct "Hrc'" as (l') "[#Hlrc #Hshr]".
    (* All right, we are done preparing our context. Let's get going. *)
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "([Hα1 Hα2] & HL & Hclose1)";
      [solve_typing..|]. wp_bind (!_)%E.
    iSpecialize ("Hshr" with "[] Hα1"); last iApply (wp_step_fupd with "Hshr"); [done..|].
    iMod (frac_bor_acc with "LFT Hlrc Hα2") as (q') "[Hlrc↦ Hclose]"; first solve_ndisj.
    iApply wp_fupd. wp_read.
    iMod ("Hclose" with "[$Hlrc↦]") as "Hα2". clear q'. iIntros "!> [Hα1 Hproto]".
    iDestruct "Hproto" as (γs γw γsw ν q') "#(Hαν & Hpersist & Hrctokb)". iModIntro. wp_let.
    wp_apply (strong_count_spec (P1 ν) (P2 l' ty.(ty_size)) _ γs γw _ _ (q.[α])%I
       with "[] [] [$Hα1 $Hα2]"); first by iDestruct "Hpersist" as "[$ _]".
    { iIntros "!# Hα".
      iMod (at_bor_acc with "LFT Hrctokb Hα") as "?". (Vb) "[Htok Hclose1]"; [solve_ndisj..|].
      iExists _. iFrame. iMod fupd_intro_mask' as "Hclose2"; last iModIntro.
      admit. set_solver.
      iIntros "Htok". iMod "Hclose2" as "_". by iApply "Hclose1". }
    iIntros (c) "[Hα _]". iMod ("Hclose1" with "Hα HL") as "HL".
    (* Finish up the proof. *)
    iApply (type_type _ _ _ [ x ◁ box (&shr{α}(arc ty)); #c ◁ int; r ◁ box (uninit 1)]
        with "[] LFT HE Hna HL Hk [-]"); last first.
    { rewrite 2!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val tctx_hasty_val' //.
      unlock. iFrame. }
    iApply type_assign; [solve_typing..|].
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.

  Definition arc_weak_count : val :=
    funrec: <> ["arc"] :=
      let: "r" := new [ #1 ] in
      let: "arc'" := !"arc" in
      let: "arc''" := !"arc'" in
      "r" <- weak_count ["arc''"];;
      delete [ #1; "arc" ];; return: ["r"].

  Lemma arc_weak_count_type ty `{!TyWf ty} :
    typed_val arc_weak_count (fn(∀ α, ∅; &shr{α}(arc ty)) → int).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply (type_new 1); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_deref; [solve_typing..|]; iIntros (rc'); simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk [Hx [Hrc' [Hr _]]]".
    rewrite !tctx_hasty_val [[x]]lock [[r]]lock.
    destruct rc' as [[|lrc|]|]; try done. iDestruct "Hrc'" as (l') "[#Hlrc #Hshr]".
    (* All right, we are done preparing our context. Let's get going. *)
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "([Hα1 Hα2] & HL & Hclose1)";
      [solve_typing..|]. wp_bind (!_)%E.
    iSpecialize ("Hshr" with "[] Hα1"); last iApply (wp_step_fupd with "Hshr"); [done..|].
    iMod (frac_bor_acc with "LFT Hlrc Hα2") as (q') "[Hlrc↦ Hclose]"; first solve_ndisj.
    iApply wp_fupd. wp_read.
    iMod ("Hclose" with "[$Hlrc↦]") as "Hα2". clear q'. iIntros "!> [Hα1 Hproto]".
    iDestruct "Hproto" as (γ ν q') "#(Hαν & Hpersist & Hrctokb)". iModIntro. wp_let.
    wp_apply (weak_count_spec (P1 ν) (P2 l' ty.(ty_size)) _ _ _ (q.[α])%I
       with "[] [] [$Hα1 $Hα2]"); first by iDestruct "Hpersist" as "[$ _]".
    { iIntros "!# Hα".
      iMod (at_bor_acc_tok with "LFT Hrctokb Hα") as "[>Htok Hclose1]"; [solve_ndisj..|].
      iExists _. iFrame. iMod fupd_intro_mask' as "Hclose2"; last iModIntro. set_solver.
      iIntros "Htok". iMod "Hclose2" as "_". by iApply "Hclose1". }
    iIntros (c) "[Hα _]". iMod ("Hclose1" with "Hα HL") as "HL".
    (* Finish up the proof. *)
    iApply (type_type _ _ _ [ x ◁ box (&shr{α}(arc ty)); #c ◁ int; r ◁ box (uninit 1)]
        with "[] LFT HE Hna HL Hk [-]"); last first.
    { rewrite 2!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val tctx_hasty_val' //.
      unlock. iFrame. }
    iApply type_assign; [solve_typing..|].
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.
End arc.