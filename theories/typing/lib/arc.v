From iris.bi Require Import fractional.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth csum frac agree.

From gpfsl.gps Require Import middleware protocols escrows.

From lrust.lang Require Import memcpy arc arc_cmra.
From lrust.lifetime Require Import at_borrow.
From lrust.typing Require Export type.
From lrust.typing Require Import typing option.

From iris.prelude Require Import options.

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

  Definition arc_persist tid ν (γi γs γw γsw : gname) (l : loc) (ty : type) : vProp  :=
    (is_arc (P1 ν) (P2 l ty.(ty_size)) arc_invN γi γs γw γsw l ∗
     (* We use this disjunction, and not simply [ty_shr] here, *)
     (*    because [weak_new] cannot prove ty_shr, even for a dead *)
     (*    lifetime. *)
     (ty.(ty_shr) ν tid (l +ₗ 2) ∨ [†ν]) ∗
     □ (1.[ν] ={↑lftN ∪ lft_userE ∪ ↑arc_endN}[lft_userE]▷=∗
          [†ν] ∗ ▷ (l +ₗ 2) ↦∗: ty.(ty_own) tid ∗ ⎡ † l…(2 + ty.(ty_size)) ⎤))%I.

  Global Instance arc_persist_ne tid ν γi γs γw γsw l n :
    Proper (type_dist2 n ==> dist n) (arc_persist tid ν γi γs γw γsw l).
  Proof.
    unfold arc_persist, P1, P2. move => ???.
    apply bi.sep_ne.
    - apply is_arc_contractive; eauto; [done|].
      solve_proper_core ltac:(fun _ => f_type_equiv || f_equiv).
    - solve_proper_core ltac:(fun _ => exact: type_dist2_S || exact: type_dist2_dist ||
                                     f_type_equiv || f_contractive_fin || f_equiv).
  Qed.

  Global Instance arc_persist_persistent tid ν γi γs γw γsw l ty :
    Persistent (arc_persist tid ν γi γs γw γsw l ty) := _.

  Lemma arc_persist_type_incl tid ν γi γs γw γsw l ty1 ty2:
    type_incl ty1 ty2 -∗
    arc_persist tid ν γi γs γw γsw l ty1 -∗ arc_persist tid ν γi γs γw γsw l ty2.
  Proof.
    iIntros "#(Heqsz & Hinclo & Hincls) #(?& Hs & Hvs)".
    iDestruct "Heqsz" as %->. iFrame "#". iSplit.
    - iDestruct "Hs" as "[?|?]"; last auto. iLeft. by iApply "Hincls".
    - iIntros "!> Hν". iMod ("Hvs" with "Hν") as "H". iModIntro. iNext.
      iMod "H" as "($ & H & $)". iDestruct "H" as (vl) "[??]". iExists _.
      iFrame. by iApply "Hinclo".
  Qed.

  Lemma arc_persist_send tid tid' ν γi γs γw γsw l ty `{!Send ty,!Sync ty} :
    arc_persist tid ν γi γs γw γsw l ty ⊢ arc_persist tid' ν γi γs γw γsw l ty.
  Proof.
    iIntros "#($ & ? & Hvs)". rewrite sync_change_tid. iFrame "#".
    iIntros "!> Hν". iMod ("Hvs" with "Hν") as "H". iModIntro. iNext.
    iMod "H" as "($ & H & $)". iDestruct "H" as (vl) "?". iExists _.
    by rewrite send_change_tid.
  Qed.

  Definition shared_arc_local l γs γw ts tw :=
    (∃ vs vw, GPS_Reader l ts () vs γs ∗ GPS_Reader (l +ₗ 1) tw () vw γw)%I.
  Global Instance shared_arc_local_persistent l γs γw ts tw :
    Persistent (shared_arc_local l γs γw ts tw) := _.
  Lemma strong_shared_arc_local t q l γi γs γw γsw:
    strong_arc t q l γi γs γw γsw -∗ ∃ tw, shared_arc_local l γs γw t tw.
  Proof.
    rewrite /strong_arc. iDestruct 1 as (???) "(?&?& R &?&?&?& SeenW & ?)".
    iDestruct "SeenW" as (??) "[Rw ?]". iExists _,_,_. iFrame "Rw".
    iDestruct (GPS_SWSharedReader_Reader with "R") as "$".
  Qed.
  Lemma weak_shared_arc_local t q l γi γs γw γsw:
    weak_arc t q l γi γs γw γsw -∗ ∃ ts, shared_arc_local l γs γw ts t.
  Proof.
    rewrite /weak_arc. iDestruct 1 as (??) "(?&?& R &?& SeenS)".
    iDestruct "SeenS" as (??) "[Rs ?]". iExists _,_,_. iFrame "Rs".
    iDestruct (GPS_SWSharedReader_Reader with "R") as "$".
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
    (∃ γi γs γw γsw ν t q, arc_persist tid ν γi γs γw γsw l ty ∗
                        strong_arc t q l γi γs γw γsw ∗ q.[ν])%I.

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
      as (γi γs γw γsw t q') "(#? & ? & ?)".
    iExists _, _, _,_, _, _, _. iFrame "∗#". iCombine "H†" "HPend" as "H".
    iDestruct (monPred_in_intro with "H") as (Vc) "[#Inc H]".
    iAssert (⎡ ∃ Vc', [†ν] Vc' ⎤ ∨ ⎡ (⎡ † l … (2 + ty_size ty) ⎤
                    ∗ ([†ν] ={↑lftN}=∗ ▷ (l +ₗ 2) ↦∗{1}: ty_own ty tid)) Vc ⎤)%I
      with "[H]" as "H". { by iRight. }
    iMod (inv_alloc arc_endN with "[H]") as "#INV".
    { rewrite -embed_or. iNext. by iApply "H". }
    iIntros "!> !> Hν".
    iMod (inv_acc with "INV") as "[[H†|[>$ Hvs]] Hclose]"; [set_solver|..].
    { iDestruct "H†" as (?) ">H†".
      iDestruct (lft_tok_dead_subj with "Hν [H†]") as "[]".
      rewrite monPred_subjectively_unfold. by iExists _. }
    iDestruct (monPred_in_elim with "Inc [Hvs]") as "Hvs";
      first by rewrite -monPred_at_later.
    rewrite 2!difference_union_distr_l_L difference_diag_L (right_id_L ∅)
            difference_disjoint_L; last solve_ndisj.
    rewrite difference_disjoint_L; last by apply disjoint_union_l; solve_ndisj.
    iMod ("Hν†" with "Hν") as "H". iModIntro. iNext. iApply fupd_trans.
    iMod "H" as "#Hν". iSpecialize ("Hvs" with "Hν").
    iMod (fupd_mask_mono _ (↑lftN ∪ lft_userE) with "Hvs") as "$"; [set_solver|].
    iIntros "{$Hν} !>". iMod ("Hclose" with "[Hν]") as "_"; [|done].
    iLeft. iDestruct (monPred_in_intro with "Hν") as (?) "[? ?]".
    iNext. by iExists _.
    Unshelve. by move => ??; iApply lft_tok_split_obj.
  Qed.

  Program Definition arc (ty : type) :=
    {| ty_size := 1;
       ty_own tid vl :=
         match vl return _ with
         | [ #(LitLoc l) ] => full_arc_own l ty tid ∨ shared_arc_own l ty tid
         | _ => False end;
       ty_shr κ tid l :=
         ∃ (l' : loc), &frac{κ} (λ q, l ↦{q} #l') ∗
           □ ∀ F q, ⌜↑shrN ∪ ↑lftN ⊆ F⌝ -∗ q.[κ]
             ={F}[F∖↑shrN]▷=∗ q.[κ] ∗ ∃ γi γs γw γsw ν, κ ⊑ ν ∗
                arc_persist tid ν γi γs γw γsw l' ty ∗
                ∃ q' ts tw, shared_arc_local l' γs γw ts tw ∗
                &at{κ, arc_shrN}(strong_arc ts q' l' γi γs γw γsw)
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
    setoid_rewrite heap_pointsto_vec_singleton.
    iFrame "Htok". iExists _. iFrame "#". rewrite bor_unfold_idx.
    iDestruct (monPred_in_intro with "Hb") as (V) "[#Hin Hb]".
    iDestruct "Hb" as (i) "(#Hpb&Hpbown)".
    set (C := (∃ γi γs γw γsw ν, κ ⊑ ν ∗ arc_persist _ _ _ _ _ _ _ _ ∗
                ∃ q' ts tw, shared_arc_local _ _ _ _ _ ∗ &at{_,_} _)%I).
    iMod (inv_alloc shrN _ (idx_bor_own i V ∨ C V)%I
          with "[Hpbown]") as "#Hinv"; [by iLeft; iFrame|].
    iIntros "!> !>" (F q0 ?) "Htok".
    iMod (inv_acc with "Hinv") as "[INV Hclose1]"; first solve_ndisj.
    iDestruct "INV" as "[>Hbtok|#Hshr]".
    - iAssert (⎡(&{κ} _) V⎤)%I with "[Hbtok]" as "Hb".
      { rewrite bor_unfold_idx. iExists _. by iFrame. }
      iClear "H↦ Hinv Hpb".
      rewrite -(Qp.div_2 q0). iDestruct (lft_tok_split_obj with "Htok") as "[$ Htok]".
      remember ((full_arc_own _ _ _ ∨ shared_arc_own _ _ _)%I) as X eqn:HeqX.
      iApply (monPred_in_elim with "Hin"). iModIntro. iSpecialize ("Htok" $! V V).
      iMod (bor_acc_cons with "LFT Hb Htok") as "[HP Hclose2]"; first solve_ndisj.
      iModIntro. iNext. iAssert (shared_arc_own l' ty tid V)%I with "[>HP]" as "HX".
      { rewrite HeqX monPred_at_or. iDestruct "HP" as "[HF|$]"; last done.
        Local Opaque shared_arc_own. iApply (arc_own_share with "LFT HF").
        Local Transparent shared_arc_own. solve_ndisj. }
      iDestruct "HX" as (γi γs γw γsw ν ts q') "[#Hpersist [Str H]]". subst X.
      iDestruct (strong_shared_arc_local with "Str") as (tw) "#lc".
      iMod ("Hclose2" $! (strong_arc ts q' l' γi γs γw γsw ∗ (q').[ν])%I
              with "[] [$Str $H]") as "[HX $]".
      { Local Opaque full_arc_own shared_arc_own.
        iIntros "!>" (V') "-> [??] !> !>". iRight.
        Local Transparent full_arc_own shared_arc_own.
        iExists _,_,_,_,_,_,_. by iFrame "#∗". } Local Transparent arc_persist.
      iAssert (C V) with "[>HX]" as "#$".
      { iExists _, _, _, _, _. iFrame "Hpersist".
        iMod (bor_sep with "LFT HX") as "[Hrc Hlft]"; first solve_ndisj.
        iDestruct (frac_bor_lft_incl with "LFT [> Hlft]") as "$".
        { iApply (bor_fracture with "LFT Hlft"); [|solve_ndisj].
          constructor; [by rewrite Qp.mul_1_r|apply _]. }
        iExists _,_,_. iFrame "lc". iApply (bor_share with "Hrc"); solve_ndisj. }
      iMod ("Hclose1" with "[]"); [|done]. by auto.
    - iMod ("Hclose1" with "[]") as "_"; first by iRight; iNext.
      iApply step_fupd_intro; first solve_ndisj. iFrame.
      iApply (monPred_in_elim with "Hin"). by rewrite monPred_at_later.
  Qed.
  Next Obligation.
    iIntros (ty κ κ' tid l) "#Hincl H". iDestruct "H" as (l') "[#Hl #Hshr]".
    iExists _. iSplit; first by iApply frac_bor_shorten.
    iModIntro. iIntros (F q) "% Htok".
    iMod (lft_incl_acc with "Hincl Htok") as (q'') "[Htok Hclose]"; first solve_ndisj.
    iMod ("Hshr" with "[] Htok") as "Hshr2"; first done.
    iModIntro. iNext. iMod "Hshr2" as "[Htok HX]".
    iMod ("Hclose" with "Htok") as "$". iDestruct "HX" as (???? ν) "(? & ? & lc)".
    iExists _,_,_,_,_. iModIntro. iFrame. iDestruct "lc" as (???) "[? ?]". iSplit.
    - by iApply lft_incl_trans.
    - iExists _,_,_. iFrame. by iApply at_bor_shorten.
  Qed.

  Global Instance arc_wf ty `{!TyWf ty} : TyWf (arc ty) :=
    { ty_lfts := ty_lfts ty; ty_wf_E := ty_wf_E ty }.

  Global Instance arc_type_contractive : TypeContractive arc.
  Proof.
    constructor=>/=; unfold arc, full_arc_own, shared_arc_own;
      solve_proper_core ltac:(fun _ => exact: type_dist2_S || exact: type_dist2_dist ||
                                       f_type_equiv || f_contractive_fin || f_equiv).
  Qed.

  Global Instance arc_ne : NonExpansive arc.
  Proof. apply type_contractive_ne, _. Qed.

  Lemma arc_subtype ty1 ty2 :
    type_incl ty1 ty2 -∗ type_incl (arc ty1) (arc ty2).
  Proof.
    iIntros "#Hincl". iPoseProof "Hincl" as "(#Hsz & #Hoincl & #Hsincl)".
    iSplit; first done. iSplit; iModIntro.
    - iIntros (tid vl) "Hvl". destruct vl as [|[[|vl|]|] [|]]; try done.
      iDestruct "Hvl" as "[(Hl1 & Hl2 & H† & Hc) | Hvl]".
      { iLeft. iFrame. iDestruct "Hsz" as %->.
        iFrame. iApply (heap_pointsto_pred_wand with "Hc"). iApply "Hoincl". }
      iDestruct "Hvl" as (???? ν t q) "(#Hpersist & Htk & Hν)".
      iRight. iExists _,_,_,_,_,_,_. iFrame "#∗". by iApply arc_persist_type_incl.
    - iIntros "* #Hshr". iDestruct "Hshr" as (l') "[Hfrac Hshr]". iExists l'.
      iIntros "{$Hfrac} !> * % Htok". iMod ("Hshr" with "[% //] Htok") as "{Hshr} H".
      iModIntro. iNext. iMod "H" as "[$ H]".
      iDestruct "H" as (???? ν) "(Hlft & Hpersist & Hna)".
      iExists _, _, _, _,_. iFrame. by iApply arc_persist_type_incl.
  Qed.

  Global Instance arc_mono E L :
    Proper (subtype E L ==> subtype E L) arc.
  Proof.
    iIntros (ty1 ty2 Hsub ??) "HL". iDestruct (Hsub with "HL") as "#Hsub".
    iIntros "!> #HE". iApply arc_subtype. by iApply "Hsub".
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
         | [ #(LitLoc l) ] => ∃ γi γs γw γsw ν t q,
                                  arc_persist tid ν γi γs γw γsw l ty ∗
                                  weak_arc t q l γi γs γw γsw
         | _ => False end;
       ty_shr κ tid l :=
         ∃ (l' : loc), &frac{κ} (λ q, l ↦{q} #l') ∗
           □ ∀ F q, ⌜↑shrN ∪ ↑lftN ⊆ F⌝ -∗ q.[κ]
             ={F}[F∖↑shrN]▷=∗ q.[κ] ∗ ∃ γi γs γw γsw ν,
                arc_persist tid ν γi γs γw γsw l' ty ∗
                ∃ q' ts tw, shared_arc_local l' γs γw ts tw ∗
                &at{κ, arc_shrN}(weak_arc tw q' l' γi γs γw γsw)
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
    setoid_rewrite heap_pointsto_vec_singleton.
    iFrame "Htok". iExists _. iFrame "#". rewrite bor_unfold_idx.
    iDestruct (monPred_in_intro with "Hb") as (V) "[#Hin Hb]".
    iDestruct "Hb" as (i) "(#Hpb&Hpbown)".
    set (C := (∃ γi γs γw γsw ν, arc_persist _ _ _ _ _ _ _ _ ∗
                ∃ q' ts tw, shared_arc_local _ _ _ _ _ ∗ &at{_,_} _)%I).
    iMod (inv_alloc shrN _ (idx_bor_own i V ∨ C V)%I
          with "[Hpbown]") as "#Hinv"; first by iLeft; iFrame.
    iIntros "!> !>" (F q0 ?) "Htok".
    iMod (inv_acc with "Hinv") as "[INV Hclose1]"; first solve_ndisj.
    iDestruct "INV" as "[>Hbtok|#Hshr]".
    - iAssert (⎡(&{κ} _) V⎤)%I with "[Hbtok]" as "Hb".
      { rewrite bor_unfold_idx. iExists _. by iFrame. }
      iClear "H↦ Hinv Hpb".
      rewrite -(Qp.div_2 q0). iDestruct (lft_tok_split_obj with "Htok") as "[$ Htok]".
      iApply (monPred_in_elim with "Hin"). iModIntro. iSpecialize ("Htok" $! V V).
      iMod (bor_acc_cons with "LFT Hb Htok") as "[HP Hclose2]"; first solve_ndisj.
      iDestruct "HP" as (γi γs γw γsw ν tw q') "[#Hpersist H]".
      iModIntro. iNext. iDestruct (weak_shared_arc_local with "H") as (ts) "#lc".
      iMod ("Hclose2" with "[] H") as "[HX $]".
      { iIntros "!> % -> ? !> !>". by auto 10. }
      iAssert (C V) with "[>HX]" as "#$".
      { iExists _, _, _, _,_. iFrame "Hpersist". iExists _,_,_. iFrame "lc".
        iApply (bor_share with "HX"); solve_ndisj. }
      iApply ("Hclose1" with "[]"). by auto.
    - iMod ("Hclose1" with "[]") as "_"; first by iRight; iNext.
      iApply step_fupd_intro; first solve_ndisj. iFrame.
      iApply (monPred_in_elim with "Hin"). by rewrite monPred_at_later.
  Qed.
  Next Obligation.
    iIntros (ty κ κ' tid l) "#Hincl H". iDestruct "H" as (l') "[#Hl #Hshr]".
    iExists _. iSplit; first by iApply frac_bor_shorten.
    iModIntro. iIntros (F q) "% Htok".
    iMod (lft_incl_acc with "Hincl Htok") as (q'') "[Htok Hclose]"; first solve_ndisj.
    iMod ("Hshr" with "[] Htok") as "Hshr2"; first done.
    iModIntro. iNext. iMod "Hshr2" as "[Htok HX]".
    iMod ("Hclose" with "Htok") as "$". iDestruct "HX" as (???? ν) "[?H]".
    iExists _, _,_,_,_. iModIntro. iFrame. iDestruct "H" as (???) "[? ?]".
    iExists _,_,_. iFrame. by iApply at_bor_shorten.
  Qed.

  Global Instance weak_wf ty `{!TyWf ty} : TyWf (weak ty) :=
    { ty_lfts := ty_lfts ty; ty_wf_E := ty_wf_E ty }.

  Global Instance weak_type_contractive : TypeContractive weak.
  Proof.
    constructor;
      solve_proper_core ltac:(fun _ => exact: type_dist2_S || exact: type_dist2_dist ||
                                       f_type_equiv || f_contractive_fin || f_equiv).
  Qed.

  Global Instance weak_ne : NonExpansive weak.
  Proof. apply type_contractive_ne, _. Qed.

  Lemma weak_subtype ty1 ty2 :
    type_incl ty1 ty2 ⊢ type_incl (weak ty1) (weak ty2).
  Proof.
    iIntros "#Hincl". iPoseProof "Hincl" as "(#Hsz & #Hoincl & #Hsincl)".
    iSplit; first done. iSplit; iModIntro.
    - iIntros (tid vl) "Hvl". destruct vl as [|[[|vl|]|] [|]]; try done.
      iDestruct "Hvl" as (???? ν ? ?) "(#Hpersist & Htk)".
      iExists _, _, _, _, _, _, _. iFrame "#∗". by iApply arc_persist_type_incl.
    - iIntros "* #Hshr". iDestruct "Hshr" as (l') "[Hfrac Hshr]". iExists l'.
      iIntros "{$Hfrac} !> * % Htok". iMod ("Hshr" with "[% //] Htok") as "{Hshr} H".
      iModIntro. iNext. iMod "H" as "[$ H]".
      iDestruct "H" as (???? ν) "[Hpersist Hna]".
      iExists _, _, _, _, _. iFrame. by iApply arc_persist_type_incl.
  Qed.

  Global Instance weak_mono E L :
    Proper (subtype E L ==> subtype E L) weak.
  Proof.
    iIntros (ty1 ty2 Hsub ??) "HL". iDestruct (Hsub with "HL") as "#Hsub".
    iIntros "!> #HE". iApply weak_subtype. by iApply "Hsub".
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
    fn: ["x"] :=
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
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !>".
      iIntros (_ ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply (type_new (2 + ty.(ty_size))); [solve_typing..|]; iIntros (rcbox); simpl_subst.
    iApply (type_new 1); [solve_typing..|]; iIntros (rc); simpl_subst.
    iIntros (tid qmax) "#LFT #HE Hna HL Hk [Hrc [Hrcbox [Hx _]]]".
    rewrite !tctx_hasty_val.
    iDestruct (ownptr_own with "Hx") as (lx vlx) "(% & Hx↦ & Hx & Hx†)". subst x.
    iDestruct (ownptr_uninit_own with "Hrcbox")
      as (lrcbox vlrcbox) "(% & Hrcbox↦ & Hrcbox†)". subst rcbox. inv_vec vlrcbox=>???.
    iDestruct (heap_pointsto_vec_cons with "Hrcbox↦") as "[Hrcbox↦0 Hrcbox↦1]".
    iDestruct (heap_pointsto_vec_cons with "Hrcbox↦1") as "[Hrcbox↦1 Hrcbox↦2]".
    rewrite shift_loc_assoc.
    iDestruct (ownptr_uninit_own with "Hrc") as (lrc vlrc) "(% & Hrc↦ & Hrc†)". subst rc.
    inv_vec vlrc=>?. rewrite heap_pointsto_vec_singleton.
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
      iExists [_]. rewrite heap_pointsto_vec_singleton. iFrame. iLeft.
      rewrite freeable_sz_full_S. iFrame. iExists _. by iFrame. }
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.

  Definition weak_new ty : val :=
    fn: [] :=
      let: "arcbox" := new [ #(2 + ty.(ty_size))%nat ] in
      let: "w" := new [ #1 ] in
      "arcbox" +ₗ #0 <- #0;;
      "arcbox" +ₗ #1 <- #1;;
      "w" <- "arcbox";;
      return: ["w"].

  Lemma weak_new_type ty `{!TyWf ty} :
    typed_val (weak_new ty) (fn(∅) → weak ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !>".
      iIntros (_ ϝ ret arg). inv_vec arg. simpl_subst.
    iApply (type_new (2 + ty.(ty_size))); [solve_typing..|]; iIntros (rcbox); simpl_subst.
    iApply (type_new 1); [solve_typing..|]; iIntros (rc); simpl_subst.
    iIntros (tid qmax) "#LFT #HE Hna HL Hk [Hrc [Hrcbox _]]". rewrite !tctx_hasty_val.
    iDestruct (ownptr_uninit_own with "Hrcbox")
      as (lrcbox vlrcbox) "(% & Hrcbox↦ & Hrcbox†)". subst rcbox. inv_vec vlrcbox=>??? /=.
    iDestruct (heap_pointsto_vec_cons with "Hrcbox↦") as "[Hrcbox↦0 Hrcbox↦1]".
    iDestruct (heap_pointsto_vec_cons with "Hrcbox↦1") as "[Hrcbox↦1 Hrcbox↦2]".
    rewrite shift_loc_assoc.
    iDestruct (ownptr_uninit_own with "Hrc") as (lrc vlrc) "(% & Hrc↦ & Hrc†)". subst rc.
    inv_vec vlrc=>?. rewrite heap_pointsto_vec_singleton.
    (* All right, we are done preparing our context. Let's get going. *)
    iMod (lft_create with "LFT") as (ν) "[Hν Hν†]"; first done.
    wp_bind (_ +ₗ _)%E. iSpecialize ("Hν†" with "Hν").
    iApply wp_mask_mono; last iApply (wp_step_fupd with "Hν†");
      [solve_ndisj|done|set_solver|..].
    wp_op. iIntros "#H† !>". rewrite shift_loc_0. wp_write. wp_op. wp_write. wp_write.
    iApply (type_type _ _ _ [ #lrc ◁ box (weak ty)]
            with "[] LFT HE Hna HL Hk [>-]"); last first.
    { rewrite tctx_interp_singleton tctx_hasty_val' //=. iFrame.
      iExists [_]. rewrite heap_pointsto_vec_singleton. iFrame.
      iMod (create_weak (P1 ν) (P2 lrcbox ty.(ty_size))
            with "Hrcbox↦0 Hrcbox↦1 [-]") as (γi γs γw γsw t q) "[Ha Htok]".
      { rewrite freeable_sz_full_S. iFrame. iExists _. iFrame.
        by rewrite vec_to_list_length. }
      iExists γi, γs, γw, γsw, ν, t, q. iFrame. iSplitL; first by auto.
      iIntros "!>!>!> Hν". iDestruct (lft_tok_dead with "Hν H†") as "[]". }
    iApply type_jump; solve_typing.
  Qed.

  (* Code : deref *)
  Definition arc_deref : val :=
    fn: ["arc"] :=
      let: "x" := new [ #1 ] in
      let: "arc'" := !"arc" in
      "x" <- (!"arc'" +ₗ #2);;
      delete [ #1; "arc" ];; return: ["x"].

  Lemma arc_deref_type ty `{!TyWf ty} :
    typed_val arc_deref (fn(∀ α, ∅; &shr{α}(arc ty)) → &shr{α}ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !>".
      iIntros (α ϝ ret arg). inv_vec arg=>rcx. simpl_subst.
    iApply (type_new 1); [solve_typing..|]; iIntros (x); simpl_subst.
    iApply type_deref; [solve_typing..|]; iIntros (rc'); simpl_subst.
    iIntros (tid qmax) "#LFT #HE Hna HL Hk [Hrcx [#Hrc' [Hx _]]]".
    rewrite !tctx_hasty_val [[rcx]]lock.
    iDestruct (ownptr_uninit_own with "Hx") as (lrc2 vlrc2) "(% & Hx & Hx†)".
    subst x. inv_vec vlrc2=>?. rewrite heap_pointsto_vec_singleton.
    destruct rc' as [[|rc'|]|]; try done. simpl of_val.
    iDestruct "Hrc'" as (l') "[Hrc' #Hdelay]".
    (* All right, we are done preparing our context. Let's get going. *)
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "([Hα1 Hα2] & HL & Hclose1)"; [solve_typing..|].
    wp_bind (!_)%E.
    iSpecialize ("Hdelay" with "[] Hα1"); last iApply (wp_step_fupd with "Hdelay"); [done..|].
    iMod (frac_bor_acc with "LFT Hrc' Hα2") as (q') "[Hrc'↦ Hclose2]"; first solve_ndisj.
    iApply wp_fupd. wp_read.
    iMod ("Hclose2" with "[$Hrc'↦]") as "Hα2". iIntros "!> [Hα1 #Hproto] !>".
    iDestruct "Hproto" as (γi γs γw γsw ν) "#(Hαν & Hpersist & _)".
    iDestruct "Hpersist" as "(_ & [Hshr|Hν†] & _)"; last first.
    { iMod (lft_incl_acc with "Hαν Hα1") as (qν) "[Hν _]"; [done|].
      iDestruct (lft_tok_dead with "Hν Hν†") as %[]. }
    wp_op. wp_write. iMod ("Hclose1" with "[$Hα1 $Hα2] HL") as "HL".
    (* Finish up the proof. *)
    iApply (type_type _ _ _ [ rcx ◁ box (&shr{α}(arc ty)); #lrc2 ◁ box (&shr{α}ty)]
        with "[] LFT HE Hna HL Hk [-]"); last first.
    { rewrite tctx_interp_cons tctx_interp_singleton !tctx_hasty_val tctx_hasty_val' //.
      unlock. iFrame "Hrcx". iFrame "Hx†". iExists [_]. rewrite heap_pointsto_vec_singleton.
      iFrame "Hx". by iApply ty_shr_mono. }
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.

  (* Code : getters *)
  Definition arc_strong_count : val :=
    fn: ["arc"] :=
      let: "r" := new [ #1 ] in
      let: "arc'" := !"arc" in
      let: "arc''" := !"arc'" in
      "r" <- strong_count ["arc''"];;
      delete [ #1; "arc" ];; return: ["r"].

  Lemma arc_strong_count_type ty `{!TyWf ty} :
    typed_val arc_strong_count (fn(∀ α, ∅; &shr{α}(arc ty)) → int).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !>".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply (type_new 1); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_deref; [solve_typing..|]; iIntros (rc'); simpl_subst.
    iIntros (tid qmax) "#LFT #HE Hna HL Hk [Hx [Hrc' [Hr _]]]".
    rewrite !tctx_hasty_val [[x]]lock [[r]]lock.
    destruct rc' as [[|lrc|]|]; try done. iDestruct "Hrc'" as (l') "[#Hlrc #Hshr]".
    (* All right, we are done preparing our context. Let's get going. *)
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "([Hα1 Hα2] & HL & Hclose1)";
      [solve_typing..|]. wp_bind (!_)%E.
    iSpecialize ("Hshr" with "[] Hα1"); last iApply (wp_step_fupd with "Hshr"); [done..|].
    iMod (frac_bor_acc with "LFT Hlrc Hα2") as (q') "[Hlrc↦ Hclose]"; first solve_ndisj.
    iApply wp_fupd. wp_read.
    iMod ("Hclose" with "[$Hlrc↦]") as "Hα2". clear q'. iIntros "!> [Hα1 Hproto]".
    iDestruct "Hproto" as (γi γs γw γsw ν) "#(Hαν & Hpersist & Hrctokb)".
    iDestruct "Hrctokb" as (q' ts tw) "[lc Hrctokb]".
    iDestruct "lc" as (vs vw) "[SR WR]". iModIntro. wp_let.
    wp_apply (strong_count_spec (P1 ν) (P2 l' ty.(ty_size)) _ γi γs γw _ _ ts vs
                                (q.[α])%I with "[] [] [$SR $Hα1 $Hα2]");
      first by iDestruct "Hpersist" as "[$ _]".
    { iIntros "!> Hα".
      iMod (at_bor_acc with "LFT Hrctokb Hα") as (Vb) "[Htok Hclose1]"; [solve_ndisj..|].
      iExists Vb, q'. iFrame. iMod fupd_mask_subseteq as "Hclose2"; last iModIntro.
      { solve_ndisj. }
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
    fn: ["arc"] :=
      let: "r" := new [ #1 ] in
      let: "arc'" := !"arc" in
      let: "arc''" := !"arc'" in
      "r" <- weak_count ["arc''"];;
      delete [ #1; "arc" ];; return: ["r"].

  Lemma arc_weak_count_type ty `{!TyWf ty} :
    typed_val arc_weak_count (fn(∀ α, ∅; &shr{α}(arc ty)) → int).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !>".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply (type_new 1); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_deref; [solve_typing..|]; iIntros (rc'); simpl_subst.
    iIntros (tid qmax) "#LFT #HE Hna HL Hk [Hx [Hrc' [Hr _]]]".
    rewrite !tctx_hasty_val [[x]]lock [[r]]lock.
    destruct rc' as [[|lrc|]|]; try done. iDestruct "Hrc'" as (l') "[#Hlrc #Hshr]".
    (* All right, we are done preparing our context. Let's get going. *)
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "([Hα1 Hα2] & HL & Hclose1)";
      [solve_typing..|]. wp_bind (!_)%E.
    iSpecialize ("Hshr" with "[] Hα1"); last iApply (wp_step_fupd with "Hshr"); [done..|].
    iMod (frac_bor_acc with "LFT Hlrc Hα2") as (q') "[Hlrc↦ Hclose]"; first solve_ndisj.
    iApply wp_fupd. wp_read.
    iMod ("Hclose" with "[$Hlrc↦]") as "Hα2". clear q'. iIntros "!> [Hα1 Hproto]".
    iDestruct "Hproto" as (γi γs γw γsw ν) "#(Hαν & Hpersist & Hrctokb)".
    iDestruct "Hrctokb" as (q' ts tw) "[lc Hrctokb]".
    iDestruct "lc" as (vs vw) "[SR WR]". iModIntro. wp_let.
    wp_apply (weak_count_spec (P1 ν) (P2 l' ty.(ty_size)) _ _ _ _ _ _ tw vw ts (q.[α])%I
       with "[] [] WR [$Hα1 $Hα2]"); first by iDestruct "Hpersist" as "[$ _]".
    { iIntros "!> Hα".
      iMod (at_bor_acc with "LFT Hrctokb Hα") as (Vb) "[Htok Hclose1]"; [solve_ndisj..|].
      iExists Vb, q'. iFrame. iMod fupd_mask_subseteq as "Hclose2"; last iModIntro.
      { solve_ndisj. } iFrame.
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

  (* Code : clone, [up/down]grade. *)
  Definition arc_clone : val :=
    fn: ["arc"] :=
      let: "r" := new [ #1 ] in
      let: "arc'" := !"arc" in
      let: "arc''" := !"arc'" in
      clone_arc ["arc''"];;
      "r" <- "arc''";;
      delete [ #1; "arc" ];; return: ["r"].

  Lemma arc_clone_type ty `{!TyWf ty} :
    typed_val arc_clone (fn(∀ α, ∅; &shr{α}(arc ty)) → arc ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !>".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply (type_new 1); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_deref; [solve_typing..|]; iIntros (rc'); simpl_subst.
    iIntros (tid qmax) "#LFT #HE Hna HL Hk [Hx [Hrc' [Hr _]]]".
    rewrite !tctx_hasty_val [[x]]lock [[r]]lock.
    destruct rc' as [[|lrc|]|]; try done. iDestruct "Hrc'" as (l') "[#Hlrc #Hshr]".
    (* All right, we are done preparing our context. Let's get going. *)
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "([Hα1 Hα2] & HL & Hclose1)";
      [solve_typing..|]. wp_bind (!_)%E.
    iSpecialize ("Hshr" with "[] Hα1"); last iApply (wp_step_fupd with "Hshr"); [done..|].
    iMod (frac_bor_acc with "LFT Hlrc Hα2") as (q') "[Hlrc↦ Hclose]"; first solve_ndisj.
    iApply wp_fupd. wp_read.
    iMod ("Hclose" with "[$Hlrc↦]") as "Hα2". clear q'. iIntros "!> [Hα1 Hproto]".
    iDestruct "Hproto" as (γi γs γw γsw ν) "#(Hαν & Hpersist & Hrctokb)".
    iDestruct "Hrctokb" as (q' ts tw) "[lc Hrctokb]".
    iDestruct "lc" as (vs vw) "[SR WR]". iModIntro. wp_let.
    wp_apply (clone_arc_spec (P1 ν) (P2 l' ty.(ty_size)) _ _ _ _ _ _ ts vs (q.[α])%I
       with "[] [] [] SR [$Hα1 $Hα2]");
       [by iDestruct "Hpersist" as "[$ _]"| |by iExists _,_|].
    { iIntros "!> Hα".
      iMod (at_bor_acc with "LFT Hrctokb Hα") as (Vb) "[Htok Hclose1]"; [solve_ndisj..|].
      iExists Vb, q'. iFrame. iMod fupd_mask_subseteq as "Hclose2"; last iModIntro.
      { solve_ndisj. } iFrame.
      iIntros "Htok". iMod "Hclose2" as "_". by iApply "Hclose1". }
    iIntros (t'' q'') "[Hα Hown]". wp_seq. iMod ("Hclose1" with "Hα HL") as "HL".
    (* Finish up the proof. *)
    iApply (type_type _ _ _ [ x ◁ box (&shr{α}(arc ty)); #l' ◁ arc ty; r ◁ box (uninit 1)]
        with "[] LFT HE Hna HL Hk [-]"); last first.
    { rewrite 2!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val tctx_hasty_val' //.
      unlock. iFrame. simpl. unfold shared_arc_own. auto 10 with iFrame. }
    iApply type_assign; [solve_typing..|].
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
    Unshelve. by move => ??; iApply lft_tok_split_obj.
  Qed.

  Definition weak_clone : val :=
    fn: ["w"] :=
      let: "r" := new [ #1 ] in
      let: "w'" := !"w" in
      let: "w''" := !"w'" in
      clone_weak ["w''"];;
      "r" <- "w''";;
      delete [ #1; "w" ];; return: ["r"].

  Lemma weak_clone_type ty `{!TyWf ty} :
    typed_val weak_clone (fn(∀ α, ∅; &shr{α}(weak ty)) → weak ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !>".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply (type_new 1); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_deref; [solve_typing..|]; iIntros (rc'); simpl_subst.
    iIntros (tid qmax) "#LFT #HE Hna HL Hk [Hx [Hrc' [Hr _]]]".
    rewrite !tctx_hasty_val [[x]]lock [[r]]lock.
    destruct rc' as [[|lrc|]|]; try done. iDestruct "Hrc'" as (l') "[#Hlrc #Hshr]".
    (* All right, we are done preparing our context. Let's get going. *)
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "([Hα1 Hα2] & HL & Hclose1)";
      [solve_typing..|]. wp_bind (!_)%E.
    iSpecialize ("Hshr" with "[] Hα1"); last iApply (wp_step_fupd with "Hshr"); [done..|].
    iMod (frac_bor_acc with "LFT Hlrc Hα2") as (q') "[Hlrc↦ Hclose]"; first solve_ndisj.
    iApply wp_fupd. wp_read.
    iMod ("Hclose" with "[$Hlrc↦]") as "Hα2". clear q'. iIntros "!> [Hα1 Hproto]".
    iDestruct "Hproto" as (γi γs γw γsw ν) "#[Hpersist Hrctokb]".
    iDestruct "Hrctokb" as (q' ts tw) "[lc Hrctokb]".
    iDestruct "lc" as (vs vw) "[SR WR]". iModIntro. wp_let.
    wp_apply (clone_weak_spec (P1 ν) (P2 l' ty.(ty_size)) _ _ _ _ _ _ tw vw (q.[α])%I
       with "[] [] [SR] WR [$Hα1 $Hα2]");
       [by iDestruct "Hpersist" as "[$ _]"| |by iExists _,_|].
    { iIntros "!> Hα".
      iMod (at_bor_acc with "LFT Hrctokb Hα") as (Vb) "[Htok Hclose1]"; [solve_ndisj..|].
      iExists Vb, q'. iFrame. iMod fupd_mask_subseteq as "Hclose2"; last iModIntro.
      { solve_ndisj. } iFrame.
      iIntros "Htok". iMod "Hclose2" as "_". by iApply "Hclose1". }
    iIntros (??) "[Hα Hown]". wp_seq. iMod ("Hclose1" with "Hα HL") as "HL".
    (* Finish up the proof. *)
    iApply (type_type _ _ _ [ x ◁ box (&shr{α}(weak ty)); #l' ◁ weak ty; r ◁ box (uninit 1) ]
        with "[] LFT HE Hna HL Hk [-]"); last first.
    { rewrite 2!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val tctx_hasty_val' //.
      unlock. iFrame. simpl. eauto 10 with iFrame. }
    iApply type_assign; [solve_typing..|].
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.

  Definition downgrade : val :=
    fn: ["arc"] :=
      let: "r" := new [ #1 ] in
      let: "arc'" := !"arc" in
      let: "arc''" := !"arc'" in
      downgrade ["arc''"];;
      "r" <- "arc''";;
      delete [ #1; "arc" ];; return: ["r"].

  Lemma downgrade_type ty `{!TyWf ty} :
    typed_val downgrade (fn(∀ α, ∅; &shr{α}(arc ty)) → weak ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !>".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply (type_new 1); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_deref; [solve_typing..|]; iIntros (rc'); simpl_subst.
    iIntros (tid qmax) "#LFT #HE Hna HL Hk [Hx [Hrc' [Hr _]]]".
    rewrite !tctx_hasty_val [[x]]lock [[r]]lock.
    destruct rc' as [[|lrc|]|]; try done. iDestruct "Hrc'" as (l') "[#Hlrc #Hshr]".
    (* All right, we are done preparing our context. Let's get going. *)
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "([Hα1 Hα2] & HL & Hclose1)";
      [solve_typing..|]. wp_bind (!_)%E.
    iSpecialize ("Hshr" with "[] Hα1"); last iApply (wp_step_fupd with "Hshr"); [done..|].
    iMod (frac_bor_acc with "LFT Hlrc Hα2") as (q') "[Hlrc↦ Hclose]"; first solve_ndisj.
    iApply wp_fupd. wp_read.
    iMod ("Hclose" with "[$Hlrc↦]") as "Hα2". clear q'. iIntros "!> [Hα1 Hproto]".
    iDestruct "Hproto" as (γi γs γw γsw ν) "#(Hαν & Hpersist & Hrctokb)".
    iDestruct "Hrctokb" as (q' ts tw) "[lc Hrctokb]".
    iDestruct "lc" as (vs vw) "[SR WR]". iModIntro. wp_let.
    wp_apply (downgrade_spec (P1 ν) (P2 l' ty.(ty_size)) _ _ _ _ _ _ tw vw ts (q.[α])%I
              with "[] [] WR [$Hα1 $Hα2]"); first by iDestruct "Hpersist" as "[$ _]".
    { iIntros "!> Hα".
      iMod (at_bor_acc with "LFT Hrctokb Hα") as (Vb) "[Htok Hclose1]"; [solve_ndisj..|].
      iExists Vb, q'. iFrame. iMod fupd_mask_subseteq as "Hclose2"; last iModIntro.
      { solve_ndisj. } iFrame.
      iIntros "Htok". iMod "Hclose2" as "_". by iApply "Hclose1". }
    iIntros (??) "[Hα Hown]". wp_seq. iMod ("Hclose1" with "Hα HL") as "HL".
    (* Finish up the proof. *)
    iApply (type_type _ _ _ [ x ◁ box (&shr{α}(arc ty)); #l' ◁ weak ty; r ◁ box (uninit 1) ]
        with "[] LFT HE Hna HL Hk [-]"); last first.
    { rewrite 2!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val tctx_hasty_val' //.
      unlock. iFrame. simpl. eauto 10 with iFrame. }
    iApply type_assign; [solve_typing..|].
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.

  Definition upgrade : val :=
    fn: ["w"] :=
      let: "r" := new [ #2 ] in
      let: "w'" := !"w" in
      let: "w''" := !"w'" in
      if: upgrade ["w''"] then
        "r" <-{Σ some} "w''";;
        delete [ #1; "w" ];; return: ["r"]
      else
        "r" <-{Σ none} ();;
        delete [ #1; "w" ];; return: ["r"].

  Lemma upgrade_type ty `{!TyWf ty} :
    typed_val upgrade (fn(∀ α, ∅; &shr{α}(weak ty)) → option (arc ty)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !>".
      iIntros (α ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iApply (type_new 2); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_deref; [solve_typing..|]; iIntros (rc'); simpl_subst.
    iIntros (tid qmax) "#LFT #HE Hna HL Hk [Hx [Hrc' [Hr _]]]".
    rewrite !tctx_hasty_val [[x]]lock [[r]]lock.
    destruct rc' as [[|lrc|]|]; try done. iDestruct "Hrc'" as (l') "[#Hlrc #Hshr]".
    (* All right, we are done preparing our context. Let's get going. *)
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "([Hα1 Hα2] & HL & Hclose1)";
      [solve_typing..|]. wp_bind (!_)%E.
    iSpecialize ("Hshr" with "[] Hα1"); last iApply (wp_step_fupd with "Hshr"); [done..|].
    iMod (frac_bor_acc with "LFT Hlrc Hα2") as (q') "[Hlrc↦ Hclose]"; first solve_ndisj.
    iApply wp_fupd. wp_read.
    iMod ("Hclose" with "[$Hlrc↦]") as "Hα2". clear q'. iIntros "!> [Hα1 Hproto]".
    iDestruct "Hproto" as (γi γs γw γsw ν) "#[Hpersist Hrctokb]".
    iDestruct "Hrctokb" as (q0 ts tw) "[lc Hrctokb]".
    iDestruct "lc" as (vs vw) "[SR WR]". iModIntro. wp_let.
    wp_apply (upgrade_spec (P1 ν) (P2 l' ty.(ty_size)) _ _ _ _ _ _ ts vs tw (q.[α])%I
              with "[] [] [] SR [$Hα1 $Hα2]");
              [by iDestruct "Hpersist" as "[$ _]"| |by iExists _,_|].
    { iIntros "!> Hα".
      iMod (at_bor_acc with "LFT Hrctokb Hα") as (Vb) "[Htok Hclose1]"; [solve_ndisj..|].
      iExists Vb, q0. iFrame. iMod fupd_mask_subseteq as "Hclose2"; last iModIntro.
      { solve_ndisj. } iFrame.
      iIntros "Htok". iMod "Hclose2" as "_". by iApply "Hclose1". }
    iIntros ([] q') "[Hα Hown]"; wp_if; iMod ("Hclose1" with "Hα HL") as "HL".
    - (* Finish up the proof (sucess). *)
      iDestruct "Hown" as (?) "Hown".
      iApply (type_type _ _ _ [ x ◁ box (&shr{α}(weak ty)); #l' ◁ arc ty;
                                r ◁ box (uninit 2) ]
              with "[] LFT HE Hna HL Hk [-]"); last first.
      { rewrite 2!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val tctx_hasty_val' //.
        unlock. iFrame. simpl. unfold shared_arc_own. eauto 10 with iFrame. }
      iApply (type_sum_assign (option (arc ty))); [solve_typing..|].
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.
    - (* Finish up the proof (fail). *)
      iApply (type_type _ _ _ [ x ◁ box (&shr{α}(weak ty)); r ◁ box (uninit 2) ]
              with "[] LFT HE Hna HL Hk [-]"); last first.
      { rewrite tctx_interp_cons tctx_interp_singleton !tctx_hasty_val.
        unlock. iFrame. }
      iApply (type_sum_unit (option (arc ty))); [solve_typing..|].
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.
      Unshelve. by move => ??; iApply lft_tok_split_obj.
  Qed.

  (* Code : drop *)
  Definition arc_drop ty : val :=
    fn: ["arc"] :=
      let: "r" := new [ #(option ty).(ty_size) ] in
      let: "arc'" := !"arc" in
      "r" <-{Σ none} ();;
      (if: drop_arc ["arc'"] then
         "r" <-{ty.(ty_size),Σ some} !("arc'" +ₗ #2);;
         if: drop_weak ["arc'"] then
           delete [ #(2 + ty.(ty_size)); "arc'" ]
         else #☠
       else #☠);;
      delete [ #1; "arc"];; return: ["r"].

  Lemma arc_drop_type ty `{!TyWf ty} :
    typed_val (arc_drop ty) (fn(∅; arc ty) → option ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !>".
    iIntros (_ ϝ ret arg). inv_vec arg=>rcx. simpl_subst.
    iApply (type_new (option ty).(ty_size)); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_deref; [solve_typing..|]; iIntros (rc'); simpl_subst.
    iApply (type_sum_unit (option ty)); [solve_typing..|].
    iIntros (tid qmax) "#LFT #HE Hna HL Hk [Hr [Hrcx [Hrc' _]]]".
    rewrite !tctx_hasty_val. destruct rc' as [[|rc'|]|]=>//=.
    iAssert (shared_arc_own rc' ty tid)%I with "[>Hrc']" as "Hrc'".
    { iDestruct "Hrc'" as "[?|$]"; last done. iApply arc_own_share; solve_ndisj. }
    iDestruct "Hrc'" as (γi γs γw γsw ν t q) "(#Hpersist & Htok & Hν)".
    wp_bind (drop_arc _). iApply (drop_arc_spec with "[] [Htok Hν]");
      [| |by iDestruct "Hpersist" as "[$?]"| |];
      [move => ??; rewrite fractional; auto| solve_ndisj|
      iSplitL "Htok"; [by iExists _|done]|].
    iNext. iIntros (b) "Hdrop". wp_bind (if: _ then _ else _)%E.
    iApply (wp_wand _ _ _ (λ _, ty_own (box (option ty)) tid [r])%I with "[Hdrop Hr]").
    { destruct b; wp_if=>//. destruct r as [[]|]; try done.
      (* FIXME: 'simpl' reveals a match here.  Didn't we forbid that for ty_own? *)
      rewrite {3}[option]lock. simpl. rewrite -{2 3}lock. (* FIXME: Tried using contextual pattern, did not work. *)
      iDestruct "Hr" as "[Hr ?]". iDestruct "Hr" as ([|d vl]) "[H↦ Hown]";
        first by iDestruct "Hown" as (???) "[>% ?]".
      rewrite heap_pointsto_vec_cons. iDestruct "H↦" as "[H↦0 H↦1]".
      iDestruct "Hpersist" as "(? & ? & H†)". wp_bind (_ <- _)%E.
      iDestruct "Hdrop" as "[Hν Hdrop]". iSpecialize ("H†" with "Hν").
      iApply wp_mask_mono; last iApply (wp_step_fupd with "H†"); [done..|set_solver|].
      iDestruct "Hown" as (???) "(_ & Hlen & _)".
      iApply (wp_mask_mono _ (↑histN)); [set_solver+|].
      wp_write. iIntros "(#Hν & Hown & H†)!>".
      wp_seq. wp_op. wp_op. iDestruct "Hown" as (?) "[H↦ Hown]".
      iDestruct (ty_size_eq with "Hown") as %?. rewrite Nat.max_0_r.
      iDestruct "Hlen" as %[= ?]. wp_apply (wp_memcpy with "[$H↦1 $H↦]"); [auto..|].
      iIntros "[? Hrc']". wp_seq.
      wp_apply (drop_fake_spec with "[//] [$Hdrop Hrc' H†] "); [solve_ndisj|..].
      { unfold P2. auto with iFrame. } unlock. iIntros ([]); last first.
      { iIntros "_". wp_if. unlock. iFrame. iExists (_::_). rewrite heap_pointsto_vec_cons.
        iFrame. iExists 1%nat, _, []. rewrite /= right_id_L Nat.max_0_r.
        auto 10 with iFrame. }
      iIntros "([H† H1] & H2 & H3)". iDestruct "H1" as (vl1) "[H1 Heq]".
      iDestruct "Heq" as %<-. wp_if.
      wp_apply (wp_delete _ _ _ _ (_::_::vl1) with "[H1 H2 H3 H†]"); [done|..].
      { simpl. lia. }
      { rewrite 2!heap_pointsto_vec_cons shift_loc_assoc. auto with iFrame. }
      iFrame. iIntros "_". iExists (_::_). rewrite heap_pointsto_vec_cons. iFrame.
      iExists 1%nat, _, []. rewrite right_id_L. iFrame. iSplit; [by auto|simpl].
      auto with lia. }
    iIntros (?) "Hr". wp_seq.
    (* Finish up the proof. *)
    iApply (type_type _ _ _ [ rcx ◁ box (uninit 1); r ◁ box (option ty) ]
            with "[] LFT HE Hna HL Hk [-]"); last first.
    { rewrite tctx_interp_cons tctx_interp_singleton tctx_hasty_val. unlock. iFrame.
      by rewrite tctx_hasty_val. }
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.

  Definition weak_drop ty : val :=
    fn: ["arc"] :=
      let: "r" := new [ #0] in
      let: "arc'" := !"arc" in
      (if: drop_weak ["arc'"] then delete [ #(2 + ty.(ty_size)); "arc'" ]
       else #☠);;
      delete [ #1; "arc"];; return: ["r"].

  Lemma weak_drop_type ty `{!TyWf ty} :
    typed_val (weak_drop ty) (fn(∅; weak ty) → unit).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !>".
    iIntros (_ ϝ ret arg). inv_vec arg=>rcx. simpl_subst.
    iApply (type_new 0); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_deref; [solve_typing..|]; iIntros (rc'); simpl_subst.
    iIntros (tid qmax) "#LFT #HE Hna HL Hk [Hrcx [Hrc' [Hr _]]]".
    rewrite !tctx_hasty_val [[rcx]]lock [[r]]lock. destruct rc' as [[|rc'|]|]=>//=.
    iDestruct "Hrc'" as (γi γs γw γsw ν t q) "[#Hpersist Htok]". wp_bind (drop_weak _).
    iApply (drop_weak_spec with "[] [Htok]");
      [|by iDestruct "Hpersist" as "[$?]"|by iExists _|]. { solve_ndisj. }
    iIntros "!>" (b) "Hdrop". wp_bind (if: _ then _ else _)%E.
    iApply (wp_wand _ _ _ (λ _, True)%I with "[Hdrop]").
    { destruct b; wp_if=>//. iDestruct "Hdrop" as "((? & H↦) & ? & ?)".
      iDestruct "H↦" as (vl) "[? Heq]". iDestruct "Heq" as %<-.
      wp_apply (wp_delete _ _ _ _ (_::_::vl) with "[-]"); [done|simpl;lia| |done].
      rewrite !heap_pointsto_vec_cons shift_loc_assoc. iFrame. }
    iIntros (?) "_". wp_seq.
    (* Finish up the proof. *)
    iApply (type_type _ _ _ [ rcx ◁ box (uninit 1); r ◁ box (uninit 0) ]
            with "[] LFT HE Hna HL Hk [-]"); last first.
    { rewrite tctx_interp_cons tctx_interp_singleton tctx_hasty_val. unlock. iFrame.
      by rewrite tctx_hasty_val. }
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.

  (* Code : other primitives *)
  Definition arc_try_unwrap ty : val :=
    fn: ["arc"] :=
      let: "r" := new [ #(ty_size Σ[ ty; arc ty ]) ] in
      let: "arc'" := !"arc" in
      if: try_unwrap ["arc'"] then
        (* Return content *)
        "r" <-{ty.(ty_size),Σ 0} !("arc'" +ₗ #2);;
        (* Decrement the "strong weak reference" *)
        (if: drop_weak ["arc'"] then delete [ #(2 + ty.(ty_size)); "arc'" ]
         else #☠);;
        delete [ #1; "arc"];; return: ["r"]
      else
        "r" <-{Σ 1} "arc'";;
        delete [ #1; "arc"];; return: ["r"].

  Lemma arc_try_unwrap_type ty `{!TyWf ty} :
    typed_val (arc_try_unwrap ty) (fn(∅; arc ty) → Σ[ ty; arc ty ]).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !>".
    iIntros (_ ϝ ret arg). inv_vec arg=>rcx. simpl_subst.
    iApply (type_new (Σ[ ty; arc ty ]).(ty_size));
      [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_deref; [solve_typing..|]; iIntros (rc'); simpl_subst.
    iIntros (tid qmax) "#LFT #HE Hna HL Hk [Hrcx [Hrc' [Hr _]]]".
    rewrite !tctx_hasty_val [[rcx]]lock [[r]]lock. destruct rc' as [[|rc'|]|]=>//=.
    iAssert (shared_arc_own rc' ty tid)%I with "[>Hrc']" as "Hrc'".
    { iDestruct "Hrc'" as "[?|$]"; last done. iApply arc_own_share; solve_ndisj. }
    iDestruct "Hrc'" as (γi γs γw γsw ν t q) "(#Hpersist & Htok & Hν)".
    wp_apply (try_unwrap_spec with "[] [Hν Htok]");
      [| |by iDestruct "Hpersist" as "[$?]"|iFrame; by iExists _|];
      [move => ??; rewrite fractional; auto|solve_ndisj|..].
    iIntros ([]) "H"; wp_if.
    - iDestruct "H" as "[Hν Hend]". rewrite -(lock [r]). destruct r as [[|r|]|]=>//=.
      iDestruct "Hr" as "[Hr >Hfree]". iDestruct "Hr" as (vl0) "[>Hr Hown]".
      iDestruct "Hown" as ">Hlen".
      destruct vl0 as [|? vl0]=>//; iDestruct "Hlen" as %[=Hlen0].
      rewrite heap_pointsto_vec_cons. iDestruct "Hr" as "[Hr0 Hr1]".
      iDestruct "Hpersist" as "(Ha & _ & H†)". wp_bind (_ <- _)%E.
      iSpecialize ("H†" with "Hν").
      iApply wp_mask_mono; last iApply (wp_step_fupd with "H†"); [done..|set_solver+|].
      iApply (wp_mask_mono _ (↑histN)); [set_solver+|].
      wp_write. iIntros "(#Hν & Hown & H†) !>". wp_seq. wp_op. wp_op.
      rewrite -(firstn_skipn ty.(ty_size) vl0) heap_pointsto_vec_app.
      iDestruct "Hr1" as "[Hr1 Hr2]". iDestruct "Hown" as (vl) "[Hrc' Hown]".
      iDestruct (ty_size_eq with "Hown") as %Hlen.
      wp_apply (wp_memcpy with "[$Hr1 $Hrc']"); [done|..];
        rewrite /= ?firstn_length_le; try lia.
      iIntros "[Hr1 Hrc']". wp_seq. wp_bind (drop_weak _).
      wp_apply (drop_fake_spec with "[//] [$Hend Hrc' H†] "); [solve_ndisj|..].
      { unfold P2. auto with iFrame. }
      iIntros (b) "Hdrop". wp_bind (if: _ then _ else _)%E.
      iApply (wp_wand _ _ _ (λ _, True)%I with "[Hdrop]").
      { destruct b; wp_if=>//. iDestruct "Hdrop" as "((? & H↦) & ? & ?)".
        iDestruct "H↦" as (vl') "[? Heq]". iDestruct "Heq" as %<-.
        wp_apply (wp_delete _ _ _ _ (_::_::vl') with "[-]"); [done|simpl; lia| |done].
        rewrite !heap_pointsto_vec_cons shift_loc_assoc. iFrame. }
      iIntros (?) "_". wp_seq.
      iApply (type_type _ _ _ [ rcx ◁ box (uninit 1); #r ◁ box (Σ[ ty; arc ty ]) ]
              with "[] LFT HE Hna HL Hk [-]"); last first.
      { rewrite tctx_interp_cons tctx_interp_singleton tctx_hasty_val. unlock.
        iFrame. iCombine "Hr1" "Hr2" as "Hr1". iCombine "Hr0" "Hr1" as "Hr".
        rewrite -[in _ +ₗ ty.(ty_size)]Hlen -heap_pointsto_vec_app
                -heap_pointsto_vec_cons tctx_hasty_val' //. iFrame. iExists _. iFrame.
        iExists O, _, _. iSplit; first by auto. iFrame. iIntros "!> !% /=".
        rewrite app_length drop_length. lia. }
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.
    - iDestruct "H" as "[H ?]". iDestruct "H" as (?) "H".
      iApply (type_type _ _ _ [ rcx ◁ box (uninit 1); #rc' ◁ arc ty;
                                r ◁ box (uninit (Σ[ ty; arc ty ]).(ty_size)) ]
              with "[] LFT HE Hna HL Hk [-]"); last first.
      { rewrite 2!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val tctx_hasty_val' //.
        unlock. iFrame. iRight. iExists _, _, _,_. auto with iFrame. }
      iApply (type_sum_assign Σ[ ty; arc ty ]); [solve_typing..|].
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.
  Qed.

  Definition arc_get_mut : val :=
    fn: ["arc"] :=
      let: "r" := new [ #2 ] in
      let: "arc'" := !"arc" in
      let: "arc''" := !"arc'" in
      if: is_unique ["arc''"] then
        Skip;;
        (* Return content *)
        "r" <-{Σ some} "arc''" +ₗ #2;;
        delete [ #1; "arc"];; return: ["r"]
      else
        "r" <-{Σ none} ();;
        delete [ #1; "arc"];; return: ["r"].

  Lemma arc_get_mut_type ty `{!TyWf ty} :
    typed_val arc_get_mut (fn(∀ α, ∅; &uniq{α}(arc ty)) → option (&uniq{α}ty)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !>".
    iIntros (α ϝ ret arg). inv_vec arg=>rcx. simpl_subst.
    iApply (type_new 2); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_deref; [solve_typing..|]; iIntros (rc'); simpl_subst.
    iIntros (tid qmax) "#LFT #HE Hna HL Hk [Hrcx [Hrc' [Hr _]]]".
    rewrite !tctx_hasty_val [[rcx]]lock [[r]]lock. destruct rc' as [[|rc'|]|]=>//=.
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "(Hα & HL & Hclose1)";
      [solve_typing..|].
    iMod (bor_exists with "LFT Hrc'") as (rcvl) "Hrc'"=>//.
    iMod (bor_sep with "LFT Hrc'") as "[Hrc'↦ Hrc]"=>//.
    destruct rcvl as [|[[|rc|]|][|]]; try by
      iMod (bor_persistent with "LFT Hrc Hα") as "[>[] ?]".
    rewrite heap_pointsto_vec_singleton.
    iMod (bor_acc with "LFT Hrc'↦ Hα") as "[Hrc'↦ Hclose2]"=>//. wp_read.
    iMod ("Hclose2" with "Hrc'↦") as "[_ Hα]".
    iMod (bor_acc_cons with "LFT Hrc Hα") as "[Hrc Hclose2]"=>//. wp_let.
    iAssert (shared_arc_own rc ty tid)%I with "[>Hrc]" as "Hrc".
    { iDestruct "Hrc" as "[Hrc|$]"=>//. by iApply arc_own_share. }
    iDestruct "Hrc" as (γi γs γw γsw ν t q') "[#(Hi & Hs & #Hc) [Htok1 Htok2]]".
    wp_apply (is_unique_spec with "Hi [Htok1 $Htok2]");
      [move => ??; rewrite fractional; auto|solve_ndisj|by iExists _|].
    iIntros ([]) "H"; wp_if.
    - iDestruct "H" as "(Hrc & Hrc1 & Hν)". iSpecialize ("Hc" with "Hν"). wp_bind Skip.
      iApply wp_mask_mono; last iApply (wp_step_fupd with "Hc"); [done..|set_solver|].
      wp_seq. iIntros "(#Hν & Hown & H†) !>". wp_seq.
      iMod ("Hclose2" with "[Hrc Hrc1 H†] Hown") as "[Hb Hα]".
      { iIntros "!> Hown !>". iLeft. iFrame. }
      iMod ("Hclose1" with "Hα HL") as "HL".
      iApply (type_type _ _ _ [ rcx ◁ box (uninit 1); #rc +ₗ #2 ◁ &uniq{α}ty;
                                r ◁ box (uninit 2) ]
              with "[] LFT HE Hna HL Hk [-]"); last first.
      { rewrite 2!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val
                tctx_hasty_val' //. unlock. iFrame. }
      iApply (type_sum_assign (option (&uniq{α}ty))); [solve_typing..|].
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.
    - iMod ("Hclose2" with "[] [H]") as "[_ Hα]";
        [by iIntros "!> H"; iRight; iApply "H"|
         iDestruct "H" as "[H ?]"; iDestruct "H" as (?) "H";
          iExists _, _, _, _, _, _, _; iFrame "∗#"|].
      iMod ("Hclose1" with "Hα HL") as "HL".
      iApply (type_type _ _ _ [ rcx ◁ box (uninit 1); r ◁ box (uninit 2) ]
              with "[] LFT HE Hna HL Hk [-]"); last first.
      { rewrite tctx_interp_cons tctx_interp_singleton !tctx_hasty_val. unlock. iFrame. }
      iApply (type_sum_unit (option (&uniq{α}ty))); [solve_typing..|].
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.
  Qed.

  Definition arc_make_mut (ty : type) (clone : val) : val :=
    fn: ["arc"] :=
      let: "r" := new [ #1 ] in
      let: "arc'" := !"arc" in
      let: "arc''" := !"arc'" in
      (case: try_unwrap_full ["arc''"] of
       [ "r" <- "arc''" +ₗ #2;;
         delete [ #1; "arc"];; return: ["r"];

         let: "rcbox" := new [ #(2 + ty.(ty_size))%nat ] in
         "rcbox" +ₗ #0 <- #1;;
         "rcbox" +ₗ #1 <- #1;;
         "rcbox" +ₗ #2 <-{ty.(ty_size)} !"arc''" +ₗ #2;;
         "arc'" <- "rcbox";;
         "r" <- "rcbox" +ₗ #2;;
         delete [ #1; "arc"];; return: ["r"];

         letalloc: "x" <- "arc''" +ₗ #2 in
         letcall: "c" := clone ["x"]%E in (* FIXME : why do I need %E here ? *)
         let: "rcbox" := new [ #(2 + ty.(ty_size))%nat ] in
         "rcbox" +ₗ #0 <- #1;;
         "rcbox" +ₗ #1 <- #1;;
         "rcbox" +ₗ #2 <-{ty.(ty_size)} !"c";;
         delete [ #ty.(ty_size); "c"];;
         "arc'" <- "rcbox";;
         letalloc: "rcold" <- "arc''" in
         (* FIXME : here, we are dropping the old arc pointer. In the
            case another strong reference has been dropped while
            cloning, it is possible that we are actually dropping the
            last reference here. This means that we may have to drop an
            instance of [ty] here. Instead, we simply forget it. *)
         let: "drop" := arc_drop ty in
         letcall: "content" := "drop" ["rcold"]%E in
         delete [ #(option ty).(ty_size); "content"];;
         "r" <- "rcbox" +ₗ #2;;
         delete [ #1; "arc"];; return: ["r"]
       ]).

  Lemma arc_make_mut_type ty `{!TyWf ty} clone :
    typed_val clone (fn(∀ α, ∅; &shr{α}ty) → ty) →
    typed_val (arc_make_mut ty clone) (fn(∀ α, ∅; &uniq{α}(arc ty)) → &uniq{α} ty).
  Proof.
    intros Hclone E L. iApply type_fn; [solve_typing..|]. rewrite [(2 + ty_size ty)%nat]lock.
    iIntros "/= !>". iIntros (α ϝ ret arg). inv_vec arg=>rcx. simpl_subst.
    iApply (type_new 1); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_deref; [solve_typing..|]; iIntros (rc'); simpl_subst.
    iIntros (tid qmax) "#LFT #HE Hna HL Hk [Hrcx [Hrc' [Hr _]]]".
    rewrite !tctx_hasty_val [[rcx]]lock [[r]]lock. destruct rc' as [[|rc'|]|]=>//=.
    iMod (lctx_lft_alive_tok α with "HE HL") as (q) "([Hα1 Hα2] & HL & Hclose1)";
      [solve_typing..|].
    iMod (bor_acc_cons with "LFT Hrc' Hα1") as "[Hrc' Hclose2]"=>//.
    iDestruct "Hrc'" as (rcvl) "[Hrc'↦ Hrc]".
    destruct rcvl as [|[[|rc|]|][|]]; try by iDestruct "Hrc" as ">[]".
    rewrite heap_pointsto_vec_singleton. wp_read.
    iAssert (shared_arc_own rc ty tid)%I with "[>Hrc]" as "Hrc".
    { iDestruct "Hrc" as "[Hrc|$]"=>//. by iApply arc_own_share. }
    iDestruct "Hrc" as (γi γs γw γsw ν t q') "[#(Hi & Hs & #Hc) [Htok1 Htok2]]". wp_let.
    wp_apply (try_unwrap_full_spec with "Hi [Htok1 $Htok2]");
      [move =>??; rewrite fractional; auto|solve_ndisj|by iExists _|..]. iIntros (x).
    pose proof (fin_to_nat_lt x). destruct (fin_to_nat x) as [|[|[]]]; last lia.
    - iIntros "(Hrc0 & Hrc1 & HP1)". wp_case. wp_bind (_ +ₗ _)%E.
      iSpecialize ("Hc" with "HP1").
      iApply wp_mask_mono; last iApply (wp_step_fupd with "Hc"); [done..|set_solver|].
      wp_op. iIntros "(#Hν & Hrc2 & H†)". iModIntro.
      iMod ("Hclose2" with "[Hrc'↦ Hrc0 Hrc1 H†] Hrc2") as "[Hb Hα1]".
      { iIntros "!> Hrc2". iExists [_]. rewrite heap_pointsto_vec_singleton.
        iFrame. iLeft. by iFrame. }
      iMod ("Hclose1" with "[$Hα1 $Hα2] HL") as "HL".
      iApply (type_type _ _ _ [ rcx ◁ box (uninit 1); #(rc +ₗ 2) ◁ &uniq{α}ty;
                                r ◁ box (uninit 1) ]
              with "[] LFT HE Hna HL Hk [-]"); last first.
      { rewrite 2!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val
                tctx_hasty_val' //. unlock. iFrame. }
      iApply type_assign; [solve_typing..|].
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.
    - iIntros "[Hν Hweak]". wp_case. iSpecialize ("Hc" with "Hν"). wp_bind (new _).
      iApply wp_mask_mono; last iApply (wp_step_fupd with "Hc"); [done..|set_solver|].
      wp_apply wp_new=>//; [set_solver+|lia|].
      iIntros (l) "(H† & Hlvl & Hml) (#Hν & Hown & H†') !>". rewrite -!lock Nat2Z.id.
      wp_let. wp_op. rewrite !heap_pointsto_vec_cons shift_loc_assoc shift_loc_0.
      iDestruct "Hlvl" as "(Hrc0 & Hrc1 & Hrc2)". wp_write. wp_op. wp_write.
      wp_op. wp_op. iDestruct "Hown" as (vl) "[H↦ Hown]".
      iDestruct (ty_size_eq with "Hown") as %Hsz.
      wp_apply (wp_memcpy with "[$Hrc2 $H↦]"); [done|..].
      { by rewrite repeat_length. } { by rewrite Hsz. }
      iIntros "[H↦ H↦']". wp_seq. wp_write.
      iMod ("Hclose2" $! ((l +ₗ 2) ↦∗: ty_own ty tid)%I
        with "[Hrc'↦ Hrc0 Hrc1 H†] [H↦ Hown]") as "[Hb Hα1]"; [|by auto with iFrame|].
      { iIntros "!> H↦". iExists [_]. rewrite heap_pointsto_vec_singleton. iFrame.
        iLeft. iFrame. iDestruct "H†" as "[?|%]"=>//. }
      iMod ("Hclose1" with "[$Hα1 $Hα2] HL") as "HL".
      iApply (type_type _ _ _ [ rcx ◁ box (uninit 1); (#l +ₗ #2) ◁ &uniq{α}ty;
                                r ◁ box (uninit 1) ]
              with "[] LFT HE Hna HL Hk [-]"); last first.
      { rewrite 2!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val
                tctx_hasty_val' //. unlock. iFrame. }
      iApply type_assign; [solve_typing..|].
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.
    - iIntros "[Htok Hν]". wp_case. wp_apply wp_new=>//.
      iIntros (l) "/= (H† & Hl & Hm)". wp_let. wp_op.
      rewrite heap_pointsto_vec_singleton. wp_write. wp_let.
      wp_bind (of_val clone).
      iApply (wp_wand with "[Hna]").
      { iApply (Hclone _ [] $! _ 1%Qp with "LFT HE Hna"); rewrite /llctx_interp /tctx_interp //. }
      clear Hclone clone. iIntros (clone) "(Hna & _ & [Hclone _])". rewrite tctx_hasty_val.
      iDestruct "Hs" as "[Hs|Hν']"; last by iDestruct (lft_tok_dead with "Hν Hν'") as "[]".
      iDestruct (lft_intersect_acc with "Hα2 Hν") as (q'') "[Hαν Hclose3]".
      rewrite -[α ⊓ ν](right_id_L static (⊓)).
      iApply (type_call_iris _ [α ⊓ ν] (α ⊓ ν) [_] with
              "LFT HE Hna Hαν Hclone [Hl H†]"); [solve_typing| |].
      { rewrite big_sepL_singleton tctx_hasty_val' //. rewrite /= freeable_sz_full.
        iFrame. iExists [_]. rewrite heap_pointsto_vec_singleton. iFrame.
        iApply ty_shr_mono; last done. iApply lft_intersect_incl_r. }
      iIntros ([[|cl|]|]) "Hna Hαν Hcl //". wp_rec.
      iDestruct "Hcl" as "[Hcl Hcl†]". iDestruct "Hcl" as (vl) "[Hcl↦ Hown]".
      iDestruct (ty_size_eq with "Hown") as %Hsz.
      iDestruct ("Hclose3" with "Hαν") as "[Hα2 Hν]".
      wp_apply wp_new=>//. { lia. }
      iIntros (l') "(Hl'† & Hl' & Hm')". wp_let. wp_op.
      rewrite shift_loc_0. rewrite -!lock Nat2Z.id.
      rewrite !heap_pointsto_vec_cons shift_loc_assoc shift_loc_0.
      iDestruct "Hl'" as "(Hl' & Hl'1 & Hl'2)". wp_write. wp_op. wp_write. wp_op.
      wp_apply (wp_memcpy with "[$Hl'2 $Hcl↦]"); [done|..].
      { by rewrite repeat_length. } { by rewrite Hsz. }
      iIntros "[Hl'2 Hcl↦]". wp_seq. rewrite freeable_sz_full.
      wp_apply (wp_delete with "[$Hcl↦ Hcl†]");
        [done|lia|by replace (length vl) with (ty.(ty_size))|].
      iIntros "_". wp_seq. wp_write.
      iMod ("Hclose2" $! ((l' +ₗ 2) ↦∗: ty_own ty tid)%I with
          "[Hrc'↦ Hl' Hl'1  Hl'†] [Hl'2 Hown]") as "[Hl' Hα1]".
      { iIntros "!> H". iExists [_]. rewrite heap_pointsto_vec_singleton. iFrame.
        iLeft. iFrame. iDestruct "Hl'†" as "[?|%]"=>//. }
      { iExists _.  iFrame. }
      iMod ("Hclose1" with "[$Hα1 $Hα2] HL") as "HL".
      iDestruct "Htok" as (?) "Htok".
      iApply (type_type _ _ _ [ #rc ◁ arc ty; #l' +ₗ #2 ◁ &uniq{α}ty;
                                r ◁ box (uninit 1); rcx ◁ box (uninit 1) ]
              with "[] LFT HE Hna HL Hk [-]"); last first.
      { rewrite 3!tctx_interp_cons tctx_interp_singleton !tctx_hasty_val
                !tctx_hasty_val' //. unlock. iFrame. iRight.
        iExists _, _, _, _, _, _, _. iFrame "∗#". }
      iApply type_letalloc_1; [solve_typing..|]. iIntros (rcold). simpl_subst.
      iApply type_let. { apply arc_drop_type. } { solve_typing. }
      iIntros (drop). simpl_subst.
      iApply (type_letcall ()); [solve_typing..|]. iIntros (content). simpl_subst.
      iApply type_delete; [solve_typing..|].
      iApply type_assign; [solve_typing..|].
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.
  Qed.
End arc.
