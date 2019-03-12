From Coq.QArith Require Import Qcanon.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth csum frac agree.
From iris.bi Require Import fractional.
From lrust.lang.lib Require Import memcpy arc.
From lrust.lifetime Require Import at_borrow.
From lrust.typing Require Export type.
From lrust.typing Require Import typing option.
Set Default Proof Using "Type".

Definition arcN := lrustN .@ "arc".
Definition arc_invN := arcN .@ "inv".
Definition arc_shrN := arcN .@ "shr".
Definition arc_endN := arcN .@ "end".

Local Notation P2 l n := ((† l…(2 + n%nat%type%stdpp))%I%I ∗ (l +ₗ 2) ↦∗: λ vl, ⌜length vl = n%nat⌝)%I.

Section arc.
  Context `{!typeG Σ, !arcG Σ}.

  (* Preliminary definitions. *)
  Let P1 ν q := (q.[ν])%I.
  Instance P1_fractional ν : Fractional (P1 ν).
  Proof. unfold P1. apply _. Qed.
  Definition arc_persist tid ν (γ : gname) (l : loc) (ty : type) : iProp Σ :=
    (is_arc (P1 ν) (P2 l ty.(ty_size)) arc_invN γ l ∗
     (* We use this disjunction, and not simply [ty_shr] here, *)
     (*    because [weak_new] cannot prove ty_shr, even for a dead *)
     (*    lifetime. *)
     (ty.(ty_shr) ν tid (l +ₗ 2) ∨ [†ν]) ∗
     □ (1.[ν] ={↑lftN ∪ ↑arc_endN,∅}▷=∗
          [†ν] ∗ ▷ (l +ₗ 2) ↦∗: ty.(ty_own) tid ∗ † l…(2 + ty.(ty_size))))%I.

  Global Instance arc_persist_ne tid ν γ l n :
    Proper (type_dist2 n ==> dist n) (arc_persist tid ν γ l).
  Proof.
    unfold arc_persist, P1, P2.
    solve_proper_core ltac:(fun _ => exact: type_dist2_S || exact: type_dist2_dist ||
                                     f_type_equiv || f_contractive || f_equiv).
  Qed.

  Lemma arc_persist_type_incl tid ν γ l ty1 ty2:
    type_incl ty1 ty2 -∗ arc_persist tid ν γ l ty1 -∗ arc_persist tid ν γ l ty2.
  Proof.
    iIntros "#(Heqsz & Hinclo & Hincls) #(?& Hs & Hvs)".
    iDestruct "Heqsz" as %->. iFrame "#". iSplit.
    - iDestruct "Hs" as "[?|?]"; last auto. iLeft. by iApply "Hincls".
    - iIntros "!# Hν". iMod ("Hvs" with "Hν") as "H". iModIntro. iNext.
      iMod "H" as "($ & H & $)". iDestruct "H" as (vl) "[??]". iExists _.
      iFrame. by iApply "Hinclo".
  Qed.

  Lemma arc_persist_send tid tid' ν γ l ty `{!Send ty,!Sync ty} :
    arc_persist tid ν γ l ty -∗ arc_persist tid' ν γ l ty.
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
  Definition full_arc_own l ty tid : iProp Σ:=
    (l ↦ #1 ∗ (l +ₗ 1) ↦ #1 ∗ † l…(2 + ty.(ty_size)) ∗
       ▷ (l +ₗ 2) ↦∗: ty.(ty_own) tid)%I.
  Definition shared_arc_own l ty tid : iProp Σ:=
    (∃ γ ν q, arc_persist tid ν γ l ty ∗ arc_tok γ q ∗ q.[ν])%I.
  Lemma arc_own_share E l ty tid :
    ↑lftN ⊆ E →
    lft_ctx -∗ full_arc_own l ty tid ={E}=∗ shared_arc_own l ty tid.
  Proof.
    iIntros (?) "#LFT (Hl1 & Hl2 & H† & Hown)".
    iMod (lft_create with "LFT") as (ν) "[Hν #Hν†]"=>//.
    (* TODO: We should consider changing the statement of
       bor_create to dis-entangle the two masks such that this is no
      longer necessary. *)
    iApply fupd_trans. iApply (fupd_mask_mono (↑lftN))=>//.
    iMod (bor_create _ ν with "LFT Hown") as "[HP HPend]"=>//. iModIntro.
    iMod (ty_share with "LFT HP Hν") as "[#? Hν]"; first solve_ndisj.
    iMod (create_arc (P1 ν) (P2 l ty.(ty_size)) arc_invN with "Hl1 Hl2 Hν")
      as (γ q') "(#? & ? & ?)".
    iExists _, _, _. iFrame "∗#". iCombine "H†" "HPend" as "H".
    iMod (inv_alloc arc_endN _ ([†ν] ∨ _)%I with "[H]") as "#INV";
      first by iRight; iApply "H". iIntros "!> !# Hν".
    iMod (inv_open with "INV") as "[[H†|[$ Hvs]] Hclose]";
      [set_solver|iDestruct (lft_tok_dead with "Hν H†") as ">[]"|].
    rewrite difference_union_distr_l_L difference_diag_L right_id_L
            difference_disjoint_L; last solve_ndisj.
    iMod ("Hν†" with "Hν") as "H". iModIntro. iNext. iApply fupd_trans.
    iMod "H" as "#Hν". iMod ("Hvs" with "Hν") as "$". iIntros "{$Hν} !>".
    iApply "Hclose". auto.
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
             ={F, F∖↑shrN}▷=∗ q.[κ] ∗ ∃ γ ν q', κ ⊑ ν ∗
                arc_persist tid ν γ l' ty ∗
                &at{κ, arc_shrN}(arc_tok γ q')
    |}%I.
  Next Obligation. by iIntros (ty tid [|[[]|][]]) "H". Qed.
  Next Obligation.
    iIntros (ty E κ l tid q ?) "#LFT Hb Htok".
    iMod (bor_exists with "LFT Hb") as (vl) "Hb"; first done.
    iMod (bor_sep with "LFT Hb") as "[H↦ Hb]"; first done.
    (* Ideally, we'd change ty_shr to say "l ↦{q} #l" in the fractured borrow,
       but that would be additional work here... *)
    iMod (bor_fracture (λ q, l ↦∗{q} vl)%I with "LFT H↦") as "#H↦"; first done.
    destruct vl as [|[[|l'|]|][|]];
      try by iMod (bor_persistent with "LFT Hb Htok") as "[>[] _]".
    setoid_rewrite heap_mapsto_vec_singleton.
    iFrame "Htok". iExists _. iFrame "#". rewrite bor_unfold_idx.
    iDestruct "Hb" as (i) "(#Hpb&Hpbown)".
    set (C := (∃ _ _ _, _ ∗ _ ∗ &at{_,_} _)%I).
    iMod (inv_alloc shrN _ (idx_bor_own 1 i ∨ C)%I
          with "[Hpbown]") as "#Hinv"; first by iLeft.
    iIntros "!> !# * % Htok".
    iMod (inv_open with "Hinv") as "[INV Hclose1]"; first solve_ndisj.
    iDestruct "INV" as "[>Hbtok|#Hshr]".
    - iAssert (&{κ} _)%I with "[Hbtok]" as "Hb".
      { rewrite bor_unfold_idx. iExists _. by iFrame. }
      iClear "H↦ Hinv Hpb".
      iMod (bor_acc_cons with "LFT Hb Htok") as "[HP Hclose2]"; first solve_ndisj.
      iModIntro. iNext. iAssert (shared_arc_own l' ty tid)%I with "[>HP]" as "HX".
      { iDestruct "HP" as "[?|$]"; last done. iApply arc_own_share; solve_ndisj. }
      iDestruct "HX" as (γ ν q') "[#Hpersist H]".
      iMod ("Hclose2" with "[] H") as "[HX $]"; first by unfold shared_arc_own; auto 10.
      iAssert C with "[>HX]" as "#$".
      { iExists _, _, _. iFrame "Hpersist".
        iMod (bor_sep with "LFT HX") as "[Hrc Hlft]"; first solve_ndisj.
        iDestruct (frac_bor_lft_incl with "LFT [> Hlft]") as "$".
        { iApply (bor_fracture with "LFT"); first solve_ndisj. by rewrite Qp_mult_1_r. }
        iApply (bor_share with "Hrc"); solve_ndisj. }
      iApply ("Hclose1" with "[]"). by auto.
    - iMod ("Hclose1" with "[]") as "_"; first by auto.
      iApply step_fupd_intro; first solve_ndisj. by iFrame.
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
      iDestruct "Hvl" as (γ ν q) "(#Hpersist & Htk & Hν)".
      iRight. iExists _, _, _. iFrame "#∗". by iApply arc_persist_type_incl.
    - iIntros "* #Hshr". iDestruct "Hshr" as (l') "[Hfrac Hshr]". iExists l'.
      iIntros "{$Hfrac} !# * % Htok". iMod ("Hshr" with "[% //] Htok") as "{Hshr} H".
      iModIntro. iNext. iMod "H" as "[$ H]".
      iDestruct "H" as (γ ν q') "(Hlft & Hpersist & Hna)".
      iExists _, _, _. iFrame. by iApply arc_persist_type_incl.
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

  (* Model of weak *)
  Program Definition weak (ty : type) :=
    {| ty_size := 1;
       ty_own tid vl :=
         match vl return _ with
         | [ #(LitLoc l) ] => ∃ γ ν, arc_persist tid ν γ l ty ∗ weak_tok γ
         | _ => False end;
       ty_shr κ tid l :=
         ∃ (l' : loc), &frac{κ} (λ q, l ↦{q} #l') ∗
           □ ∀ F q, ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ q.[κ]
             ={F, F∖↑shrN}▷=∗ q.[κ] ∗ ∃ γ ν,
                arc_persist tid ν γ l' ty ∗ &at{κ, arc_shrN}(weak_tok γ)
    |}%I.
  Next Obligation. by iIntros (ty tid [|[[]|][]]) "H". Qed.
  Next Obligation.
    iIntros (ty E κ l tid q ?) "#LFT Hb Htok".
    iMod (bor_exists with "LFT Hb") as (vl) "Hb"; first done.
    iMod (bor_sep with "LFT Hb") as "[H↦ Hb]"; first done.
    (* Ideally, we'd change ty_shr to say "l ↦{q} #l" in the fractured borrow,
       but that would be additional work here... *)
    iMod (bor_fracture (λ q, l ↦∗{q} vl)%I with "LFT H↦") as "#H↦"; first done.
    destruct vl as [|[[|l'|]|][|]];
      try by iMod (bor_persistent with "LFT Hb Htok") as "[>[] _]".
    setoid_rewrite heap_mapsto_vec_singleton.
    iFrame "Htok". iExists _. iFrame "#". rewrite bor_unfold_idx.
    iDestruct "Hb" as (i) "(#Hpb&Hpbown)".
    set (C := (∃ _ _, _ ∗ &at{_,_} _)%I).
    iMod (inv_alloc shrN _ (idx_bor_own 1 i ∨ C)%I
          with "[Hpbown]") as "#Hinv"; first by iLeft.
    iIntros "!> !# * % Htok".
    iMod (inv_open with "Hinv") as "[INV Hclose1]"; first solve_ndisj.
    iDestruct "INV" as "[>Hbtok|#Hshr]".
    - iAssert (&{κ} _)%I with "[Hbtok]" as "Hb".
      { rewrite bor_unfold_idx. iExists _. by iFrame. }
      iClear "H↦ Hinv Hpb".
      iMod (bor_acc_cons with "LFT Hb Htok") as "[HP Hclose2]"; first solve_ndisj.
      iDestruct "HP" as (γ ν) "[#Hpersist H]".
      iMod ("Hclose2" with "[] H") as "[HX $]"; first by auto 10.
      iModIntro. iNext. iAssert C with "[>HX]" as "#$".
      { iExists _, _. iFrame "Hpersist". iApply bor_share; solve_ndisj. }
      iApply ("Hclose1" with "[]"). by auto.
    - iMod ("Hclose1" with "[]") as "_"; first by auto.
      iApply step_fupd_intro; first solve_ndisj. by iFrame.
  Qed.
  Next Obligation.
    iIntros (ty κ κ' tid l) "#Hincl H". iDestruct "H" as (l') "[#Hl #Hshr]".
    iExists _. iSplit; first by iApply frac_bor_shorten.
    iAlways. iIntros (F q) "% Htok".
    iMod (lft_incl_acc with "Hincl Htok") as (q'') "[Htok Hclose]"; first solve_ndisj.
    iMod ("Hshr" with "[] Htok") as "Hshr2"; first done.
    iModIntro. iNext. iMod "Hshr2" as "[Htok HX]".
    iMod ("Hclose" with "Htok") as "$". iDestruct "HX" as (? ν) "[??]".
    iExists _, _. iModIntro. iFrame. by iApply at_bor_shorten.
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
      iDestruct "Hvl" as (γ ν) "(#Hpersist & Htk)".
      iExists _, _. iFrame "#∗". by iApply arc_persist_type_incl.
    - iIntros "* #Hshr". iDestruct "Hshr" as (l') "[Hfrac Hshr]". iExists l'.
      iIntros "{$Hfrac} !# * % Htok". iMod ("Hshr" with "[% //] Htok") as "{Hshr} H".
      iModIntro. iNext. iMod "H" as "[$ H]". iDestruct "H" as (γ ν) "[Hpersist Hna]".
      iExists _, _. iFrame. by iApply arc_persist_type_incl.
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
End arc.

  (* Code : drop *)
  Definition arc_drop `{!typeG Σ, !arcG Σ} ty : val :=
    funrec: <> ["arc"] :=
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

  Lemma arc_drop_type `{!typeG Σ, !arcG Σ} ty `{!TyWf ty} :
    typed_val (arc_drop ty) (fn(∅; arc ty) → option ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros (_ ϝ ret arg). inv_vec arg=>rcx. simpl_subst.


    iApply (type_new (option ty).(ty_size)); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_deref; [solve_typing..|]; iIntros (rc'); simpl_subst.
    iApply (type_sum_unit (option ty)); [solve_typing..|].
    iIntros (tid) "#LFT #HE Hna HL Hk [Hr [Hrcx [Hrc' _]]]".
    rewrite !tctx_hasty_val. destruct rc' as [[|rc'|]|]=>//=.
    iAssert (shared_arc_own rc' ty tid)%I with "[>Hrc']" as "Hrc'".
    { iDestruct "Hrc'" as "[?|$]"; last done. iApply arc_own_share; solve_ndisj. }
    iDestruct "Hrc'" as (γ ν q) "(#Hpersist & Htok & Hν)".
    wp_bind (drop_arc _). iApply (drop_arc_spec (λ q, (q).[ν])%I with "[] [$Htok $Hν]");
      [by iDestruct "Hpersist" as "[$?]"|].
    iNext. iIntros (b) "Hdrop". wp_bind (if: _ then _ else _)%E.
    iApply (wp_wand _ _ _ (λ _, ty_own (box (option ty)) tid [r])%I with "[Hdrop Hr]").
    { destruct b; wp_if=>//. destruct r as [[]|]; try done.
      (* FIXME: 'simpl' reveals a match here.  Didn't we forbid that for ty_own? *)
      rewrite {3}[option]lock. simpl. rewrite -{2 3}lock. (* FIXME: Tried using contextual pattern, did not work. *)
      iDestruct "Hr" as "[Hr ?]". iDestruct "Hr" as ([|d vl]) "[H↦ Hown]";
        first by iDestruct "Hown" as (???) "[>% ?]".
      rewrite heap_mapsto_vec_cons. iDestruct "H↦" as "[H↦0 H↦1]".
      iDestruct "Hpersist" as "(? & ? & H†)". wp_bind (_ <- _)%E.
      iDestruct "Hdrop" as "[Hν Hdrop]". iSpecialize ("H†" with "Hν").
      iApply wp_mask_mono; last iApply (wp_step_fupd with "H†"); try solve_ndisj.
      iDestruct "Hown" as (???) "(_ & Hlen & _)". wp_write. iIntros "(#Hν & Hown & H†)!>".
      wp_seq. wp_op. wp_op. iDestruct "Hown" as (?) "[H↦ Hown]".
      iDestruct (ty_size_eq with "Hown") as %?. rewrite Max.max_0_r.
      iDestruct "Hlen" as %[= ?]. wp_apply (wp_memcpy with "[$H↦1 $H↦]"); [congruence..|].
      iIntros "[? Hrc']". wp_seq. iMod ("Hdrop" with "[Hrc' H†]") as "Htok".
      { unfold P2. iFrame. iExists H2.

(* This should succeed, but it fails. *)
match goal with |- (environments.envs_entails _ (bi_sep _ _)) => idtac end.

Set Printing All.

(* This produces exactly the same goal but succeeds. *)
iAssert ((rc' +ₗ 2) ↦∗ H2 ∗ ⌜length H2 = ty_size ty⌝)%I with "[Hrc']" as "FOO".
simpl.
match goal with |- (environments.envs_entails _ (bi_sep _ _)) => idtac end.
