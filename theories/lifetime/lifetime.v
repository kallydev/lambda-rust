From lrust.lifetime Require Export lifetime_sig.
From lrust.lifetime.model Require definitions primitive accessors faking borrow
     borrow_sep reborrow creation.
From iris.proofmode Require Import tactics.
Set Default Proof Using "Type".

Module Export lifetime : lifetime_sig.
  Definition lft := (*gset*)gmultiset positive.
  Include definitions.
  Include primitive.
  Include borrow.
  Include faking.
  Include borrow_sep.
  Include reborrow.
  Include accessors.
  Include creation.
End lifetime.

Notation lft_intersect_list l := (foldr lft_intersect static (*(remove_dups l)*)l).

Instance lft_inhabited : Inhabited lft := populate static.

Canonical lftC := leibnizC lft.

Section derived.
Context `{invG Σ, lftG Σ}.
Implicit Types κ : lft.

Lemma bor_acc_atomic_cons E κ P :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ} P ={E,E∖↑lftN}=∗
    (▷ P ∗ ∀ Q, ▷ (▷ Q ={∅}=∗ ▷ P) -∗ ▷ Q ={E∖↑lftN,E}=∗ &{κ} Q) ∨
    ([†κ] ∗ |={E∖↑lftN,E}=> True).
Proof.
  iIntros (?) "#LFT HP".
  iMod (bor_acc_atomic_strong with "LFT HP") as "[H|[??]]"; first done.
  - iLeft. iDestruct "H" as (κ') "(#Hκκ' & $ & Hclose)". iIntros "!>* HPQ HQ".
    iMod ("Hclose" with "[HPQ] HQ") as "Hb".
    + iNext. iIntros "? _". by iApply "HPQ".
    + iApply (bor_shorten with "Hκκ' Hb").
  - iRight. by iFrame.
Qed.

Lemma bor_acc_atomic E κ P :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}P ={E,E∖↑lftN}=∗
       (▷ P ∗ (▷ P ={E∖↑lftN,E}=∗ &{κ}P)) ∨ ([†κ] ∗ |={E∖↑lftN,E}=> True).
Proof.
  iIntros (?) "#LFT HP".
  iMod (bor_acc_atomic_cons with "LFT HP") as "[[HP Hclose]|[? ?]]"; first done.
  - iLeft. iIntros "!> {$HP} HP". iMod ("Hclose" with "[] HP"); auto.
  - iRight. by iFrame.
Qed.

Lemma bor_acc_cons E q κ P :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ} P -∗ q.[κ] ={E}=∗ ▷ P ∗
    ∀ Q, ▷ (▷ Q ={∅}=∗ ▷ P) -∗ ▷ Q ={E}=∗ &{κ} Q ∗ q.[κ].
Proof.
  iIntros (?) "#LFT HP Htok".
  iMod (bor_acc_strong with "LFT HP Htok") as (κ') "(#Hκκ' & $ & Hclose)"; first done.
  iIntros "!>* HPQ HQ". iMod ("Hclose" with "[HPQ] HQ") as "[Hb $]".
  - iNext. iIntros "? _". by iApply "HPQ".
  - iApply (bor_shorten with "Hκκ' Hb").
Qed.

Lemma bor_acc E q κ P :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}P -∗ q.[κ] ={E}=∗ ▷ P ∗ (▷ P ={E}=∗ &{κ}P ∗ q.[κ]).
Proof.
  iIntros (?) "#LFT HP Htok".
  iMod (bor_acc_cons with "LFT HP Htok") as "($ & Hclose)"; first done.
  iIntros "!>HP". iMod ("Hclose" with "[] HP") as "[$ $]"; auto.
Qed.

Lemma bor_exists {A} (Φ : A → iProp Σ) `{!Inhabited A} E κ :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}(∃ x, Φ x) ={E}=∗ ∃ x, &{κ}(Φ x).
Proof.
  iIntros (?) "#LFT Hb".
  iMod (bor_acc_atomic_cons with "LFT Hb") as "[H|[H† >_]]"; first done.
  - iDestruct "H" as "[HΦ Hclose]". iDestruct "HΦ" as (x) "HΦ".
    iExists x. iApply ("Hclose" with "[] HΦ"). iIntros "!> ?"; eauto.
  - iExists inhabitant. by iApply (bor_fake with "LFT").
Qed.

Lemma bor_or E κ P Q :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}(P ∨ Q) ={E}=∗ (&{κ}P ∨ &{κ}Q).
Proof.
  iIntros (?) "#LFT H". rewrite bi.or_alt.
  (* The (A:=...) is needed due to Coq bug #5458 *)
  iMod (bor_exists (A:=bool) with "LFT H") as ([]) "H"; auto.
Qed.

Lemma bor_iff_proper κ P P': ▷ □ (P ↔ P') -∗ □ (&{κ}P ↔ &{κ}P').
Proof.
  iIntros "#HP !#". iSplit; iIntros "?"; iApply bor_iff; try done.
  iNext. iAlways. iSplit; iIntros "?"; iApply "HP"; done.
Qed.

Lemma bor_later E κ P :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}(▷ P) ={E,E∖↑lftN}▷=∗ &{κ}P.
Proof.
  iIntros (?) "#LFT Hb".
  iMod (bor_acc_atomic_cons with "LFT Hb") as "[H|[H† Hclose]]"; first done.
  - iDestruct "H" as "[HP  Hclose]". iModIntro. iNext.
    iApply ("Hclose" with "[] HP"). by iIntros "!> $".
  - iIntros "!> !>". iMod "Hclose" as "_". by iApply (bor_fake with "LFT").
Qed.

Lemma bor_later_tok E q κ P :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}(▷ P) -∗ q.[κ] ={E}▷=∗ &{κ}P ∗ q.[κ].
Proof.
  iIntros (?) "#LFT Hb Htok".
  iMod (bor_acc_cons with "LFT Hb Htok") as "[HP Hclose]"; first done.
  iModIntro. iNext. iApply ("Hclose" with "[] HP"). by iIntros "!> $".
Qed.

Lemma bor_persistent_notok P `{!Persistent P} E κ :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}P ={E}=∗ ▷ P ∨ [†κ].
Proof.
  iIntros (?) "#LFT Hb".
  iMod (bor_acc_atomic with "LFT Hb") as "[[#HP Hob]|[#H† Hclose]]"; first done.
  - iMod ("Hob" with "HP") as "_". auto.
  - iMod "Hclose" as "_". auto.
Qed.

Lemma bor_persistent P `{!Persistent P} E κ q :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}P -∗ q.[κ] ={E}=∗ ▷ P ∗ q.[κ].
Proof.
  iIntros (?) "#LFT Hb Htok".
  iMod (bor_acc with "LFT Hb Htok") as "[#HP Hob]"; first done.
  by iMod ("Hob" with "HP") as "[_ $]".
Qed.

Lemma later_bor_static E P :
  ↑lftN ⊆ E →
  lft_ctx -∗ ▷ P ={E}=∗ &{static} P.
Proof.
  iIntros (?) "#LFT HP". iMod (bor_create with "LFT HP") as "[$ _]"; done.
Qed.

Lemma bor_static_later E P :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{static} P ={E}=∗ ▷ P.
Proof.
  iIntros (?) "LFT HP". iMod (bor_acc _ 1%Qp with "LFT HP []") as "[$ _]"; try done.
  iApply lft_tok_static.
Qed.

Lemma rebor E κ κ' P :
  ↑lftN ⊆ E →
  lft_ctx -∗ κ' ⊑ κ -∗ &{κ}P ={E}=∗ &{κ'}P ∗ ([†κ'] ={E}=∗ &{κ}P).
Proof.
  iIntros (?) "#LFT #Hκ'κ Hbor". rewrite [(&{κ}P)%I]bor_unfold_idx.
  iDestruct "Hbor" as (i) "[#Hbor Hidx]".
  iMod (bor_create _ κ' with "LFT Hidx") as "[Hidx Hinh]"; first done.
  iMod (idx_bor_unnest with "LFT Hbor Hidx") as "Hbor'"; first done.
  iDestruct (bor_shorten with "[] Hbor'") as "$".
  { iApply lft_incl_glb. done. iApply lft_incl_refl. }
  iIntros "!> H†". iMod ("Hinh" with "H†") as ">Hidx". auto with iFrame.
Qed.

Lemma bor_unnest E κ κ' P :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ'} (&{κ} P) ={E}▷=∗ &{κ ⊓ κ'} P.
Proof.
  iIntros (?) "#LFT Hbor".
  rewrite ->(bor_unfold_idx _ P).
  iMod (bor_exists with "LFT Hbor") as (i) "Hbor"; [done|].
  iMod (bor_sep with "LFT Hbor") as "[Hidx Hbor]"; [done|].
  iMod (bor_persistent_notok with "LFT Hidx") as "#[Hidx|H†]"; [done| |].
  - iIntros "!>". iNext. by iApply (idx_bor_unnest with "LFT Hidx Hbor").
  - iApply (bor_fake with "LFT"); [done|]. rewrite -lft_dead_or. auto.
Qed.

Lemma lft_incl_static κ : (κ ⊑ static)%I.
Proof.
  iApply lft_incl_intro. iIntros "!#". iSplitR.
  - iIntros (q) "?". iExists 1%Qp. iSplitR. by iApply lft_tok_static. auto.
  - iIntros "Hst". by iDestruct (lft_dead_static with "Hst") as "[]".
Qed.

Lemma lft_intersect_list_elem_of_incl κs κ :
  κ ∈ κs → (lft_intersect_list κs ⊑ κ)%I.
Proof.
  induction 1 as [|???? IH].
  - iApply lft_intersect_incl_l.
  - iApply lft_incl_trans; last iApply IH. (* FIXME: Why does "done" not do this? Looks like "assumption" to me. *)
    iApply lft_intersect_incl_r.
Qed.

(* Problem *)
Lemma lft_eternalize E q κ :
  q.[κ] ={E}=∗ static ⊑ κ.
Proof.
  iIntros "Hκ". iMod (inv_alloc lftN _ (∃ q, q.[κ])%I with "[Hκ]") as "#Hnv".
  { iExists _. done. }
  iApply lft_incl_intro. iIntros "!> !#". iSplitL.
  - iIntros (q') "$". iInv lftN as ">Hκ" "Hclose". iDestruct "Hκ" as (q'') "[Hκ1 Hκ2]".
    iMod ("Hclose" with "[Hκ2]") as "_". { iExists _. done. }
    iModIntro. iExists _. iFrame. iIntros "_". done.
  - iIntros "H†". iInv lftN as ">Hκ" "_". iDestruct "Hκ" as (q'') "Hκ".
    iDestruct (lft_tok_dead with "Hκ H†") as "[]".
Qed.

Definition lft_incl_syntactic κ κ' := ∃ κ'', κ'' ⊓ κ' = κ.
(* Definition lft_incl_syntactic :=  *)

Infix "⊑₀" := lft_incl_syntactic (at level 40) : bi_scope.

Global Instance lft_incl_syntactic_semantic : subrelation (λ κ κ', κ ⊑₀ κ')%I (λ κ κ', κ ⊑ κ')%I.
Proof.
  intros x y [z Hxy].
  rewrite -Hxy.
  by apply lft_intersect_incl_r.
Qed.

Lemma lft_intersect_incl_syntactic_l κ κ' : (κ ⊓ κ' ⊑₀ κ)%I.
Proof.
  (*rewrite /lft_incl_syntactic.
  rewrite -assoc (comm _ κ' κ) assoc.
  f_equal.
  by rewrite idemp.*)
  by exists κ'; rewrite (comm _ κ κ').
  (*eauto.
  rewrite /=.
  eauto.
  rewrite (comm _ κ κ').
  f_equal.
  by rewrite /lft_incl_syntactic (comm _ κ κ') -assoc idemp. *)
Qed.

Lemma lft_intersect_incl_syntactic_r κ κ' : (κ ⊓ κ' ⊑₀ κ')%I.
Proof.
  by exists κ.
  (* rewrite /lft_incl_syntactic -assoc.
  by rewrite idemp. *)
Qed.
  
Lemma lft_incl_syntactic_refl κ : (*(forall κ, Inj eq eq (lft_intersect κ)) → *)(κ ⊑₀ κ)%I.
Proof.
  (*intros Hinj.
  pose proof (lft_intersect_incl_syntactic_l κ κ).
  pose proof (lft_intersect_incl_syntactic_r κ (κ ⊓ κ)).
  pose proof (lft_intersect_incl_syntactic_l κ (κ ⊓ κ)).
  rewrite /lft_incl_syntactic.
  rewrite /lft_incl_syntactic in H0, H1, H2.
  setoid_rewrite comm in H0.
  pose proof (Hinj _ _ _ H0). *)
  exists static; by rewrite left_id.
  (* by rewrite /lft_incl_syntactic idemp. *)
Qed.

Lemma lft_incl_syntactic_trans κ κ' κ'' : (κ ⊑₀ κ')%I → (κ' ⊑₀ κ'')%I → (κ ⊑₀ κ'')%I.
Proof.
  intros [κ'0 H0] [κ''0 H1].
  rewrite -H0 -H1.
  rewrite assoc.
  by apply lft_intersect_incl_syntactic_r.
  (* rewrite /lft_incl_syntactic.
  intros H0 H1.
  setoid_rewrite <- H0.
  by rewrite -assoc; congruence. *)
Qed.

(* Lemma lft_incl_syntactic_glb κ κ' κ'' : (κ ⊑₀ κ')%I → (κ ⊑₀ κ'')%I → (κ ⊑₀ (κ' ⊓ κ''))%I.
Proof.
  rewrite /lft_incl_syntactic.
  intros H1 H2.
  by rewrite -{2}H2 -{2}H1 -assoc.
Qed. *)

Lemma lft_syntactic_intersect_mono κ1 κ1' κ2 κ2' :
  (κ1 ⊑₀ κ1')%I → (κ2 ⊑₀ κ2')%I → ((κ1 ⊓ κ2) ⊑₀ (κ1' ⊓ κ2'))%I.
Proof.
  intros [κ1'' H0] [κ2'' H1].
  exists (κ1'' ⊓ κ2'').
  rewrite -!assoc.
  rewrite (comm _ κ2'' _).
  rewrite -assoc assoc.
  rewrite (comm _ κ2' _).
  by f_equal.
  (* rewrite /lft_incl_syntactic.
  intros H0 H1.
  rewrite -{2}H0 -{2}H1 -!assoc.
  f_equal.
  rewrite !assoc.
  f_equal.
  by rewrite (comm _ κ2 κ1'). *)
Qed.

(* Lemma lft_incl_syntactic_acc κ κ' q :
  (κ ⊑₀ κ')%I → q.[κ] -∗ ∃ q', q'.[κ'] ∗ (q'.[κ'] -∗ q.[κ]).
Proof.
  iIntros (?) "Hq".
  (* pose proof (lft_intersect_acc). *)
  (*rewrite -H0.
  rewrite -{1}(lft_tok_sep q κ κ').
  iDestruct "Hq" as "[Hq' Hq'']".
  iExists q.
  iFrame.
  rewrite H0.
  iIntros.
  iFrame "Hq".
  iFrame.
  iPoseProof (lft_intersect_acc κ κ' q q with "Hq") as "Hq'".
  rewrite H0.
  iExists q.*)
  
  (*setoid_rewrite (lft_tok_sep  q κ κ').*)

  iPoseProof (lft_tok_sep (q)%Qp κ' κ with "[Hq]") as "[Hq' Hq'']".
  { by rewrite -{1}H0 comm. }
  iExists q.
  iFrame "Hq'".
  by iIntros.
Qed. *)

(* Lemma lft_incl_syntactic_dead κ κ' : (κ ⊑₀ κ')%I → [†κ'] -∗ [†κ].
  iIntros (?) "Hq".
  rewrite -H0 -(lft_dead_or κ κ').
  by iFrame.
Qed. *)

(* Lemma lft_syntactic_eternalize E q κ :
  q.[κ] ={E}=∗ ⌜static ⊑₀ κ⌝.
Proof.
  iIntros "Hκ".
  iDestruct (lft_tok_dead with "Hκ") as "Hfoo".
  iPoseProof (lft_dead_or static κ) as "Hp".
  iPoseProof (lft_dead_static) as "Hs".
  rewrite /lft_incl_syntactic.
  iDestruct "Hp" as "[X Y]".
  rewrite lft_intersect_left_id.
  iAssert ([†static] ∨ [†κ] -∗ False)%I with "[Hfoo]" as "Hy".
  { iIntros "Hstatic".
    iDestruct "Hstatic" as "[X'|Y']".
    by iApply "Hs".
    by iApply "Hfoo".
    iApply "Y".
     
    iApply 
    { 
  iApply "Hs".
  iExFalso.
  iApply "Hfoo".
  
  iApply 
  iApply "Y".
  iDestruct "X" as "[A _]".
  
  rewrite /lft_incl
  
  first done.

  iDestruct "Hκ" as (q'') "Hκ".
  iIntros "Hκ". iMod (inv_alloc lftN _ (∃ q, q.[κ])%I with "[Hκ]") as "#Hnv".
  { iExists _. done. }
  (*iApply lft_incl_intro. *)
  rewrite /lft_incl_syntactic.
  (* iIntros (q') "$".  *)
  iInv lftN as ">Hκ" "_". done. iDestruct "Hκ" as (q'') "Hκ".
    iDestruct (lft_tok_dead with "Hκ H†") as "[]".
  iInv 
  iIntros "!>".
  
  iSplitL.
  iIntros "!> !#". iSplitL.
  - iIntros (q') "$". iInv lftN as ">Hκ" "Hclose". iDestruct "Hκ" as (q'') "[Hκ1 Hκ2]".
    iMod ("Hclose" with "[Hκ2]") as "_". { iExists _. done. }
    iModIntro. iExists _. iFrame. iIntros "_". done.
  - iIntros "H†". iInv lftN as ">Hκ" "_". iDestruct "Hκ" as (q'') "Hκ".
    iDestruct (lft_tok_dead with "Hκ H†") as "[]".
Qed. *)


(*Lemma lft_incl_syntactic_intro κ κ' :
  □ ((∀ q, q.[κ] ={↑lftN}=∗ ∃ q', q'.[κ'] ∗ (q'.[κ'] ={↑lftN}=∗ q.[κ])) ∗
      ([†κ'] ={↑lftN}=∗ [†κ])) -∗ ⌜κ ⊑₀ κ'⌝.
Proof.
  iIntros "[#H1 H2]".
  iSpecialize ("H" with "[]").
  reflexivity.
Qed. *)

(* Lemma rebor_syntactic E κ κ' P :
  ↑lftN ⊆ E →
  lft_ctx -∗ ⌜κ' ⊑₀ κ⌝ -∗ &{κ}P ={E}=∗ &{κ'}P ∗ ([†κ'] ={E}=∗ &{κ}P).
Proof.
  iIntros (?) "#LFT % Hbor". rewrite [(&{κ}P)%I]bor_unfold_idx.
  iDestruct "Hbor" as (i) "[#Hbor Hidx]".
  iMod (bor_create _ κ' with "LFT Hidx") as "[Hidx Hinh]"; first done.
  iMod (idx_bor_unnest with "LFT Hbor Hidx") as "Hbor'"; first done.
  iDestruct (bor_shorten with "[] Hbor'") as "$".
  { iApply lft_incl_glb. by iApply lft_incl_syntactic_semantic. iApply lft_incl_refl. }
  iIntros "!> H†". iMod ("Hinh" with "H†") as ">Hidx". auto with iFrame.
Qed. *)

Lemma lft_incl_syntactic_static κ : (κ ⊑₀ static)%I.
Proof.
  exists κ; by apply lft_intersect_right_id.
  (* apply right_id.

  iApply lft_incl_intro. iIntros "!#". iSplitR.
  - iIntros (q) "?". iExists 1%Qp. iSplitR. by iApply lft_tok_static. auto.
  - iIntros "Hst". by iDestruct (lft_dead_static with "Hst") as "[]".
  apply lft_incl_
  apply lft_intersect_right_id. *)
Qed.

Lemma lft_intersect_list_elem_of_incl_syntactic κs κ :
  κ ∈ κs → (lft_intersect_list κs ⊑₀ κ)%I.
Proof.
  induction 1 as [|???? IH].
  - apply lft_intersect_incl_syntactic_l.
  - eapply lft_incl_syntactic_trans; last apply IH. (* FIXME: Why does "done" not do this? Looks like "assumption" to me. *)
    apply lft_intersect_incl_syntactic_r.
Qed.

Global Instance lft_incl_syntactic_anti_symm : AntiSymm eq (λ x y, x ⊑₀ y)%I.
Proof.
  intros x y [y' H1] [x' H2].
  assert (x' ⊓ y' = static) as Hx'y'.
  { eapply (inj (Inj := lft_intersect_inj_1 x) _ _ _).
    rewrite assoc right_id.
    eapply (inj (Inj := lft_intersect_inj_2 y) _ _ _).
    rewrite -assoc (comm _ x x') (comm _ x y).
    congruence. }
  assert (x' = static) as Hx'; first by eapply lft_intersect_static_L.
  by rewrite Hx' left_id in H2.
Qed.
(*(*  (*assert ((x' ⊓ x) ⊓ (y' ⊓ y) = y ⊓ x) by congruence.
rewrite assoc in H0. *)
  assert (x' ⊓ y' = static). 
  { eapply (inj (Inj := lft_intersect_inj_1 x) _ _ _).
    rewrite assoc right_id.
    eapply (inj (Inj := lft_intersect_inj_2 y) _ _ _).
    rewrite -assoc (comm _ x x') (comm _ x y).
    congruence. }
  rewrite -left_id in H0.
  assert (static ⊑₀ x')%I.
  { exists y'. by rewrite (comm _ y'). }
  assert (static ⊑₀ y')%I.
  { by exists x'. }
  assert (y ⊑₀ x')%I.
  { exists x. by rewrite (comm _ x). }
  assert (x ⊑₀ y')%I.
  { exists y. by rewrite (comm _ y). }
  assert (x ⊓ (x' ⊓ y') = x).
  { rewrite -{2}(right_id _ _ x).
    by f_equal. }
  rewrite -H1 -H2.
  assert 
  rewrite -H1 -{1}H2.
  
  
  assert (x' ⊑₀ y')%I.
  { apply (lft_incl_syntactic_trans _ static); last done.
    apply lft_incl_syntactic_static. }
    apply 
    eapply 
  assert (x ⊑₀ x')%I.
  eauto.
  assert (x' ⊓ y' = static ⊓ static).
  { by rewrite left_id. }
  rewrite -H0 in H3.
  rewrite -H1 -H2 in H3.
  assert (y' = static).
  { eapply (inj (Inj := lft_intersect_inj_2 y) _ _ _).
    eapply (inj (Inj := lft_intersect_inj_2 x) _ _ _).
    rewrite -{1}H2.
    f_equal.

    =
    
    rewrite -H1.
    
    rewrite H2.

    rewrite -H0.
    rewrite (right_id ).
    eapply (inj (Inj := lft_intersect_inj_2 x) _ _ _).
    rewrite left_id -{2}H0.
    f_equal.
    congruence.
    rewrite -H0 -{1}(right_id _ _ x').
    f_equal.
    by congruence.

    rewrite (comm 
    rewrite (inj (Inj := lft_intersect_inj_1 x') _ _ _).
    pose proof (inj _ _ _ H0). *)

    apply inj.
  rewrite -H1.
  rewrite -H1 -H2.
  rewrite assoc.
  rewrite 
  f_equal.
  
       
       rewrite H1.
         by rewrite -H1 lft_intersect_comm H2. Qed.

)*

(* Definition lft_incl_static_/Pr

Definition lft_intersect_incl_syntactic_l : ∀ κ κ', (κ ⊓ κ' ⊑₀ κ)%I.
Proof.
  intros.
  rewrite /lft_incl_syntactic.
  
  eapply lft_intersect_inj_2.
  apply lft_incl_syntactic_anti_symm.
  rewrite /lft_incl_syntactic.
  
  reflexivity.
  eauto.
  apply leibniz_equiv.
  set_solver.
  apply lft_intersect_assoc.
  set_solver. anti_symm.
  rewrite -lft_intersect_incl_l.
  apply lft_
  apply _.
  eauto.
  Parameter lft_intersect_incl_r : ∀ κ κ', (κ ⊓ κ' ⊑ κ')%I.
  Parameter lft_incl_refl : ∀ κ, (κ ⊑ κ)%I.
  Parameter lft_incl_trans : ∀ κ κ' κ'', κ ⊑ κ' -∗ κ' ⊑ κ'' -∗ κ ⊑ κ''.
  Parameter lft_incl_glb : ∀ κ κ' κ'', κ ⊑ κ' -∗ κ ⊑ κ'' -∗ κ ⊑ κ' ⊓ κ''.
  Parameter lft_intersect_mono : ∀ κ1 κ1' κ2 κ2',
    κ1 ⊑ κ1' -∗ κ2 ⊑ κ2' -∗ κ1 ⊓ κ2 ⊑ κ1' ⊓ κ2'.
  Parameter lft_incl_acc : ∀ E κ κ' q,
    ↑lftN ⊆ E → κ ⊑ κ' -∗ q.[κ] ={E}=∗ ∃ q', q'.[κ'] ∗ (q'.[κ'] ={E}=∗ q.[κ]).
  Parameter lft_incl_dead : ∀ E κ κ', ↑lftN ⊆ E → κ ⊑ κ' -∗ [†κ'] ={E}=∗ [†κ].
  (* Parameter lft_incl_antisymm : AntiSymm eq (λ κ κ', lft_intersect κ κ' = κ). *)
  Parameter lft_incl_intro : ∀ κ κ',
    □ ((∀ q, q.[κ] ={↑lftN}=∗ ∃ q', q'.[κ'] ∗ (q'.[κ'] ={↑lftN}=∗ q.[κ])) ∗
        ([†κ'] ={↑lftN}=∗ [†κ])) -∗ κ ⊑ κ'.
*) *)

End derived.
