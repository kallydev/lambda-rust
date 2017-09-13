From lrust.lifetime Require Export lifetime_sig.
From lrust.lifetime.model Require definitions primitive accessors faking borrow
     borrow_sep reborrow creation in_at_borrow.
From iris.proofmode Require Import tactics.
Set Default Proof Using "Type".

Module Export lifetime : lifetime_sig.
  Definition lft := gmultiset positive.
  Include definitions.
  Include primitive.
  Include borrow.
  Include faking.
  Include borrow_sep.
  Include reborrow.
  Include accessors.
  Include creation.
  Include in_at_borrow.
End lifetime.

Notation lft_intersect_list l := (foldr lft_intersect static l).

Instance lft_inhabited : Inhabited lft := populate static.

Canonical lftC := leibnizC lft.

Section derived.
Context `{invG Σ, lftG View Σ}.
Implicit Types κ : lft.

Lemma bor_acc_atomic_cons E κ P V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}P V ={E,E∖↑lftN}=∗
    (∃ P', ▷ (P' ∧ P V) ∗
             ∀ (Q : vProp _ _) V', ⌜V ⊑ V'⌝ -∗
               ▷ (∀ V'', ⌜V' ⊑ V''⌝ -∗ ▷ Q V'' ={∅}=∗ ▷ P V'') -∗
               ▷ (P' ∧ Q V') ={E∖↑lftN,E}=∗ &{κ}Q V') ∨
    (∃ κ', (κ ⊑ κ') V ∗ obj [†κ'] ∗ |={E∖↑lftN,E}=> True).
Proof.
  iIntros (?) "#LFT HP".
  iMod (bor_acc_atomic_strong with "LFT HP") as "[H|H]"; [done| |auto].
  iLeft. iDestruct "H" as (P' κ') "(#Hκκ' & H & Hclose)". iExists P'.
  iIntros "{$H} !>* % HPQ HQ".
  iMod ("Hclose" $! Q with "[//] [HPQ] HQ") as "Hb".
  - iNext. iIntros (?) "% ? _". by iApply "HPQ".
  - iApply (bor_shorten with "[Hκκ'] Hb"). by assert (V ⊑  V') as ->.
Qed.

Lemma bor_acc_atomic E κ P V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}P V ={E,E∖↑lftN}=∗
       (∃ P', ▷ (P' ∧ P V) ∗ (▷ P' ={E∖↑lftN,E}=∗ &{κ}P V )) ∨
       (∃ κ', (κ ⊑ κ') V ∗ obj [†κ'] ∗ |={E∖↑lftN,E}=> True).
Proof.
  iIntros (?) "#LFT HP".
  iMod (bor_acc_atomic_cons with "LFT HP") as "[H|H]"; [done| |auto].
  iDestruct "H" as (P') "[HP Hclose]". iLeft. iExists (P' ∧ P V)%I. iSplitL "HP".
  - iModIntro. iSplit; [done|]. iDestruct "HP" as "[_ $]".
  - iIntros "!> HP". iMod ("Hclose" with "[] [] HP"); auto.
Qed.

Lemma bor_acc_cons E q κ P V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}P V -∗ q.[κ] V ={E}=∗ ▷ P V ∗
    ∀ (Q : vProp _ _) V',
      ⌜V ⊑ V'⌝ -∗ ▷ (∀ V'', ⌜V' ⊑ V''⌝ -∗ ▷ Q V'' ={∅}=∗ ▷ P V'') -∗
       ▷ Q V' ={E}=∗ &{κ}Q V' ∗ q.[κ] V'.
Proof.
  iIntros (?) "#LFT HP Htok".
  iMod (bor_acc_strong with "LFT HP Htok") as (κ') "(#Hκκ' & $ & Hclose)"; first done.
  iIntros "!>* % HPQ HQ". iMod ("Hclose" with "[//] [HPQ] HQ") as "[Hb $]".
  - iNext. iIntros "* % ? _". by iApply "HPQ".
  - iApply (bor_shorten with "[Hκκ'] Hb"). by assert (V ⊑  V') as ->.
Qed.

Lemma bor_acc E q κ P V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}P V -∗ q.[κ] V ={E}=∗ ▷ P V
       ∗ (∀ V', ⌜V ⊑ V'⌝ -∗ ▷ P V' ={E}=∗ &{κ}P V' ∗ q.[κ] V').
Proof.
  iIntros (?) "#LFT HP Htok".
  iMod (bor_acc_cons with "LFT HP Htok") as "($ & Hclose)"; [done|].
  iIntros "!> * % HP". iMod ("Hclose" with "[//] [] HP") as "[$ $]"; auto.
Qed.

Lemma idx_bor_acc_sync E q κ i P V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ,i}P V -∗ idx_bor_own i V -∗ q.[κ] V ={E}=∗
      ▷ P V ∗ (∀ V', ⌜V ⊑ V'⌝ -∗ ▷ P V' ={E}=∗ idx_bor_own i V' ∗ q.[κ] V').
Proof.
  iIntros (?) "#LFT #Hb Hown Htok".
  iMod (idx_bor_acc with "LFT Hb Hown Htok") as (V') "(HV' & HP & Hclose)". done.
 iDestruct "HV'" as %HV'. rewrite semilattice_join_idem in HV'.
 iSplitL "HP"; [by rewrite HV'|]. iModIntro.
 iIntros (V'') "% HP". iMod ("Hclose" $! V'' with "[//] [HP]") as "[Hown $]";
                         rewrite semilattice_le_join_l ?HV' //.
Qed.

Lemma bor_exists {A} (Φ : A → vProp _ _) `{!Inhabited A} E κ V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}(vProp_exist Φ) V ={E}=∗ ∃ x, &{κ}(Φ x) V.
Proof.
  iIntros (?) "#LFT Hb".
  iMod (bor_acc_atomic_cons with "LFT Hb") as "[H|H]"; [done| |].
  - iDestruct "H" as (P') "[HΦ Hclose]". rewrite uPred.and_exist_l.
    iDestruct "HΦ" as (x) "HΦ". iExists x.
    iApply ("Hclose" with "[//] [] HΦ"). iIntros "!> * % ?". simpl. eauto.
  - iExists inhabitant. iDestruct "H" as (κ') "(#? & #? & >_)".
    by iApply bor_shorten; [|iApply bor_fake].
Qed.

Lemma bor_or E κ P Q V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}(vProp_or P Q) V ={E}=∗ &{κ}P V ∨ &{κ}Q V.
Proof.
  iIntros (?) "#LFT H".
  assert (vProp_or P Q ≡ vProp_exist (λ b, if b is true then P else Q)) as ->.
  { intros ?. rewrite /= uPred.or_alt. by f_equiv=>-[]. }
  (* The (A:=...) is needed due to Coq bug #5458 *)
  iMod (bor_exists (A:=bool) with "LFT H") as ([]) "H"; auto.
Qed.

Lemma bor_iff_proper κ (P P' : vProp _ _) V :
  ▷ □ (∀ V', ⌜V ⊑ V'⌝ -∗ P V' ↔ P' V') -∗ □ (&{κ}P V ↔ &{κ}P' V).
Proof.
  iIntros "#HP !#". iSplit; iIntros "?"; iApply bor_iff; try done.
  iNext. iIntros "!# * %". iSplit; iIntros "?"; iApply "HP"; done.
Qed.

Lemma bor_later E κ P V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}(vProp_later P) V ={E,E∖↑lftN}▷=∗ &{κ}P V.
Proof.
  iIntros (?) "#LFT Hb".
  iMod (bor_acc_atomic_cons with "LFT Hb") as "[H|H]"; first done.
  - iDestruct "H" as (P') "[HP  Hclose]". iModIntro. iNext.
    iApply ("Hclose" with "[//] [] [HP]"); [by iIntros "!> * % $"|].
    iSplit. iDestruct "HP" as "[$ _]". iDestruct "HP" as "[_ $]".
  - iIntros "!> !>". iDestruct "H" as (κ') "(#? & #? & >_)".
    by iApply bor_shorten; [|iApply bor_fake].
Qed.

Lemma bor_later_tok E q κ P V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}(vProp_later P) V -∗ q.[κ] V
  ={E}▷=∗ &{κ}P V ∗ q.[κ] V.
Proof.
  iIntros (?) "#LFT Hb Htok".
  iMod (bor_acc_cons with "LFT Hb Htok") as "[HP Hclose]"; first done.
  iModIntro. iNext. iApply ("Hclose" with "[//] [] HP"). by iIntros "!> * % $".
Qed.

Lemma bor_persistent_notok (P : vProp _ _) `{!∀ V, PersistentP (P V)} E κ V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}P V ={E}=∗ ▷ P V ∨ ∃ κ', (κ ⊑ κ') V ∗ obj [†κ'].
Proof.
  iIntros (?) "#LFT Hb".
  iMod (bor_acc_atomic with "LFT Hb") as "[H|H]"; [done| |].
  - iLeft. iDestruct "H" as (P') "[HP Hob]". iDestruct "HP" as "[HP $]".
    iMod ("Hob" with "HP") as "_". auto.
  - iDestruct "H" as (?) "(? & ? & >_)". auto.
Qed.

Lemma bor_persistent (P : vProp _ _) `{!∀ V, PersistentP (P V)} E κ q V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ}P V -∗ q.[κ] V ={E}=∗ ▷ P V ∗ q.[κ] V.
Proof.
  iIntros (?) "#LFT Hb Htok".
  iMod (bor_acc with "LFT Hb Htok") as "[#HP Hob]"; first done.
  by iMod ("Hob" with "[//] HP") as "[_ $]".
Qed.

Lemma later_bor_static E (P : vProp _ _) V :
  ↑lftN ⊆ E →
  lft_ctx -∗ ▷ P V ={E}=∗ &{static}P V.
Proof.
  iIntros (?) "#LFT HP". iMod (bor_create with "LFT HP") as "[$ _]"; done.
Qed.

Lemma bor_static_later E P V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{static}P V ={E}=∗ ▷ P V.
Proof.
  iIntros (?) "LFT HP". iMod (bor_acc _ 1%Qp with "LFT HP []") as "[$ _]"; try done.
  iApply lft_tok_static.
Qed.

Lemma rebor E κ κ' P V :
  ↑lftN ⊆ E →
  lft_ctx -∗ (κ' ⊑ κ) V -∗ &{κ}P V
  ={E}=∗ &{κ'}P V ∗ (∀ V', ⌜V ⊑ V'⌝ -∗ [†κ'] V' ={E}=∗ &{κ}P V').
Proof.
  iIntros (?) "#LFT #Hκ'κ Hbor". setoid_rewrite ->(bor_unfold_idx κ).
  iDestruct "Hbor" as (i) "[#Hbor Hidx]".
  iMod (bor_create _ κ' with "LFT Hidx") as "[Hidx Hinh]"; first done.
  iMod (idx_bor_unnest with "LFT Hbor Hidx") as "Hbor'"; first done.
  iDestruct (bor_shorten with "[] Hbor'") as "$".
  { iApply lft_incl_glb. done. iApply lft_incl_refl. }
  iIntros "!> * % H†". iMod ("Hinh" with "[//] H†") as ">Hidx".
  iExists _. iFrame. by assert (V ⊑ V') as ->.
Qed.

Lemma bor_unnest E κ κ' P V :
  ↑lftN ⊆ E →
  lft_ctx -∗ &{κ'}(&{κ}P) V ={E}▷=∗ &{κ ⊓ κ'}P V.
Proof.
  iIntros (?) "#LFT Hbor".
  rewrite ->(bor_unfold_idx _ P).
  iMod (bor_exists with "LFT Hbor") as (i) "Hbor"; [done|].
  iMod (bor_sep with "LFT Hbor") as "[Hidx Hbor]"; [done|].
  iMod (bor_persistent_notok with "LFT Hidx") as "#[Hidx|H†]"; [done| |].
  - iIntros "!>". iNext. by iApply (idx_bor_unnest with "LFT Hidx Hbor").
  - iDestruct "H†" as (κ'') "[#? #?]".
    iApply bor_shorten; [|by iApply (bor_fake with "LFT")].
    iApply lft_incl_trans; [|done]. iApply lft_intersect_incl_r.
Qed.

Lemma lft_incl_static κ V : (κ ⊑ static)%I V.
Proof.
  iApply lft_incl_intro. iIntros "!#".
  iIntros (q V' ?) "?". iExists 1%Qp. iSplitR. by iApply lft_tok_static. iModIntro.
    by iIntros (? ->) "_ !>".
Qed.

Lemma lft_intersect_list_elem_of_incl κs κ V :
  κ ∈ κs → (lft_intersect_list κs ⊑ κ)%I V.
Proof.
  induction 1 as [|???? IH].
  - iApply lft_intersect_incl_l.
  - iApply lft_incl_trans; last iApply IH. (* FIXME: Why does "done" not do this? Looks like "assumption" to me. *)
    iApply lft_intersect_incl_r.
Qed.

Lemma lft_eternalize E q κ V :
  q.[κ] V ={E}=∗ static ⊑ κ V.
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

Lemma in_at_bor_fake E κ P V :
  ↑lftN ⊆ E → lft_ctx -∗ obj [†κ] ={E}=∗ &in_at{κ}P V.
Proof.
  iIntros (?) "#LFT#H†". iApply (in_at_bor_share with "[>]"); try done.
  by iApply (bor_fake with "LFT H†").
Qed.
End derived.
