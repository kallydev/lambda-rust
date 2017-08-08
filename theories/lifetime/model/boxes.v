From iris.base_logic.lib Require Export invariants.
From iris.algebra Require Import auth gmap agree.
From iris.base_logic Require Import big_op.
From iris.proofmode Require Import tactics.
From lrust.lifetime Require Import lifetime_sig.
From lrust.lifetime.model Require Import view_cmra.
Set Default Proof Using "Type".
Import uPred.

(** The CMRAs we need. *)
Class boxG (View : viewT) Σ :=
  boxG_inG :> inG Σ (prodR
    (authR (optionUR (exclR (optionC (ViewC View)))))
    (optionR (agreeR (laterC (View -c> iPreProp Σ))))).

Definition boxΣ (View : viewT) : gFunctors := #[
   GFunctor (authR (optionUR (exclR (optionC (ViewC View)))) *
   optionRF (agreeRF (▶ (View -c> ∙))) ) ].

Instance subG_stsΣ View Σ : subG (boxΣ View) Σ → boxG View Σ.
Proof. solve_inG. Qed.

Section box_defs.
  Context `{invG Σ, boxG View Σ} (N : namespace).

  Definition slice_name := gname.

  Definition box_own_auth (γ : slice_name) (a : auth _) : iProp Σ :=
    own γ (a, ∅).

  Definition box_own_prop (γ : slice_name) (P : vProp View Σ) : iProp Σ :=
    own γ (∅, Some (to_agree (Next (iProp_unfold ∘ P : _ -c> _)))).

  Definition slice_inv (γ : slice_name) (P : vProp View Σ) : iProp Σ :=
    (∃ o, box_own_auth γ (● Excl' o) ∗ from_option P True o)%I.

  Definition slice (γ : slice_name) (P : vProp View Σ) : iProp Σ :=
    (box_own_prop γ P ∗ inv N (slice_inv γ P))%I.

  Definition box (f : gmap slice_name (option View)) (P : vProp View Σ) : iProp Σ :=
    (∃ Φ : slice_name → vProp View Σ,
      ▷ (∀ V, P V ≡ [∗ map] γ ↦ _ ∈ f, Φ γ V) ∗
      [∗ map] γ ↦ o ∈ f, box_own_auth γ (◯ Excl' o) ∗ box_own_prop γ (Φ γ) ∗
                         inv N (slice_inv γ (Φ γ)))%I.
End box_defs.

Instance: Params (@box_own_prop) 4.
Instance: Params (@box_own_auth) 4.
Instance: Params (@slice_inv) 4.
Instance: Params (@slice) 6.
Instance: Params (@box) 6.

Section box.
Context `{invG Σ, boxG View Σ} (N : namespace).
Implicit Types P Q : vProp View Σ.

Global Instance box_own_prop_ne γ : NonExpansive (box_own_prop γ).
Proof. solve_proper. Qed.
Global Instance box_own_prop_contractive γ : Contractive (box_own_prop γ).
Proof. solve_contractive. Qed.

Global Instance box_own_auth_proper γ : Proper ((≡) ==> (≡)) (box_own_auth γ).
Proof. solve_proper. Qed.

Global Instance box_inv_ne γ : NonExpansive (slice_inv γ).
Proof. unfold slice_inv, from_option=>??? Heq. repeat (apply Heq || f_equiv). Qed.

Global Instance slice_ne γ : NonExpansive (slice N γ).
Proof. solve_proper. Qed.
Global Instance slice_contractive γ : Contractive (slice N γ).
Proof. solve_contractive. Qed.
Global Instance slice_proper γ : Proper ((≡) ==> (≡)) (slice N γ).
Proof. apply ne_proper, _. Qed.

Global Instance slice_persistent γ P : PersistentP (slice N γ P).
Proof. apply _. Qed.

Global Instance box_contractive f : Contractive (box N f).
Proof. unfold box=>??? Heq. repeat (apply Heq || f_contractive || f_equiv). Qed.
Global Instance box_ne f : NonExpansive (box N f).
Proof. apply (contractive_ne _). Qed.
Global Instance box_proper f : Proper ((≡) ==> (≡)) (box N f).
Proof. apply ne_proper, _. Qed.

Lemma box_own_auth_agree γ o1 o2 :
  box_own_auth γ (● Excl' o1) ∗ box_own_auth γ (◯ Excl' o2) ⊢ o1 ≡ o2.
Proof.
  rewrite /box_own_prop -own_op own_valid prod_validI /= and_elim_l.
  iDestruct 1 as %[[[[]|] EQ%(inj Some)] _]%auth_valid_discrete; by inversion_clear EQ.
Qed.

Lemma box_own_auth_update γ o1 o2 o3 :
  box_own_auth γ (● Excl' o1) ∗ box_own_auth γ (◯ Excl' o2)
  ==∗ box_own_auth γ (● Excl' o3) ∗ box_own_auth γ (◯ Excl' o3).
Proof.
  rewrite /box_own_auth -!own_op. apply own_update, prod_update; last done.
  by apply auth_update, option_local_update, exclusive_local_update.
Qed.

Lemma box_own_agree γ Q1 Q2 :
  box_own_prop γ Q1 ∗ box_own_prop γ Q2 ⊢ ▷ (Q1 ≡ Q2).
Proof.
  rewrite /box_own_prop -own_op own_valid prod_validI /= and_elim_r.
  rewrite option_validI /= agree_validI agree_equivI later_equivI /=.
  iIntros "#HQ". iNext. rewrite vProp_equivI ofe_funC_equivI.
  iIntros (x). iSpecialize ("HQ" $! x). by rewrite iProp_unfold_equivI.
Qed.

Lemma box_alloc : box N ∅ (vProp_const True%I).
Proof.
  iIntros; iExists (λ _, vProp_const True%I); iSplit; last done.
  iNext. iIntros (V). by rewrite big_opM_empty.
Qed.

Lemma slice_insert_empty E q f Q P :
  ▷?q box N f P ={E}=∗ ∃ γ, ⌜f !! γ = None⌝ ∗
    slice N γ Q ∗ ▷?q box N (<[γ:=None]> f) (vProp_sep Q P).
Proof.
  iDestruct 1 as (Φ) "[#HeqP Hf]".
  iMod (own_alloc_strong (● Excl' None ⋅ ◯ Excl' None,
    Some (to_agree (Next ((λ V, iProp_unfold (Q V)) : _ -c> _)))) (dom _ f))
    as (γ) "[Hdom Hγ]"; first done.
  rewrite pair_split. iDestruct "Hγ" as "[[Hγ Hγ'] #HγQ]".
  iDestruct "Hdom" as % ?%not_elem_of_dom.
  iMod (inv_alloc N _ (slice_inv γ Q) with "[Hγ]") as "#Hinv".
  { iNext. iExists None; eauto. }
  iModIntro; iExists γ; repeat iSplit; auto.
  iNext. iExists (<[γ:=Q]> Φ); iSplit.
  - iNext. iIntros (V). rewrite vProp_sep_unfold. iRewrite ("HeqP" $! V).
    rewrite -big_sepM_fn_insert' //. iPureIntro. do 3 f_equiv.
    rewrite /functions.fn_insert /insert /=. by destruct decide.
  - rewrite (big_opM_fn_insert (λ _ _ P',  _ ∗ _ _ P' ∗ _ _ (_ _ P')))%I //.
    iFrame; eauto.
Qed.

Lemma slice_delete_empty q f P Q γ :
  f !! γ = Some None →
  slice N γ Q -∗ ▷?q box N f P -∗ ∃ P',
    ▷?q ▷ (P ≡ vProp_sep Q P') ∗ ▷?q box N (delete γ f) P'.
Proof.
  iIntros (?) "#[HγQ _] H". iDestruct "H" as (Φ) "[#HeqP Hf]".
  iDestruct (big_opM_delete _ f _ None with "Hf") as "[[_ [HΦ _]] Hf]"; [done|].
  set (P' := (λ V, [∗ map] γ'↦_ ∈ delete γ f, Φ γ' V)%I).
  assert (HMon : Monotone P') by solve_proper. iExists (P' ↾ HMon). iNext. iSplitR "Hf".
  - iDestruct (box_own_agree γ Q (Φ γ) with "[#]") as "HeqQ"; first by eauto. iNext.
    rewrite !vProp_equivI. iIntros (V). iRewrite ("HeqP" $! V).
    rewrite vProp_sep_unfold big_opM_delete //. iRewrite ("HeqQ" $! V). auto.
  - iExists Φ; eauto.
Qed.

Lemma slice_fill E q f γ P Q V :
  ↑N ⊆ E →
  f !! γ = Some None →
  slice N γ Q -∗ ▷ Q V -∗ ▷?q box N f P ={E}=∗ ▷?q box N (<[γ:=Some V]> f) P.
Proof.
  iIntros (??) "#[HγQ Hinv] HQ H"; iDestruct "H" as (Φ) "[#HeqP Hf]".
  iInv N as (o') "[>Hγ _]" "Hclose".
  iDestruct (big_opM_delete _ f _ None with "Hf")
    as "[[>Hγ' #[HγΦ Hinv']] ?]"; first done.
  iMod (box_own_auth_update γ o' None (Some V) with "[$Hγ $Hγ']") as "[Hγ Hγ']".
  iMod ("Hclose" with "[Hγ HQ]") as "_"; [iNext; iExists (Some V); by iFrame|].
  iModIntro; iNext; iExists Φ; iSplit.
  - iNext. iIntros (V'). by rewrite big_opM_insert_override.
  - rewrite -insert_delete big_opM_insert ?lookup_delete //. auto with iFrame.
Qed.

Lemma slice_empty E q f P Q γ V :
  ↑N ⊆ E →
  f !! γ = Some (Some V) →
  slice N γ Q -∗ ▷?q box N f P ={E}=∗ ▷ Q V ∗ ▷?q box N (<[γ:=None]> f) P.
Proof.
  iIntros (??) "#[HγQ Hinv] H"; iDestruct "H" as (Φ) "[#HeqP Hf]".
  iInv N as (o) "[>Hγ HQ]" "Hclose".
  iDestruct (big_opM_delete _ f with "Hf") as "[[>Hγ' #[HγΦ Hinv']] ?]"; [done|].
  iDestruct (box_own_auth_agree γ o (Some V) with "[-]") as %EQ; [by iFrame|].
  inversion_clear EQ. setoid_subst. iFrame "HQ".
  iMod (box_own_auth_update γ with "[$Hγ $Hγ']") as "[Hγ Hγ']".
  iMod ("Hclose" with "[Hγ]") as "_"; [iNext; iExists None; by repeat iSplit|].
  iModIntro; iNext; iExists Φ; iSplit.
  - iNext. iIntros (V'). by rewrite big_opM_insert_override.
  - rewrite -insert_delete big_opM_insert ?lookup_delete //. auto with iFrame.
Qed.

Lemma slice_insert_full E q f P Q V :
  ↑N ⊆ E →
  ▷ Q V -∗ ▷?q box N f P ={E}=∗ ∃ γ, ⌜f !! γ = None⌝ ∗
    slice N γ Q ∗ ▷?q box N (<[γ:=Some V]> f) (vProp_sep Q P).
Proof.
  iIntros (?) "HQ Hbox".
  iMod (slice_insert_empty with "Hbox") as (γ) "(% & #Hslice & Hbox)".
  iExists γ. iFrame "%#". iMod (slice_fill with "Hslice HQ Hbox"); first done.
  by apply lookup_insert. by rewrite insert_insert.
Qed.

Lemma slice_delete_full E q f P Q γ V :
  ↑N ⊆ E →
  f !! γ = Some (Some V) →
  slice N γ Q -∗ ▷?q box N f P ={E}=∗
  ∃ P', ▷ Q V ∗ ▷?q ▷ (P ≡ (vProp_sep Q P')) ∗ ▷?q box N (delete γ f) P'.
Proof.
  iIntros (??) "#Hslice Hbox".
  iMod (slice_empty with "Hslice Hbox") as "[$ Hbox]"; try done.
  iDestruct (slice_delete_empty with "Hslice Hbox") as (P') "[Heq Hbox]".
  { by apply lookup_insert. }
  iExists P'. iFrame. rewrite -insert_delete delete_insert ?lookup_delete //.
Qed.

Lemma box_fill E f P V :
  ↑N ⊆ E →
  box N f P -∗ ▷ P V ={E}=∗ box N (const (Some V) <$> f) P.
Proof.
  iIntros (?) "H HP"; iDestruct "H" as (Φ) "[#HeqP Hf]".
  iExists Φ; iSplitR.
  { iModIntro. iNext. iIntros (V'). iRewrite ("HeqP" $! V'). by rewrite big_opM_fmap. }
  rewrite later_forall (forall_elim V) internal_eq_iff later_iff big_sepM_later.
  iDestruct ("HeqP" with "HP") as "HP". iCombine "Hf" "HP" as "Hf".
  rewrite -big_opM_opM big_opM_fmap; iApply (fupd_big_sepM _ _ f).
  iApply (@big_sepM_impl with "[$Hf]").
  iAlways; iIntros (γ b' ?) "[(Hγ' & #$ & #$) HΦ]".
  iInv N as (b) "[>Hγ _]" "Hclose".
  iMod (box_own_auth_update γ with "[Hγ Hγ']") as "[Hγ $]"; first by iFrame.
  iApply "Hclose". iNext; iExists (Some V). by iFrame.
Qed.

Lemma box_empty E f P V :
  ↑N ⊆ E →
  map_Forall (λ _, from_option (⊑ V) False) f →
  box N f P ={E}=∗ ▷ P V ∗ box N (const None <$> f) P.
Proof.
  iDestruct 1 as (Φ) "[#HeqP Hf]".
  iAssert (([∗ map] γ↦b ∈ f, ▷ Φ γ V) ∗
    [∗ map] γ↦b ∈ f, box_own_auth γ (◯ Excl' None) ∗  box_own_prop γ (Φ γ) ∗
      inv N (slice_inv γ (Φ γ)))%I with "[> Hf]" as "[HΦ ?]".
  { rewrite -big_opM_opM -fupd_big_sepM. iApply (@big_sepM_impl with "[$Hf]").
    iAlways; iIntros (γ o ?) "(Hγ' & #HγΦ & #Hinv)".
    assert (Ho : from_option (⊑ V) False o) by eauto.
    destruct o as [V'|]=>//. rewrite -Ho.
    iInv N as (b) "[>Hγ HΦ]" "Hclose".
    iDestruct (box_own_auth_agree γ b (Some _) with "[-]") as %EQ; first by iFrame.
    inversion_clear EQ. setoid_subst.
    iMod (box_own_auth_update γ (Some _) (Some _) None with "[$Hγ $Hγ']") as "[Hγ $]".
    iMod ("Hclose" with "[Hγ]") as "_"; [unfold slice_inv; by auto with iFrame|].
    iFrame "HγΦ Hinv". by iApply "HΦ". }
  iModIntro; iSplitL "HΦ".
  - rewrite later_forall (forall_elim V) internal_eq_iff later_iff
            big_opM_commute. by iApply "HeqP".
  - iExists Φ; iSplit; [|by rewrite big_opM_fmap].
    iNext. iIntros (V'). iRewrite ("HeqP" $! V'). by rewrite big_opM_fmap.
Qed.

Lemma slice_iff E q f P Q Q' γ o :
  ↑N ⊆ E → f !! γ = Some o →
  ▷ □ (∀ V, Q V ↔ Q' V) -∗ slice N γ Q -∗ ▷?q box N f P ={E}=∗ ∃ γ' P',
    ⌜delete γ f !! γ' = None⌝ ∗ ▷?q ▷ □ (∀ V, P V ↔ P' V) ∗
    slice N γ' Q' ∗ ▷?q box N (<[γ' := o]>(delete γ f)) P'.
Proof.
  iIntros (??) "#HQQ' #Hs Hb". destruct o.
  - iMod (slice_delete_full with "Hs Hb") as (P') "(HQ & #Heq & Hb)"; try done.
    iDestruct ("HQQ'" with "HQ") as "HQ'".
    iMod (slice_insert_full with "HQ' Hb") as (γ') "(% & #Hs' & Hb)"; try done.
    iExists γ', _. iFrame "∗#%". iIntros "!>". do 2 iNext. iAlways. iIntros (V).
    rewrite vProp_equivI. iRewrite ("Heq" $! V). by iSplit; iIntros "[? $]"; iApply "HQQ'".
  - iDestruct (slice_delete_empty with "Hs Hb") as (P') "(#Heq & Hb)"; [done|].
    iMod (slice_insert_empty with "Hb") as (γ') "(% & #Hs' & Hb)"; try done.
    iExists γ', _. iFrame "∗#%". iIntros "!>". do 2 iNext. iAlways. iIntros (V).
    rewrite vProp_equivI. iRewrite ("Heq" $! V). by iSplit; iIntros "[? $]"; iApply "HQQ'".
Qed.

Lemma slice_split E q f P Q1 Q2 γ o :
  ↑N ⊆ E → f !! γ = Some o →
  slice N γ (vProp_sep Q1 Q2) -∗ ▷?q box N f P ={E}=∗ ∃ γ1 γ2,
    ⌜delete γ f !! γ1 = None⌝ ∗ ⌜delete γ f !! γ2 = None⌝ ∗ ⌜γ1 ≠ γ2⌝ ∗
    slice N γ1 Q1 ∗ slice N γ2 Q2 ∗ ▷?q box N (<[γ2 := o]>(<[γ1 := o]>(delete γ f))) P.
Proof.
  iIntros (??) "#Hslice Hbox". destruct o as [V|].
  - iMod (slice_delete_full with "Hslice Hbox") as (P') "([HQ1 HQ2] & Heq & Hbox)"; try done.
    iMod (slice_insert_full with "HQ1 Hbox") as (γ1) "(% & #Hslice1 & Hbox)"; first done.
    iMod (slice_insert_full with "HQ2 Hbox") as (γ2) "(% & #Hslice2 & Hbox)"; first done.
    iExists γ1, γ2. iFrame "%#". iModIntro. iSplit; last iSplit; try iPureIntro.
    { by eapply lookup_insert_None. }
    { by apply (lookup_insert_None (delete γ f) γ1 γ2 (Some V)). }
    iNext. eapply internal_eq_rewrite_contractive; [by apply _| |by eauto].
    iNext. iRewrite "Heq". iPureIntro. by rewrite assoc (comm _ (Q2)).
  - iDestruct (slice_delete_empty with "Hslice Hbox") as (P') "[Heq Hbox]"; [done|].
    iMod (slice_insert_empty with "Hbox") as (γ1) "(% & #Hslice1 & Hbox)".
    iMod (slice_insert_empty with "Hbox") as (γ2) "(% & #Hslice2 & Hbox)".
    iExists γ1, γ2. iFrame "%#". iModIntro. iSplit; last iSplit; try iPureIntro.
    { by eapply lookup_insert_None. }
    { by apply (lookup_insert_None (delete γ f) γ1 γ2 None). }
    iNext. eapply internal_eq_rewrite_contractive; [by apply _| |by eauto].
    iNext. iRewrite "Heq". iPureIntro. by rewrite assoc (comm _ Q2).
Qed.

Lemma slice_combine E q f P Q1 Q2 γ1 γ2 o :
  ↑N ⊆ E → γ1 ≠ γ2 → f !! γ1 = Some o → f !! γ2 = Some o →
  slice N γ1 Q1 -∗ slice N γ2 Q2 -∗ ▷?q box N f P ={E}=∗ ∃ γ,
    ⌜delete γ2 (delete γ1 f) !! γ = None⌝ ∗ slice N γ (vProp_sep Q1 Q2) ∗
    ▷?q box N (<[γ := o]>(delete γ2 (delete γ1 f))) P.
Proof.
  iIntros (????) "#Hslice1 #Hslice2 Hbox". destruct o as [V|].
  - iMod (slice_delete_full with "Hslice1 Hbox") as (P1) "(HQ1 & Heq1 & Hbox)"; try done.
    iMod (slice_delete_full with "Hslice2 Hbox") as (P2) "(HQ2 & Heq2 & Hbox)"; first done.
    { by simplify_map_eq. }
    iMod (slice_insert_full _ _ _ _ (vProp_sep Q1 Q2)%I with "[$HQ1 $HQ2] Hbox")
      as (γ) "(% & #Hslice & Hbox)"; first done.
    iExists γ. iFrame "%#". iModIntro. iNext.
    eapply internal_eq_rewrite_contractive; [by apply _| |by eauto].
    iNext. iRewrite "Heq1". iRewrite "Heq2". by rewrite assoc.
  - iDestruct (slice_delete_empty with "Hslice1 Hbox") as (P1) "(Heq1 & Hbox)"; [done|].
    iDestruct (slice_delete_empty with "Hslice2 Hbox") as (P2) "(Heq2 & Hbox)".
    { by simplify_map_eq. }
    iMod (slice_insert_empty with "Hbox") as (γ) "(% & #Hslice & Hbox)".
    iExists γ. iFrame "%#". iModIntro. iNext.
    eapply internal_eq_rewrite_contractive; [by apply _| |by eauto].
    iNext. iRewrite "Heq1". iRewrite "Heq2". by rewrite assoc.
Qed.
End box.

Typeclasses Opaque slice box.
