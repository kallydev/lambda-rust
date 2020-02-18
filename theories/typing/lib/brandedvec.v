From stdpp Require Import gmap pmap sets.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth frac agree gmap coPset.
From iris.bi Require Import fractional.
From iris.base_logic.lib Require Import cancelable_invariants.
From lrust.lang Require Import proofmode notation lib.new_delete.
From lrust.typing Require Import typing.
From lrust.typing.lib Require Import gsingleton.
Set Default Proof Using "Type".

(* Idea: Singletons reserve some infinite set of names for themselves, while leaving a still
         infinite set for everyone else.
   The set of names reserved for each singleton is identifiable.
   Additionally, everyone agrees on these things:
   - The names reserved for each singleton are disjoint and can be identified using some
     specific token.
   - Exactly which name in the set of singleton names is chosen is irrelevant; however, when
     one is allocated, everyone should agree on which it was (or the map should quotient over
     sets rather than specific names, so everyone can choose a different name).
   - The predicate should be monotone (no step-indexing I guess).
    *)
Axiom lft_create_strong :
  ∀ {Σ : gFunctors} {H : invG Σ} {lftG : lftG Σ} (P : gname → Prop) (E : coPset),
  pred_infinite P →
  ↑lftN ⊆ E →
  lft_ctx ={E}=∗ ∃ κ : lft, ⌜P (encode κ)⌝ ∧ (1).[κ] ∗ □ ((1).[κ] ={↑lftN,∅}▷=∗ [†κ]).

Lemma decode_pred_infinite `{Countable A}
  {P : A → Prop} :
  pred_infinite (P ) →
  pred_infinite ((λ x, default False (P <$> decode x))).
Proof.
  intros Hpred a.
  pose proof (Hpred (omap decode a)) as [x [??]].
  exists (encode x).
  setoid_rewrite elem_of_list_omap in H1.
  split.
  + by rewrite decode_encode.
  + intros ?.
    pose proof (decode_encode x).
    apply H1.
    by exists (encode x).
Qed.

Lemma encode_pred_infinite `{Countable A}
  {P : positive → Prop} :
  pred_infinite (P) →
  pred_infinite ((λ x, ∃ y, P y ∧ x = encode y)).
Proof.
  intros Hpred a.
  pose proof (Hpred (omap decode a)) as [x [??]].
  exists (encode x).
  setoid_rewrite elem_of_list_omap in H1.
  split.
  + by eauto.
  + intros ?.
    pose proof (decode_encode x).
    apply H1.
    by exists (encode x).
Qed.

Lemma lft_alloc_name :
  ∀ {Σ : gFunctors} {H : invG Σ} {lftG : lftG Σ} {singletonG : singletonG Σ} (γ : gname) (E : coPset),
  ↑lftN ⊆ E →
  lft_ctx ={E}=∗
  ∃ κ : lft, singleton_own κ γ ∗
             (1).[κ] ∗ □ ((1).[κ] ={↑lftN,∅}▷=∗ [†κ]).
Proof.
  iIntros (?????? HE) "#LFT".
  iMod (own_gsingleton_unit) as (T) "[% Hown]".
  iMod (lft_create_strong with "LFT")as (κ) "[% H]"=>//.
  iMod (own_updateP _ singleton_name with "Hown") as ([m T']) "[% Hown]".
  by eapply (gsingleton_insert_update (encode κ) γ).
  simpl in H2.
  destruct H2 as [T'' Heq].
  inversion Heq.
  inversion H2; subst.
  iExists κ.
  rewrite -{1}(right_id (A := gsingletonUR) _ _ (_, CoPset T'')) -pair_op cmra_comm_L
          pair_op own_op.
  by iDestruct "Hown" as "[$ _]".
Qed.

  Lemma cinv_alloc_strong' `{cinvG Σ,invG Σ, singletonG Σ} (G : gset gname) E N (α : lft) :
    (|={E}=> ∀ P, ▷ P ={E}=∗ (∃ P', □ ▷ (P ↔ P') ∗ inv N (P' ∨ ∃ γ, singleton_own α γ ∗ cinv_own γ 1)))%I.
  Proof.
    rewrite /cinv_own. iIntros "!>" (P) "HP".
    iMod (inv_alloc N _ (P ∨ ∃ γ, singleton_own α γ ∗ own γ 1%Qp)%I with "[HP]"); first by eauto.
    iIntros "!>". rewrite /cinv. iExists P. rewrite /cinv_own.
    iSplit; last done. iIntros "!# !>"; iSplit; auto.
  Qed.

Section lft_incl'.
  Context `{lftG Σ, invG Σ}.

  Definition lft_incl' E L κ κ' := ∀ qL, llctx_interp L qL -∗ □ (elctx_interp E -∗ κ ⊑ κ').

  Definition lft_eq' E L κ κ' : Prop :=
    lft_incl' E L κ κ' ∧ lft_incl' E L κ' κ.

  Lemma lft_incl'_incl E L κ κ' : lft_incl' E L κ κ' → lft_incl' E L κ κ'.
  Proof. done. Qed.

  Lemma lft_incl'_relf E L κ : lft_incl' E L κ κ.
  Proof. iIntros (qL) "_ !# _".
         iApply lft_incl_refl. Qed.

  Global Instance lft_incl'_preorder : PreOrder (lft_incl' E L).
  Proof.
    clear.
    split; first by intros ?; apply lft_incl'_relf.
    iIntros (??? H1 H2 ?) "HL".
    iDestruct (H1 with "HL") as "#H1".
    iDestruct (H2 with "HL") as "#H2".
    iClear "∗". iIntros "!# #HE".
    iDestruct ("H1" with "HE") as "#?". iDestruct ("H2" with "HE") as "#?".
    by iApply lft_incl_trans.
  Qed.

  Global Instance lft_incl'_proper E L :
    Proper (lft_eq' E L ==> lft_eq' E L ==> iff) (lft_incl' E L).
  Proof. intros ??[] ??[]. split; intros; by etrans; [|etrans]. Qed.

  Global Instance lft_eq'_equivalence : Equivalence (lft_eq' E L).
  Proof.
    clear.
    split.
    - by split.
    - intros ?? Heq; split; apply Heq.
    - intros ??? H1 H2. split; etrans; (apply H1 || apply H2).
  Qed.

  Lemma lft_incl'_static E L κ : lft_incl' E L κ static.
  Proof. iIntros (qL) "_ !# _". iApply lft_incl_static. Qed.

  Lemma lft_incl'_local E L κ q0 κ0 κ' κs :
    (κ,(q0,κ0)) ⊑ₗ κs  ∈ L → κ' ∈ κs → lft_incl' E L κ κ'.
  Proof.
    iIntros (? Hκ'κs qL) "H".
    iDestruct (big_sepL_elem_of with "H") as "H"; first done.
    iDestruct "H" as (κ'') "[EQ _]". iDestruct "EQ" as %EQ.
    simpl in EQ; subst. iIntros "!# #HE".
    do 2 (iApply lft_incl_trans; first iApply lft_intersect_incl_l).
    by iApply lft_intersect_list_elem_of_incl.
  Qed.

  Lemma lft_incl'_local' E L κ q0 κ0 κ' κ'' κs :
    (κ,(q0,κ0)) ⊑ₗ κs ∈ L → κ' ∈ κs → lft_incl' E L κ' κ'' → lft_incl' E L κ κ''.
  Proof. intros. etrans; last done. by eapply lft_incl'_local. Qed.

  Lemma lft_incl'_external κ κ' E L : κ ⊑ₑ κ' ∈ E → lft_incl' E L κ κ'.
  Proof.
    iIntros (??) "_ !# #HE".
    rewrite /elctx_interp /elctx_elt_interp big_sepL_elem_of //. simpl.
    iDestruct "HE" as "%".
    by iApply lft_incl_syntactic_semantic.
  Qed.

  Lemma lft_incl'_external' E L κ κ' κ'' :
    κ ⊑ₑ κ' ∈ E → lft_incl' E L κ' κ'' → lft_incl' E L κ κ''.
  Proof. intros. etrans; last done. by eapply lft_incl'_external. Qed.

  Lemma lft_incl'_intersect E L κ κ' κ'' :
    lft_incl' E L κ κ' → lft_incl' E L κ κ'' →
    lft_incl' E L (κ ⊓ κ) (κ' ⊓ κ'').
  Proof.
    iIntros (Hκ' Hκ'' ?) "HL".
    iDestruct (Hκ' with "HL") as "#Hκ'".
    iDestruct (Hκ'' with "HL") as "#Hκ''".
    iIntros "!# #HE".
    iDestruct ("Hκ'" with "HE") as "#?".
    iDestruct ("Hκ''" with "HE") as "#?".
      by iApply lft_intersect_mono.
  Qed.

  Lemma lft_incl'_intersect_l E L κ κ' κ'' :
    lft_incl' E L κ κ' →
    lft_incl' E L (κ ⊓ κ'') κ'.
  Proof.
    iIntros (Hκ' ?) "HL".
    iDestruct (Hκ' with "HL") as "#Hκ'".
    iIntros "!# #HE". iDestruct ("Hκ'" with "HE") as "#?".
    iApply lft_incl_trans.
      by iApply lft_intersect_incl_l. done.
  Qed.

  Lemma lft_incl'_intersect_r E L κ κ' κ'' :
    lft_incl' E L κ κ' →
    lft_incl' E L (κ'' ⊓ κ) κ'.
  Proof.
    iIntros (Hκ' ?) "HL".
    iDestruct (Hκ' with "HL") as "#Hκ'".
    iIntros "!# #HE". iDestruct ("Hκ'" with "HE") as "#?".
    iApply lft_incl_trans.
      by iApply lft_intersect_incl_r. done.
  Qed.

  Lemma lft_alive'_incl E L κ κ':
    lctx_lft_alive E L κ → lft_incl' E L κ κ' → lctx_lft_alive E L κ'.
  Proof.
    iIntros (Hal Hinc F qL ?) "#HE HL".
    iAssert (κ ⊑ κ')%I with "[#]" as "#Hincl". rewrite Hinc.
    iDestruct ("HL" with "HE") as "#?".
    done.
    iMod (Hal with "HE HL") as (q') "[Htok Hclose]". done.
    iMod (lft_incl_acc with "Hincl Htok") as (q'') "[Htok Hclose']". done.
    iExists q''. iIntros "{$Htok}!>Htok". iApply ("Hclose" with "[> -]").
    by iApply "Hclose'".
  Qed.

Hint Resolve
     lft_incl'_relf lft_incl'_static lft_incl'_local'
     lft_incl'_external' lft_incl'_intersect
     lft_incl'_intersect_l lft_incl'_intersect_r
  : lrust_typing.
End lft_incl'.

Global Instance cinv_own_fractional' `{cinvG Σ, singletonG Σ} (α : lft) :
  Fractional (λ q, ∃ γ, (singleton_own α γ ∗ cinv_own γ q))%I.
Proof.
  intros ??.
  iSplit.
  - iIntros "H".
    iDestruct "H" as (γ) "[#Hs H]".
    iDestruct "H" as "[Hp Hq]".
    iSplitL "Hp"; iExists _; by iFrame.
  - iIntros "[Hp Hq]".
    iDestruct "Hp" as (γ) "[#Hs1 Hp]".
    iDestruct "Hq" as (γ') "[#Hs2 Hq]".
    iCombine "Hs1 Hs2" as "Hs".
    rewrite -pair_op left_id_L op_singleton.
    iPoseProof (own_valid _ (_ : gsingleton) with "Hs") as "%".
    destruct H1 as [? _].
    apply singleton_valid, agree_op_invL' in H1.
    subst γ'.
    iExists γ; by iFrame.
Qed.

Definition ghostcell_stR := mnatUR.
Class ghostcellG Σ := GhostcellG {
  ghostcell_inG :> inG Σ (authR ghostcell_stR);
}.

Definition ghostcellΣ : gFunctors :=
  #[GFunctor (authR ghostcell_stR)].
Instance subG_ghostcellΣ {Σ} : subG ghostcellΣ Σ → ghostcellG Σ.
Proof. solve_inG. Qed.

Global Instance T_invariant_mono `{typeG Σ} E L T : Proper (lctx_lft_eq E L ==> subtype E L) T.
  intros x y [H1 H2].
  iIntros (qL) "L".
  iPoseProof (H1 with "L") as "#Hxy".
  iPoseProof (H2 with "L") as "#Hyx".
  iIntros "!> #E".
  iDestruct ("Hxy" with "E") as %Hxy. 
  iDestruct ("Hyx" with "E") as %Hyx.
  iClear "Hyx Hxy".
  rewrite (anti_symm _ _ _ Hxy Hyx).
  iApply type_incl_refl.
Qed.

Global Instance T_invariant_equiv `{typeG Σ} E L T : Proper (lctx_lft_eq E L ==> eqtype E L) T.
Proof.
  split; by apply T_invariant_mono.
Qed.

Global Instance lft_countable : Countable lft := _.

Section ghostcell.
  Definition ghostcellN := lrustN .@ "ghostcell".
  Definition ghostsetN := lrustN .@ "ghostset".

  Context `{typeG Σ, cinvG Σ, ghostcellG Σ, singletonG Σ}.

  Definition ghostset_inv (q : Qp) (α : lft) (γ : gname) (γc : gname) (n : mnat) : iProp Σ :=
    (singleton_own α γ ∗ (cinv ghostcellN γc (own γ (● n)) ∗ cinv_own γc q ))%I.

  Program Definition ghostset (α : lft) : type :=
    {| ty_size := int.(ty_size);
       ty_own tid vl := (∃ (n : mnat), (∃ γ γc, (ghostset_inv 1 α γ γc n)) ∗ ⌜vl = #n::nil⌝)%I;
       ty_shr κ tid l := (∃ (n : mnat) γ γc, (&frac{κ}(λ q : Qp, l ↦∗{q} (#n::nil) ∗ ghostset_inv q α γ γc n)%I))%I;
    |}.
  Next Obligation. iIntros "* H". iDestruct "H" as (?) "[_ %]". by subst vl. Qed.
  Next Obligation.
    iIntros (ty E κ l tid q ?) "#LFT Hown Hκ".
    iMod (bor_exists with "LFT Hown") as (vl) "Hown"; first solve_ndisj.
    iMod (bor_sep with "LFT Hown") as "[Hshr Hown]"; first solve_ndisj.
    iMod (bor_exists with "LFT Hown") as (n) "Hown"; first solve_ndisj.
    iMod (bor_sep with "LFT Hown") as "[Hghost Hown]"; first solve_ndisj.
    iMod (bor_exists with "LFT Hghost") as (γ) "Hghost"; first solve_ndisj.
    iMod (bor_exists with "LFT Hghost") as (γc) "Hghost"; first solve_ndisj.
    iMod (bor_persistent with "LFT Hown Hκ") as "[> % $]"; first solve_ndisj.
    subst.
    iMod (bor_combine with "LFT Hshr Hghost") as "Hown"; first solve_ndisj.
    iExists n, γ, γc.
    by iApply (bor_fracture with "LFT"); first solve_ndisj.
  Qed.
  Next Obligation.
    iIntros (ty ?? tid l) "#H⊑ H".
    iDestruct "H" as (n γ γc) "H".
    iExists n, γ, γc.
    by iApply (frac_bor_shorten with "H⊑").
  Qed.

  Global Instance ghostset_wf α : TyWf (ghostset α) :=
    { ty_lfts := [α]; ty_wf_E := [] }.

  Global Instance ghostset_ne : NonExpansive ghostset.
  Proof.
    solve_proper.
  Qed.

  Global Instance ghostset_mono : Proper (lctx_lft_eq E L ==> subtype E L) ghostset := _.

  Global Instance ghostset_equiv : Proper (lctx_lft_eq E L ==> eqtype E L) ghostset := _.

  Global Instance ghostset_send α :
    Send (ghostset α).
  Proof. by unfold ghostset, Send. Qed.

  Global Instance ghostset_sync α :
    Sync (ghostset α).
  Proof. by unfold ghostset, Sync. Qed.

  Definition ghostcell_inv (α : lft) (γ : gname) (m : mnat) : iProp Σ :=
    (singleton_own α γ ∗ own γ (◯ m))%I.

  Program Definition ghostcell (α : lft) :=
    {| ty_size := int.(ty_size);
       ty_own tid vl := (∃ γ m, (ghostcell_inv α γ m) ∗ ⌜vl = #m::nil⌝)%I;
       ty_shr κ tid l := (∃ γ, &frac{κ}(λ q, ∃ m : mnat, l ↦∗{q} (#m::nil) ∗ ghostcell_inv α γ m))%I;
    |}.
  Next Obligation. iIntros "* H". iDestruct "H" as (??) "[_ %]". by subst vl. Qed.
  Next Obligation.
    iIntros (ty E κ l tid q ?) "#LFT Hown $".
    iPoseProof (bor_iff κ _ (∃ γ (m : mnat), l ↦∗ (#m::nil) ∗ ghostcell_inv ty γ m)%I with "[] Hown") as "Hown".
    { iIntros "!> !>".
      iSplit.
      - iIntros "H".
        iDestruct "H" as (vl) "[Hvl H]".
        iDestruct "H" as (γ m) "[Hghost %]".
        subst.
        iExists γ, m.
        eauto.
      - iIntros "H".
        iDestruct "H" as (γ m) "[? H]".
        iExists (#m::nil).
        iFrame "∗".
        iExists γ, m.
        eauto. }
    iMod (bor_exists with "LFT Hown") as (γ) "Hown"; first solve_ndisj.
    iExists γ.
    by iApply (bor_fracture with "LFT [Hown]"); first solve_ndisj.
  Qed.
  Next Obligation.
    iIntros (ty ?? tid l) "#H⊑ H".
    iDestruct "H" as (γ) "H".
    iExists γ.
    by iApply (frac_bor_shorten with "H⊑").
  Qed.

  Global Instance ghostcell_wf α (*`{!TyWf ty}*) : TyWf (ghostcell (*ty*)α) :=
    { ty_lfts := (*ty.(ty_lfts)*)[α]; ty_wf_E := (*ty.(ty_wf_E)*)[] }.

  Global Instance ghostcell_ne : NonExpansive ghostcell.
  Proof.
    solve_proper.
  Qed.

  Global Instance ghostcell_mono : Proper (lctx_lft_eq E L ==> subtype E L) ghostcell := _.

  Global Instance ghostcell_equiv : Proper (lctx_lft_eq E L ==> eqtype E L) ghostcell := _.

  Global Instance ghostcell_send α :
    Send (ghostcell α).
  Proof. by unfold ghostcell, Send. Qed.

  Global Instance ghostcell_sync α :
    Sync (ghostcell α).
  Proof. by unfold ghostcell, Sync. Qed.

End ghostcell.

Section typing.
  Context `{cinvG Σ, typeG Σ, ghostcellG Σ, singletonG Σ}.
  Definition ghostset_new (call_once : val) (R_F : type) : val :=
    funrec: <> [(*"n";*)"f"] :=
      let: "call_once" := call_once in
      letalloc: "n" <- #0 in
      letcall: "r" := "call_once" ["f";"n"]%E in
      letalloc: "r'" <-{ R_F.(ty_size)} !"r" in
      delete [ #R_F.(ty_size); "r"];;
      return: ["r'"].

  Lemma ghostset_new_type F R_F call_once `{!TyWf F, !TyWf R_F} :
    typed_val call_once (fn(∀ α, ∅; F, ghostset α) → R_F) →
    typed_val (ghostset_new call_once R_F) (fn(∅; (*int, *)(*(fn(∀ α, ∅; F, ghostset α) → R_F)*)F) → R_F).
  Proof.
    iIntros (Hf E L). iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros (_ ϝ ϝl qϝl ret args). inv_vec args=>(*n *)env. simpl_subst.
    iApply type_let; [apply Hf|solve_typing|]. iIntros (f); simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hc (Hf & Henv & _)".
    wp_let.
    wp_op.
    wp_case.
    wp_alloc n as "Hn" "Hdead".
    wp_let.
    rewrite !heap_mapsto_vec_singleton.
    wp_write.
    iAssert (∀ E : coPset, (*⌜↑ghostcellN ⊆ E⌝ → *)⌜↑lftN ⊆ E⌝ → |={E}=> ∃ α, tctx_elt_interp tid ((LitV n : expr) ◁ box (ghostset α)) ∗ 1.[α])%I with "[Hn Hdead]" as "Hn'".
    { iIntros (E' (*Hghost*) Hlft).
      iMod (own_alloc (● (0%nat : mnat))) as (γ) "Hown"; first by apply auth_auth_valid.
      iMod (cinv_alloc _ ghostcellN ((*∃ n' : mnat, *)own γ (● (0%nat : mnat)))%I with "[Hown]") as (*(γ') *)"Hinv"; first by eauto.
      iMod (lft_alloc_name γ with "LFT") as (α) "[#Hsing [Htok #Hα]]"; first done.
      iExists (α).
      rewrite !tctx_hasty_val.
      rewrite ownptr_own.
      rewrite -heap_mapsto_vec_singleton.
      iFrame "Htok".
      iExists n, (Vector.cons (LitV 0) Vector.nil).
      iSplitR; first done.
      simpl.
      rewrite freeable_sz_full.
      iFrame.
      iExists 0%nat.
      iSplitL; last done.
      iExists γ.
      iFrame "#".
      iFrame "∗".
      done.
      }
      iMod ("Hn'" with "[%]") as (α) "[Hn Htok]"; [solve_typing..|].
      wp_let.
    iMod (lctx_lft_alive_tok (ϝ ⊓ lft_intersect_list ϝl) with "HE HL") as (qϝf) "(Hϝf & HL & Hclosef)"; [solve_typing..|].

    iDestruct (lft_intersect_acc with "Htok Hϝf") as (?) "[Hαϝ Hcloseα]".
    rewrite !tctx_hasty_val.
    iApply (type_call_iris _ [α; ϝ ⊓ lft_intersect_list ϝl] α [_;_]  _ _ _ _ (*(λ α, (*[_; #0 ◁ ghostset α]*)_)*) with "LFT HE Hna [Hαϝ] Hf [Hn Henv]"); try solve_typing.
    + rewrite /=.
      by rewrite right_id.
    + rewrite /= right_id.
      rewrite !tctx_hasty_val.
      by iFrame.
    + iIntros (r) "Hna Hf Hown".
      simpl_subst.
      iDestruct ("Hcloseα" with "[Hf]") as "[Htok Hf]"; first by rewrite right_id.
      iMod ("Hclosef" with "Hf HL") as "HL".
      wp_let.
      iApply (type_type _ _ _ [ r ◁ box R_F ]
            with "[] LFT HE Hna HL Hc"); try solve_typing; last by rewrite !tctx_interp_singleton tctx_hasty_val.
      iApply type_letalloc_n; [solve_typing..|].
      iIntros (r').
      simpl_subst.
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.
  Qed.

  Definition ghostcell_new : val :=
    funrec: <> [(*"n";*)"n"] :=
      let: "n'" := !"n" in
      letalloc: "r" (*<-{1}*)<- !"n'" in
      return: ["r"].

  Lemma ghostcell_new_type :
    typed_val ghostcell_new (fn(∀ '(α, β), ∅; &shr{β} (ghostset α)) → (ghostcell α))%T.
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros ([α β] ϝ ϝl qϝl ret args). inv_vec args=>(*n *)n. simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (n'); simpl_subst.
    iApply type_new; [solve_typing..|].
    iIntros (r); simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk (Htm & _ & #Hn' & _)".
    rewrite !tctx_hasty_val.
    iDestruct (shr_is_ptr with "Hn'") as (l) "%".
    inversion H3; subst; clear H3.
    iDestruct "Hn'" as (m γ γc) "#Hn'".
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "(Hβ & HL & Hclose)"; [solve_typing..|].
    iMod (frac_bor_acc with "LFT Hn' Hβ") as (qβ') "[[> Hn'↦ [#Hs [#Hβcinv Hβcown]]] Hcloseβ]"; first done.
    rewrite !heap_mapsto_vec_singleton.
    wp_read.
    iApply fupd_wp.
    iMod (cinv_acc with "Hβcinv Hβcown") as "[> Hown [Hβcown Hclosec]]"; first done.
    iAssert (|==> own γ (● m) ∗ own γ (◯ m))%I with "[Hown]" as "> [Hown #Hr]".
    { rewrite -own_op. iApply (own_update with "Hown"). apply auth_update_alloc.
      by apply mnat_local_update. }
    iMod ("Hclosec" with "Hown") as "_".
    iMod ("Hcloseβ" with "[$Hn'↦ $Hs $Hβcinv $Hβcown]") as "Hβ".
    iMod ("Hclose" with "Hβ HL") as "HL".
    rewrite ownptr_own.
    iDestruct "Htm" as (l' vl) "(% & > Hvl & _ & > Hfree)".
    subst.
    inv_vec vl=>rl'.
    simpl_subst.
    rewrite heap_mapsto_vec_singleton.
    iIntros "!>".
    wp_write.
    iApply (type_type _ _ _ [(LitV l') ◁ box (ghostcell α)] with "[] LFT HE Hna HL Hk").
    { iApply type_jump; solve_typing. }
    rewrite tctx_interp_singleton tctx_hasty_val ownptr_own.
    iExists l', (Vector.cons #m Vector.nil).
    iSplit; first done.
    rewrite heap_mapsto_vec_singleton.
    iFrame "∗".
    simpl_subst.
    iExists γ, m.
    iSplit; last done.
    rewrite /ghostcell_inv.
    by iFrame "#".
  Qed.

  Global Instance ghostcell_inv_fractional lm α γm :
    Fractional (λ q : Qp, (∃ m : mnat, lm ↦∗{q} (#m::nil) ∗ ghostcell_inv α γm m)%I).
  Proof.
    intros ??.
    iSplit.
    - iIntros "H".
      iDestruct "H" as (m) "[H #Hghost]".
      iDestruct "H" as "[H1 H2]".
      iSplitL "H1"; iExists m; eauto.
    - iIntros "[H1 H2]".
      iDestruct "H1" as (m1) "[Hm1 #H1]".
      iDestruct "H2" as (m2) "[Hm2 #H2]".
      iCombine "Hm1 Hm2" as "Hm".
      rewrite heap_mapsto_vec_op; last done.
      iDestruct "Hm" as "[% Hm]".
      inversion H3; subst; clear H3.
      apply Z_of_nat_inj in H5; subst.
      iExists m2; eauto.
  Qed.

  Definition ghostcell_get : val :=
    funrec: <> [(*"n";*)"s";"c"] :=
      let: "n" := !"s" in
      let: "m" := !"c" in
      if: !"n" + #1 ≤ !"m" then !#☠ else
      let: "r" := new [ #0] in return: ["r"].


  Lemma ghostcell_get_type :
    typed_val ghostcell_get (fn(∀ '(α, β), ∅; &shr{β} (ghostset α), &shr{β} (ghostcell α)) → unit)%T.
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros ([α β] ϝ ϝl qϝl ret args). inv_vec args=>(*n *)s c. simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (n); simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (m); simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL HC (_ & Hm & _ & Hn & _)".
    rewrite !tctx_hasty_val.
    iDestruct (shr_is_ptr with "Hm") as (lm) "%"; inversion H3; subst; clear H3.
    iDestruct (shr_is_ptr with "Hn") as (ln) "%"; inversion H3; subst; clear H3.
    simpl in *.
    wp_bind (!#ln)%E.
    iDestruct "Hm" as (γm) "Hm".
    iDestruct "Hn" as (n γn γc) "Hn".
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "([Hβ1 Hβ2] & HL & Hclose)"; [solve_typing..|].
    iMod (frac_bor_acc with "LFT Hn Hβ1") as (qβn) "[[> Hn↦ [#Hs1 [#Hβcinv Hβcown]]] Hcloseβ1]"; first solve_ndisj.
    iMod (frac_bor_acc with "LFT Hm Hβ2") as (qβm) "[Hβ2 Hcloseβ2]"; first solve_ndisj.
    iDestruct "Hβ2" as (m) "[> Hm↦ [#Hs2 Hown]]".
    rewrite !heap_mapsto_vec_singleton.
    wp_read.
    wp_op.
    wp_read.
    wp_op.
    wp_case.
    iCombine ("Hs1 Hs2") as "Hs".
    rewrite -pair_op left_id_L op_singleton.
    iPoseProof (own_valid _ (_ : gsingleton) with "Hs") as "%".
    destruct H3 as [? _].
    apply singleton_valid, agree_op_invL' in H3.
    subst.
    iApply fupd_wp.
    iMod (cinv_acc with "Hβcinv Hβcown") as "[> Hown' [Hβcown Hclosec]]"; first done.
    iCombine "Hown Hown'" as "Hown".
    iPoseProof (own_valid _ (_ : auth mnat) with "Hown") as "%".
    iDestruct "Hown" as "[Hown Hown']".
    iMod ("Hclosec" with "Hown'") as "_".
    iMod ("Hcloseβ2" with "[Hm↦ Hown $Hs2]") as "Hq1";
      first by (iExists m; rewrite heap_mapsto_vec_singleton; iFrame "∗").
    iMod ("Hcloseβ1" with "[Hn↦ $Hs1 Hβcinv Hβcown]") as "Hq2"; first by iFrame "∗#".
    iCombine "Hq1 Hq2" as "Htok".
    iMod ("Hclose" with "Htok HL") as "HL".
    iModIntro.
    rewrite -> comm in H3; [|apply _].
    apply auth_both_valid in H3.
    destruct H3 as [? ?].
    rewrite /included in H3.
    setoid_rewrite leibniz_equiv_iff in H3.
    destruct H3.
    rewrite /op /cmra_op /mnatUR /ucmra_op /= /ucmra_op /mnat_op in H3.
    pose proof (Max.le_max_l m x).
    rewrite -H3 in H5.
    assert (¬(n + 1%nat ≤ m)) by lia.
    case_bool_decide.
    done.
    iApply (type_type _ _ _ []
            with "[] LFT HE Hna HL HC []"); last by rewrite tctx_interp_nil.
    iApply (type_new _); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_jump; solve_typing.
  Qed.

  Definition ghostset_push : val :=
    funrec: <> ["s"] :=
      let: "n" := !"s" in
      "n" <- !"n" + #1;;
      let: "r" := new [ #0] in return: ["r"].

  Lemma ghostset_push_type :
    typed_val ghostset_push (fn(∀ '(α, β), ∅; &uniq{β} (ghostset α)) → unit).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros ([α β] ϝ ϝl qϝl ret args). inv_vec args=>(*n *)s. simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (n); simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL HC (_ & Hn & _)".
    rewrite !tctx_hasty_val.
    iDestruct (uniq_is_ptr with "Hn") as (ln) "%"; inversion H3; subst; clear H3.
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "(Hβ & HL & Hclose)"; [solve_typing..|].
    iMod (bor_acc with "LFT Hn Hβ") as "[H↦ Hclose']"; first solve_ndisj.
    iDestruct "H↦" as (vl) "[> H↦ Hn]".
    iDestruct "Hn" as (n) "[Hn > %]".
    inversion H3; subst; clear H4.
    rewrite !heap_mapsto_vec_singleton.
    wp_read.
    wp_op.
    wp_write.
    iDestruct "Hn" as (γ γc) "[#Hs [Hcinv Hcown]]".
    iMod (cinv_cancel with "Hcinv Hcown") as "> Hown"; first solve_ndisj.
    iMod (own_update _ _ (● (n+1 : mnat)%nat ⋅ _) with "Hown") as "[Hown _]".
    { apply auth_update_alloc.
      apply mnat_local_update.
      lia.
    }
    clear γc.
    iMod (cinv_alloc _ ghostcellN with "Hown") as (γc) "Hcinv".
    iMod ("Hclose'" with "[H↦ Hs Hcinv]") as "[Hn Hβ]".
    { iExists (#(n+1)::nil).
      rewrite heap_mapsto_vec_singleton.
      iFrame "∗".
      iIntros "!>".
      iExists (n + 1)%nat.
      iSplitL; last by (iPureIntro; do 3 f_equal; lia).
      iExists γ, γc.
      iFrame "#∗".
    }
    iMod ("Hclose" with "Hβ HL") as "HL".
    iApply (type_type _ _ _ []
            with "[] LFT HE Hna HL HC []"); last by rewrite tctx_interp_nil.
    iApply (type_new _); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_jump; solve_typing.
  Qed.

End typing.
