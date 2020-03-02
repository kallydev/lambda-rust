From stdpp Require Import gmap pmap sets.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth frac agree gmap coPset.
From iris.bi Require Import fractional.
From iris.base_logic.lib Require Import cancelable_invariants.
From lrust.lang Require Import proofmode notation lib.new_delete.
From lrust.typing Require Import typing.
From lrust.typing.lib Require Import gsingleton.
Set Default Proof Using "Type".

Instance T_invariant_mono `{!typeG Σ} E L T :
  Proper (lctx_lft_eq E L ==> subtype E L) T.
Proof.
  iIntros (x y [H1 H2] qL) "L".
  iPoseProof (H1 with "L") as "#Hxy".
  iPoseProof (H2 with "L") as "#Hyx".
  iIntros "!> #E".
  iDestruct ("Hxy" with "E") as %Hxy.
  iDestruct ("Hyx" with "E") as %Hyx.
  iClear "Hyx Hxy".
  rewrite (anti_symm _ _ _ Hxy Hyx).
  iApply type_incl_refl.
Qed.

Instance T_invariant_equiv `{!typeG Σ} E L T :
  Proper (lctx_lft_eq E L ==> eqtype E L) T.
Proof. split; by apply T_invariant_mono. Qed.

Definition brandidx_stR := mnatUR.
Class brandidxG Σ := BrandedIdxG {
  brandidx_inG :> inG Σ (authR brandidx_stR);
  brandidx_gsingletonG :> gsingletonG Σ;
  brandidx_cinvG :> cinvG Σ;
}.

Definition brandidxΣ : gFunctors
  := #[GFunctor (authR brandidx_stR); GFunctor gsingletonR; GFunctor fracR].
Instance subG_brandidxΣ {Σ} : subG brandidxΣ Σ → brandidxG Σ.
Proof. solve_inG. Qed.

Definition brandidxN := lrustN .@ "brandix".
Definition brandvecN := lrustN .@ "brandvec".

Section brandedvec.
  Context `{!typeG Σ, !brandidxG Σ}.
  Implicit Types (q : Qp) (α : lft) (γ : gname) (n m : mnat).
  Local Notation iProp := (iProp Σ).

  Definition brandvec_inv q α γ γc n : iProp :=
    (∃ α' : atomic_lft, ⌜α = encode_atomic α'⌝ ∧ gsingleton_own α' γ) ∗
    (cinv brandidxN γc (own γ (● n)) ∗ cinv_own γc q)%I.

  Program Definition brandvec (α : lft) : type :=
    {| ty_size        := int.(ty_size);
       ty_own tid vl  :=
        (∃ n, (∃ γ γc, brandvec_inv 1 α γ γc n) ∗ ⌜vl = [ #n]⌝)%I;
       ty_shr κ tid l :=
        (∃ n γ γc, &frac{κ}(λ q, l ↦∗{q} [ #n] ∗ brandvec_inv q α γ γc n))%I;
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

  Global Instance brandvec_wf α : TyWf (brandvec α) :=
    { ty_lfts := [α]; ty_wf_E := [] }.
  Global Instance brandvec_ne : NonExpansive brandvec.
  Proof. solve_proper. Qed.
  Global Instance brandvec_mono :
    Proper (lctx_lft_eq E L ==> subtype E L) brandvec := _.
  Global Instance brandvec_equiv :
    Proper (lctx_lft_eq E L ==> eqtype E L) brandvec := _.

  Global Instance brandvec_send α :
    Send (brandvec α).
  Proof. by unfold brandvec, Send. Qed.

  Global Instance brandvec_sync α :
    Sync (brandvec α).
  Proof. by unfold brandvec, Sync. Qed.

  Definition brandidx_inv α γ m : iProp :=
    (∃ α' : atomic_lft, ⌜α = encode_atomic α'⌝ ∧ gsingleton_own α' γ) ∗ own γ (◯ m)%I.

  Program Definition brandidx α :=
    {| ty_size        := int.(ty_size);
       ty_own tid vl  := (∃ γ m, brandidx_inv α γ m ∗ ⌜vl = [ #m]⌝)%I;
       ty_shr κ tid l := (∃ γ, &frac{κ}(λ q, ∃ m, l ↦∗{q} [ #m] ∗ brandidx_inv α γ m))%I;
    |}.
  Next Obligation. iIntros "* H". iDestruct "H" as (??) "[_ %]". by subst vl. Qed.
  Next Obligation.
    iIntros (ty E κ l tid q ?) "#LFT Hown $".
    iPoseProof (bor_iff κ _ (∃ γ m, l ↦∗ [ #m] ∗ brandidx_inv ty γ m)%I with "[] Hown") as "Hown".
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

  Global Instance brandidx_wf α : TyWf (brandidx α) :=
    { ty_lfts := [α]; ty_wf_E := [] }.
  Global Instance brandidx_ne : NonExpansive brandidx.
  Proof. solve_proper. Qed.
  Global Instance brandidx_mono :
    Proper (lctx_lft_eq E L ==> subtype E L) brandidx := _.
  Global Instance brandidx_equiv :
    Proper (lctx_lft_eq E L ==> eqtype E L) brandidx := _.

  Global Instance brandidx_send α :
    Send (brandidx α).
  Proof. by unfold brandidx, Send. Qed.

  Global Instance brandidx_sync α :
    Sync (brandidx α).
  Proof. by unfold brandidx, Sync. Qed.

  Global Instance brandidx_inv_fractional lm α γm :
    Fractional (λ q, (∃ m, lm ↦∗{q} [ #m] ∗ brandidx_inv α γm m)%I).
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
      iDestruct "Hm" as (H) "Hm". simplify_eq.
      iExists m2; eauto.
  Qed.

End brandedvec.

Section typing.
  Context `{!typeG Σ, !brandidxG Σ}.
  Implicit Types (q : Qp) (α : lft) (γ : gname) (n m : mnat).
  Local Notation iProp := (iProp Σ).

  Definition brandvec_new (call_once : val) (R_F : type) : val :=
    funrec: <> ["f"] :=
      let: "call_once" := call_once in
      letalloc: "n" <- #0 in
      letcall: "r" := "call_once" ["f";"n"]%E in
      letalloc: "r'" <-{ R_F.(ty_size)} !"r" in
      delete [ #R_F.(ty_size); "r"];;
      return: ["r'"].

  Lemma brandvec_new_type F R_F call_once `{!TyWf F, !TyWf R_F} :
    typed_val call_once (fn(∀ α, ∅; F, brandvec α) → R_F) →
    typed_val (brandvec_new call_once R_F) (fn(∅; F) → R_F).
  Proof.
    iIntros (Hf E L). iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros (_ ϝ ϝl qϝl ret args). inv_vec args=> env. simpl_subst.
    iApply type_let; [apply Hf|solve_typing|]. iIntros (f); simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hc (Hf & Henv & _)".
    wp_let.
    wp_op.
    wp_case.
    wp_alloc n as "Hn" "Hdead".
    wp_let.
    rewrite !heap_mapsto_vec_singleton.
    wp_write.
    iAssert (∀ E : coPset, ⌜↑lftN ⊆ E⌝ →
      |={E}=> ∃ α, tctx_elt_interp tid ((LitV n : expr) ◁ box (brandvec α)) ∗ 1.[α])%I
      with "[Hn Hdead]" as "Hn'".
    { iIntros (E' Hlft).
      iMod (own_alloc (● (0%nat : mnat))) as (γ) "Hown"; first by apply auth_auth_valid.
      iMod (cinv_alloc _ brandidxN (own γ (● (0%nat : mnat)))%I with "[Hown]") as (γc) "Hinv"; first by eauto.
      iMod (lft_alloc_name γ with "LFT") as (α) "[#Hsing [Htok #Hα]]"; first done.
      iExists (encode_atomic α).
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
      iExists γ, γc; iSplitR; by eauto. }
    iMod ("Hn'" with "[%]") as (α) "[Hn Htok]"; [solve_typing..|].
    wp_let.
    iMod (lctx_lft_alive_tok (ϝ ⊓ lft_intersect_list ϝl) with "HE HL")
      as (qϝf) "(Hϝf & HL & Hclosef)"; [solve_typing..|].

    iDestruct (lft_intersect_acc with "Htok Hϝf") as (?) "[Hαϝ Hcloseα]".
    rewrite !tctx_hasty_val.
    iApply (type_call_iris _ [α; ϝ ⊓ lft_intersect_list ϝl] α [_;_]  _ _ _ _
              with "LFT HE Hna [Hαϝ] Hf [Hn Henv]"); try solve_typing.
    + by rewrite /= right_id.
    + rewrite /= right_id.
      rewrite !tctx_hasty_val.
      by iFrame.
    + iIntros (r) "Hna Hf Hown".
      simpl_subst.
      iDestruct ("Hcloseα" with "[Hf]") as "[Htok Hf]"; first by rewrite right_id.
      iMod ("Hclosef" with "Hf HL") as "HL".
      wp_let.
      iApply (type_type _ _ _ [ r ◁ box R_F ] with "[] LFT HE Hna HL Hc");
        try solve_typing; last by rewrite !tctx_interp_singleton tctx_hasty_val.
      iApply type_letalloc_n; [solve_typing..|].
      iIntros (r').
      simpl_subst.
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.
  Qed.

  Definition brandidx_new : val :=
    funrec: <> ["n"] :=
      let: "n'" := !"n" in
      letalloc: "r" <- !"n'" in
      return: ["r"].

  Lemma brandidx_new_type :
    typed_val brandidx_new (fn(∀ '(α, β), ∅; &shr{β} (brandvec α)) → (brandidx α))%T.
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros ([α β] ϝ ϝl qϝl ret args). inv_vec args=>n. simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (n'); simpl_subst.
    iApply type_new; [solve_typing..|].
    iIntros (r); simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk (Htm & _ & #Hn' & _)".
    rewrite !tctx_hasty_val.
    iDestruct (shr_is_ptr with "Hn'") as % [l ?]. simplify_eq.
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
    iApply (type_type _ _ _ [(LitV l') ◁ box (brandidx α)] with "[] LFT HE Hna HL Hk").
    { iApply type_jump; solve_typing. }
    rewrite tctx_interp_singleton tctx_hasty_val ownptr_own.
    iExists l', (vcons #m vnil).
    iSplit; first done.
    rewrite heap_mapsto_vec_singleton.
    iFrame "∗".
    simpl_subst.
    iExists γ, m.
    iSplit; last done.
    by iFrame "#".
  Qed.

  Definition brandidx_get : val :=
    funrec: <> ["s";"c"] :=
      let: "n" := !"s" in
      let: "m" := !"c" in
      if: !"n" + #1 ≤ !"m" then (* stuck *) !#☠ else
      let: "r" := new [ #0] in return: ["r"].

  Lemma brandidx_get_type :
    typed_val brandidx_get (fn(∀ '(α, β), ∅; &shr{β} (brandvec α), &shr{β} (brandidx α)) → unit)%T.
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros ([α β] ϝ ϝl qϝl ret args). inv_vec args=> s c. simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (n); simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (m); simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL HC (_ & Hm & _ & Hn & _)".
    rewrite !tctx_hasty_val.
    iDestruct (shr_is_ptr with "Hm") as %[lm ?]. simplify_eq.
    iDestruct (shr_is_ptr with "Hn") as %[ln ?]. simplify_eq.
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
    iPoseProof "Hs2" as (α'0) "[% Hs2']".
    subst.
    iPoseProof "Hs1" as (α') "[% Hs1']".
    apply encode_atomic_inj in H; subst.
    wp_op.
    wp_read.
    wp_op.
    wp_case.
    iCombine ("Hs1' Hs2'") as "Hs".
    rewrite -pair_op left_id_L op_singleton.
    iDestruct (own_valid _ (_ : gsingleton) with "Hs")
      as %[?%singleton_valid%agree_op_invL' _]. subst.
    iApply fupd_wp.
    iMod (cinv_acc with "Hβcinv Hβcown") as "[> Hown' [Hβcown Hclosec]]"; first done.
    iCombine "Hown Hown'" as "Hown".
    iDestruct (own_valid _ (_ : auth mnat) with "Hown") as %HVal.
    iDestruct "Hown" as "[Hown Hown']".
    iMod ("Hclosec" with "Hown'") as "_".
    iMod ("Hcloseβ2" with "[Hm↦ Hown Hs2]") as "Hq1";
      first by iExists m; rewrite heap_mapsto_vec_singleton; iFrame "∗".
    iMod ("Hcloseβ1" with "[Hn↦ $Hs1 Hβcinv Hβcown]") as "Hq2"; first by iFrame "∗#".
    iCombine "Hq1 Hq2" as "Htok".
    iMod ("Hclose" with "Htok HL") as "HL".
    iModIntro.
    rewrite -> comm in HVal; [|apply _].
    apply auth_both_valid in HVal as [[z Hval] ?].
    setoid_rewrite leibniz_equiv_iff in Hval.
    rewrite /op /cmra_op /mnatUR /ucmra_op /= /ucmra_op /mnat_op in Hval.
    pose proof (Max.le_max_l m z) as Hmx.
    rewrite -Hval in Hmx.
    assert (¬(n + 1%nat ≤ m)) by lia.
    case_bool_decide.
    done.
    iApply (type_type _ _ _ []
            with "[] LFT HE Hna HL HC []"); last by rewrite tctx_interp_nil.
    iApply (type_new _); [solve_typing..|]; iIntros (r); simpl_subst.
    iApply type_jump; solve_typing.
  Qed.

  Definition brandvec_push : val :=
    funrec: <> ["s"] :=
      let: "n" := !"s" in
      "n" <- !"n" + #1;;
      let: "r" := new [ #0] in return: ["r"].

  Lemma brandvec_push_type :
    typed_val brandvec_push (fn(∀ '(α, β), ∅; &uniq{β} (brandvec α)) → unit).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros ([α β] ϝ ϝl qϝl ret args). inv_vec args=>(*n *)s. simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (n); simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL HC (_ & Hn & _)".
    rewrite !tctx_hasty_val.
    iDestruct (uniq_is_ptr with "Hn") as %[ln H]. simplify_eq.
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "(Hβ & HL & Hclose)"; [solve_typing..|].
    iMod (bor_acc with "LFT Hn Hβ") as "[H↦ Hclose']"; first solve_ndisj.
    iDestruct "H↦" as (vl) "[> H↦ Hn]".
    iDestruct "Hn" as (n) "[Hn > %]". simplify_eq.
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
    iMod (cinv_alloc _ brandidxN with "Hown") as (γc) "Hcinv".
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
