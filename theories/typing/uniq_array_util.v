From lrust.typing Require Export type array_util uniq_util.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Section uniq_array_util.
  Context `{!typeG Σ}.

  Lemma ty_share_big_sepL_uniq_body {𝔄} (ty: type 𝔄) n (vξil: vec _ n)
      d κ tid l κ' q E :
    ↑lftN ⊆ E → lft_ctx -∗ κ' ⊑ κ -∗ κ' ⊑ ty_lft ty -∗
    &{κ'} ([∗ list] i ↦ vξi ∈ vξil, uniq_body ty vξi.1 vξi.2 d κ tid (l +ₗ[ty] i)) -∗
    q.[κ'] ={E}=∗ |={E}▷=>^(S d) |={E}=>
      let ξl := vmap (λ vξi, PrVar 𝔄 vξi.2) vξil in
      &{κ'} 1:+[ξl] ∗
      ([∗ list] i ↦ v ∈ vmap fst vξil, ty.(ty_shr) v d κ' tid (l +ₗ[ty] i)) ∗
      q.[κ'].
  Proof.
    iIntros (?) "#LFT #In #In' Bor κ'".
    iMod (bor_big_sepL with "LFT Bor") as "Bors"; [done|].
    iInduction vξil as [|] "IH" forall (q l)=>/=.
    { iApply step_fupdN_full_intro. iFrame "κ'".
      by iMod (bor_create _ _ True%I with "LFT [//]") as "[$ _]". }
    iDestruct "Bors" as "[Bor Bors]". iDestruct "κ'" as "[κ' κ'₊]".
    iMod (ty_share_uniq_body with "LFT In In' Bor κ'") as "Upd"; [done|].
    simpl. iMod "Upd".
    setoid_rewrite <-shift_loc_assoc_nat. iMod ("IH" with "κ'₊ Bors") as ">Upd'".
    iIntros "!>!>!>". iMod "Upd". iMod "Upd'". iCombine "Upd Upd'" as "Upd". iModIntro.
    iApply (step_fupdN_wand with "Upd"). iIntros "[>(ξ &$&$) >(ξl &$&$)]".
    by iMod (bor_combine with "LFT ξ ξl") as "$".
  Qed.

  Lemma resolve_big_sepL_uniq_body {𝔄} (ty: type 𝔄) n (vξil: vec _ n) d κ tid l E L q F :
    lctx_lft_alive E L κ → ↑lftN ∪ ↑prophN ⊆ F →
    lft_ctx -∗ proph_ctx -∗ κ ⊑ ty_lft ty -∗ elctx_interp E -∗ llctx_interp L q -∗
    ([∗ list] i ↦ vξi ∈ vξil, uniq_body ty vξi.1 vξi.2 d κ tid (l +ₗ[ty] i))
      ={F}=∗ |={F}▷=>^(S d) |={F}=>
      let φπ (π: ∀ x, pv_ty x) := lforall (λ vξi, π (PrVar 𝔄 vξi.2) = vξi.1) vξil in
      .⟨φπ⟩ ∗ llctx_interp L q.
  Proof.
    iIntros (??) "#LFT #PROPH #In #E L uniqs". iInduction vξil as [|] "IH" forall (q l).
    { iApply step_fupdN_full_intro. iFrame "L". by iApply proph_obs_true. }
    iDestruct "uniqs" as "[uniq uniqs]". iDestruct "L" as "[L L₊]"=>/=.
    iMod (resolve_uniq_body with "LFT PROPH In E L uniq") as "Upd"; [done..|].
    setoid_rewrite <-shift_loc_assoc_nat. iMod ("IH" with "L₊ uniqs") as "Upd'".
    simpl. iMod "Upd". iMod "Upd'". iIntros "!>!>!>". iMod "Upd". iMod "Upd'".
    iCombine "Upd Upd'" as "Upd". iApply (step_fupdN_wand _ _ _ with "Upd").
    iIntros "!> [>[Obs $] >[Obs' $]]". by iCombine "Obs Obs'" as "$".
  Qed.

  Lemma incl_big_sepL_uniq_body {𝔄} (ty ty': type 𝔄) vξil d κ κ' tid l :
    κ' ⊑ κ -∗ □ (∀v d tid vl, ty.(ty_own) v d tid vl ↔ ty'.(ty_own) v d tid vl) -∗
    ([∗ list] i ↦ vξi ∈ vξil, uniq_body ty vξi.1 vξi.2 d κ tid (l +ₗ[ty] i)) -∗
    [∗ list] i ↦ vξi ∈ vξil, uniq_body ty' vξi.1 vξi.2 d κ' tid (l +ₗ[ty] i).
  Proof.
    iIntros "#InLft #EqOwn uniqs". iInduction vξil as [|] "IH" forall (l); [done|].
    iDestruct "uniqs" as "[uniq uniqs]".
    iDestruct (incl_uniq_body with "InLft EqOwn uniq") as "$"=>/=.
    setoid_rewrite <-shift_loc_assoc_nat. iDestruct ("IH" with "uniqs") as "$".
  Qed.

  Lemma uniq_intro_vec' {𝔄 n} (vl: vec 𝔄 n) d E :
    ↑prophN ∪ ↑uniqN ⊆ E → proph_ctx -∗ uniq_ctx ={E}=∗ ∃ξil,
      [∗ list] vξi ∈ vzip vl ξil,
        let ξ := PrVar 𝔄 vξi.2 in
        .VO[ξ] (const vξi.1) d ∗ .PC[ξ] (const vξi.1) d.
  Proof.
    iIntros (?) "#PROPH #UNIQ". iInduction vl as [|v] "IH".
    { iModIntro. by iExists [#]. }
    iMod (uniq_intro (const v) with "PROPH UNIQ") as (?) "?"; [done|].
    iMod "IH" as (?) "?". iModIntro. iExists (_:::_). iFrame.
  Qed.

  Lemma uniq_tok_vec {𝔄 n} (vξil: vec (𝔄 * _) n) d :
    ([∗ list] vξi ∈ vξil,
      let ξ := PrVar 𝔄 vξi.2 in
      .VO[ξ] (const vξi.1) d ∗ .PC[ξ] (const vξi.1) d) -∗
    let ξl := map (λ vξi, PrVar 𝔄 vξi.2) vξil in
    1:+[ξl] ∗ (1:+[ξl] -∗ [∗ list] vξi ∈ vξil,
      let ξ := PrVar 𝔄 vξi.2 in
      .VO[ξ] (const vξi.1) d ∗ .PC[ξ] (const vξi.1) d).
  Proof.
    iIntros "VoPcs". iInduction vξil as [|] "IH". { iSplitL; by [|iIntros]. }
    iDestruct "VoPcs" as "[[Vo Pc] VoPcs]"=>/=.
    iDestruct (uniq_proph_tok with "Vo Pc") as "($&$& ToPc)".
    iDestruct ("IH" with "VoPcs") as "[$ ToVoPcs]". iIntros "[ξ ξl]".
    iDestruct ("ToPc" with "ξ") as "$". iDestruct ("ToVoPcs" with "ξl") as "$".
  Qed.

  Lemma proph_dep_prvars {𝔄 n} (vξil: vec (𝔄 * _) n) :
    let ξl := map (λ vξi, PrVar 𝔄 vξi.2) vξil in
    let vπl' := vmap (λ vπξi (π: proph_asn), π (PrVar 𝔄 vπξi.2): 𝔄) vξil in
    vapply vπl' ./ ξl.
  Proof.
    elim: vξil; [done|]=>/= ????. apply (proph_dep_vec_S [_]); [|done].
    apply proph_dep_one.
  Qed.

  Lemma merge_big_sepL_proph_ctrl_mt_ty_own {𝔄 n}
      (vl: vec _ n) ξil (ty: type 𝔄) d tid l :
    ⧖(S d) -∗
    ([∗ list] vξi ∈ vzip vl ξil,
      .PC[PrVar 𝔄 vξi.2] (const vξi.1) d) -∗
    ([∗ list] i ↦ v ∈ vl, (l +ₗ[ty] i) ↦∗: ty.(ty_own) v d tid) -∗
    [∗ list] i ↦ vξi ∈ vzip vl ξil, ∃v' d', ⧖(S d') ∗
      .PC[PrVar 𝔄 vξi.2] (const v') d' ∗
      (l +ₗ[ty] i) ↦∗: ty.(ty_own) v' d' tid.
  Proof.
    iIntros "#⧖ Pcs ↦tys". iInduction vl as [|] "IH" forall (l); inv_vec ξil=>//= ??.
    iDestruct "Pcs" as "[Pc Pcs]". iDestruct "↦tys" as "[(%& ↦ & ty) ↦tys]".
    setoid_rewrite <-shift_loc_assoc_nat. iDestruct ("IH" with "Pcs ↦tys") as "$".
    iExists _, _. iFrame "⧖ Pc". iExists _. iFrame.
  Qed.

  Lemma split_big_sepL_proph_ctrl_mt_ty_own {𝔄 n}
      (vξil: vec (𝔄 * _) n) (ty: type 𝔄) dex tid l :
    proph_ctx -∗ ⧖(S dex) -∗
    ([∗ list] i ↦ vξi ∈ vξil, ∃v' d', ⧖(S d') ∗
      .PC[PrVar 𝔄 vξi.2] (const v') d' ∗
      (l +ₗ[ty] i) ↦∗: ty.(ty_own) v' d' tid) -∗
    ∃wl d, ⧖(S d) ∗
      ([∗ list] vξiw ∈ vzip vξil wl,
        (.$ PrVar 𝔄 vξiw.1.2) :== const vξiw.2) ∗
      ([∗ list] i ↦ w ∈ wl, (l +ₗ[ty] i) ↦∗: ty.(ty_own) w d tid).
  Proof.
    iIntros "#PROPH #⧖ex Pc↦tys". iInduction vξil as [|] "IH" forall (l).
    { iExists [#], _. by iFrame "⧖ex"=>/=. }
    iDestruct "Pc↦tys" as "[(%&%& ⧖ & Pc & ↦ty) Pc↦tys]".
    iDestruct (proph_ctrl_eqz with "PROPH Pc") as "Eqz".
    setoid_rewrite <-shift_loc_assoc_nat.
    iDestruct ("IH" with "Pc↦tys") as (??) "(⧖' & Eqzs & ↦tys)".
    iCombine "⧖ ⧖'" as "⧖". iExists (_:::_), _=>/=. iFrame "⧖ Eqz Eqzs".
    iSplitL "↦ty"; iClear "#"; iStopProof.
    - do 3 f_equiv. apply ty_own_depth_mono. lia.
    - setoid_rewrite shift_loc_assoc_nat. do 6 f_equiv. apply ty_own_depth_mono. lia.
  Qed.

  Lemma proph_eqz_prvars {𝔄 n} (vξil: vec (𝔄 * _) n) (wl: vec 𝔄 n) :
    ([∗ list] vξiw ∈ vzip vξil wl,
      (.$ PrVar 𝔄 vξiw.1.2) :== (const vξiw.2)) -∗
    let vπl := vmap (λ vξi (π: proph_asn), π (PrVar 𝔄 vξi.2): 𝔄) vξil in
    vapply vπl :== const wl.
  Proof.
    iIntros "Eqzs". iInduction vξil as [|] "IH"; inv_vec wl=>/= *.
    { iApply proph_eqz_refl. }
    iDestruct "Eqzs" as "[Eqz Eqzs]". iDestruct ("IH" with "Eqzs") as "Eqz'".
    iApply (proph_eqz_constr2 vcons' with "Eqz Eqz'").
  Qed.
End uniq_array_util.
