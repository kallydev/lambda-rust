From lrust.typing Require Export type.
Set Default Proof Using "Type".

Implicit Type (𝔄 𝔅: syn_type).

Section uniq_util.
  Context `{!typeG Σ}.

  Definition uniq_body {𝔄} (ty: type 𝔄) (vπ: 𝔄) (ξi: positive) (d: nat)
      (κ: lft) (tid: thread_id) (l: loc) : iProp Σ :=
    let ξ := PrVar 𝔄 ξi in
    .VO[ξ] (const vπ) d ∗
    &{κ} (∃vπ' d', ⧖(S d') ∗ .PC[ξ] (const vπ') d' ∗ l ↦∗: ty.(ty_own) vπ' d' tid).

  Lemma ty_share_uniq_body {𝔄} (ty: type 𝔄) vπ ξi d κ tid l κ' q E :
    ↑lftN ⊆ E → lft_ctx -∗ κ' ⊑ κ -∗ κ' ⊑ ty_lft ty -∗
    &{κ'} (uniq_body ty vπ ξi d κ tid l) -∗ q.[κ'] ={E}=∗ |={E}▷=>^(S d) |={E}=>
      &{κ'} 1:[PrVar 𝔄 ξi] ∗ ty.(ty_shr) vπ d κ' tid l ∗ q.[κ'].
  Proof.
    set ξ := PrVar _ ξi.
    iIntros (?) "#LFT #In #In' Bor κ'".
    iMod (bor_sep with "LFT Bor") as "[BorVo Bor]"; [done|].
    iMod (bor_unnest with "LFT Bor") as "Bor"; [done|]. iIntros "!>!>!>".
    iMod (bor_shorten with "[] Bor") as "Bor".
    { iApply lft_incl_glb; [done|iApply lft_incl_refl]. }
    do 2 (iMod (bor_exists with "LFT Bor") as (?) "Bor"; [done|]).
    iMod (bor_sep with "LFT Bor") as "[_ Bor]"; [done|].
    iMod (bor_sep with "LFT Bor") as "[BorPc Borty]"; [done|].
    iMod (bor_combine with "LFT BorVo BorPc") as "Bor"; [done|].
    iMod (bor_acc_cons with "LFT Bor κ'") as "[[Vo Pc] ToBor]"; [done|].
    iMod (uniq_strip_later with "Vo Pc") as (Eq <-) "[Vo Pc]".
    iDestruct (uniq_proph_tok with "Vo Pc") as "(Vo & ξ & ToPc)".
    iMod ("ToBor" with "[Vo ToPc] ξ") as "[Borξ κ']".
    { iIntros "!> >ξ !>!>". iFrame "Vo". by iApply "ToPc". }
    iMod (ty_share with "LFT [] Borty κ'") as "Upd"; [done..|].
    iApply (step_fupdN_wand with "Upd").
    rewrite const_inj in Eq; subst. by iIntros "!> >$".
  Qed.

  Lemma resolve_uniq_body {𝔄} (ty: type 𝔄) vπ ξi d κ tid l E L q F :
    lctx_lft_alive E L κ → ↑lftN ∪ ↑prophN ⊆ F →
    lft_ctx -∗ proph_ctx -∗ κ ⊑ ty_lft ty -∗ elctx_interp E -∗ llctx_interp L q -∗
    uniq_body ty vπ ξi d κ tid l ={F}=∗ |={F}▷=>^(S d) |={F}=>
      ⟨π, π (PrVar 𝔄 ξi) = vπ⟩ ∗ llctx_interp L q.
  Proof.
    iIntros (Alv ?) "#LFT PROPH In E L [Vo Bor] /=".
    iMod (Alv with "E L") as (?) "[[κ κ₊] ToL]"; [solve_ndisj|].
    iMod (bor_acc with "LFT Bor κ") as "[(%&%& ⧖ & Pc &%& ↦ & ty) ToBor]"; [solve_ndisj|].
    iIntros "!>!>!>". iDestruct (uniq_agree with "Vo Pc") as %[Eq <-].
    rewrite const_inj in Eq; subst.
    iMod (uniq_resolve with "PROPH Vo Pc") as "($ & Pc)"; [ set_solver | done.. |].
    iMod ("ToBor" with "[⧖ Pc ↦ ty]") as "[_ κ]".
    { iNext. iExists _, _. iSpecialize ("Pc" $! d). iFrame "⧖ Pc". iExists _. iFrame. }
    iApply step_fupdN_full_intro.
    iApply "ToL". by iFrame.
  Qed.

  Lemma incl_uniq_body {𝔄} (ty ty': type 𝔄) vπ ξi d κ κ' tid l :
    κ' ⊑ κ -∗ □ (∀vπ d tid vl, ty.(ty_own) vπ d tid vl ↔ ty'.(ty_own) vπ d tid vl) -∗
    uniq_body ty vπ ξi d κ tid l -∗ uniq_body ty' vπ ξi d κ' tid l.
  Proof.
    iIntros "#InLft #EqOwn [$ Pc]". iApply (bor_shorten with "InLft").
    iApply bor_iff; [|done]. iIntros "!>!>".
    iSplit; iDestruct 1 as (vπ' d'') "(⧖ & Pc &%vl & ↦ & ?)"; iExists vπ', d'';
    iFrame "⧖ Pc"; iExists vl; iFrame "↦"; by iApply "EqOwn".
  Qed.
End uniq_util.
