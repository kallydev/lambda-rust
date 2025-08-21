From lrust.typing Require Export type.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

Notation "l +ₗ[ ty ] i" := (l%L +ₗ Z.of_nat (i%nat * ty.(ty_size))%nat)
  (format "l  +ₗ[ ty ]  i", at level 50, left associativity) : loc_scope.

Notation "l ↦∗len n" := (∃vl, ⌜length vl = n%nat⌝ ∗ l ↦∗ vl)%I
  (at level 20, format "l  ↦∗len  n") : bi_scope.

Section array_util.
  Context `{!typeG Σ}.

  Lemma shift_loc_ty_assoc {𝔄} (ty: type 𝔄) l m n :
    l +ₗ[ty] (m + n) = l +ₗ[ty] m +ₗ[ty] n.
  Proof. by rewrite Nat.mul_add_distr_r shift_loc_assoc_nat. Qed.

  Lemma trans_big_sepL_mt_ty_own {𝔄} (ty: type 𝔄) n (al: vec _ n) l d tid :
    ([∗ list] i ↦ a ∈ al, (l +ₗ[ty] i) ↦∗: ty.(ty_own) a d tid) ⊣⊢
    ∃wll: vec (list val) n, l ↦∗ concat wll ∗
      [∗ list] awl ∈ vzip al wll, ty.(ty_own) awl.1 d tid awl.2.
  Proof.
    iSplit.
    - iIntros "↦owns". iInduction al as [|] "IH" forall (l)=>/=.
      { iExists [#]. by rewrite heap_mapsto_vec_nil /=. }
      iDestruct "↦owns" as "[(%& ↦ & ty) ↦owns]".
      rewrite shift_loc_0. setoid_rewrite <-shift_loc_assoc_nat.
      iDestruct ("IH" with "↦owns") as (?) "(↦s & tys)". iExists (_:::_).
      rewrite heap_mapsto_vec_app. iDestruct (ty_size_eq with "ty") as %->.
      iFrame.
    - iIntros "(%& ↦s & tys)". iInduction al as [|] "IH" forall (l); [done|].
      inv_vec wll=>/= ??. rewrite heap_mapsto_vec_app.
      iDestruct "↦s" as "[↦ ↦s]". iDestruct "tys" as "[ty tys]".
      iDestruct (ty_size_eq with "ty") as %->. iSplitL "↦ ty".
      { iExists _. rewrite shift_loc_0. iFrame. }
      setoid_rewrite <-shift_loc_assoc_nat. iApply ("IH" with "↦s tys").
  Qed.

  Lemma big_sepL_ty_own_length {𝔄} (ty: type 𝔄) n (al: vec _ n) wll d tid :
    ([∗ list] awl ∈ vzip al wll, ty.(ty_own) awl.1 d tid awl.2) -∗
    ⌜length (concat wll) = (n * ty.(ty_size))%nat⌝.
  Proof.
    induction al as [|??? IH]; inv_vec wll; [by iIntros|].
    iIntros (??) "/=[ty tys]". iDestruct (ty_size_eq with "ty") as %?.
    iDestruct (IH with "tys") as %?. iPureIntro. rewrite length_app. lia.
  Qed.

  Lemma ty_share_big_sepL {𝔄} (ty: type 𝔄) E al d κ l tid q :
    ↑lftN ⊆ E → lft_ctx -∗ κ ⊑ ty_lft ty -∗
    &{κ} ([∗ list] i ↦ a ∈ al, (l +ₗ[ty] i) ↦∗: ty.(ty_own) a d tid) -∗ q.[κ]
      ={E}=∗ |={E}▷=>^d |={E}=>
        ([∗ list] i ↦ a ∈ al, ty.(ty_shr) a d κ tid (l +ₗ[ty] i)) ∗ q.[κ].
  Proof.
    iIntros (?) "#LFT #In Bor κ".
    iMod (bor_big_sepL with "LFT Bor") as "Bors"; [done|].
    iInduction al as [|] "IH" forall (l q)=>/=.
    { iApply step_fupdN_full_intro. by iFrame. }
    iDestruct "κ" as "[κ κ₊]". iDestruct "Bors" as "[Bor Bors]".
    iMod (ty_share with "LFT In Bor κ") as "Toshr"; [done|].
    setoid_rewrite <-shift_loc_assoc_nat. iMod ("IH" with "κ₊ Bors") as "Toshrs".
    iCombine "Toshr Toshrs" as "Toshrs". iApply (step_fupdN_wand with "Toshrs").
    by iIntros "!> [>[$$] >[$$]]".
  Qed.

  Lemma resolve_big_sepL_ty_own {𝔄} (ty: type 𝔄) Φ n (al: vec _ n) wll d tid F q E L :
    resolve E L ty Φ → ↑lftN ∪ ↑prophN ⊆ F →
    lft_ctx -∗ proph_ctx -∗ elctx_interp E -∗ llctx_interp L q -∗
    ([∗ list] i ↦ awl ∈ vzip al wll, ty.(ty_own) awl.1 d tid awl.2)
      ={F}=∗ |={F}▷=>^d |={F}=> ⟨π, lforall (λ x, Φ x π) al⟩ ∗ llctx_interp L q.
  Proof.
    iIntros (Rslv ?) "#LFT #PROPH #E L tys".
    iInduction al as [|] "IH" forall (q).
    { iApply step_fupdN_full_intro. iFrame "L". by iApply proph_obs_true. }
    inv_vec wll=>/= ??. iDestruct "tys" as "[ty tys]". iDestruct "L" as "[L L₊]".
    iMod (Rslv with "LFT PROPH E L ty") as "Upd"; [done|].
    iMod ("IH" with "L₊ tys") as "Upd'". iCombine "Upd Upd'" as "Upd".
    iApply (step_fupdN_wand with "Upd"). iIntros "!> [>[#? $] >[#? $]]".
    by iApply proph_obs_and.
  Qed.

  Lemma real_big_sepL_ty_own {𝔄 𝔅} (ty: type 𝔄) (f: 𝔄 → 𝔅) n
      (al: vec _ n) wll d tid E L F q :
    ↑lftN ⊆ F → lft_ctx -∗ elctx_interp E -∗ llctx_interp L q -∗
    ([∗ list] awl ∈ vzip al wll, ty.(ty_own) awl.1 d tid awl.2)
      ={F}=∗ |={F}▷=>^d |={F}=>
        ⌜∃bl, vmap f al = bl⌝ ∗ llctx_interp L q ∗
        [∗ list] awl ∈ vzip al wll, ty.(ty_own) awl.1 d tid awl.2.
  Proof.
    iIntros (?) "#LFT #E L tys". iInduction al as [|] "IH" forall (q).
    { iApply step_fupdN_full_intro. iFrame "L tys". iPureIntro. by exists [#]. }
    inv_vec wll=>/= ??. iDestruct "tys" as "[ty tys]". iDestruct "L" as "[L L₊]".
    iMod ("IH" with "L₊ tys") as "Upd". 
    iApply (step_fupdN_wand with "Upd"). iFrame. iIntros "!> >(%Eq & $ & $) !%".
    move: Eq=> [bl Eq]. eexists (_ ::: bl). by f_equal.
  Qed.

  Lemma real_big_sepL_ty_shr {𝔄 𝔅} (ty: type 𝔄) (f: 𝔄 → 𝔅) n
      (al: vec _ n) d κ tid l E L F q :
    ↑lftN ⊆ F → lft_ctx -∗ elctx_interp E -∗ llctx_interp L q -∗
    ([∗ list] i ↦ a ∈ al, ty.(ty_shr) a d κ tid (l +ₗ[ty] i))
      ={F}▷=∗ |={F}▷=>^d |={F}=>
        ⌜∃bl, vmap f al = bl⌝ ∗ llctx_interp L q ∗
        [∗ list] i ↦ a ∈ al, ty.(ty_shr) a d κ tid (l +ₗ[ty] i).
  Proof.
    iIntros (?) "#LFT #E L tys". iInduction al as [|] "IH" forall (l q)=>/=.
    { iApply step_fupdN_full_intro. iFrame "L". iPureIntro. by exists [#]. }
    iDestruct "tys" as "[ty tys]". iDestruct "L" as "[L L₊]".
    setoid_rewrite <-shift_loc_assoc_nat.
    iMod ("IH" with "L₊ tys") as "Upd". iIntros "!>!>". iMod "Upd".
    iApply (step_fupdN_wand with "Upd"). iFrame. iIntros "!> >(%Eq & $ & $) !%".
    move: Eq=> [bl Eq]. eexists (_ ::: bl). by f_equal.
  Qed.

  Lemma incl_big_sepL_ty_own {𝔄 𝔅} (ty: type 𝔄) (ty': type 𝔅)
      f n (al: vec _ n) wll d tid :
    □ (∀a d tid vl, ty.(ty_own) a d tid vl -∗ ty'.(ty_own) (f a) d tid vl) -∗
    ([∗ list] awl ∈ vzip al wll, ty.(ty_own) awl.1 d tid awl.2) -∗
    [∗ list] bwl ∈ vzip (vmap f al) wll, ty'.(ty_own) bwl.1 d tid bwl.2.
  Proof.
    iIntros "#In tys". iInduction al as [|] "IH"; inv_vec wll; [done|]=>/= ??.
    iDestruct "tys" as "[ty tys]". iSplitL "ty"; by [iApply "In"|iApply "IH"].
  Qed.

  Lemma incl_big_sepL_ty_shr {𝔄 𝔅} (ty: type 𝔄) (ty': type 𝔅)
      f n (al: vec _ n) d κ tid l :
    ty.(ty_size) = ty'.(ty_size) →
    □ (∀a d κ tid l', ty.(ty_shr) a d κ tid l' -∗ ty'.(ty_shr) (f a) d κ tid l') -∗
    ([∗ list] i ↦ a ∈ al, ty.(ty_shr) a d κ tid (l +ₗ[ty] i)) -∗
    [∗ list] i ↦ b ∈ vmap f al, ty'.(ty_shr) b d κ tid (l +ₗ[ty'] i).
  Proof.
    iIntros (->) "#In tys". iInduction al as [|] "IH" forall (l); [done|]=>/=.
    iDestruct "tys" as "[ty tys]". setoid_rewrite <-shift_loc_assoc_nat.
    iSplitL "ty"; by [iApply "In"|iApply "IH"].
  Qed.

  Lemma big_sepL_ty_shr_lft_mono {𝔄} (ty: type 𝔄) al d κ κ' tid l :
    κ' ⊑ κ -∗ ([∗ list] i ↦ a ∈ al, ty.(ty_shr) a d κ tid (l +ₗ[ty] i)) -∗
    [∗ list] i ↦ a ∈ al, ty.(ty_shr) a d κ' tid (l +ₗ[ty] i).
  Proof.
    iIntros "#? tys". iInduction al as [|] "IH" forall (l); [done|]=>/=.
    iDestruct "tys" as "[ty tys]". setoid_rewrite <-shift_loc_assoc_nat.
    iSplitL "ty"; by [iApply ty_shr_lft_mono|iApply "IH"].
  Qed.

End array_util.
