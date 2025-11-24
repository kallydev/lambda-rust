From lrust.typing Require Export type.
From lrust.typing Require Import typing uniq_array_util.
Set Default Proof Using "Type".

Implicit Type (𝔄 𝔅: syn_type).

Section slice.
  Context `{!typeG Σ}.

  Lemma split_mt_shr_slice {A} d φ Φ l' q :
    (l' ↦∗{q}: (λ vl, [S(d') := d] ∃(l: loc) (n: nat) (al: A n),
      ⌜vl = [ #l; #n] ∧ φ n al⌝ ∗ Φ d' l n al)) ⊣⊢
    [S(d') := d] ∃(l: loc) (n: nat) (al: A n),
      ⌜φ n al⌝ ∗ l' ↦{q} #l ∗ (l' +ₗ 1) ↦{q} #n ∗ Φ d' l n al.
  Proof.
    iSplit.
    - iIntros "(%& ↦ & big)". case d; [done|]=>/= ?.
      iDestruct "big" as (???[->?]) "?". iExists _, _, _.
      rewrite !heap_mapsto_vec_cons. iDestruct "↦" as "($&$&_)". by iFrame.
    - iIntros "big". case d; [done|]=>/= ?.
      iDestruct "big" as (????) "(↦ & ↦' & ?)". iExists [_;_].
      rewrite !heap_mapsto_vec_cons heap_mapsto_vec_nil. iFrame "↦ ↦'".
      iExists _, _, _. by iFrame.
  Qed.

  Lemma split_mt_shr_slice' {A} φ Φ l' q :
    (l' ↦∗{q}: (λ vl, ∃(l: loc) (n: nat) (al: A n),
      ⌜vl = [ #l; #n] ∧ φ n al⌝ ∗ Φ l n al)) ⊣⊢
    ∃(l: loc) (n: nat) (al: A n),
      ⌜φ n al⌝ ∗ l' ↦{q} #l ∗ (l' +ₗ 1) ↦{q} #n ∗ Φ l n al.
  Proof.
    set Φ' := λ _: nat, Φ. have ->: Φ = Φ' 0%nat by done.
    by apply (split_mt_shr_slice (S _)).
  Qed.

  (* Rust's &'a [T] *)
  Program Definition shr_slice {𝔄} (κ: lft) (ty: type 𝔄) : type (listₛ 𝔄) := {|
    st_size := 2;  st_lfts := κ :: ty.(ty_lfts);  st_E := ty.(ty_E) ++ ty_outlives_E ty κ;
    st_own (al: listₛ 𝔄) d tid vl := [S(d') := d]
      ∃(l: loc) (n: nat) (v: vec 𝔄 n),
        ⌜vl = [ #l; #n] ∧ al = v⌝ ∗
        [∗ list] i ↦ a ∈ v, ty.(ty_shr) a d' κ tid (l +ₗ[ty] i);
  |}%I.
  Next Obligation.
    iIntros (????[|]??) "big"; [done|]. by iDestruct "big" as (???[->_]) "_".
  Qed.
  Next Obligation.
    move=> ???[|?][|?]*/=; try (by iIntros); [lia|]=>/=. do 10 f_equiv.
    apply ty_shr_depth_mono. lia.
  Qed.

  Global Instance shr_slice_ne {𝔄} κ : NonExpansive (@shr_slice 𝔄 κ).
  Proof. rewrite /shr_slice. solve_ne_type. Qed.

  Lemma split_mt_uniq_slice {A} P Ψ Φ l' q :
    (l' ↦∗{q}: (λ vl, P ∗
      ∃(l: loc) (n d': nat) (aξil: A n),
        ⌜vl = [ #l; #n] ∧ Ψ n aξil d'⌝ ∗ Φ l n d' aξil)) ⊣⊢
    P ∗ ∃(l: loc) (n d': nat) aξil,
      ⌜Ψ n aξil d'⌝ ∗ l' ↦{q} #l ∗ (l' +ₗ 1) ↦{q} #n ∗ Φ l n d' aξil.
  Proof.
    iSplit.
    - iIntros "(%& ↦ &$&%&%&%&%&[->%]& Φ)". iExists _, _, _, _. iSplit; [done|].
      iFrame "Φ". rewrite !heap_mapsto_vec_cons. iDestruct "↦" as "($&$&_)".
    - iIntros "($&%&%&%&%&%& ↦ & ↦' & Φ)". iExists [_;_].
      rewrite !heap_mapsto_vec_cons heap_mapsto_vec_nil. iFrame "↦ ↦'".
      iExists _, _, _, _. by iFrame.
  Qed.

  (* Rust's &'a mut [T] *)
  Program Definition uniq_slice {𝔄} (κ: lft) (ty: type 𝔄) : type (listₛ (𝔄 * proph_idₛ)) := {|
    ty_size := 2;  ty_lfts := κ :: ty.(ty_lfts);  ty_E := ty.(ty_E) ++ ty_outlives_E ty κ;

    ty_own v d tid vl := κ ⊑ ty_lft ty ∗
      ∃(l: loc) (n d': nat) (aξil: vec (𝔄 * proph_id) n),
        ⌜vl = [ #l; #n] ∧ v = aξil ∧ (S d' ≤ d)%nat⌝ ∗
        [∗ list] i ↦ aξi ∈ aξil, uniq_body ty aξi.1 aξi.2 d' κ tid (l +ₗ[ty] i);

    ty_shr v d κ' tid l' := [S(d') := d]
      ∃(l: loc) (n: nat) (al: vec 𝔄 n) ξl,
        ⌜map fst v = al⌝ ∗
        &frac{κ'} (λ q, l' ↦{q} #l ∗ (l' +ₗ 1) ↦{q} #n) ∗ &frac{κ'} (λ q, q:+[ξl]) ∗
        ▷ [∗ list] i ↦ a ∈ al, ty.(ty_shr) a d' κ' tid (l +ₗ[ty] i);
  |}%I.
  Next Obligation. by iIntros "* (_&%&%&%&%&[->?]&_)". Qed.
  Next Obligation. move=>/= *. by do 14 f_equiv. Qed.
  Next Obligation.
    move=> ???[|?][|?]*/=; try (by iIntros); [lia|]. do 15 f_equiv.
    apply ty_shr_depth_mono. lia.
  Qed.
  Next Obligation.
    move=> ??????[|?]*; [by iIntros|]. iIntros "#? (%&%&%&%&%&#?&#?& #All)".
    iExists _, _, _, _. iSplit; [done|].
    do 2 (iSplitL; [by iApply frac_bor_shorten|]). iNext. rewrite !big_sepL_forall.
    iIntros (???). iApply ty_shr_lft_mono; [done|]. by iApply "All".
  Qed.
  Next Obligation.
    iIntros (????? d) "*% #LFT #In Bor κ'". rewrite split_mt_uniq_slice.
    iMod (bor_sep with "LFT Bor") as "[_ Bor]"; [done|].
    do 3 (iMod (bor_exists with "LFT Bor") as (?) "Bor"; [done|]).
    iMod (bor_exists_tok with "LFT Bor κ'") as (aξil) "[Bor κ']"; [done|].
    iMod (bor_sep_persistent with "LFT Bor κ'") as "(>[->%] & Bor & κ')"; [done|].
    rewrite assoc. iMod (bor_sep with "LFT Bor") as "[Bor↦ Bor]"; [done|].
    iMod (bor_fracture (λ q, _ ↦{q} _ ∗ _ ↦{q} _)%I with "LFT Bor↦") as "Bor↦"; [done|].
    iMod (ty_share_big_sepL_uniq_body with "LFT [] [] Bor κ'") as "Upd"; [done|..].
    { iApply lft_incl_trans; [done|]. iApply lft_intersect_incl_l. }
    { iApply lft_incl_trans; [done|]. iApply lft_intersect_incl_r. }
    iApply step_fupdN_nmono; [done|]. iApply (step_fupdN_wand with "Upd").
    iIntros "!> >(Borξl & tys &$)". set ξl := vmap _ _.
    iMod (bor_fracture (λ q, q:+[_])%I with "LFT Borξl") as "Borξl"; [done|].
    iModIntro. case d as [|]; [lia|]. iExists _, _, _, _. iFrame "Bor↦ Borξl".
    iSplit; last first.
    { iClear "#". iNext. iStopProof. do 3 f_equiv; [|done].
      iApply ty_shr_depth_mono. lia. }
    iPureIntro. Set Printing Coercions.
    by elim aξil; [ done |] => /= ???->.
  Qed.

  Global Instance uniq_slice_ne {𝔄} κ : NonExpansive (@uniq_slice 𝔄 κ).
  Proof. rewrite /uniq_slice /uniq_body. solve_ne_type. Qed.
End slice.
