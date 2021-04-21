Require Import FunctionalExtensionality Equality.
From lrust.typing Require Export type.
From lrust.typing Require Import uninit mod_ty.
Set Default Proof Using "Type".

Section product.
  Context `{!typeG Σ}.

  Lemma split_prod_mt {A B} (vπ: _ → A) d (vπ': _ → B) d' tid ty ty' q l :
    (l ↦∗{q}: λ vl, ∃wl wl', ⌜vl = wl ++ wl'⌝ ∗
      ty.(ty_own) vπ d tid wl ∗ ty'.(ty_own) vπ' d' tid wl')%I ⊣⊢
    l ↦∗{q}: ty.(ty_own) vπ d tid ∗
      (l +ₗ ty.(ty_size)) ↦∗{q}: ty'.(ty_own) vπ' d' tid.
  Proof.
    iSplit.
    - iIntros "(%& Mt &%&%&->& Own & Own')". rewrite heap_mapsto_vec_app.
      iDestruct "Mt" as "[Mt Mt']". iDestruct (ty_size_eq with "Own") as %->.
      iSplitL "Mt Own"; iExists _; iFrame.
    - iIntros "[(%wl & Mt & Own) (%wl' & Mt' & Own')]". iExists (wl ++ wl').
      rewrite heap_mapsto_vec_app. iDestruct (ty_size_eq with "Own") as %->.
      iFrame "Mt Mt'". iExists wl, wl'. by iFrame.
  Qed.

  Program Definition prod_ty {A B} (ty: type A) (ty': type B) : type (A * B) := {|
    ty_size := ty.(ty_size) + ty'.(ty_size);
    ty_lfts := ty.(ty_lfts) ++ ty'.(ty_lfts);  ty_E := ty.(ty_E) ++ ty'.(ty_E);
    ty_own vπ d tid vl := ∃wl wl', ⌜vl = wl ++ wl'⌝ ∗
      ty.(ty_own) (fst ∘ vπ) d tid wl ∗ ty'.(ty_own) (snd ∘ vπ) d tid wl';
    ty_shr vπ d κ tid l := ty.(ty_shr) (fst ∘ vπ) d κ tid l ∗
      ty'.(ty_shr) (snd ∘ vπ) d κ tid (l +ₗ ty.(ty_size))
  |}%I.
  Next Obligation.
    iIntros "* (%&%&->& H)". rewrite app_length !ty_size_eq. by iDestruct "H" as "[->->]".
  Qed.
  Next Obligation.
    iIntros "*% (%&%&->& Own &?)". iExists wl, wl'. iSplit; [done|].
    by iSplitL "Own"; iApply ty_own_depth_mono.
  Qed.
  Next Obligation.
    iIntros "*%[??]". iSplit; by iApply ty_shr_depth_mono.
  Qed.
  Next Obligation.
    iIntros "* In [??]". iSplit; by iApply (ty_shr_lft_mono with "In").
  Qed.
  Next Obligation.
    move=> */=. iIntros "#LFT #? Own [Tok Tok']". rewrite split_prod_mt.
    iMod (bor_sep with "LFT Own") as "[Own Own']"; first done.
    iMod (ty_share with "LFT [] Own Tok") as "Own"; first done.
    { iApply lft_incl_trans; [done|]. rewrite lft_intersect_list_app.
      iApply lft_intersect_incl_l. }
    iMod (ty_share with "LFT [] Own' Tok'") as "Own'"; first solve_ndisj.
    { iApply lft_incl_trans; [done|]. rewrite lft_intersect_list_app.
      iApply lft_intersect_incl_r. }
    iDestruct (step_fupdN_combine with "Own Own'") as "Own".
    iApply (step_fupdN_wand with "Own"). by iIntros "!> [>[$$] >[$$]]".
  Qed.
  Next Obligation.
    move=> *. iIntros "#LFT #? (%wl & %wl' &->& Own & Own') [Tok Tok']".
    iDestruct (ty_own_proph with "LFT [] Own Tok") as ">Close"; first done.
    { iApply lft_incl_trans; [done|]. rewrite lft_intersect_list_app.
      iApply lft_intersect_incl_l. }
    iDestruct (ty_own_proph with "LFT [] Own' Tok'") as ">Close'"; first done.
    { iApply lft_incl_trans; [done|]. rewrite lft_intersect_list_app.
      iApply lft_intersect_incl_r. }
    iDestruct (step_fupdN_combine with "Close Close'") as "Close".
    iApply (step_fupdN_wand with "Close"). iIntros "!> [Close Close']".
    iMod "Close" as (ξs q ?) "[PTok Close]". iMod "Close'" as (ξs' q' ?) "[PTok' Close']".
    iDestruct (proph_tok_combine with "PTok PTok'") as (q0) "[PTok ToPTok]".
    iExists (ξs ^++ ξs'), q0. iModIntro. iSplit. { iPureIntro. by apply proph_dep_pair. }
    iFrame "PTok". iIntros "PTok". iDestruct ("ToPTok" with "PTok") as "[PTok PTok']".
    iMod ("Close" with "PTok") as "[?$]". iMod ("Close'" with "PTok'") as "[?$]".
    iModIntro. iExists wl, wl'. iSplit; [done|]. iFrame.
  Qed.
  Next Obligation.
    move=> *. iIntros "#LFT #In #? [Shr Shr'] [Tok Tok']".
    iDestruct (ty_shr_proph with "LFT In [] Shr Tok") as "> Close"; first done.
    { iApply lft_incl_trans; [done|]. rewrite lft_intersect_list_app.
      iApply lft_intersect_incl_l. }
    iDestruct (ty_shr_proph with "LFT In [] Shr' Tok'") as "> Close'"; first done.
    { iApply lft_incl_trans; [done|]. rewrite lft_intersect_list_app.
      iApply lft_intersect_incl_r. }
    iIntros "!>!>". iMod (step_fupdN_combine with "Close Close'") as ">Close".
    iApply (step_fupdN_wand with "Close"). iIntros "!> [Close Close']".
    iMod "Close" as (ξs q ?) "[PTok Close]". iMod "Close'" as (ξs' q' ?) "[PTok' Close']".
    iDestruct (proph_tok_combine with "PTok PTok'") as (q0) "[PTok ToPTok]".
    iExists (ξs ^++ ξs'), q0. iModIntro. iSplit. { iPureIntro. by apply proph_dep_pair. }
    iFrame "PTok". iIntros "PTok". iDestruct ("ToPTok" with "PTok") as "[PTok PTok']".
    iMod ("Close" with "PTok") as "[$$]". by iMod ("Close'" with "PTok'") as "[$$]".
  Qed.

  Global Instance prod_ty_ne {A B} : NonExpansive2 (@prod_ty A B).
  Proof. solve_ne_type. Qed.

  Definition nil_unit_ty: type :1 := <{unique}> unit_ty.

  Definition cons_prod_ty {A B} (ty: type A) (ty': type B)
    : type (A :* B) := <{prod_to_cons_prod}> (prod_ty ty ty').

  Global Instance cons_prod_ty_ne {A B} : NonExpansive2 (@cons_prod_ty A B).
  Proof. move=> ???????. rewrite /cons_prod_ty. by do 2 f_equiv. Qed.

  Fixpoint xprod_ty {As} (tyl: typel As) : type (Π! As) :=
    match tyl with +[] => nil_unit_ty | ty +:: tyl' => cons_prod_ty ty (xprod_ty tyl') end.

  Global Instance product_ne {As} : NonExpansive (@xprod_ty As).
  Proof. move=> ???. elim; [done|]=> */=. by f_equiv. Qed.

End product.

Notation "ty * ty'" := (prod_ty ty%T ty'%T) : lrust_type_scope.
Notation ":1" := nil_unit_ty : lrust_type_scope.
Notation "ty :* ty'" := (cons_prod_ty ty%T ty'%T) : lrust_type_scope.
Notation "Π!" := xprod_ty : lrust_type_scope.

Section typing.
  Context `{!typeG Σ}.

  Global Instance prod_lft_morphism {A B C} (T: _ A → _ B) (T': _ → _ C):
    TypeLftMorphism T → TypeLftMorphism T' → TypeLftMorphism (λ ty, T ty * T' ty)%T.
  Proof.
    case=> [α βs E Hα HE|α E Hα HE]; case=> [α' βs' E' Hα' HE'|α' E' Hα' HE'].
    - apply (type_lft_morphism_add _ (α ⊓ α') (βs ++ βs') (E ++ E'))=> ty.
      + rewrite lft_intersect_list_app. iApply lft_equiv_trans.
        { iApply lft_intersect_equiv_proper; [iApply Hα|iApply Hα']. }
        rewrite -!assoc (comm (⊓) (ty_lft ty) (α' ⊓ _)) -!assoc.
        repeat iApply lft_intersect_equiv_proper; try iApply lft_equiv_refl.
        iApply lft_intersect_equiv_idemp.
      + rewrite /= !elctx_interp_app HE HE' big_sepL_app -!assoc.
        iSplit; iIntros "#H"; repeat iDestruct "H" as "[?H]"; iFrame "#".
    - apply (type_lft_morphism_add _ (α ⊓ α') βs (E ++ E'))=>ty.
      + rewrite lft_intersect_list_app -assoc (comm (⊓) α' (ty_lft ty)) assoc.
        iApply lft_intersect_equiv_proper; [iApply Hα|iApply Hα'].
      + rewrite /= !elctx_interp_app HE HE' -!assoc.
        iSplit; iIntros "#H"; repeat iDestruct "H" as "[?H]"; iFrame "#".
    - apply (type_lft_morphism_add _ (α ⊓ α') βs' (E ++ E'))=>ty.
      + rewrite lft_intersect_list_app -assoc.
        iApply lft_intersect_equiv_proper; [iApply Hα|iApply Hα'].
      + by rewrite /= !elctx_interp_app HE HE' -!assoc.
    - apply (type_lft_morphism_const _ (α ⊓ α') (E ++ E'))=>ty.
      + rewrite lft_intersect_list_app.
        iApply lft_intersect_equiv_proper; [iApply Hα|iApply Hα'].
      + by rewrite /= !elctx_interp_app HE HE'.
  Qed.

  Global Instance prod_type_ne {A B C} (T: _ A → _ B) (T': _ → _ C) :
    TypeNonExpansive T → TypeNonExpansive T' → TypeNonExpansive (λ ty, T ty * T' ty)%T.
  Proof. move=> ??. split=>/=; first apply _.
    - move=> *. f_equiv; by apply type_non_expansive_ty_size.
    - move=> *. do 6 f_equiv; by apply type_non_expansive_ty_own.
    - move=> ? ty ty' *. rewrite (type_non_expansive_ty_size (T:=T) ty ty'); [|done].
      f_equiv; by apply type_non_expansive_ty_shr.
  Qed.
  (* TODO : find a way to avoid this duplication. *)
  Global Instance prod_type_contractive {A B C} (T: _ A → _ B) (T': _ → _ C) :
    TypeContractive T → TypeContractive T' → TypeContractive (λ ty, T ty * T' ty)%T.
  Proof. move=> ??. split=>/=; first apply _.
    - move=> *. f_equiv; by apply type_contractive_ty_size.
    - move=> *. do 6 f_equiv; by apply type_contractive_ty_own.
    - move=> ? ty ty' *. rewrite (type_contractive_ty_size (T:=T) ty ty').
      f_equiv; by apply type_contractive_ty_shr.
  Qed.

  Global Instance cons_prod_type_ne {A B C} (T: _ A → _ B) (T': _ → _ C) :
    TypeNonExpansive T → TypeNonExpansive T' → TypeNonExpansive (λ ty, T ty :* T' ty)%T.
  Proof.
    have ->: ((λ ty, T ty :* T' ty) = <{prod_to_cons_prod}> ∘ λ ty, T ty * T' ty)%T
    by done. move=> ??. apply type_ne_ne_compose; apply _.
  Qed.
  Global Instance cons_prod_type_contractive {A B C} (T: _ A → _ B) (T': _ → _ C) :
    TypeContractive T → TypeContractive T' → TypeContractive (λ ty, T ty :* T' ty)%T.
  Proof.
    have ->: ((λ ty, T ty :* T' ty) = <{prod_to_cons_prod}> ∘ λ ty, T ty * T' ty)%T
    by done. move=> ??. apply type_contractive_compose_left; apply _.
  Qed.

  Global Instance xprod_type_ne {A Bs} (T: _ A → _ Bs) :
    ListTypeNonExpansive T → TypeNonExpansive (Π! ∘ T)%T.
  Proof.
    move=> [Tl[->All]]. clear T. dependent induction All.
    { rewrite /happly /hmap /compose. apply _. } by apply cons_prod_type_ne.
  Qed.
  Global Instance xprod_type_contractive {A Bs} (T: _ A → _ Bs) :
    ListTypeContractive T → TypeContractive (Π! ∘ T)%T.
  Proof.
    move=> [Tl[->All]]. clear T. dependent induction All.
    { rewrite /happly /hmap /compose. apply _. } by apply cons_prod_type_contractive.
  Qed.

  Global Instance prod_copy {A B} (ty: _ A) (ty': _ B) :
    Copy ty → Copy ty' → Copy (ty * ty').
  Proof.
    move=> ??. split; [by apply _|]=>/= > ? HF. iIntros "#LFT [Shr Shr'] Na [Tok Tok']".
    iMod (copy_shr_acc with "LFT Shr Na Tok") as (q wl) "(Na & Mt & #Own & Close)";
    first done. { rewrite <-HF. apply shr_locsE_subseteq=>/=. lia. }
    iMod (copy_shr_acc with "LFT Shr' Na Tok'") as (q' wl') "(Na & Mt' & #Own' & Close')";
    first done. { apply subseteq_difference_r. { symmetry. apply shr_locsE_disj. }
      move: HF. rewrite -plus_assoc shr_locsE_shift. set_solver. }
    iDestruct (na_own_acc with "Na") as "[$ ToNa]".
    { rewrite shr_locsE_shift. set_solver. }
    case (Qp_lower_bound q q')=> [q''[?[?[->->]]]].
    iExists q'', (wl ++ wl'). rewrite heap_mapsto_vec_app.
    iDestruct (ty_size_eq with "Own") as ">->".
    iDestruct "Mt" as "[$ Mtr]". iDestruct "Mt'" as "[$ Mtr']".
    iSplitR. { iIntros "!>!>". iExists wl, wl'. iSplit; by [|iSplit]. }
    iIntros "!> Na [Mt Mt']". iDestruct ("ToNa" with "Na") as "Na".
    iMod ("Close'" with "Na [$Mt' $Mtr']") as "[Na $]".
    iApply ("Close" with "Na [$Mt $Mtr]").
  Qed.

  Global Instance prod_send {A B} (ty: _ A) (ty': _ B) :
    Send ty → Send ty' → Send (ty * ty').
  Proof. move=> >/=. by do 6 f_equiv. Qed.
  Global Instance prod_sync {A B} (ty: _ A) (ty': _ B) :
    Sync ty → Sync ty' → Sync (ty * ty').
  Proof. move=> >/=. by f_equiv. Qed.

  Global Instance xprod_copy {As} (tyl: _ As) : ListCopy tyl → Copy (Π! tyl).
  Proof. elim; apply _. Qed.
  Global Instance xprod_send {As} (tyl: _ As) : ListSend tyl → Send (Π! tyl).
  Proof. elim; apply _. Qed.
  Global Instance xprod_sync {As} (tyl: _ As) : ListSync tyl → Sync (Π! tyl).
  Proof. elim; apply _. Qed.

  Lemma prod_subtype {A B A' B'} E L (f: A → A') (g: B → B') ty1 ty2 ty1' ty2' :
    subtype E L f ty1 ty1' → subtype E L g ty2 ty2' →
    subtype E L (prod_map f g) (ty1 * ty2) (ty1' * ty2').
  Proof.
    move=> Sub Sub' ?. iIntros "L". iDestruct (Sub with "L") as "#Sub".
    iDestruct (Sub' with "L") as "#Sub'". iIntros "!> #E".
    iDestruct ("Sub" with "E") as (Eq) "(#InLft & #InOwn & #InShr)".
    iDestruct ("Sub'" with "E") as (?) "(#InLft' & #InOwn' & #InShr')".
    iSplit=>/=. { iPureIntro. by f_equal. } iSplit.
    { rewrite !lft_intersect_list_app. by iApply lft_intersect_mono. }
    iSplit; iModIntro.
    - iIntros "* (%wl & %wl' &->& Own & Own')". iExists wl, wl'.
      iSplit; [done|]. iSplitL "Own"; by [iApply "InOwn"|iApply "InOwn'"].
    - iIntros "* #[??]". rewrite Eq. iSplit; by [iApply "InShr"|iApply "InShr'"].
  Qed.
  Lemma prod_eqtype {A B A' B'} E L (f: A → A') f' (g: B → B') g' ty1 ty2 ty1' ty2' :
    eqtype E L f f' ty1 ty1' → eqtype E L g g' ty2 ty2' →
    eqtype E L (prod_map f g) (prod_map f' g') (ty1 * ty2) (ty1' * ty2').
  Proof. move=> [??][??]. split; by apply prod_subtype. Qed.

  Lemma cons_prod_subtype {A B A' B'} E L (f: A → A') (g: B → B') ty1 ty2 ty1' ty2' :
    subtype E L f ty1 ty1' → subtype E L g ty2 ty2' →
    subtype E L (cons_prod_map f g) (ty1 :* ty2) (ty1' :* ty2').
  Proof.
    move=> ??. eapply subtype_eq. { apply mod_ty_subtype;
    [apply _|by apply prod_subtype]. } { fun_ext. by case. }
  Qed.

  Lemma xprod_subtype {As Bs} E L (tyl: _ As) (tyl': _ Bs) fl :
    subtypel E L tyl tyl' fl → subtype E L (xprod_map fl) (Π! tyl) (Π! tyl').
  Proof.
    move=> Subs. dependent induction Subs; by [|apply cons_prod_subtype].
  Qed.

  Lemma xprod_eqtype {As Bs} E L (tyl: _ As) (tyl': _ Bs) fl gl :
    eqtypel E L tyl tyl' fl gl →
    eqtype E L (xprod_map fl) (xprod_map gl) (Π! tyl) (Π! tyl').
  Proof.
    move=> /eqtypel_subtypel[??]. by split; apply xprod_subtype.
  Qed.

  Lemma prod_ty_assoc {A B C} E L (ty1: _ A) (ty2: _ B) (ty3: _ C) :
    eqtype E L prod_assoc prod_assoc' (ty1 * (ty2 * ty3)) ((ty1 * ty2) * ty3).
  Proof.
    have Eq: ∀vπ: proph (A * (B * C)),
      fst ∘ (fst ∘ (prod_assoc ∘ vπ)) = fst ∘ vπ ∧
      snd ∘ (fst ∘ (prod_assoc ∘ vπ)) = fst ∘ (snd ∘ vπ) ∧
      snd ∘ (prod_assoc ∘ vπ) = snd ∘ (snd ∘ vπ).
    { move=> vπ. split; [|split]; fun_ext=>/= xyz; by case (vπ xyz)=> [?[??]]. }
    apply eqtype_unfold; [apply _|]. iIntros "*_!>_/=". iSplit; [iPureIntro; lia|].
    iSplit; [rewrite (assoc (++)); by iApply lft_equiv_refl|].
    iSplit; iIntros "!>" (vπ) "*"; move: (Eq vπ)=> [->[->->]]; [iSplit|].
    - iIntros "(%wl1 & %&->&?& %wl2 & %wl3 &->&?& Own3)". iExists (wl1 ++ wl2), wl3.
      iSplit; [by rewrite assoc|]. iFrame "Own3". iExists wl1, wl2. by iFrame.
    - iIntros "(%& %wl3 &->& (%wl1 & %wl2 &->& Own1 &?) &?)". iExists wl1, (wl2 ++ wl3).
      iSplit; [by rewrite assoc|]. iFrame "Own1". iExists wl2, wl3. by iFrame.
    - rewrite -assoc shift_loc_assoc_nat. by iApply (bi.iff_refl True%I).
  Qed.

  Lemma prod_ty_left_id {A} E L (ty: _ A) :
    eqtype E L prod_left_id prod_left_id' (() * ty) (ty).
  Proof.
    apply eqtype_unfold; [apply _|]. iIntros "*_!>_/=". iSplit; [done|].
    iSplit; [by iApply lft_equiv_refl|].
    have Eq: ∀vπ: proph (() * A), prod_left_id ∘ vπ = snd ∘ vπ.
    { move=> vπ. fun_ext=> π. simpl. by case (vπ π)=> [[]?]. }
    iSplit; iIntros "!> *"; rewrite Eq.
    - iSplit; [by iDestruct 1 as ([|]?->?) "?"|]. iIntros. iExists [], _. by iFrame.
    - rewrite left_id shift_loc_0. by iApply (bi.iff_refl True%I).
  Qed.

  Lemma prod_ty_right_id {A} E L (ty: _ A) :
    eqtype E L prod_right_id prod_right_id' (ty * ()) (ty).
  Proof.
    apply eqtype_unfold; [apply _|]. iIntros "*_!>_/=".
    rewrite !right_id. iSplit; [done|]. iSplit; [by iApply lft_equiv_refl|].
    have Eq: ∀vπ: proph (A * ()), prod_right_id ∘ vπ = fst ∘ vπ.
    { move=> vπ. fun_ext=> π. simpl. by case (vπ π)=> [?[]]. }
    iSplit; iIntros "!>*"; rewrite Eq; [iSplit|].
    - iDestruct 1 as (?[|]->) "[?%]"; by [rewrite right_id|].
    - iIntros. iExists _, []. rewrite right_id. by iFrame.
    - rewrite right_id. by iApply (bi.iff_refl True%I).
  Qed.

  Lemma xprod_app_prod {As Bs} E L (tyl: _ As) (tyl': _ Bs) :
    eqtype E L psep (curry papp) (Π! (tyl h++ tyl')) (Π! tyl * Π! tyl').
  Proof. elim: tyl=> [|> Eq].
    - eapply eqtype_eq. { eapply eqtype_trans;
      [apply eqtype_symm; apply prod_ty_left_id|]. apply prod_eqtype; [|done].
      apply mod_ty_inout, _. } { done. } { done. }
    - eapply eqtype_eq. { eapply eqtype_trans; [by apply mod_ty_outin, _|].
      eapply eqtype_trans. { eapply prod_eqtype; [reflexivity|apply Eq]. }
      eapply eqtype_trans; [by apply prod_ty_assoc|]. apply prod_eqtype;
      [apply mod_ty_inout, _|done]. } { fun_ext. by case. }
      { fun_ext. by case=> [[??]?]. }
  Qed.

  Lemma uninit_plus_prod E L m n :
    eqtype E L unique unique (↯ (m + n)) (↯ m * ↯ n).
  Proof.
    apply eqtype_unfold; [apply _|]. iIntros "*_!>_". iSplit; [done|].
    iSplit; [iApply lft_equiv_refl|]. iSplit; iIntros "!>*!%"; [|done]. split.
    - move: vl. elim m; [by exists [], vl|]=>/= ? IH [|v?]// [=/IH[wl[wl'[->[??]]]]].
      exists (v :: wl), wl'. split; [done|]. split; [|done]=>/=. by f_equal.
    - move=> [?[?[->[??]]]]. rewrite app_length. by f_equal.
  Qed.

  Lemma prod_outlv_E {A B} (ty: _ A) (ty': _ B) κ :
    ty_outlv_E (ty * ty') κ = ty_outlv_E ty κ ++ ty_outlv_E ty' κ.
  Proof. by rewrite /ty_outlv_E /= fmap_app. Qed.

  Lemma xprod_outlv_E_elctx_sat {As} E L (tyl: _ As) κ:
    elctx_sat E L (tyl_outlv_E tyl κ) → elctx_sat E L (ty_outlv_E (Π! tyl) κ).
  Proof.
    move=> ?. eapply eq_ind; [done|]. rewrite /ty_outlv_E /=.
    elim tyl=>/= [|> IH]; [done|]. by rewrite fmap_app -IH.
  Qed.

End typing.

Global Hint Resolve prod_subtype prod_eqtype xprod_subtype xprod_eqtype
  xprod_outlv_E_elctx_sat : lrust_typing.
