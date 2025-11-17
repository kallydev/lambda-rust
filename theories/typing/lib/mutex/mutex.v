From iris.proofmode Require Import proofmode.
From iris.algebra Require Import auth csum frac agree.
From lrust.lang.lib Require Import memcpy lock.
From lrust.lifetime Require Import na_borrow.
From lrust.typing Require Export type.
From lrust.typing Require Import typing.
Set Default Proof Using "Type".

Implicit Type (𝔄 𝔅: syn_type).

Definition mutexN := lrustN .@ "mutex".

Section mutex.
  Context `{!typeG Σ}.

  (*
    pub struct Mutex<T: ?Sized> {
      // Note that this mutex is in a *box*, not inlined into the struct itself.
      // Once a native mutex has been used once, its address can never change (it
      // can't be moved). This mutex type can be safely moved at any time, so to
      // ensure that the native mutex is used correctly we box the inner lock to
      // give it a constant address.
      inner: Box<sys::Mutex>,
      poison: poison::Flag,
      data: UnsafeCell<T>,
    }
  *)

  Definition mutex_body {𝔄} (ty: type 𝔄) (Φ: pred' 𝔄) (κ: lft)
      (l: loc) (tid: thread_id) : iProp Σ :=
    &{κ} (∃v d, ⌜Φ v⌝ ∗ ⧖(S d) ∗ (l +ₗ 1) ↦∗: ty.(ty_own) v d tid).

  Lemma mutex_body_iff {𝔄 𝔅} f g `{!@Iso 𝔄 𝔅 f g} ty ty' Φ κ l tid :
    □ (∀v d tid vl, ty_own ty v d tid vl ↔ ty_own ty' (f v) d tid vl) -∗
    □ (mutex_body ty Φ κ l tid ↔ mutex_body ty' (Φ ∘ g) κ l tid).
  Proof.
    iIntros "#EqOwn". iApply bor_iff_proper. iIntros "!>!>".
    iSplit; iIntros "(%&%&%& ⧖ &%& ↦ & ty)".
    - iExists (f v), _. iFrame "⧖". iSplitR.
      { iPureIntro => /=. by rewrite semi_iso'. }
      iExists _. iFrame "↦". by iApply "EqOwn".
    - iExists (g v), _. iFrame "⧖ ↦ %".
      iApply "EqOwn". by rewrite semi_iso'.
  Qed.

  Lemma split_mt_mutex {𝔄} Ψ l (Φ: pred' 𝔄) :
    (l ↦∗: λ vl, ∃(b: bool) vl' v d,
      ⌜vl = #b :: vl'⌝ ∗ ⌜Φ v⌝ ∗ ⧖(S d) ∗ Ψ v d vl') ⊣⊢
    (∃ (b: bool) v d, l ↦ #b ∗ ⌜Φ v⌝ ∗ ⧖(S d) ∗ (l +ₗ 1) ↦∗: Ψ v d).
  Proof.
    iSplit.
    - iIntros "(%& ↦ &%&%&%&%&->&%& ⧖ &?)". iExists _, _, _.
      rewrite heap_mapsto_vec_cons. iDestruct "↦" as "[$ ?]". by iFrame.
    - iIntros "(%&%&%& ↦b &%& ⧖ &%& ↦ &?)". iExists (_::_).
      rewrite heap_mapsto_vec_cons. iFrame "↦b ↦". iExists _, _, _, _. by iFrame.
  Qed.

  (* Rust's sync::Mutex<T> *)
  Program Definition mutex {𝔄} (ty: type 𝔄) : type (predₛ 𝔄) := {|
      ty_size := 1 + ty.(ty_size);  ty_lfts := ty.(ty_lfts);  ty_E := ty.(ty_E);
      ty_own Φ _ tid vl := ∃ (b: bool) vl' (v: 𝔄) d,
        ⌜vl = #b :: vl'⌝ ∗ ⌜Φ v⌝ ∗ ⧖(S d) ∗ ty.(ty_own) v d tid vl';
      ty_shr Φ _ κ tid l := ∃κ', κ ⊑ κ' ∗ κ' ⊑ ty_lft ty ∗
        &at{κ, mutexN} (lock_proto l (mutex_body ty Φ κ' l tid));
    |}%I.
  Next Obligation.
    iIntros "* (%&%&%&%&->&_&_& ty) /=". rewrite ty_size_eq.
    by iDestruct "ty" as %->.
  Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation.
    iIntros "* #? (%&#?&?&?)". iExists _.
    iSplit; [|iSplit; [done|]]; by [iApply lft_incl_trans|iApply at_bor_shorten].
  Qed.
  Next Obligation.
    iIntros (??? Φ) "*% #LFT #In Bor κ !>".
    iApply step_fupdN_full_intro. rewrite split_mt_mutex.
    iMod (bor_acc_cons with "LFT Bor κ") as "[(%&%& big) ToBor]"; [done|].
    iMod (bi.later_exist_except_0 with "big") as (?) "(↦b & >% & >⧖ & ↦ty)".
    iMod ("ToBor" $! ((∃b: bool, l ↦ #b) ∗
      ∃v d, ⌜Φ v⌝ ∗ ⧖(S d) ∗ (l +ₗ 1) ↦∗: ty.(ty_own) v d tid)%I
      with "[] [↦b ⧖ ↦ty]") as "[Bor κ]".
    { iIntros "!> big !>!>". iDestruct "big" as "[[% ↦b] (%&%&%& ⧖ &%& ↦ &?)]".
      iExists _, v0, d0. iFrame "↦b ⧖". iSplit; [done|]. iFrame. }
    { iNext. iSplitL "↦b"; [by iExists _|]. iFrame "% ∗". }
    iMod (bor_sep with "LFT Bor") as "[Borb Borty]"; [done|]. clear b.
    iMod (bor_acc_cons with "LFT Borb κ") as "[>(%b & ↦b) ToBorb]"; [done|].
    iMod (lock_proto_create with "↦b [Borty]") as "Proto".
    { case b; [done|]. by iExact "Borty". }
    iMod ("ToBorb" with "[] Proto") as "[Bor $]".
    { iIntros "!> Proto !>!>".
      iDestruct (lock_proto_destroy with "Proto") as (?) "[? _]". by iExists _. }
    iExists _. iMod (bor_share with "Bor") as "$"; [solve_ndisj|].
    iFrame "In". iApply lft_incl_refl.
  Qed.

  Global Instance mutex_ne {𝔄} : NonExpansive (@mutex 𝔄).
  Proof. rewrite /mutex /mutex_body. solve_ne_type. Qed.

  Global Instance mutex_type_ne {𝔄} : TypeNonExpansive (@mutex 𝔄).
  Proof.
    split; [by apply type_lft_morphism_id_like|by move=>/= ??->|..].
    - move=>/= *. by do 11 f_equiv.
    - move=>/= *. do 4 f_equiv. { by apply equiv_dist, lft_incl_equiv_proper_r. }
      rewrite /mutex_body. do 12 (f_contractive || f_equiv). eapply dist_later_dist_lt; [|done]. lia.
  Qed.

  Global Instance mutex_send {𝔄} (ty: type 𝔄) : Send ty → Send (mutex ty).
  Proof. move=> ?>/=. by do 11 f_equiv. Qed.

  Global Instance mutex_sync {𝔄} (ty: type 𝔄) : Send ty → Sync (mutex ty).
  Proof. move=> ?>/=. rewrite /mutex_body. by do 16 f_equiv. Qed.

  (* In order to prove [mutex_resolve] with a non-trivial postcondition,
    we need to modify the model of [resolve] to use [⧖d] inside [ty_own] *)
  Lemma mutex_resolve {𝔄} (ty: type 𝔄) E L : resolve E L (mutex ty) (const (const True)).
  Proof. apply resolve_just. Qed.

  Lemma mutex_subtype {𝔄 𝔅} f g `{!@Iso 𝔄 𝔅 f g} ty ty' E L :
    eqtype E L ty ty' f g → subtype E L (mutex ty) (mutex ty') (.∘ g).
  Proof.
    move=> /eqtype_unfold Eq ?. iIntros "L". iDestruct (Eq with "L") as "#Eq".
    iIntros "!> E". iDestruct ("Eq" with "E") as "(%EqSz & [#? #?] & #EqOwn &_)".
    iSplit; [by rewrite/= EqSz|]. iSplit; [done|]. iSplit; iIntros "!> *".
    - iDestruct 1 as (??????) "(⧖ & ty)". iExists _, _, (f _), _.
      iSplit; [done|]. iFrame "⧖". iSplitR "ty"; [|by iApply "EqOwn"].
      by simpl; rewrite semi_iso'.
    - iDestruct 1 as (?) "(In & #In' & At)". iExists _.
      iFrame "In". iSplit; [by iApply lft_incl_trans|].
      iApply (at_bor_iff with "[] At"). iNext. iApply lock_proto_iff_proper.
      by iApply mutex_body_iff.
  Qed.
  Lemma mutex_eqtype {𝔄 𝔅} f g `{!@Iso 𝔄 𝔅 f g} ty ty' E L :
    eqtype E L ty ty' f g → eqtype E L (mutex ty) (mutex ty') (.∘ g) (.∘ f).
  Proof. move=> [??]. split; by (eapply mutex_subtype; [split; apply _|]). Qed.

  (* Rust's Mutex::new *)
  Definition mutex_new {𝔄} (ty: type 𝔄) : val :=
    fn: ["x"] :=
      let: "m" := new [ #(mutex ty).(ty_size)] in
      "m" +ₗ #1 <-{ty.(ty_size)} !"x";;
      mklock_unlocked ["m" +ₗ #0];;
      delete [ #ty.(ty_size); "x"];; return: ["m"].

  Lemma mutex_new_type {𝔄} Φ (ty: type 𝔄) :
    typed_val (mutex_new ty)
      ((fn(∅; ty) → mutex ty)
        (λ _ post '-[a], Φ a ∧ post Φ)) tt.
  Proof.
    eapply type_fn; [apply _|]=> _ ??[x[]]. simpl_subst.
    iIntros (?[?[]]?) "_ _ #PROPH _ _ Na L C /=[x _] #Obs".
    rewrite tctx_hasty_val. iDestruct "x" as ([|]) "[#⧖ box]"=>//.
    case x as [[|x|]|]=>//=. iDestruct "box" as "[(%& >↦x & ty) †x]".
    wp_apply wp_new; [done..|]. iIntros (?) "[†m ↦m]".
    iDestruct (ty_size_eq with "ty") as %Szvl.
    rewrite Nat2Z.id /= heap_mapsto_vec_cons. iDestruct "↦m" as "[↦b ↦m]". wp_let.
    wp_op. wp_apply (wp_memcpy with "[$↦m $↦x]"); [by rewrite repeat_length|lia|].
    iIntros "[↦m ↦x]". wp_seq. wp_op. rewrite shift_loc_0. wp_rec. wp_write.
    wp_apply (wp_delete with "[$↦x †x]"); [lia| |]. { by rewrite freeable_sz_full Szvl. }
    iIntros "_". do 3 wp_seq. rewrite cctx_interp_singleton.
    iMod (proph_obs_sat with "PROPH Obs") as (?) "[% _]"; [ done |].
    iApply ("C" $! [# #_] -[Φ] with "Na L [-] []"); last first.
    { by iApply proph_obs_impl; [|done]=>/= ?[_ ?]. }
    rewrite/= right_id (tctx_hasty_val #_). iExists _. iSplitR; [by iApply "⧖"|].
    rewrite/= freeable_sz_full. iFrame "†m". iNext. rewrite split_mt_mutex.
    iExists _, _, _. iFrame "↦b ⧖".
    iSplit; [done |]. iExists _. iFrame.
  Qed.

  (* Rust's Mutex::into_inner *)
  Definition mutex_into_inner {𝔄} (ty: type 𝔄) : val :=
    fn: ["m"] :=
      let: "x" := new [ #ty.(ty_size)] in
      "x" <-{ty.(ty_size)} !("m" +ₗ #1);;
      delete [ #(mutex ty).(ty_size); "m"];; return: ["x"].

  Lemma mutex_into_inner_type {𝔄} (ty: type 𝔄) :
    typed_val (mutex_into_inner ty)
      ((fn(∅; mutex ty) → ty)
        (λ _ post '-[Φ], ∀a: 𝔄, Φ a → post a)) tt.
  Proof.
    eapply type_fn; [apply _|]=>/= _ ??[m[]]. simpl_subst.
    iIntros (?[?[]]?) "_ _ _ _ _ Na L C /=[m _] #?". rewrite tctx_hasty_val.
    iDestruct "m" as ([|]) "[_ box]"=>//. case m as [[|m|]|]=>//=.
    rewrite split_mt_mutex. iDestruct "box" as "[↦mtx †m]".
    wp_apply wp_new; [lia|done|]. rewrite Nat2Z.id. iIntros (?) "[†x ↦x]".
    wp_let. iDestruct "↦mtx" as (???) "(↦b & % & ⧖ & ↦mty)".
    iDestruct "↦mty" as (?) "(↦m & ty)".
    iDestruct (ty_size_eq with "ty") as %Szvl. wp_op.
    wp_apply (wp_memcpy with "[$↦x $↦m]"); [|lia|]. { by rewrite repeat_length. }
    iIntros "[↦x ↦m]". wp_seq. wp_apply (wp_delete (_::_) with "[↦b ↦m †m]"); swap 1 2.
    { rewrite heap_mapsto_vec_cons freeable_sz_full -Szvl. iFrame. } { simpl. lia. }
    iIntros "_". do 3 wp_seq. rewrite cctx_interp_singleton.
    iApply ("C" $! [# #_] -[_] with "Na L [-]"); last first.
    { iApply proph_obs_impl; [|done]=>/= ? Imp. by apply Imp. }
    rewrite/= right_id (tctx_hasty_val #_). iExists _. iFrame "⧖".
    rewrite/= freeable_sz_full. iFrame "†x". iNext. iExists _. iFrame.
  Qed.

  (* Rust's Mutex::get_mut *)
  Definition mutex_get_uniq: val :=
    fn: ["m"] :=
      let: "m'" := !"m" in
      "m" <- ("m'" +ₗ #1);;
      return: ["m"].

  (* The final invariant of [&uniq{α} (mutex ty)] should be trivial,
    because [&uniq{α} ty] does not restrict the target value *)
  Lemma mutex_get_uniq_type {𝔄} (ty: type 𝔄) :
    typed_val mutex_get_uniq
      ((fn<α>(∅; &uniq{α} (mutex ty)) → &uniq{α} ty)
        (λ π post '-[(Φ, i)], ∀ (a: 𝔄) i', Φ a →
           @read_proph (predₛ 𝔄) i π = const True → post (a, i'))) tt.
  Proof.
    eapply type_fn; [apply _|]=>/= α ??[m[]]. simpl_subst.
    iIntros (?[v[]]?) "LFT TIME #PROPH UNIQ E Na L C /=[m _] Obs".
    rewrite tctx_hasty_val. iDestruct "m" as ([|]) "[_ box]"=>//.
    case m as [[|m|]|]=>//=. rewrite split_mt_uniq_bor.
    iDestruct "box" as "[(#In &%&%& %ξi &>[% %Eq1]& ↦ & Vo & Bor) †m]".
    move: Eq. set ξ := PrVar _ ξi=> Eq. wp_read. setoid_rewrite split_mt_mutex.
    iMod (lctx_lft_alive_tok α with "E L") as (?) "(α & L & ToL)"; [solve_typing..|].
    iMod (bor_acc_cons with "LFT Bor α") as "[big ToBor]"; [done|]. wp_let.
    iDestruct "big" as (??) "(_& Pc &%&%a& % & ↦b &%& #⧖ & ↦ty)".
    iDestruct (uniq_agree with "Vo Pc") as %[Eq2 _].
    rewrite const_inj in Eq2; subst.
    wp_op. wp_bind (_ <- _)%E.
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|].
    wp_write. iIntros "#⧖S". do 3 wp_seq.
    iMod (uniq_preresolve ξ [] (const (const True)) 1%Qp with "PROPH Vo Pc []")
      as "(Obs' &_& ToPc)"; [done..|]. iCombine "Obs' Obs" as "#Obs"=>/=.
    iMod (uniq_intro (const a) with "PROPH UNIQ") as (ζj) "[Vo' Pc']"; [done|].
    set ζ := PrVar _ ζj.
    iMod ("ToBor" with "[↦b ToPc] [↦ty Pc']") as "[Bor α]"; last first.
    - rewrite cctx_interp_singleton. iMod ("ToL" with "α L") as "L".
      iApply ("C" $! [# #_] -[(a, ζj)] with "Na L [-] []"); last first.
      { iApply proph_obs_impl; [|done]=>/= π.
        case v eqn:Heq =>/= [[? Imp]]. by apply Imp. }
      rewrite/= right_id (tctx_hasty_val #_). iExists _. iFrame "⧖S".
      rewrite/= freeable_sz_full. iFrame "†m". iNext. rewrite split_mt_uniq_bor.
      iFrame "In". iExists _, _, _. by iFrame.
    - iNext. iExists _, _. by iFrame.
    - iIntros "!> big !>!>". iDestruct "big" as (??) "(⧖' &_& $)". iFrame "⧖ ⧖' ↦b".
      iApply "ToPc". iApply proph_eqz_refl.
  Qed.
End mutex.

Global Hint Resolve mutex_resolve mutex_subtype mutex_eqtype
  : lrust_typing.
