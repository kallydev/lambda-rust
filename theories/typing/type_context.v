From iris.proofmode Require Import proofmode.
From lrust.typing Require Import type lft_contexts.
Set Default Proof Using "Type".

Implicit Type (𝔄 𝔅: syn_type) (𝔄b 𝔅b ℭb: syn_typeb).
Implicit Type (𝔄l 𝔅l: syn_typel) (𝔄bl 𝔅bl: syn_typebl).

Definition path := expr.
Bind Scope expr_scope with path.

Inductive tctx_elt `{!typeG Σ} : syn_typeb → Type :=
| TCtx_hasty: ∀ {𝔄} (p: path) (ty: type 𝔄), tctx_elt (𝔄, false)
| TCtx_blocked: ∀ {𝔄} (p: path) (κ: lft) (ty: type 𝔄), tctx_elt (𝔄, true).

Definition tctx_elt_type 𝔄b : Type :=
  if snd 𝔄b then proph (fst 𝔄b) else fst 𝔄b.

Notation tctx := (hlist tctx_elt).

Notation "p ◁ ty" := (TCtx_hasty p ty%T) (at level 55).
Notation "p ◁{ κ } ty" := (TCtx_blocked p κ ty%T)
   (at level 55, format "p  ◁{ κ }  ty").

(* [pred] is used by [Nat] *)
Notation pred' A := (A → Prop) (only parsing).
Notation predₛ 𝔄 := (𝔄 → Propₛ)%ST.

Global Instance pred'_equiv A : Equiv (pred' A) :=
  pointwise_relation _ (↔).

Notation predl 𝔄l := (pred' (plist of_syn_type 𝔄l)).
Notation predl_trans 𝔄l 𝔅l := (predl 𝔅l → predl 𝔄l).
Notation predl_trans' 𝔄l 𝔅 := (pred' 𝔅 → predl 𝔄l).

Global Instance predl_trans_equiv {𝔄l 𝔅l} : Equiv (predl_trans 𝔄l 𝔅l) :=
  pointwise_relation _ (≡).
Global Instance predl_trans'_equiv 𝔄l 𝔅 : Equiv (predl_trans' 𝔄l 𝔅) :=
  pointwise_relation _ (≡).

Notation predbl 𝔄bl := (pred' (plist tctx_elt_type 𝔄bl)).
Notation predbl_trans 𝔄bl 𝔅bl := (predbl 𝔅bl → predbl 𝔄bl).
Notation predbl_trans' 𝔄bl 𝔅 := (pred' 𝔅 → predbl 𝔄bl).

Global Instance predbl_trans_equiv {𝔄bl 𝔅bl} : Equiv (predbl_trans 𝔄bl 𝔅bl) :=
  pointwise_relation _ (≡).
Global Instance predbl_trans'_equiv 𝔄bl 𝔅 : Equiv (predbl_trans' 𝔄bl 𝔅) :=
  pointwise_relation _ (≡).


Definition trans_app {𝔄bl 𝔅bl ℭbl 𝔇bl}
    (tr: proph (predbl_trans 𝔄bl 𝔅bl)) (tr': proph (predbl_trans ℭbl 𝔇bl)):
  proph (predbl_trans (𝔄bl ++ ℭbl) (𝔅bl ++ 𝔇bl)) :=
    λ π post acl,
      let '(al, cl) := psep acl in tr π (λ bl, tr' π (λ dl, post (bl -++ dl)) cl) al.

Global Instance trans_app_proper {𝔄bl 𝔅bl ℭbl 𝔇bl} tr tr' :
  Proper ((≡) ==> (≡) ==> (≡)) tr →
  Proper ((≡) ==> (≡) ==> (≡)) tr' →
  Proper ((≡) ==> (≡) ==> (≡)) (@trans_app 𝔄bl 𝔅bl ℭbl 𝔇bl tr tr').
Proof.
  intros Htr Htr' ????; unfold trans_app.

  intros ???. apply Htr; [ done |].
  intros ?. apply Htr'; [ done |].
  by intros ?.
Qed.

Global Instance const_id_proper {𝔄bl} :
  Proper ((≡) ==> (≡) ==> (≡)) (λ (_ : proph_asn) (x : predbl 𝔄bl), x).
Proof. by intros ????. Qed.

Definition trans_lower {𝔄bl 𝔅bl ℭbl} (tr: proph (predbl_trans 𝔄bl 𝔅bl))
  : proph (predbl_trans (ℭbl ++ 𝔄bl) (ℭbl ++ 𝔅bl)) := λ π post cal,
  let '(cl, al) := psep cal in tr π (λ bl, post (cl -++ bl)) al.

Definition trans_upper {𝔄bl 𝔅bl ℭbl} (tr: proph (predbl_trans 𝔄bl 𝔅bl))
  : proph (predbl_trans (𝔄bl ++ ℭbl) (𝔅bl ++ ℭbl)) := λ π post acl,
  let '(al, cl) := psep acl in tr π (λ bl, post (bl -++ cl)) al.

Definition trans_tail {ℭb 𝔄bl 𝔅bl} (tr: proph (predbl_trans 𝔄bl 𝔅bl))
  : proph (predbl_trans (ℭb :: 𝔄bl) (ℭb :: 𝔅bl)) :=
  λ π post '(c -:: al), tr π (λ bl, post (c -:: bl)) al.

Section type_context.
  Context `{!typeG Σ}.

  Fixpoint eval_path (p: path) : option val := match p with
    | BinOp OffsetOp e (#(LitInt n))%E => match eval_path e with
        Some #(LitLoc l) => Some #(l +ₗ n) | _ => None end
    | e => to_val e end.

  Lemma eval_path_of_val (v: val) : eval_path v = Some v.
  Proof. case v; [done|]=>/= *. by rewrite (decide_True_pi _). Qed.

  Lemma wp_eval_path E p v :
    eval_path p = Some v → ⊢ WP p @ E {{ v', ⌜v' = v⌝ }}.
  Proof.
    move: v. elim: p=>//.
    - move=> > [=] ?. by iApply wp_value.
    - move=> > ?? /of_to_val ?. by iApply wp_value.
    - case=>// e Wp. case=>//. case=>//= ?. move: Wp.
      case (eval_path e)=>//. case=>//. case=>// ? Wp _ ?[=<-].
      wp_bind e. iApply wp_wand; [by iApply Wp|]. iIntros. subst. by wp_op.
  Qed.

  Lemma eval_path_closed p v : eval_path p = Some v → Closed [] p.
  Proof.
    move: v. elim p=>//.
    - move=> >. rewrite /eval_path=> /of_to_val <-. apply is_closed_of_val.
    - case=>// e IH. case=>//. case=>//= ? _. move: IH. case (eval_path e)=>//.
      case=>//. case=>// ? IH ? _. move: (IH _ eq_refl). apply _.
  Qed.

  (** Type Context Element Interpretation *)

  Definition tctx_elt_interp {𝔄b} (tid: thread_id) (t: tctx_elt 𝔄b) :=
    match t in tctx_elt 𝔄b return tctx_elt_type 𝔄b → iProp Σ with
    | p ◁ ty => λ vπ, ∃v d, ⌜eval_path p = Some v⌝ ∗ ⧖d ∗ ty.(ty_own) vπ d tid [v]
    | p ◁{κ} ty => λ vπ, ∃v, ⌜eval_path p = Some v⌝ ∗
                       ([†κ] ={⊤}=∗ ∃ vππ d, (▷|={⊤}=> ⟨π, vπ π = vππ⟩) ∗ ⧖d ∗ ty.(ty_own) vππ d tid [v])
    end%I.

  (* Block tctx_elt_interp from reducing with simpl when t is a constructor. *)
  Global Arguments tctx_elt_interp : simpl never.
End type_context.

(** Type Context Interpretation *)
Notation tctx_interp tid :=
  (big_sepHL_1 (λ 𝔄b t vπ, tctx_elt_interp (𝔄b := 𝔄b) tid t vπ)).

Section lemmas.
  Context `{!typeG Σ}.

  Lemma tctx_hasty_val {𝔄} (v: val) (ty: type 𝔄) vπ tid :
    tctx_elt_interp tid (v ◁ ty) vπ ⊣⊢ ∃d, ⧖d ∗ ty.(ty_own) vπ d tid [v].
  Proof.
    rewrite /tctx_elt_interp eval_path_of_val. iSplit.
    - iIntros "H". iDestruct "H" as (??[=->]) "[??]". iExists _. iFrame.
    - iDestruct 1 as (d) "[??]". iExists _, _. by iFrame.
  Qed.

  Lemma tctx_elt_interp_hasty_path {𝔄} p1 p2 (ty: type 𝔄) tid vπ :
    eval_path p1 = eval_path p2 →
    tctx_elt_interp tid (p1 ◁ ty) vπ ⊣⊢ tctx_elt_interp tid (p2 ◁ ty) vπ.
  Proof. move=> Hp. rewrite /tctx_elt_interp. by setoid_rewrite Hp. Qed.

  Lemma tctx_hasty_val' {𝔄} tid p v (ty: type 𝔄) vπ:
    Some v = eval_path p →
    tctx_elt_interp tid (p ◁ ty) vπ ⊣⊢ ∃d, ⧖d ∗ ty.(ty_own) vπ d tid [v].
  Proof.
    move=> ?. rewrite -tctx_hasty_val. apply tctx_elt_interp_hasty_path.
    by rewrite eval_path_of_val.
  Qed.

  Lemma wp_hasty {𝔄} E tid p (ty: type 𝔄) vπ Φ :
    tctx_elt_interp tid (p ◁ ty) vπ -∗
    (∀v d, ⌜Some v = eval_path p⌝ -∗ ⧖d -∗ ty.(ty_own) vπ d tid [v] -∗ Φ v) -∗
    WP p @ E {{ Φ }}.
  Proof.
    iIntros "(%&%&%&#?&?) ToΦ". iApply (wp_wand with "[]"); [by iApply wp_eval_path|].
    iIntros (?->). by iApply "ToΦ".
  Qed.

  Lemma closed_hasty {𝔄} tid p (ty: type 𝔄) vπ :
    tctx_elt_interp tid (p ◁ ty) vπ -∗ ⌜Closed [] p⌝.
  Proof. iIntros "(%&%&%&_)!%". by eapply eval_path_closed. Qed.

  (** resolving a Type Context *)

  Definition resolve_tctx {𝔄bl} (E: elctx) (L: llctx) (T: tctx 𝔄bl)
    (Φ: plist _ 𝔄bl → proph Prop → proph Prop) : Prop :=
    ∀F q tid vπl, ↑lftN ∪ ↑prophN ⊆ F → lft_ctx -∗ proph_ctx -∗
      elctx_interp E -∗ llctx_interp L q -∗ tctx_interp tid T vπl ={F}=∗
        ∃d, ⧖d ∗ |={F}▷=>^d |={F}=>
          ⟨π, ∀φ, Φ vπl φ π → φ π⟩ ∗ llctx_interp L q.

  Lemma resolve_tctx_just {𝔄bl} E L (T: tctx 𝔄bl) : resolve_tctx E L T (const id).
  Proof.
    move=> *. iMod persistent_time_receipt_0 as "⧖". iIntros "_ _ _ $ _!>". iExists _.
    iFrame "⧖". iApply step_fupdN_full_intro. by iApply proph_obs_true=>/= ?.
  Qed.

  Lemma resolve_tctx_nil E L : resolve_tctx E L +[] (const id).
  Proof. apply resolve_tctx_just. Qed.

  Lemma resolve_tctx_cons_hasty {𝔄 𝔅bl} E L p (ty: type 𝔄) Φ (T: tctx 𝔅bl) Ψ :
    resolve E L ty Φ → resolve_tctx E L T Ψ →
    resolve_tctx E L (p ◁ ty +:: T) (λ '(a -:: bl) φ π, Φ a π → Ψ bl φ π).
  Proof.
    iIntros (Rslv Rslv' ???[??]?) "#LFT #PROPH #E [L L₊] /=[(%&%&_& ⧖ & ty) T]".
    iMod (Rslv with "LFT PROPH E L ty") as "ToObs"; [done|].
    iMod (Rslv' with "LFT PROPH E L₊ T") as (?) "[⧖' ToObs']"; [done|].
    iCombine "⧖ ⧖'" as "⧖". iCombine "ToObs ToObs'" as "ToObs".
    iExists _. iFrame "⧖". iApply (step_fupdN_wand with "ToObs").
    iIntros "!> [>[Obs $] >[Obs' $]] !>". iCombine "Obs Obs'" as "?".
    iApply proph_obs_impl; [|done]=>/= ?[? Imp]? Imp'. by apply Imp, Imp'.
  Qed.

  Lemma resolve_tctx_cons_just {𝔄b 𝔅bl} E L (t: tctx_elt 𝔄b) (T: tctx 𝔅bl) Φ :
    resolve_tctx E L T Φ → resolve_tctx E L (t +:: T) (λ '(_ -:: bl), Φ bl).
  Proof.
    iIntros (Rslv ???[??]?) "LFT PROPH E L /=[_ T]".
    by iApply (Rslv with "LFT PROPH E L T").
  Qed.

  Lemma resolve_tctx_cons_just_hasty {𝔄 𝔅bl} E L p (ty: type 𝔄) (T: tctx 𝔅bl) Φ :
    resolve E L ty (const (const True)) → resolve_tctx E L T Φ →
    resolve_tctx E L (p ◁ ty +:: T) (λ '(_ -:: bl), Φ bl).
  Proof. move=> ?. apply resolve_tctx_cons_just. Qed.

  Lemma resolve_tctx_cons_just_blocked {𝔄 𝔅bl} E L p κ (ty: type 𝔄) (T: tctx 𝔅bl) Φ :
    resolve_tctx E L T Φ → resolve_tctx E L (p ◁{κ} ty +:: T) (λ '(_ -:: bl), Φ bl).
  Proof. apply resolve_tctx_cons_just. Qed.

  (** Type Context Inclusion *)
  Definition tctx_incl {𝔄bl 𝔅bl} (E: elctx) (L: llctx) (T: tctx 𝔄bl) (T': tctx 𝔅bl)
    (tr: proph (predbl_trans 𝔄bl 𝔅bl)) : Prop :=
    Proper ((≡) ==> (≡) ==> (≡)) tr ∧
    ∀q tid vπl postπ,
      lft_ctx -∗ proph_ctx -∗ uniq_ctx -∗ elctx_interp E -∗ llctx_interp L q -∗
      tctx_interp tid T vπl -∗ ⟨π, tr π (postπ π) vπl⟩
      ={⊤}=∗
      ∃vπl', llctx_interp L q ∗ tctx_interp tid T' vπl' ∗ ⟨π, postπ π vπl'⟩.

  Lemma tctx_incl_impl {𝔄bl 𝔅bl} (T: tctx 𝔄bl) (T': tctx 𝔅bl)
                       (tr tr': proph (predbl_trans 𝔄bl 𝔅bl)) E L :
    tctx_incl E L T T' tr' → (∀post vl π, tr π post vl → tr' π post vl) →
    Proper ((≡) ==> (≡) ==> (≡)) tr →
    tctx_incl E L T T' tr.
  Proof.
    move=> [? In] Imp. split; [done|].
    iIntros (????) "LFT PROPH UNIQ E L T #Obs".
    iMod (In with "LFT PROPH UNIQ E L T []") as "$"; [|done].
    iApply proph_obs_impl; [|done]=>/= ?. apply Imp.
  Qed.

  Lemma tctx_incl_ext {𝔄bl 𝔅bl} (T: tctx 𝔄bl) (T': tctx 𝔅bl) tr tr' E L :
    tctx_incl E L T T' tr' → (∀post vl π, tr post vl π ↔ tr' post vl π) →
    tctx_incl E L T T' tr.
  Proof.
    intros In Eq.
    eapply tctx_incl_impl; [done| |].
    - intros ???.
      by rewrite Eq.
    - intros ???????.
      rewrite !Eq.
      by apply In.
 Qed.

  Lemma tctx_incl_refl {𝔄bl} (T: tctx 𝔄bl) E L : tctx_incl E L T T (const id).
  Proof.
    * split; [ apply _ |].
    intros ?? vπl ?; iIntros.
    iExists vπl.
    by iFrame.
  Qed.

  Lemma tctx_incl_trans {𝔄bl 𝔅bl ℭbl} tr tr' (T1: tctx 𝔄bl) (T2: tctx 𝔅bl) (T3: tctx ℭbl) E L :
    tctx_incl E L T1 T2 tr → tctx_incl E L T2 T3 tr' → tctx_incl E L T1 T3 (λ π, (tr π) ∘ (tr' π)).
  Proof.
    move=> In In'. split.
    { intros ???. by eapply compose_proper; [apply In|apply In']. }
    iIntros "* #LFT #PROPH #UNIQ #E L T Obs".
    destruct In as [? In]. destruct In' as [? In'].
    iMod (In with "LFT PROPH UNIQ E L T Obs") as (?) "(L & T & Obs)".
    iMod (In' with "LFT PROPH UNIQ E L T Obs") as (vπl'') "(?&?&?)".
    iExists vπl''. by iFrame.
  Qed.

  Lemma tctx_incl_app {𝔄bl 𝔅bl ℭbl 𝔇bl}
    (T1: tctx 𝔄bl) (T1': tctx 𝔅bl) (T2: tctx ℭbl) (T2': tctx 𝔇bl) tr tr' E L :
    tctx_incl E L T1 T1' tr → tctx_incl E L T2 T2' tr' →
    tctx_incl E L (T1 h++ T2) (T1' h++ T2') (trans_app tr tr').
  Proof.
    move=> [? In1] [? In2]. split; [apply _|].
    move=>?? vπl ?. move: (papp_ex vπl)=> [?[?->]].
    iIntros "#LFT #PROPH #UNIQ #E L [T1 T2] Obs".
    iMod (In1 with "LFT PROPH UNIQ E L T1 [Obs]") as (wπl) "(L & T1' & Obs)".
    { iApply proph_obs_eq; [|done]=> ?.
      by rewrite /trans_app papp_sepl papp_sepr. }
    iMod (In2 with "LFT PROPH UNIQ E L T2 Obs") as (wπl') "(L & T2' &?)".
    iExists (wπl -++ wπl'). iFrame "L T1' T2'".
    by iApply proph_obs_eq.
  Qed.

  Lemma tctx_incl_frame_l {𝔄bl 𝔅bl ℭbl} (T: tctx 𝔄bl) (T': tctx 𝔅bl) (Tf: tctx ℭbl) tr E L :
    tctx_incl E L T T' tr → tctx_incl E L (Tf h++ T) (Tf h++ T') (trans_lower tr).
  Proof.
    move=> ?. eapply tctx_incl_ext.
    { apply tctx_incl_app; [|done]. apply tctx_incl_refl. }
    done.
  Qed.

  Lemma tctx_incl_frame_r {𝔄bl 𝔅bl ℭbl} (T: tctx 𝔄bl) (T': tctx 𝔅bl) (Tf: tctx ℭbl) tr E L :
    tctx_incl E L T T' tr → tctx_incl E L (T h++ Tf) (T' h++ Tf) (trans_upper tr).
  Proof.
    move=> ?. eapply tctx_incl_ext.
    { apply tctx_incl_app; [done|]. apply tctx_incl_refl. }
    done.
  Qed.

  Lemma tctx_incl_tail {𝔄b 𝔄bl 𝔅bl} (t: tctx_elt 𝔄b) (T1: tctx 𝔄bl) (T2: tctx 𝔅bl) tr E L :
    tctx_incl E L T1 T2 tr → tctx_incl E L (t +:: T1) (t +:: T2) (trans_tail tr).
  Proof.
    move=> ?. eapply tctx_incl_ext. { by apply (tctx_incl_frame_l _ _ +[_]). }
    by move=> ??[??].
  Qed.

  Lemma tctx_incl_swap {𝔄b 𝔅b 𝔄bl} (t: tctx_elt 𝔄b) (t': tctx_elt 𝔅b) (T: tctx 𝔄bl) E L :
    tctx_incl E L (t +:: t' +:: T) (t' +:: t +:: T)
      (λ _ post '(a -:: b -:: al), post (b -:: a -:: al)).
  Proof.
    split; [by intros ?????? [? [? ?]]|].
    iIntros (??(vπ & vπ' & wπl)?) "_ _ _ _ $ (?&?&?) ?!>".
    iExists (vπ' -:: vπ -:: wπl). iFrame.
  Qed.

  Lemma tctx_incl_resolve_head {𝔄b 𝔅bl} (t: tctx_elt 𝔄b) (T: tctx 𝔅bl) E L :
    tctx_incl E L (t +:: T) T (λ _ post '(_ -:: bl), post bl).
  Proof.
    split; [by intros ?????? [? ?]|].
    iIntros (??[??]?) "_ _ _ _ $ [_ T] ? !>". iExists _. by iFrame "T".
  Qed.

  Lemma tctx_incl_resolve_lower {𝔄bl 𝔅bl} (T: tctx 𝔄bl) (T': tctx 𝔅bl) E L :
    tctx_incl E L (T h++ T') T (λ _ post abl, post (psepl abl)).
  Proof.
    split; [by intros ???????|].
    move=> ?? abπl ?. move: (papp_ex abπl)=> [aπl[?->]].
    iIntros "_ _ _ _ $ [T _] ? !>". iExists aπl. iFrame "T".
    iApply proph_obs_eq; [|done]=> ?. by rewrite/= papp_sepl.
  Qed.

  Definition tctx_equiv {𝔄bl} (T T': tctx 𝔄bl) : Prop :=
    ∀E L, tctx_incl E L T T' (const id) ∧ tctx_incl E L T' T (const id).

  Lemma get_tctx_equiv {𝔄bl} (T T': tctx 𝔄bl) :
    (∀tid vπl, tctx_interp tid T vπl ⊣⊢ tctx_interp tid T' vπl) → tctx_equiv T T'.
  Proof.
    move=> Eq ??; split; (split; [apply _|]);
      iIntros (????) "_ _ _ _ $ T Obs !>"; iExists _; rewrite Eq; iFrame.
  Qed.

  Lemma copy_tctx_incl {𝔄 𝔄bl} (ty: type 𝔄) `{!Copy ty} (T: tctx 𝔄bl) p E L :
    tctx_incl E L (p ◁ ty +:: T) (p ◁ ty +:: p ◁ ty +:: T)
      (λ _ post '(a -:: al), post (a -:: a -:: al)).
  Proof.
    split; [by intros ?????? [??]|].
    iIntros (??[vπ wπl]?) "_ _ _ _ $ /=[#? T] Obs !>".
    iExists (vπ -:: vπ -:: wπl). iFrame "Obs T". by iSplit.
  Qed.

  Lemma tctx_to_shift_loc_0 {𝔄 𝔅bl} (ty: type 𝔄) p (T: tctx 𝔅bl) E L :
    JustLoc ty → tctx_incl E L (p ◁ ty +:: T) (p +ₗ #0 ◁ ty +:: T) (const id).
  Proof.
    intros JLoc. split; [apply _|].
    - iIntros (??[??]?) "_ _ _ _ $ /=[(%&%& %Ev & ⧖ & ty) T] Obs !>".
      iExists (_-::_). iDestruct (JLoc with "ty") as %[?[=->]]. iFrame "T Obs".
      iExists _, _. iFrame "⧖ ty". by rewrite/= Ev shift_loc_0.
  Qed.

  Lemma tctx_of_shift_loc_0 {𝔄 𝔅bl} (ty: type 𝔄) p (T: tctx 𝔅bl) E L :
    tctx_incl E L (p +ₗ #0 ◁ ty +:: T) (p ◁ ty +:: T) (const id).
  Proof.
    split; [apply _|]. iIntros (??[??]?) "_ _ _ _ $ /=[(%&%& %Ev & ⧖ty) T] Obs !>".
    iExists (_-::_). iFrame "T Obs". iExists _, _. iFrame "⧖ty". iPureIntro.
    move: Ev=>/=. case (eval_path p)=>//. (do 2 case=>//)=> ?. by rewrite shift_loc_0.
  Qed.

  Lemma tctx_shift_loc_assoc {𝔄 𝔅bl} (ty: type 𝔄) p (T: tctx 𝔅bl) (z z': Z) :
    tctx_equiv (p +ₗ #z +ₗ #z' ◁ ty +:: T) (p +ₗ #(z + z') ◁ ty +:: T).
  Proof.
    apply get_tctx_equiv=>/= ?[??]. f_equiv.
    rewrite tctx_elt_interp_hasty_path; [done|]=>/=. case (eval_path p)=>//.
    (do 2 case=>//)=> ?. by rewrite shift_loc_assoc.
  Qed.

  Lemma subtype_tctx_incl {𝔄 𝔅 𝔄bl} ty ty' (f: 𝔄 → 𝔅) (T: tctx 𝔄bl) p E L :
    subtype E L ty ty' f →
    tctx_incl E L (p ◁ ty +:: T) (p ◁ ty' +:: T)
      (λ _ post '(a -:: al), post (f a -:: al)).
  Proof.
    intros Sub. split; [by intros ?????? [??]|].
    iIntros (??[vπ wπl]?) "#LFT _ _ E L /=[(%v & %d &%&?& ty) T] Obs /=".
    iDestruct (Sub with "L E") as "#(_ & _ & #InOwn & _)". iModIntro.
    iExists (f vπ -:: wπl). iFrame "L T Obs". iExists v, d.
    do 2 (iSplit; [done|]). by iApply "InOwn".
  Qed.

  Lemma subtype_tctx_incl_blocked {𝔄 𝔅 𝔄bl} (ty : type 𝔄) (ty' : type 𝔅)
                                  `{!Inj (=) (=) f}  κ κ' (T: tctx 𝔄bl) p E L :
    subtype E L ty ty' f → lctx_lft_incl E L κ κ' →
    tctx_incl E L (p ◁{κ} ty +:: T) (p ◁{κ'} ty' +:: T)
      (λ _ post '(a -:: al), post (f ∘ a -:: al)).
  Proof.
    intros Sub InLft. split; [by intros ?????? [??]|].
    iIntros (??[vπ wπl]?) "#LFT _ _ E L /=[(%v &%& Toty) T] Obs".
    iDestruct (Sub with "L E") as "#(_&_& #InOwn &_)".
    iDestruct (InLft with "L E") as "#κ⊑κ'". iModIntro. iExists (f ∘ vπ -:: wπl).
    iFrame "L Obs T". iExists v. iSplit; [done|]. iIntros "†κ'".
    iMod (lft_incl_dead with "κ⊑κ' †κ'") as "†κ"; [done|].
    iMod ("Toty" with "†κ") as (vππ d) "(Obs & ⧖ & ty)". iModIntro.
    iExists (f vππ), d. iFrame "⧖".
    iSplitL "Obs"; [| by iApply "InOwn" ].
    by iApply proph_obs_impl; [| done ] => ? <-.
  Qed.

  (* Extracting from a type context. *)

  Definition tctx_extract_elt {𝔄b 𝔄bl 𝔅bl} E L (t: tctx_elt 𝔄b)
    (T: tctx 𝔄bl) (T': tctx 𝔅bl) (tr: proph (predbl_trans 𝔄bl (𝔄b :: 𝔅bl))) : Prop :=
    tctx_incl E L T (t +:: T') tr.

  Lemma tctx_extract_elt_further {𝔄b 𝔅b 𝔄bl 𝔅bl}
    (t: tctx_elt 𝔄b) (t': tctx_elt 𝔅b) (T: tctx 𝔄bl) (T': tctx 𝔅bl) tr E L :
    tctx_extract_elt E L t T T' tr →
    tctx_extract_elt E L t (t' +:: T) (t' +:: T')
      (λ π post '(b -:: al), tr π (λ '(a -:: bl), post (a -:: b -:: bl)) al).
  Proof.
    move=> ?. eapply tctx_incl_ext.
    { eapply tctx_incl_trans; by [eapply tctx_incl_tail|apply tctx_incl_swap]. }
    move=> ??[??]/=. f_equal.
  Qed.

  Lemma tctx_extract_elt_here_copy {𝔄 𝔅 𝔄bl} ty ty' (f: 𝔅 → 𝔄) (T: tctx 𝔄bl) p p' E L :
    p = p' → Copy ty' → subtype E L ty' ty f →
    tctx_extract_elt E L (p ◁ ty) (p' ◁ ty' +:: T) (p' ◁ ty' +:: T)
      (λ _ post '(b -:: al), post (f b -:: b -:: al)).
  Proof.
    move=> ->??. eapply tctx_incl_ext.
    { by eapply tctx_incl_trans; [apply copy_tctx_incl|apply subtype_tctx_incl]. }
    by move=> ??[??].
  Qed.

  Lemma tctx_extract_elt_here_exact {𝔄b 𝔄bl} (t: tctx_elt 𝔄b) (T: tctx 𝔄bl) E L :
    tctx_extract_elt E L t (t +:: T) T (const id).
  Proof. apply tctx_incl_refl. Qed.

  Lemma tctx_extract_elt_here {𝔄 𝔅 𝔄bl} ty ty' (f: 𝔅 → 𝔄) (T: tctx 𝔄bl) p E L :
    subtype E L ty' ty f →
    tctx_extract_elt E L (p ◁ ty) (p ◁ ty' +:: T) T
      (λ _ post '(b -:: al), post (f b -:: al)).
  Proof.
    move=> ?. eapply tctx_incl_ext; [by apply subtype_tctx_incl|]. by move=> ??[??].
  Qed.

  Definition tctx_extract_ctx {𝔄bl 𝔅bl ℭbl} E L (T: tctx 𝔄bl)
    (T1: tctx 𝔅bl) (T2: tctx ℭbl) (tr: proph (predbl_trans 𝔅bl (𝔄bl ++ ℭbl))) : Prop :=
    tctx_incl E L T1 (T h++ T2) tr.

  Lemma tctx_extract_ctx_eq {𝔄bl 𝔅bl ℭbl} tr tr' E L
                            (T: tctx 𝔄bl) (T1: tctx 𝔅bl) (T2: tctx ℭbl) :
    tctx_extract_ctx E L T T1 T2 tr' → tr = tr' → tctx_extract_ctx E L T T1 T2 tr.
  Proof. by move=> ?->. Qed.

  Lemma tctx_extract_ctx_nil {𝔄bl} (T: tctx 𝔄bl) E L :
    tctx_extract_ctx E L +[] T T (const id).
  Proof. apply tctx_incl_refl. Qed.

  Lemma tctx_extract_ctx_elt {𝔄b 𝔄bl 𝔅bl ℭbl 𝔇bl}
      (t: tctx_elt 𝔄b) (T: tctx 𝔄bl) (T1: tctx 𝔅bl) (T2: tctx ℭbl) (T3: tctx 𝔇bl)
      tr tr' E L :
    tctx_extract_elt E L t T1 T2 tr → tctx_extract_ctx E L T T2 T3 tr' →
    tctx_extract_ctx E L (t +:: T) T1 T3 (λ π, (tr π) ∘ (trans_tail tr' π)).
  Proof. move=> ??. eapply tctx_incl_trans; by [|apply tctx_incl_tail]. Qed.

  Lemma tctx_extract_ctx_incl {𝔄bl 𝔅bl ℭbl} (T: tctx 𝔄bl) (T': tctx 𝔅bl) (Tx: tctx ℭbl) tr E L :
    tctx_extract_ctx E L T' T Tx tr →
    tctx_incl E L T T' (λ π post, tr π (λ bcl, post (psepl bcl))).
  Proof.
    move=> Ex. eapply tctx_incl_ext.
    { eapply tctx_incl_trans; [apply Ex|apply tctx_incl_resolve_lower]. }
    done.
  Qed.

  (** resolveing for Unblocking *)

  (* [κ] is a dummy parameter for automation *)
  Definition resolve_unblock_tctx {𝔄bl 𝔅bl} (E: elctx) (L: llctx) (κ: lft)
      (T: tctx 𝔄bl) (T': tctx 𝔅bl) (tr: proph (predbl_trans 𝔄bl 𝔅bl)) : Prop :=
    ∀q tid vπl (postπ: proph (predbl 𝔅bl)), lft_ctx -∗ proph_ctx -∗ elctx_interp E -∗ llctx_interp L q -∗
      tctx_interp tid T vπl -∗ ⟨π, tr π (postπ π) vπl⟩ ={⊤}=∗
        ∃d vπl', ⧖d ∗ |={⊤}▷=>^d |={⊤}=>
          llctx_interp L q ∗ tctx_interp tid T' vπl' ∗ ⟨π, postπ π vπl'⟩.

  Lemma resolve_unblock_tctx_impl {𝔄bl 𝔅bl} (tr tr': proph (predbl_trans 𝔄bl 𝔅bl)) T T' E L κ :
    resolve_unblock_tctx E L κ T T' tr' → (∀π post al, tr π post al → tr' π post al) →
    resolve_unblock_tctx E L κ T T' tr.
  Proof.
    iIntros (RslvU Imp ????) "LFT PROPH E L T Obs".
    iApply (RslvU with "LFT PROPH E L T [Obs]").
    iApply proph_obs_impl; [|done]=>/= ?. apply Imp.
  Qed.

  Lemma resolve_unblock_tctx_nil κ E L : resolve_unblock_tctx E L κ +[] +[] (const id).
  Proof.
    iIntros (??[]?) "/= _ _ _ $ _ $". iMod persistent_time_receipt_0 as "⧖".
    iExists 0%nat. by iFrame "⧖".
  Qed.

  Lemma resolve_unblock_tctx_cons_resolve {𝔄 𝔅bl ℭbl} (ty: type 𝔄) p Φ
      (T: tctx 𝔅bl) (T': tctx ℭbl) tr κ E L :
    κ ∈ ty_lfts ty → resolve' E L ty Φ → resolve_unblock_tctx E L κ T T' tr →
    resolve_unblock_tctx E L κ (p ◁ ty +:: T) T'
      (λ π post '(a -:: bl), tr π (λ cl, Φ π a (post cl)) bl).
  Proof.
    iIntros (_ Rslv RslvU ??[vπ ?]?)
      "#LFT #PROPH #E [L L₊] /=[(%& %d &_& ⧖ & ty) T] Obs".
    iMod (Rslv with "LFT PROPH E L₊ ty") as "Upd"; [done|].
    iMod (RslvU with "LFT PROPH E L T Obs") as (? vπl') "[⧖' Upd']".
    iCombine "Upd Upd'" as "Upd". iCombine "⧖ ⧖'" as "⧖".
    iExists _, vπl'. iFrame "⧖". iApply (step_fupdN_wand with "Upd").
    iIntros "!> [>[Obs $] >($&$& Obs')]". iCombine "Obs Obs'" as "?".
    iApply proph_obs_impl; [|done]=>/= ?[Imp ?]. by apply Imp.
  Qed.

  Lemma resolve_unblock_tctx_cons_keep {𝔄b 𝔅bl ℭbl} (t: tctx_elt 𝔄b)
      (T: tctx 𝔅bl) (T': tctx ℭbl) tr κ E L :
    resolve_unblock_tctx E L κ T T' tr →
    resolve_unblock_tctx E L κ (t +:: T) (t +:: T') (trans_tail tr).
  Proof.
    iIntros (RslvU ??[vπ ?]?) "LFT PROPH E L /=[t T] Obs".
    iMod (RslvU with "LFT PROPH E L T Obs") as (d vπl') "[⧖ Upd]". iModIntro.
    iExists d, (vπ -:: vπl'). iFrame "⧖". iApply (step_fupdN_wand with "Upd").
    iIntros ">($&$&?) !>". iFrame.
  Qed.

  (** Unblocking a Type Context *)

  Definition unblock_tctx {𝔄bl 𝔄bl'} (E: elctx) (L: llctx) (κ: lft)
      (T: tctx 𝔄bl) (T': tctx 𝔄bl') (f: proph (plist _ 𝔄bl → plist _ 𝔄bl')) : Prop :=
    ∀q tid vπl, lft_ctx -∗ elctx_interp E -∗ llctx_interp L q -∗ [†κ] -∗
      tctx_interp tid T vπl ={⊤}=∗ ∃d vπl', ⧖d ∗ |={⊤}▷=> |={⊤}▷=>^d |={⊤}=>
        llctx_interp L q ∗ tctx_interp tid T' vπl' ∗ ⟨π, f π vπl = vπl'⟩.

  Lemma unblock_tctx_nil κ E L : unblock_tctx E L κ +[] +[] (λ _, id).
  Proof.
    iIntros (??[]) "_ _ $ _ _". iMod persistent_time_receipt_0 as "⧖". iExists 0%nat, -[].
    iIntros "{$⧖}!>!>!>!>!>". iSplit; [done|]. by iApply proph_obs_true.
  Qed.

  Lemma unblock_tctx_cons_unblock {𝔄 𝔄bl 𝔄bl'} p (ty: type 𝔄) (T: tctx 𝔄bl) (T': tctx 𝔄bl') f κ E L :
    lctx_lft_alive E L (ty_lft ty) → unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (p ◁{κ} ty +:: T) (p ◁ ty +:: T')
      (λ π '(vπ -:: vπl), vπ π -:: f π vπl).
  Proof.
    iIntros (Alv Un ??[??]) "#LFT #E [L L'] #†κ /=[(%v &%& Upd) T]".
    iMod ("Upd" with "†κ") as (vππ dp) "(Obs & #⧖dp & ty)".
    iMod (Un with "LFT E L †κ T") as (dT vπl') "[⧖dT >ToT']".
    iMod (Alv with "E L'") as (?) "[lft ToL']"; [done|].
    iExists dT, (vππ -:: vπl'). iFrame. iIntros "!>!>!>". iMod "ToT'".
    iModIntro. iApply (step_fupdN_wand with "ToT'"). iMod "Obs".
    iIntros ">($ & $ & Obs')". iMod ("ToL'" with "lft") as "$".
    iModIntro. iCombine "Obs Obs'" as "Obs". iFrame "% #".
    by iApply proph_obs_impl; [| done ] => ? /= [->->].
  Qed.

  Lemma unblock_tctx_cons_just {𝔄b 𝔄bl 𝔄bl'} (t: tctx_elt 𝔄b) (T: tctx 𝔄bl) (T': tctx 𝔄bl') κ E L f :
    unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (t +:: T) (t +:: T') (λ π '(vπ -:: vπl), vπ -:: f π vπl).
  Proof.
    iIntros (Un ??[vπ ?]) "LFT E L †κ /=[t T]".
    iMod (Un with "LFT E L †κ T") as (d vππ) "[⧖ Upd]". iModIntro.
    iExists d, (vπ -:: vππ). iFrame "⧖". iApply (step_fupdN_wand with "Upd").
    iIntros "!> >($&$&?) !>". iFrame.
    by iApply proph_obs_impl; [| done ] => ? /= ->.
  Qed.

  Lemma unblock_tctx_cons_just_hasty {𝔄 𝔄bl 𝔄bl'} p (ty: type 𝔄) (T: tctx 𝔄bl) (T': tctx 𝔄bl') κ E L f :
    unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (p ◁ ty +:: T) (p ◁ ty +:: T')
      (λ π '(vπ -:: vπl), vπ -:: f π vπl).
  Proof. apply unblock_tctx_cons_just. Qed.

  Lemma unblock_tctx_cons_just_blocked {𝔄 𝔄bl 𝔄bl'} p (ty: type 𝔄) (T: tctx 𝔄bl) (T': tctx 𝔄bl') κ κ' E L f :
    κ ≠ κ' → unblock_tctx E L κ T T' f →
    unblock_tctx E L κ (p ◁{κ'} ty +:: T) (p ◁{κ'} ty +:: T')
        (λ π '(vπ -:: vπl), vπ -:: f π vπl).
  Proof. move=> ?. apply unblock_tctx_cons_just. Qed.
End lemmas.

Ltac solve_extract :=
  eapply tctx_extract_ctx_eq; [solve_typing|];
  rewrite /trans_tail /compose /=; by reflexivity.

Ltac solve_resolve_unblock :=
  eapply resolve_unblock_tctx_impl; [solve_typing|]=> ???;
  rewrite /trans_tail /=; by exact id.

Global Hint Resolve resolve_tctx_nil : lrust_typing.
(* Mysteriously, registering [resolve_tctx_cons_*] with [Global Hint Resolve]
  does not help automation in some situations,
  but the following hints let automation work *)
Global Hint Extern 10 (resolve_tctx _ _ _ _) =>
  simple apply resolve_tctx_cons_hasty : lrust_typing.
Global Hint Extern 0 (resolve_tctx _ _ _ _) =>
  simple apply resolve_tctx_cons_just_hasty : lrust_typing.
Global Hint Extern 0 (resolve_tctx _ _ _ _) =>
  simple apply resolve_tctx_cons_just_blocked : lrust_typing.

Global Hint Resolve tctx_extract_elt_here_copy | 1 : lrust_typing.
Global Hint Resolve tctx_extract_elt_here_exact | 2 : lrust_typing.
Global Hint Resolve tctx_extract_elt_here | 20 : lrust_typing.
(* We need [eapply] to use [tctx_extract_elt_further] *)
Global Hint Extern 50 (tctx_extract_elt _ _ _ _ _ _) =>
  eapply tctx_extract_elt_further : lrust_typing.

Global Hint Resolve tctx_extract_ctx_nil tctx_extract_ctx_elt
  tctx_extract_ctx_incl : lrust_typing.

Global Hint Resolve resolve_unblock_tctx_nil resolve_unblock_tctx_cons_resolve
  : lrust_typing.
Global Hint Resolve resolve_unblock_tctx_cons_keep | 20 : lrust_typing.

Global Hint Resolve unblock_tctx_nil unblock_tctx_cons_unblock
  unblock_tctx_cons_just_hasty unblock_tctx_cons_just_blocked : lrust_typing.

Global Hint Opaque resolve_tctx tctx_incl tctx_extract_elt tctx_extract_ctx
  resolve_unblock_tctx unblock_tctx : lrust_typing.
