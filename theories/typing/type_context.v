From iris.proofmode Require Import tactics.
From lrust.typing Require Import type lft_contexts.
Set Default Proof Using "Type".

Inductive bor_kind : Type :=
| Owned | Uniq (κ : lft) | Shr (κ : lft).

Inductive tytree `{!typeG Σ} : Type :=
| Tt_type (ty : type)
| Tt_blocked (κ : lft) (ty : type)
| Tt_deref (b : bor_kind) (t : tytree)
| Tt_prod2 (t1 : tytree) (t2 : tytree).

Notation "◁ ty" := (Tt_type ty%list%T) (at level 70).
Notation "◁{ κ } ty" := (Tt_blocked κ ty) (at level 70, format "◁{ κ }  ty").
Notation "!{ b } t" := (Tt_deref b t) (at level 70, format "!{ b } t").
Notation "[ t1 , t2 ]" := (Tt_prod2 t1 t2) (at level 70, format "[ t1 , t2 ]").

Inductive tctx_elt `{!typeG Σ} : Type :=
| TCtx_val (v : list val) (ty : type)
| TCtx_loc (l : loc) (t : tytree).

Notation tctx := (list tctx_elt).

Notation "p ◁ᵥ ty" := (TCtx_val p ty%list%T) (at level 70).
Notation "p ◁ₗ ty" := (TCtx_loc p ty%list%T) (at level 70).

Section type_context.
  Context `{!typeG Σ}.
  Implicit Types T : tctx.

  Definition min_borrow (b1 : bor_kind) (b2 : bor_kind) :=
    match b1,b2 with
    | Owned, b2 => b2
    | b1, Owned => b1
    | Uniq κ, Uniq κ' => Uniq (κ ⊓ κ')
    | Uniq κ, Shr κ' => Shr (κ ⊓ κ')
    | Shr κ, Uniq κ' => Shr (κ ⊓ κ')
    | Shr κ, Shr κ' => Shr (κ ⊓ κ')
    end.

  Definition ty_borrow (ty : type) (b : bor_kind) (tid : thread_id) (l : loc) : iProp Σ :=
    match b with
    | Owned => ty.(ty_own_place) tid l
    | Uniq κ => &{κ}(ty.(ty_own_place) tid l)
    | Shr κ => ty.(ty_shr) κ tid l
    end%I.

  Fixpoint tytree_size (t : tytree) : nat :=
    match t with
    | ◁ ty | ◁{_}ty => ty.(ty_size)
    | !{b}t => 1%nat
    | [t1,t2] => t1.(tytree_size) + t2.(tytree_size)
    end.

  Definition freeable (l : loc) (sz : nat) : iProp Σ := († l … sz ∨ ⌜Z.of_nat sz = 0⌝)%I.

  Fixpoint tytree_interp (tid : thread_id) (l : loc) (b : bor_kind) (t : tytree) : iProp Σ :=
    match t with
    | ◁ ty => ty.(ty_borrow) b tid l
    | ◁{κ} ty => [†κ] ={⊤}=∗ ▷ ty.(ty_borrow) b tid l
    (* TODO: the exists of the location should probably be inside the borrow *)
    | !{b'}t => ∃ (l' : loc),
       tytree_interp tid l' (min_borrow b b') t ∗
         match b with
         | Owned => l↦#l' ∗ freeable l t.(tytree_size)
         | Uniq κ => &{κ} (l↦#l')
         | Shr κ => &frac{κ}(λ q, l↦{q} #l')
         end
    | [t1,t2] => tytree_interp tid l b t1 ∗ tytree_interp tid (l +ₗ tytree_size t1) b t2
    end%I.
  Global Arguments tytree_interp : simpl never.

  (** Type context element *)
  Definition tctx_elt_interp (tid : thread_id) (x : tctx_elt) : iProp Σ :=
    match x with
    | vl ◁ᵥ ty => ty.(ty_own_val) tid vl
    | l ◁ₗ t => tytree_interp tid l Owned t ∗ freeable l t.(tytree_size)
    end%I.

  (* Block tctx_elt_interp from reducing with simpl when x is a constructor. *)
  Global Arguments tctx_elt_interp : simpl never.

  (** Type context *)
  Definition tctx_interp (tid : thread_id) (T : tctx) : iProp Σ :=
    ([∗ list] x ∈ T, tctx_elt_interp tid x)%I.

  Global Instance tctx_interp_permut tid:
    Proper ((≡ₚ) ==> (⊣⊢)) (tctx_interp tid).
  Proof. intros ???. by apply big_opL_permutation. Qed.

  Lemma tctx_interp_cons tid x T :
    tctx_interp tid (x :: T) ≡ (tctx_elt_interp tid x ∗ tctx_interp tid T)%I.
  Proof. done. Qed.

  Lemma tctx_interp_app tid T1 T2 :
    tctx_interp tid (T1 ++ T2) ≡ (tctx_interp tid T1 ∗ tctx_interp tid T2)%I.
  Proof. rewrite /tctx_interp big_sepL_app //. Qed.

  Definition tctx_interp_nil tid :
    tctx_interp tid [] = True%I := eq_refl _.

  Lemma tctx_interp_singleton tid x :
    tctx_interp tid [x] ≡ tctx_elt_interp tid x.
  Proof. rewrite /tctx_interp /= right_id //. Qed.

  (** Copy typing contexts *)
  Class CopyC (T : tctx) :=
    copyc_persistent tid : Persistent (tctx_interp tid T).
  Global Existing Instances copyc_persistent.

  Global Instance tctx_nil_copy : CopyC [].
  Proof. rewrite /CopyC. apply _. Qed.

  Global Instance tctx_ty_copy T p ty :
    CopyC T → CopyVal ty → CopyC ((p ◁ᵥ ty) :: T).
  Proof. intros ???. rewrite tctx_interp_cons. apply _. Qed.

  (** Send typing contexts *)
  Class SendC (T : tctx) :=
    sendc_change_tid tid1 tid2 : tctx_interp tid1 T -∗ tctx_interp tid2 T.

  Global Instance tctx_nil_send : SendC [].
  Proof. done. Qed.

  Global Instance tctx_ty_send T p ty :
    SendC T → Send ty → SendC ((p ◁ₗ ◁ ty) :: T).
  Proof.
    iIntros (HT Hty ??). rewrite !tctx_interp_cons.
    iIntros "[Hty HT]". iSplitR "HT".
    - iDestruct "Hty" as "[Hty Hf]". iFrame.
      by iApply send_place_change_tid.
    - by iApply HT.
  Qed.

  (** Type context inclusion *)
  Definition tctx_incl (E : elctx) (L : llctx) (T1 T2 : tctx): Prop :=
    ∀ tid q2, lft_ctx -∗ elctx_interp E -∗ llctx_interp L q2 -∗
              tctx_interp tid T1 ={⊤}=∗ llctx_interp L q2 ∗ tctx_interp tid T2.
  Global Instance : ∀ E L, RewriteRelation (tctx_incl E L) := {}.

  Global Instance tctx_incl_preorder E L : PreOrder (tctx_incl E L).
  Proof.
    split.
    - by iIntros (???) "_ _ $ $".
    - iIntros (??? H1 H2 ??) "#LFT #HE HL H".
      iMod (H1 with "LFT HE HL H") as "(HL & H)".
      by iMod (H2 with "LFT HE HL H") as "($ & $)".
  Qed.

  Lemma contains_tctx_incl E L T1 T2 : T1 ⊆+ T2 → tctx_incl E L T2 T1.
  Proof.
    rewrite /tctx_incl. iIntros (Hc ??) "_ _ $ H". by iApply big_sepL_submseteq.
  Qed.

  Global Instance tctx_incl_app E L :
    Proper (tctx_incl E L ==> tctx_incl E L ==> tctx_incl E L) app.
  Proof.
    intros ?? Hincl1 ?? Hincl2 ??. rewrite /tctx_interp !big_sepL_app.
    iIntros "#LFT #HE HL [H1 H2]".
    iMod (Hincl1 with "LFT HE HL H1") as "(HL & $)".
    iApply (Hincl2 with "LFT HE HL H2").
  Qed.
  Global Instance tctx_incl_cons E L x :
    Proper (tctx_incl E L ==> tctx_incl E L) (cons x).
  Proof. by apply (tctx_incl_app E L [_] [_]). Qed.

  Lemma tctx_incl_frame_l {E L} T T1 T2 :
    tctx_incl E L T1 T2 → tctx_incl E L (T++T1) (T++T2).
  Proof. by apply tctx_incl_app. Qed.
  Lemma tctx_incl_frame_r {E L} T T1 T2 :
    tctx_incl E L T1 T2 → tctx_incl E L (T1++T) (T2++T).
  Proof. by intros; apply tctx_incl_app. Qed.

  Lemma copy_tctx_incl E L p ty :
    CopyVal ty → tctx_incl E L [p ◁ᵥ ty] [p ◁ᵥ ty; p ◁ᵥ ty].
  Proof. iIntros (???) "_ _ $ * [#$ $] //". Qed.

  Lemma copy_elem_of_tctx_incl E L T vl `{!CopyVal ty} :
    vl ◁ᵥ ty ∈ T → tctx_incl E L T ((vl ◁ᵥ ty) :: T).
  Proof.
    remember (vl ◁ᵥ ty). induction 1 as [|???? IH]; subst.
    - apply (tctx_incl_frame_r _ [_] [_;_]), copy_tctx_incl, _.
    - etrans. by apply (tctx_incl_frame_l [_]), IH, reflexivity.
      apply contains_tctx_incl, submseteq_swap.
  Qed.

  (* Lemma subtype_tctx_incl E L p ty1 ty2 : *)
  (*   subtype E L ty1 ty2 → tctx_incl E L [p ◁ ty1] [p ◁ ty2]. *)
  (* Proof. *)
  (*   iIntros (Hst ??) "#LFT #HE HL [H _]". *)
  (*   iDestruct "H" as (v) "[% [? ?]]". *)
  (*   iDestruct (Hst with "HL [$]") as (->) "#(#Hp & _)". *)
  (*   iFrame "HL". iApply big_sepL_singleton. iExists _. iFrame "%∗". by iApply "Hp". *)
  (* Qed. *)

  (* Extracting from a type context. *)

  Definition tctx_extract_val E L p ty T T' : Prop :=
    tctx_incl E L T ((p ◁ᵥ ty)::T').
  Lemma tctx_extract_val_further E L p ty T T' x :
    tctx_extract_val E L p ty T T' →
    tctx_extract_val E L p ty (x::T) (x::T').
  Proof. unfold tctx_extract_val=>->. apply contains_tctx_incl, submseteq_swap. Qed.
  (* TODO: add a special val subtype here? *)
  Lemma tctx_extract_val_here_copy E L p1 p2 ty T :
    p1 = p2 → CopyVal ty →
    tctx_extract_val E L p1 ty ((p2 ◁ᵥ ty)::T) ((p2 ◁ᵥ ty)::T).
  Proof.
    intros -> ??. apply (tctx_incl_frame_r _ [_] [_;_]).
    etrans; first by apply copy_tctx_incl, _.
    by apply (tctx_incl_frame_r _ [_] [_]).
  Qed.
  Lemma tctx_extract_val_here E L p1 p2 ty T :
    p1 = p2 → tctx_extract_val E L p1 ty ((p2 ◁ᵥ ty)::T) T.
  Proof.
    intros -> ?. by apply (tctx_incl_frame_r _ [_] [_]).
  Qed.

  (* Definition tctx_extract_hasty E L p ty T T' : Prop := *)
  (*   tctx_incl E L T ((p ◁ ty)::T'). *)
  (* Lemma tctx_extract_hasty_further E L p ty T T' x : *)
  (*   tctx_extract_hasty E L p ty T T' → *)
  (*   tctx_extract_hasty E L p ty (x::T) (x::T'). *)
  (* Proof. unfold tctx_extract_hasty=>->. apply contains_tctx_incl, submseteq_swap. Qed. *)
  (* Lemma tctx_extract_hasty_here E L p1 p2 ty ty' T : *)
  (*   p1 = p2 → subtype E L ty ty' → tctx_extract_hasty E L p1 ty' ((p2 ◁ ty)::T) T. *)
  (* Proof. *)
  (*   intros -> ?. by apply (tctx_incl_frame_r _ [_] [_]), subtype_tctx_incl. *)
  (* Qed. *)
  (* Lemma tctx_extract_hasty_here_eq E L p1 p2 ty T : *)
  (*   p1 = p2 → tctx_extract_hasty E L p1 ty ((p2 ◁ ty)::T) T. *)
  (* Proof. intros ->. by apply tctx_extract_hasty_here. Qed. *)

  (* Definition tctx_extract_blocked E L p κ ty T T' : Prop := *)
  (*   tctx_incl E L T ((p ◁{κ} ty)::T'). *)
  (* Lemma tctx_extract_blocked_cons E L p κ ty T T' x : *)
  (*   tctx_extract_blocked E L p κ ty T T' → *)
  (*   tctx_extract_blocked E L p κ ty (x::T) (x::T'). *)
  (* Proof. *)
  (*   move=> /(tctx_incl_frame_l [x]) /= Hincl. rewrite /tctx_extract_blocked. *)
  (*   etrans; first done. apply contains_tctx_incl, submseteq_swap. *)
  (* Qed. *)
  (* Lemma tctx_extract_blocked_here E L p κ ty T : *)
  (*   tctx_extract_blocked E L p κ ty ((p ◁{κ} ty)::T) T. *)
  (* Proof. intros. by apply (tctx_incl_frame_r _ [_] [_]). Qed. *)

  Definition tctx_extract_ctx E L T T1 T2 : Prop :=
    tctx_incl E L T1 (T++T2).
  Lemma tctx_extract_ctx_nil E L T:
    tctx_extract_ctx E L [] T T.
  Proof. by unfold tctx_extract_ctx. Qed.
  Lemma tctx_extract_ctx_val E L T T1 T2 T3 p ty:
    tctx_extract_val E L p ty T1 T2 → tctx_extract_ctx E L T T2 T3 →
    tctx_extract_ctx E L ((p ◁ᵥ ty)::T) T1 T3.
  Proof. unfold tctx_extract_ctx, tctx_extract_val=>->->//. Qed.
  (* Lemma tctx_extract_ctx_hasty E L T T1 T2 T3 p ty: *)
  (*   tctx_extract_hasty E L p ty T1 T2 → tctx_extract_ctx E L T T2 T3 → *)
  (*   tctx_extract_ctx E L ((p ◁ ty)::T) T1 T3. *)
  (* Proof. unfold tctx_extract_ctx, tctx_extract_hasty=>->->//. Qed. *)
  (* Lemma tctx_extract_ctx_blocked E L T T1 T2 T3 p κ ty: *)
  (*   tctx_extract_blocked E L p κ ty T1 T2 → tctx_extract_ctx E L T T2 T3 → *)
  (*   tctx_extract_ctx E L ((p ◁{κ} ty)::T) T1 T3. *)
  (* Proof. unfold tctx_extract_ctx, tctx_extract_blocked=>->->//. Qed. *)

  Lemma tctx_extract_ctx_incl E L T T' T0:
    tctx_extract_ctx E L T' T T0 →
    tctx_incl E L T T'.
  Proof.
    unfold tctx_extract_ctx=>->.
      by apply contains_tctx_incl, submseteq_inserts_r.
  Qed.

  (* Unblocking a type context. *)
  (* TODO : That would be great if this could also remove all the
     instances mentionning the lifetime in question.
     E.g., if [p ◁ &uniq{κ} ty] should be removed, because this is now
     useless. *)

  Class UnblockTctx (κ : lft) (T1 T2 : tctx) : Prop :=
    unblock_tctx : ∀ tid, [†κ] -∗ tctx_interp tid T1 ={⊤}=∗ ▷ tctx_interp tid T2.

  Class UnblockTyTree (κ : lft) (t1 t2 : tytree) : Prop := {
     unblock_tytree : ∀ tid l b, [†κ] -∗ tytree_interp tid l b t1 ={⊤}=∗ ▷ tytree_interp tid l b t2;
     unblock_tytree_sz : t1.(tytree_size) = t2.(tytree_size)
  }.

  Global Instance unblock_tctx_nil κ : UnblockTctx κ [] [].
  Proof. by iIntros (tid) "_ $". Qed.

  Global Instance unblock_tctx_cons_unblock T1 T2 p κ t1 t2 :
    UnblockTctx κ T1 T2 →
    UnblockTyTree κ t1 t2 →
    UnblockTctx κ ((p ◁ₗ t1)::T1) ((p ◁ₗ t2)::T2).
  Proof.
    iIntros (H12 Ht tid) "#H†". rewrite !tctx_interp_cons.
    iIntros "[[H Hsz] HT1]".
    iMod (H12 with "H† HT1") as "$".
    iSplitR "Hsz"; last by rewrite unblock_tytree_sz.
    by iApply unblock_tytree.
  Qed.

  Global Instance unblock_tctx_cons κ T1 T2 x :
    UnblockTctx κ T1 T2 → UnblockTctx κ (x::T1) (x::T2) | 100.
  Proof.
    iIntros (H12 tid) "#H†". rewrite !tctx_interp_cons. iIntros "[$ HT1]".
    by iMod (H12 with "H† HT1") as "$".
  Qed.

  Global Instance unblock_tytree_unblocked κ ty :
    UnblockTyTree κ (◁{κ} ty) (◁ ty).
  Proof.
    constructor => //. iIntros (tid l b) "#Hκ H".
    iMod ("H" with "Hκ"). by destruct b.
  Qed.

  Global Instance unblock_tytree_deref κ t1 t2 b :
    UnblockTyTree κ t1 t2 →
    UnblockTyTree κ (!{b}t1) (!{b}t2).
  Proof.
    move => H12. constructor => //. iIntros (tid l b2) "#Hκ".
    (* TODO: get rid of this refolding. Why is it necessary? *)
    iDestruct 1 as (l') "[H H↦]". rewrite -/tytree_interp.
    iMod (unblock_tytree with "Hκ H"). rewrite unblock_tytree_sz.
    do 2 iModIntro. iExists _. by iFrame.
  Qed.

  Global Instance unblock_tytree_prod κ t1 t1' t2 t2' :
    UnblockTyTree κ t1 t1' →
    UnblockTyTree κ t2 t2' →
    UnblockTyTree κ ([t1, t2]) ([t1', t2']).
  Proof.
    move => H1 H2. constructor.
    2: by rewrite /= (@unblock_tytree_sz _ t1) (@unblock_tytree_sz _ t2).
    iIntros (tid l b2) "#Hκ".
    iDestruct 1 as "[H1 H2]". rewrite -/tytree_interp.
    iMod (@unblock_tytree _ t1 with "Hκ H1").
    iMod (@unblock_tytree _ t2 with "Hκ H2").
    rewrite unblock_tytree_sz. by iFrame.
  Qed.

  Global Instance unblock_tytree_trivial κ t :
    UnblockTyTree κ t t | 100.
  Proof. constructor => //. by iIntros (???) "??". Qed.

End type_context.

(* Hint Resolve tctx_extract_hasty_here_copy | 1 : lrust_typing. *)
(* Hint Resolve tctx_extract_val_here_copy | 1 : lrust_typing. *)
(* Hint Resolve tctx_extract_hasty_here tctx_extract_val_here | 20 : lrust_typing. *)
(* Hint Resolve tctx_extract_hasty_further tctx_extract_val_further | 50 : lrust_typing. *)
(* Hint Resolve tctx_extract_blocked_here tctx_extract_blocked_cons *)
(*              tctx_extract_ctx_nil tctx_extract_ctx_hasty *)
(*              tctx_extract_ctx_blocked tctx_extract_ctx_incl : lrust_typing. *)
(* Hint Opaque tctx_extract_ctx tctx_extract_hasty tctx_extract_blocked *)
(*             tctx_incl : lrust_typing. *)

(* (* In general, we want reborrowing to be tried before subtyping, so *)
(*    that we get the extraction. However, in the case the types match *)
(*    exactly, we want to NOT use reborrowing. Therefore, we add *)
(*    [tctx_extract_hasty_here_eq] as a hint with a very low cost. *) *)
(* Hint Resolve tctx_extract_hasty_here_eq | 2 : lrust_typing. *)
