From iris.proofmode Require Import tactics.
From lrust.typing Require Import type lft_contexts.
From lrust.typing Require Export uniq_bor own shr_bor product.
Set Default Proof Using "Type".

(* Notation "◁ ty" := (Tt_type ty%list%T) (at level 70). *)
(* Notation "◁{ κ } ty" := (Tt_blocked κ ty) (at level 70, format "◁{ κ }  ty"). *)
(* Notation "!{ b } t" := (Tt_deref b t) (at level 70, format "!{ b } t"). *)
(* Notation "[! t1 , t2 ]" := (Tt_prod2 t1 t2) (at level 70, format "[! t1 , t2 ]"). *)

Inductive tctx_elt `{!typeG Σ} : Type :=
| TCtx_val (v : list val) (ty : type)
| TCtx_loc (l : loc) (t : typelike).

Notation tctx := (list tctx_elt).

Notation "p ◁ᵥ ty" := (TCtx_val p ty%list%T) (at level 70).
Notation "p ◁ₗ ty" := (TCtx_loc p ty%list%T) (at level 70).

Section type_context.
  Context `{!typeG Σ}.
  Implicit Types T : tctx.

  Program Definition blocked (κ : lft) (ty : type) : typelike := {|
    tyl_size := ty.(ty_size);
    tyl_own b tid l :=
      match b with
      | Owned _ => [†κ] ={lftE}=∗ ▷ ty.(ty_own_place) tid NotPinned l
      | Uniq κ' => [†κ] ={lftE}=∗ &{κ'}(ty.(ty_own_place) tid NotPinned l)
      | Shr κ => False
      end%I
  |}.
  Next Obligation. iIntros (????) "$". Qed.
  Next Obligation. done. Qed.
  Next Obligation. by iIntros (??????) "? ?". Qed.


  (** Type context element *)
  Definition tctx_elt_interp (tid : thread_id) (x : tctx_elt) : iProp Σ :=
    match x with
    | vl ◁ᵥ ty => ty.(ty_own_val) tid vl
    | l ◁ₗ t => t.(tyl_own) (Owned false) tid l ∗ freeable l t.(tyl_size)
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
    - iDestruct "Hty" as "[Hty $]".
      by iApply send_place_change_tid.
    - by iApply HT.
  Qed.

  (** Type tree inclusion *)
  (* Definition tytree_incl (E : elctx) (L : llctx) (b : bor_kind) (t1 t2 : tytree): Prop := *)
    (* ∀ tid γ q2, lft_ctx -∗ elctx_interp E -∗ llctx_interp L q2 -∗ *)
              (* tytree_interp tid γ b t1 ={⊤}=∗ ⌜t1.(tytree_size) = t2.(tytree_size)⌝ ∗ llctx_interp L q2 ∗ tytree_interp tid γ b t2. *)

  (* Global Instance tytree_incl_preorder E L b : PreOrder (tytree_incl E L b). *)
  (* Proof. *)
  (*   split. *)
  (*   - by iIntros (????) "_ _ $ $". *)
  (*   - iIntros (??? H1 H2 ???) "#LFT #HE HL H". *)
  (*     iMod (H1 with "LFT HE HL H") as (->) "(HL & H)". *)
  (*     by iMod (H2 with "LFT HE HL H") as (->) "($ & $)". *)
  (* Qed. *)

  (* Lemma tytree_incl_subtype_owned E L ty1 ty2 : *)
  (*   subtype E L ty1 ty2 → *)
  (*   tytree_incl E L Owned (◁ ty1) (◁ ty2). *)
  (* Proof. *)
  (*   iIntros (Ht tid l q) "#LFT #HE HL HT". *)
  (*   iDestruct (Ht with "HL") as "#H". *)
  (*   iDestruct ("H" with "HE") as "(Hsz & #Hp & _)". *)
  (*   iFrame. iSplitR => //. *)
  (*   by iDestruct ("Hp" with "HT") as "HT". *)
  (* Qed. *)

  (* Lemma tytree_incl_eqtype_uniq E L ty1 ty2 κ : *)
  (*   eqtype E L ty1 ty2 → *)
  (*   tytree_incl E L (Uniq κ) (◁ ty1) (◁ ty2). *)
  (* Proof. *)
  (*   move => /eqtype_unfold Ht. *)
  (*   iIntros (tid l q) "#LFT #HE HL HT". *)
  (*   iDestruct (Ht with "HL") as "#H". *)
  (*   iDestruct ("H" with "HE") as "(Hsz & #Hp & _)". *)
  (*   iFrame "HL Hsz". *)
  (*   by iApply (bor_iff with "[]"). *)
  (* Qed. *)

  (* Lemma tytree_incl_subtype_shr E L ty1 ty2 κ : *)
  (*   subtype E L ty1 ty2 → *)
  (*   tytree_incl E L (Shr κ) (◁ ty1) (◁ ty2). *)
  (* Proof. *)
  (*   iIntros (Ht tid l q) "#LFT #HE HL HT". *)
  (*   iDestruct (Ht with "HL") as "#H". *)
  (*   iDestruct ("H" with "HE") as "(Hsz & _ & #Hs)". *)
  (*   iDestruct ("Hs" with "HT") as "HT". *)
  (*   by iFrame. *)
  (* Qed. *)

  (* (* Lemma tytree_incl_deref E L t1 t2 b1 b2 : *) *)
  (* (*   tytree_incl E L (min_borrow b1 b2) t1 t2 → *) *)
  (* (*   tytree_incl E L b1 (!{b2} t1) (!{b2} t2). *) *)
  (* (* Proof. *) *)
  (* (*   iIntros (Ht tid l q) "#LFT #HE HL HT". *) *)
  (* (*   iSplitR => //. *) *)
  (* (*   iMod (Ht with "LFT HE HL HT") as (->) "[$ H]". *) *)
  (* (*   iSplitR => //. iExists _. by iFrame. *) *)
  (* (* Qed. *) *)

  (* Lemma tytree_incl_prod E L t1 t1' t2 t2' b : *)
  (*   tytree_incl E L b t1 t1' → *)
  (*   tytree_incl E L b t2 t2' → *)
  (*   tytree_incl E L b ([!t1, t2]) ([! t1', t2']). *)
  (* Proof. *)
  (*   iIntros (Ht1 Ht2 tid l q) "#LFT #HE HL HT". *)
  (*   iMod (fupd_intro_mask' _ lftE) as "Hc"; first done. *)
  (*   iMod "HT" as "[HT1 HT2]". rewrite -/tytree_interp /=. *)
  (*   iMod "Hc". *)
  (*   iMod (Ht1 with "LFT HE HL HT1") as (->) "[HL HT1]". *)
  (*   iMod (Ht2 with "LFT HE HL HT2") as (->) "[HL HT2]". *)
  (*   iSplitR => //. by iFrame. *)
  (* Qed. *)

  (** Type context inclusion *)
  Definition tctx_incl (E : elctx) (L : llctx) (T1 T2 : tctx): Prop :=
    ∀ tid F q2, lftE ∪ ↑lrustN ⊆ F → lft_ctx -∗ elctx_interp E -∗ llctx_interp L q2 -∗
              tctx_interp tid T1 ={F}=∗ llctx_interp L q2 ∗ tctx_interp tid T2.
  Global Instance : ∀ E L, RewriteRelation (tctx_incl E L) := {}.

  Global Instance tctx_incl_preorder E L : PreOrder (tctx_incl E L).
  Proof.
    split.
    - by iIntros (?????) "_ _ $ $".
    - iIntros (??? H1 H2 ????) "#LFT #HE HL H".
      iMod (H1 with "LFT HE HL H") as "(HL & H)" => //.
      by iMod (H2 with "LFT HE HL H") as "($ & $)".
  Qed.

  Lemma contains_tctx_incl E L T1 T2 : T1 ⊆+ T2 → tctx_incl E L T2 T1.
  Proof.
    rewrite /tctx_incl. iIntros (Hc ????) "_ _ $ H". by iApply big_sepL_submseteq.
  Qed.

  Global Instance tctx_incl_app E L :
    Proper (tctx_incl E L ==> tctx_incl E L ==> tctx_incl E L) app.
  Proof.
    intros ?? Hincl1 ?? Hincl2 ????. rewrite /tctx_interp !big_sepL_app.
    iIntros "#LFT #HE HL [H1 H2]".
    iMod (Hincl1 with "LFT HE HL H1") as "(HL & $)" => //.
    by iApply (Hincl2 with "LFT HE HL H2").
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
  Proof. iIntros (?????) "_ _ $ * [#$ $] //". Qed.

  Lemma copy_elem_of_tctx_incl E L T vl `{!CopyVal ty} :
    vl ◁ᵥ ty ∈ T → tctx_incl E L T ((vl ◁ᵥ ty) :: T).
  Proof.
    remember (vl ◁ᵥ ty). induction 1 as [|???? IH]; subst.
    - apply (tctx_incl_frame_r _ [_] [_;_]), copy_tctx_incl, _.
    - etrans. by apply (tctx_incl_frame_l [_]), IH, reflexivity.
      apply contains_tctx_incl, submseteq_swap.
  Qed.

  (* TODO: allow rewriting with subtype further down *)
  Lemma subtype_tctx_incl E L p t1 t2 :
    subtype E L t1 t2 → tctx_incl E L [p ◁ₗ ◁ t1] [p ◁ₗ ◁ t2].
  Proof.
    iIntros (Ht ????) "#LFT #HE HL [[He Hf] _]" => /=.
    iDestruct (Ht with "HL HE") as "#(-> & #Ho & _)".
    rewrite tctx_interp_singleton.
    iModIntro. iFrame. by iApply "Ho".
  Qed.

  Lemma eqtypelike_tctx_incl E L p t1 t2 :
    eqtypelike E L t1 t2 → tctx_incl E L [p ◁ₗ t1] [p ◁ₗ t2].
  Proof.
    iIntros (Ht ????) "#LFT #HE HL [[He Hf] _]" => /=.
    rewrite tctx_interp_singleton.
    iDestruct (Ht with "HL LFT HE") as "#(-> & #Ho)".
    iFrame. by iApply "Ho".
  Qed.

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

  Definition tctx_extract_tyl E L p t T T' : Prop :=
    tctx_incl E L T ((p ◁ₗ t)::T').
  Lemma tctx_extract_tyl_further E L p t T T' x :
    tctx_extract_tyl E L p t T T' →
    tctx_extract_tyl E L p t (x::T) (x::T').
  Proof. unfold tctx_extract_tyl=>->. apply contains_tctx_incl, submseteq_swap. Qed.
  Lemma tctx_extract_tyl_here E L l1 l2 t1 t2 T :
    l1 = l2 → eqtypelike E L t2 t1 → tctx_extract_tyl E L l1 t1 ((l2 ◁ₗ t2)::T) T.
  Proof.
    intros -> Ht. by apply (tctx_incl_frame_r _ [_] [_]), eqtypelike_tctx_incl.
  Qed.
  Lemma tctx_extract_tyl_here_eq E L l1 l2 t T :
    l1 = l2 → tctx_extract_tyl E L l1 t ((l2 ◁ₗ t)::T) T.
  Proof.
    intros ->. by apply (tctx_incl_frame_r _ [_] [_]).
  Qed.

  Definition tctx_extract_ctx E L T T1 T2 : Prop :=
    tctx_incl E L T1 (T++T2).
  Lemma tctx_extract_ctx_nil E L T:
    tctx_extract_ctx E L [] T T.
  Proof. by unfold tctx_extract_ctx. Qed.
  Lemma tctx_extract_ctx_val E L T T1 T2 T3 p ty:
    tctx_extract_val E L p ty T1 T2 → tctx_extract_ctx E L T T2 T3 →
    tctx_extract_ctx E L ((p ◁ᵥ ty)::T) T1 T3.
  Proof. unfold tctx_extract_ctx, tctx_extract_val=>->->//. Qed.
  Lemma tctx_extract_ctx_tyl E L T T1 T2 T3 p t:
    tctx_extract_tyl E L p t T1 T2 → tctx_extract_ctx E L T T2 T3 →
    tctx_extract_ctx E L ((p ◁ₗ t)::T) T1 T3.
  Proof. unfold tctx_extract_ctx, tctx_extract_tyl=>->->//. Qed.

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

  Definition unblockable (κ : lft) (t1 t2 : typelike) : iProp Σ :=
    (□ (⌜t1.(tyl_size) = t2.(tyl_size)⌝ ∗
      (∀ tid l, [†κ] -∗ t1.(tyl_own) (Owned false) tid l ={lftE}=∗ ▷ t2.(tyl_own) (Owned false) tid l) ∗
      (∀ tid l, [†κ] -∗ (|={lftE}=> t1.(tyl_own) (Owned true) tid l) ↔ (|={lftE}=> t2.(tyl_own) (Owned true) tid l)) ∗
      (∀ κ' κ'' tid l, κ ⊑ κ'' -∗ [†κ''] -∗ t1.(tyl_own) (Uniq κ') tid l ↔ t2.(tyl_own) (Uniq κ') tid l)))%I.

  Lemma unblockable_sz κ t1 t2 :
    unblockable κ t1 t2 -∗ ⌜t1.(tyl_size) = t2.(tyl_size)⌝.
  Proof. iDestruct 1 as "#[$ ?]". Qed.

  Class UnblockTypelike (κ : lft) (t1 t2 : typelike) : Prop := unblock_tyl : unblockable κ t1 t2.
  Arguments unblock_tyl {_ _ _} _.

  Global Instance unblock_tctx_nil κ : UnblockTctx κ [] [].
  Proof. by iIntros (tid) "_ $". Qed.

  Global Instance unblock_tctx_cons_unblock T1 T2 p κ t1 t2 :
    UnblockTctx κ T1 T2 →
    UnblockTypelike κ t1 t2 →
    UnblockTctx κ ((p ◁ₗ t1)::T1) ((p ◁ₗ t2)::T2).
  Proof.
    iIntros (H12 Ht tid) "#H†". rewrite !tctx_interp_cons.
    iIntros "[[Ht Hf] HT1]".
    iMod (H12 with "H† HT1") as "$".
    iDestruct (unblock_tyl Ht) as (->) "#[Hown _]".
    iSplitR "Hf" => //.
    by iApply fupd_mask_mono; last by iApply "Hown".
  Qed.

  Global Instance unblock_tctx_cons κ T1 T2 x :
    UnblockTctx κ T1 T2 → UnblockTctx κ (x::T1) (x::T2) | 100.
  Proof.
    iIntros (H12 tid) "#H†". rewrite !tctx_interp_cons. iIntros "[$ HT1]".
    by iMod (H12 with "H† HT1") as "$".
  Qed.

  Lemma unblockable_blocked κ ty :
    unblockable κ (blocked κ ty) (◁ ty).
  Proof.
    iModIntro. do ! iSplitR.
    - done.
    - iIntros (tid l) "#Hκ Hown". by iApply "Hown".
    - iIntros (tid l) "#Hκ".
      iSplit; iIntros "Huniq" => /=.
      + iMod "Huniq". by iMod ("Huniq" with "Hκ").
      + by iIntros "!# _".
    - iIntros (κ' κ'' tid l) "#Hincl #Hκ".
      iSplit; iIntros "Huniq" => /=; last by iIntros "_".
      iMod (lft_incl_dead with "Hincl Hκ") as "#?" => //.
      by iApply "Huniq".
  Qed.

  Global Instance unblock_tyl_blocked κ ty :
    UnblockTypelike κ (blocked κ ty) (◁ ty).
  Proof. apply unblockable_blocked. Qed.

  Lemma unblockable_box κ ty1 ty2 :
    unblockable κ ty1 ty2 -∗
    unblockable κ (!box ty1) (!box ty2).
  Proof.
    iDestruct 1 as (Hsz) "#(_ & Hownlater & _)". iModIntro. do ! iSplitR.
    - done.
    - iIntros (tid l) "#Hκ Hown" => /=.
      iDestruct "Hown" as (l') "[? [? Hown]]".
      rewrite Hsz.
      iExists _. iFrame. do 2 iModIntro.
        by iApply "Hownlater".
    - iIntros (tid l) "#Hκ" => /=.
      iSplit; iMod 1 as (l') "[? [? Hown]]"; do 2 iModIntro;
        rewrite Hsz; iExists _; iFrame;
        by iApply "Hownlater".
    - iIntros (κ' κ'' tid l) "#Hincl #Hκ".
      iSplit => /=.
      all: iIntros ">H".
      all: iApply (bor_iff with "[] H").
      all: iIntros "!# !#".
      all: iSplit.
      all: iDestruct 1 as (?) "[? [? ?]]".
      all: iExists _.
      all: iFrame.
      all: rewrite Hsz.
      all: iFrame.
      all: iMod (lft_incl_dead with "Hincl Hκ") as "#?" => //.
      all: by iApply "Hownlater".
  Qed.

  Global Instance unblock_tyl_box κ ty1 ty2 :
    UnblockTypelike κ ty1 ty2 →
    UnblockTypelike κ (!box ty1) (!box ty2).
  Proof. move => ?. rewrite /UnblockTypelike. iApply unblockable_box. by iApply unblock_tyl. Qed.

  Lemma unblockable_uniq_bor κ κ' ty1 ty2 :
    unblockable κ ty1 ty2 -∗
    unblockable κ (!uniq{κ'} ty1) (!uniq{κ'} ty2).
  Proof.
    iDestruct 1 as (Hsz) "#(_ & _ & Huniq)". iModIntro. do ! iSplitR.
    - done.
    - iIntros (tid l) "#Hκ Hown" => /=. iDestruct "Hown" as (l') "[? Hown]".
      do 2 iModIntro. iExists _. iFrame. iApply ("Huniq" with "[] Hκ Hown").
      by iApply lft_incl_refl.
    - iIntros (tid l) "#Hκ".
      iSplit => /=.
      all: iIntros ">H".
      all: iDestruct "H" as (?) "[? ?]".
      all: iIntros "!# !#".
      all: iExists _; iFrame.
      all: iApply ("Huniq" with "[] Hκ") => //.
      all: by iApply lft_incl_refl.
    - iIntros (κ'' κ''' tid l) "#Hincl #Hκ".
    (* TODO unify this proof with the proof in uniq bor mono*)
      iSplit => /=.
      all: iIntros ">H".
      all: iApply (bor_iff with "[] H").
      all: iIntros "!# !#".
      all: iSplit; iDestruct 1 as (?) "[? ?]"; iExists _; iFrame; by iApply "Huniq".
  Qed.

  Global Instance unblock_tyl_uniq_bor κ κ' ty1 ty2 :
    UnblockTypelike κ ty1 ty2 →
    UnblockTypelike κ (!uniq{κ'} ty1) (!uniq{κ'} ty2).
  Proof. move => ?. rewrite /UnblockTypelike. iApply unblockable_uniq_bor. by iApply unblock_tyl. Qed.

  Lemma unblockable_prod κ  ty1 ty1' ty2 ty2' :
    unblockable κ ty1 ty1' -∗
    unblockable κ ty2 ty2' -∗
    unblockable κ (product2_tyl ty1 ty2) (product2_tyl ty1' ty2').
  Proof.
    iDestruct 1 as (Hsz1) "#(Hown1 & Hownl1 & Huniq1)".
    iDestruct 1 as (Hsz2) "#(Hown2 & Hownl2 & Huniq2)". iModIntro. do ! iSplitR => /=.
    - by rewrite /= Hsz1 Hsz2.
    - iIntros (tid l) "#Hκ [H1 H2]".
      iMod ("Hown1" with "Hκ H1").
      iMod ("Hown2" with "Hκ H2").
      iIntros "!# !#". iFrame.
      by rewrite Hsz1.
    - iIntros (tid l) "#Hκ".
      iSplit; iIntros ">[H1 H2]".
      all: iMod ("Hownl1" with "Hκ H1").
      all: iMod ("Hownl2" with "Hκ H2").
      all: iFrame.
      all: by rewrite Hsz1.
    - iIntros (κ' κ'' tid l) "#Hincl #Hκ".
      iSplit; iIntros ">[H1 H2]"; iModIntro.
      all: iDestruct ("Huniq1" with "Hincl Hκ H1") as "H1".
      all: iDestruct ("Huniq2" with "Hincl Hκ H2") as "H2".
      all: iFrame.
      all: by rewrite Hsz1.
  Qed.

  Global Instance unblock_tyl_prod κ ty1 ty1' ty2 ty2' :
    UnblockTypelike κ ty1 ty1' →
    UnblockTypelike κ ty2 ty2' →
    UnblockTypelike κ (product2_tyl ty1 ty2) (product2_tyl ty1' ty2').
  Proof. move => ??. rewrite /UnblockTypelike. iApply unblockable_prod; by iApply unblock_tyl. Qed.

  Lemma unblockable_eq κ t1 t2 :
    typelike_eq t1 t2 -∗ unblockable κ t1 t2.
  Proof.
    iDestruct 1 as (Hsz) "#Heq".
    iModIntro. do ! iSplitR.
    - done.
    - iIntros (??) "??". by iApply "Heq".
    - iIntros (??) "#?". by iSplit; iIntros; iApply "Heq".
    - iIntros (????) "#? #?". by iSplit; iIntros; iApply "Heq".
  Qed.

  Global Instance unblock_tyl_trivial κ t :
    UnblockTypelike κ t t | 100.
  Proof. rewrite /UnblockTypelike. iApply unblockable_eq. iApply typelike_eq_refl. Qed.

  Lemma unblockable_mono κ κ' tyl1 tyl2 tyl2' :
    κ ⊑ κ' -∗ typelike_eq tyl2 tyl2' -∗ unblockable κ tyl1 tyl2 -∗ unblockable κ' tyl1 tyl2'.
  Proof.
    iIntros "#Hincl". iDestruct 1 as (Hsz1) "#Heq".
    iDestruct 1 as (Hsz) "#(Hown & Hownl & Huniq)". iModIntro. do ! iSplitR.
    - iPureIntro. congruence.
    - iIntros (tid l) "#Hκ Ho" => /=.
      iMod (lft_incl_dead with "Hincl Hκ") as "#?" => //. iApply "Heq". by iApply "Hown".
    - iIntros (tid l) "#Hκ".
      iSplit.
      all: iIntros ">H".
      all: iMod (lft_incl_dead with "Hincl Hκ") as "#?" => //.
      1: by iApply "Heq"; iApply "Hownl".
      iDestruct ("Heq" with "H") as "H".
      by iApply "Hownl".
    - iIntros (κ'' κ''' tid l) "#Hincl2 #Hκ".
      iSplit; iIntros "H".
      1: iApply "Heq".
      2: iDestruct ("Heq" with "H") as "H".
      all: iApply ("Huniq" with "[] Hκ") => //.
      all: by iApply lft_incl_trans.
  Qed.

End type_context.

Section folding.
  Context `{!typeG Σ}.

  Definition fold_tctx (E : elctx) (L : llctx) (T1 T2 : tctx) := tctx_incl E L T1 T2 ∧ tctx_incl E L T2 T1.

  Definition fold_typelike (E : elctx) (L : llctx) (tyl1 tyl2 : typelike) := eqtypelike E L tyl1 tyl2.

  Lemma fold_tctx_nil E L : fold_tctx E L [] [].
  Proof. done. Qed.

  Lemma fold_tctx_val E L T1 T2 v ty :
    fold_tctx E L T1 T2 →
    fold_tctx E L ((v ◁ᵥ ty) :: T1) ((v ◁ᵥ ty) :: T2).
  Proof.
    move => [H1 H2].
    split; iIntros (????) "??? [$ ?]".
    - by iApply (H1 with "[$] [$] [$] [$]").
    - by iApply (H2 with "[$] [$] [$] [$]").
  Qed.

  Lemma fold_tctx_tyl E L T1 T2 l tyl1 tyl2 :
    fold_typelike E L tyl1 tyl2 →
    fold_tctx E L T1 T2 →
    fold_tctx E L ((l ◁ₗ tyl1) :: T1) ((l ◁ₗ tyl2) :: T2).
  Proof.
    move => Hfold [H1 H2].
    split; iIntros (????) "#? #? ? [[? ?] ?]".
    all: iDestruct (Hfold with "[$] [//] [//]") as (Hsz) "#Ho".
    1: iMod (H1 with "[$] [$] [$] [$]") as "[$ $]" => //; rewrite Hsz.
    2: iMod (H2 with "[$] [$] [$] [$]") as "[$ $]" => //; rewrite -Hsz.
    all: iFrame.
    all: by iApply "Ho".
  Qed.


  Lemma fold_tyl_shr E L ty tyl κ:
    fold_typelike E L (◁ ty) tyl →
    fold_typelike E L (◁ &shr{κ} ty) (!shr{κ} tyl).
  Proof.  Admitted.

  Lemma fold_tyl_shr_rec E L tyl1 tyl2 κ:
    fold_typelike E L tyl1 tyl2 →
    fold_typelike E L (!shr{κ} tyl1) (!shr{κ} tyl2).
  Proof. by apply: shr_tyl_mono. Qed.

  Lemma fold_tyl_uniq `{!typeG Σ} E L ty tyl κ :
    fold_typelike E L (◁ ty) tyl →
    fold_typelike E L (◁ &uniq{κ} ty) (!uniq{κ} tyl).
  Proof. by apply: uniq_tyl_mono. Qed.

  Lemma fold_tyl_uniq_rec E L tyl1 tyl2 κ:
    fold_typelike E L tyl1 tyl2 →
    fold_typelike E L (!uniq{κ} tyl1) (!uniq{κ} tyl2).
  Proof. by apply: uniq_tyl_mono. Qed.

  Lemma fold_tyl_box E L ty tyl :
    fold_typelike E L (◁ ty) tyl →
    fold_typelike E L (◁ box ty) (!box tyl).
  Proof. by apply: box_tyl_mono. Qed.

  Lemma fold_tyl_box_rec E L tyl1 tyl2 :
    fold_typelike E L tyl1 tyl2 →
    fold_typelike E L (!box tyl1) (!box tyl2).
  Proof. by apply: box_tyl_mono. Qed.

  Lemma fold_tyl_prod E L ty tys tyl tyls :
    fold_typelike E L (◁ ty) tyl →
    fold_typelike E L (◁ Π tys) tyls →
    fold_typelike E L (◁ Π (ty :: tys)) (product2_tyl tyl tyls).
  Proof.
    rewrite /fold_typelike product_cons => Heq1 Heq2.
    iIntros (?) "HL". iDestruct (Heq1 with "HL") as "#Hty1". iDestruct (Heq2 with "HL") as "#Hty2".
    iIntros "!# #LFT #HE".
    iApply typelike_eq_trans.
    iApply (product2_fold with "LFT").
    iApply product2_tyl_mono'; by [iApply "Hty1"| iApply "Hty2"].
  Qed.

  Lemma fold_tyl_prod_rec E L tyl1 tyl1' tyl2 tyl2' :
    fold_typelike E L (tyl1) tyl1' →
    fold_typelike E L (tyl2) tyl2' →
    fold_typelike E L (product2_tyl tyl1 tyl2) (product2_tyl tyl1' tyl2').
  Proof. move => ?. by apply: product2_tyl_mono. Qed.

  Lemma fold_tyl_refl `{!typeG Σ} E L ty : fold_typelike E L ty ty.
  Proof. apply: eqtypelike_refl. Qed.

End folding.

Hint Mode fold_typelike + + + + + - : lrust_typing.
Hint Mode fold_typelike + + + + - + : lrust_typing.

Hint Resolve fold_tctx_nil fold_tctx_val fold_tctx_tyl : lrust_typing.
Hint Resolve fold_tyl_shr fold_tyl_uniq fold_tyl_box fold_tyl_prod | 10 : lrust_typing.
Hint Resolve fold_tyl_shr_rec fold_tyl_uniq_rec fold_tyl_box_rec fold_tyl_prod_rec | 20 : lrust_typing.
Hint Resolve fold_tyl_refl | 100 : lrust_typing.
Hint Opaque fold_typelike fold_tctx : lrust_typing.

(* Hint Resolve tctx_extract_hasty_here_copy | 1 : lrust_typing. *)
Hint Resolve tctx_extract_val_here_copy | 1 : lrust_typing.
Hint Resolve tctx_extract_tyl_here_eq tctx_extract_val_here | 20 : lrust_typing.
Hint Resolve tctx_extract_tyl_further tctx_extract_val_further | 50 : lrust_typing.
Hint Resolve tctx_extract_ctx_nil tctx_extract_ctx_tyl
             tctx_extract_ctx_incl : lrust_typing.
Hint Opaque tctx_extract_ctx tctx_extract_tyl tctx_incl : lrust_typing.


Section test.
  Context `{!typeG Σ}.

  Example test_unfold_shr E L κ ty : ∃ tyl, fold_typelike E L (◁ (&shr{κ} ty)) tyl ∧
                                            tyl = (!shr{κ} (◁ ty))%T.
  Proof. eexists. split. solve_typing. done. Unshelve. Fail idtac. Abort.

  Example test_fold_shr E L κ ty : ∃ tyl, fold_typelike E L tyl (!shr{κ} (◁ ty)) ∧ tyl = (◁ (&shr{κ} ty)).
  Proof. eexists. split. solve_typing. done. Unshelve. Fail idtac. Abort.

  Example test_unfold_nested E L κ κ' ty1 ty2 : ∃ tyl, fold_typelike E L (
     ◁ (&shr{κ} (Π [ &uniq{κ'} ty1; box ty2]%T))) tyl ∧ tyl =
     (!shr{κ} (product2_tyl (!uniq{κ'} (◁ ty1)) (product2_tyl (!box (◁ ty2)) (◁ (Π [])))))%T.
  Proof. eexists. split. solve_typing. done. Unshelve. Fail idtac. Abort.

  Example test_fold_nested E L κ κ' ty1 ty2 : ∃ tyl, fold_typelike E L tyl (
    !shr{κ} (product2_tyl (!uniq{κ'} (◁ ty1)) (product2_tyl (!box (◁ ty2)) (◁ (Π [])))))
    ∧ tyl = (◁ (&shr{κ} (product [ &uniq{κ'} ty1; box ty2]%T))).
  Proof. eexists. split. solve_typing. done. Unshelve. Fail idtac. Abort.

  Example test_unfold_partial E L κ κ' ty1 ty2 : ∃ tyl, fold_typelike E L (
    !shr{κ} (product2_tyl (blocked κ' ty1) (◁ (Π [box ty2])))) tyl ∧ tyl =
    !shr{κ}%T (product2_tyl (blocked κ' ty1) (product2_tyl (!box (◁ ty2)) (◁ Π []))).
  Proof. eexists. split. solve_typing. done. Unshelve. Fail idtac. Abort.

  Example test_fold_partial E L κ κ' ty1 ty2 : ∃ tyl, fold_typelike E L tyl (
    !shr{κ}%T (product2_tyl (blocked κ' ty1) (product2_tyl (!box (◁ ty2)) (◁ Π []))))
    ∧ tyl = !shr{κ}%T (product2_tyl (blocked κ' ty1) (◁ (Π [box ty2]))).
  Proof. eexists. split. solve_typing. done. Unshelve. Fail idtac. Abort.

End test.

(* (* Hint Resolve tctx_extract_hasty_here_copy | 1 : lrust_typing. *) *)
(* Hint Resolve tctx_extract_val_here_copy | 1 : lrust_typing. *)
(* Hint Resolve tctx_extract_tytree_here tctx_extract_val_here | 20 : lrust_typing. *)
(* Hint Resolve tctx_extract_tytree_further tctx_extract_val_further | 50 : lrust_typing. *)
(* Hint Resolve tctx_extract_ctx_nil tctx_extract_ctx_tytree *)
(*              tctx_extract_ctx_incl : lrust_typing. *)
(* Hint Opaque tctx_extract_ctx tctx_extract_tytree *)
(*             tctx_incl : lrust_typing. *)

(* (* (* In general, we want reborrowing to be tried before subtyping, so *) *)
(* (*    that we get the extraction. However, in the case the types match *) *)
(* (*    exactly, we want to NOT use reborrowing. Therefore, we add *) *)
(* (*    [tctx_extract_hasty_here_eq] as a hint with a very low cost. *) *) *)
(* (* Hint Resolve tctx_extract_hasty_here_eq | 2 : lrust_typing. *) *)
(* Hint Resolve tctx_extract_tytree_here_eq | 2 : lrust_typing. *)
