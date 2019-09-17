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
Bind Scope lrust_type_scope with tytree.

Notation "◁ ty" := (Tt_type ty%list%T) (at level 70).
Notation "◁{ κ } ty" := (Tt_blocked κ ty) (at level 70, format "◁{ κ }  ty").
Notation "!{ b } t" := (Tt_deref b t) (at level 70, format "!{ b } t").
Notation "[! t1 , t2 ]" := (Tt_prod2 t1 t2) (at level 70, format "[! t1 , t2 ]").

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
    | Uniq κ, Uniq κ' => Uniq (κ')
    | Uniq κ, Shr κ' => Shr (κ ⊓ κ')
    | Shr κ, Uniq κ' => Shr (κ ⊓ κ')
    | Shr κ, Shr κ' => Shr (κ ⊓ κ')
    end.

  Global Instance min_borrow_left_id : LeftId (=) Owned min_borrow.
  Proof. done. Qed.

  Global Instance min_borrow_right_id : RightId (=) Owned min_borrow.
  Proof. by move => []. Qed.

  (* Definition borrow_incl (b1 : bor_kind) (b2 : bor_kind) : Prop := *)
  (*   b1 = min_borrow b1 b2. *)

  (* Global Instance borrow_sqsubseteq : SqSubsetEq bor_kind := borrow_incl . *)


  (* Definition ty_borrow (ty : type) (b : bor_kind) (tid : thread_id) (γ : gname) : iProp Σ := *)
  (*   match b with *)
  (*   | Owned => ∃ l, (1/2).@[l @ γ] ∗ ty.(ty_own_place) tid l *)
  (*   | Uniq κ => ∃ l, (1/2).@[l@γ] ∗ &{κ}(ty.(ty_own_place) tid l) *)
  (*   | Shr κ => ∃ l, (1/2).@[l@γ] ∗ ty.(ty_shr) κ tid l *)
  (*   end%I. *)

  Fixpoint tytree_size (t : tytree) : nat :=
    match t with
    | ◁ ty | ◁{_}ty => ty.(ty_size)
    | !{b}t => 1%nat
    | [!t1,t2] => (t1.(tytree_size) + t2.(tytree_size))%nat
    end%T.

  Definition freeable (l : loc) (sz : nat) : iProp Σ := († l … sz ∨ ⌜Z.of_nat sz = 0⌝)%I.

  Fixpoint tytree_interp (tid : thread_id) (l : loc) (b : bor_kind) (t : tytree) : iProp Σ :=
    match t with
    | ◁ ty => match b with
             | Owned => ty.(ty_own_place) tid l
             | Uniq κ => |={lftE}=> &{κ}(ty.(ty_own_place) tid l)
             | Shr κ => ty.(ty_shr) κ tid l
             end
    | ◁{κ} ty => match b with
             | Owned => [†κ] ={⊤}=∗ ▷ ty.(ty_own_place) tid l
             | Uniq κ' => [†κ] ={lftE}=∗ &{κ'}(ty.(ty_own_place) tid l)
             | Shr κ' => [†κ] ={lftE}=∗ ty.(ty_shr) κ' tid l
             end
    | !{b'}t =>
         match b with
         | Owned => ∃ (l' : loc),l↦#l' ∗ freeable l' t.(tytree_size) ∗ tytree_interp tid l b' t
         | Uniq κ => |={lftE}=> &{κ} (∃ (l' :loc), l↦#l' ∗ tytree_interp tid l (min_borrow b b') t)
         | Shr κ => ∃ (l' : loc), &frac{κ}(λ q, l↦{q} #l') ∗ tytree_interp tid l (min_borrow b b') t
         end
    | [!t1,t2] => |={lftE}=> tytree_interp tid l b t1 ∗ tytree_interp tid (l +ₗ tytree_size t1) b t2
    end%I%T.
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
    - iDestruct "Hty" as "[Hty $]".
      by iApply send_place_change_tid.
    - by iApply HT.
  Qed.

  (** Type tree inclusion *)
  Definition tytree_incl (E : elctx) (L : llctx) (b : bor_kind) (t1 t2 : tytree): Prop :=
    ∀ tid γ q2, lft_ctx -∗ elctx_interp E -∗ llctx_interp L q2 -∗
              tytree_interp tid γ b t1 ={⊤}=∗ ⌜t1.(tytree_size) = t2.(tytree_size)⌝ ∗ llctx_interp L q2 ∗ tytree_interp tid γ b t2.

  Global Instance tytree_incl_preorder E L b : PreOrder (tytree_incl E L b).
  Proof.
    split.
    - by iIntros (????) "_ _ $ $".
    - iIntros (??? H1 H2 ???) "#LFT #HE HL H".
      iMod (H1 with "LFT HE HL H") as (->) "(HL & H)".
      by iMod (H2 with "LFT HE HL H") as (->) "($ & $)".
  Qed.

  Lemma tytree_incl_subtype_owned E L ty1 ty2 :
    subtype E L ty1 ty2 →
    tytree_incl E L Owned (◁ ty1) (◁ ty2).
  Proof.
    iIntros (Ht tid l q) "#LFT #HE HL HT".
    iDestruct (Ht with "HL") as "#H".
    iDestruct ("H" with "HE") as "(Hsz & #Hp & _)".
    iFrame. iSplitR => //.
    by iDestruct ("Hp" with "HT") as "HT".
  Qed.

  Lemma tytree_incl_eqtype_uniq E L ty1 ty2 κ :
    eqtype E L ty1 ty2 →
    tytree_incl E L (Uniq κ) (◁ ty1) (◁ ty2).
  Proof.
    move => /eqtype_unfold Ht.
    iIntros (tid l q) "#LFT #HE HL HT".
    iDestruct (Ht with "HL") as "#H".
    iDestruct ("H" with "HE") as "(Hsz & #Hp & _)".
    iFrame "HL Hsz".
    by iApply (bor_iff with "[]").
  Qed.

  Lemma tytree_incl_subtype_shr E L ty1 ty2 κ :
    subtype E L ty1 ty2 →
    tytree_incl E L (Shr κ) (◁ ty1) (◁ ty2).
  Proof.
    iIntros (Ht tid l q) "#LFT #HE HL HT".
    iDestruct (Ht with "HL") as "#H".
    iDestruct ("H" with "HE") as "(Hsz & _ & #Hs)".
    iDestruct ("Hs" with "HT") as "HT".
    by iFrame.
  Qed.

  (* Lemma tytree_incl_deref E L t1 t2 b1 b2 : *)
  (*   tytree_incl E L (min_borrow b1 b2) t1 t2 → *)
  (*   tytree_incl E L b1 (!{b2} t1) (!{b2} t2). *)
  (* Proof. *)
  (*   iIntros (Ht tid l q) "#LFT #HE HL HT". *)
  (*   iSplitR => //. *)
  (*   iMod (Ht with "LFT HE HL HT") as (->) "[$ H]". *)
  (*   iSplitR => //. iExists _. by iFrame. *)
  (* Qed. *)

  Lemma tytree_incl_prod E L t1 t1' t2 t2' b :
    tytree_incl E L b t1 t1' →
    tytree_incl E L b t2 t2' →
    tytree_incl E L b ([!t1, t2]) ([! t1', t2']).
  Proof.
    iIntros (Ht1 Ht2 tid l q) "#LFT #HE HL HT".
    iMod (fupd_intro_mask' _ lftE) as "Hc"; first done.
    iMod "HT" as "[HT1 HT2]". rewrite -/tytree_interp /=.
    iMod "Hc".
    iMod (Ht1 with "LFT HE HL HT1") as (->) "[HL HT1]".
    iMod (Ht2 with "LFT HE HL HT2") as (->) "[HL HT2]".
    iSplitR => //. by iFrame.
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

  Lemma tytree_tctx_incl E L p t1 t2 :
    tytree_incl E L Owned t1 t2 → tctx_incl E L [p ◁ₗ t1] [p ◁ₗ t2].
  Proof.
    iIntros (Ht ??) "#LFT #HE HL [[He Hf] _]".
    iMod (Ht with "LFT HE HL He") as (->) "[$ He]".
    rewrite tctx_interp_singleton.
    by iFrame.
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

  Definition tctx_extract_tytree E L p t T T' : Prop :=
    tctx_incl E L T ((p ◁ₗ t)::T').
  Lemma tctx_extract_tytree_further E L p t T T' x :
    tctx_extract_tytree E L p t T T' →
    tctx_extract_tytree E L p t (x::T) (x::T').
  Proof. unfold tctx_extract_tytree=>->. apply contains_tctx_incl, submseteq_swap. Qed.
  Lemma tctx_extract_tytree_here E L l1 l2 t1 t2 T :
    l1 = l2 → tytree_incl E L Owned t2 t1 → tctx_extract_tytree E L l1 t1 ((l2 ◁ₗ t2)::T) T.
  Proof.
    intros -> Ht. by apply (tctx_incl_frame_r _ [_] [_]), tytree_tctx_incl.
  Qed.
  Lemma tctx_extract_tytree_here_eq E L l1 l2 t T :
    l1 = l2 → tctx_extract_tytree E L l1 t ((l2 ◁ₗ t)::T) T.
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
  Lemma tctx_extract_ctx_tytree E L T T1 T2 T3 p t:
    tctx_extract_tytree E L p t T1 T2 → tctx_extract_ctx E L T T2 T3 →
    tctx_extract_ctx E L ((p ◁ₗ t)::T) T1 T3.
  Proof. unfold tctx_extract_ctx, tctx_extract_tytree=>->->//. Qed.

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
     unblock_tytree tid l : [†κ] -∗ tytree_interp tid l Owned t1 ={⊤}=∗ ▷ tytree_interp tid l Owned t2;
     unblock_tytree_sz : t1.(tytree_size) = t2.(tytree_size)
  }.
  Class UnblockTyTreeUniq  (κ : lft) (t1 t2 : tytree) : Prop := {
     unblock_tytree_uniq tid l κ' :
                      [†κ] -∗ tytree_interp tid l (Uniq κ') t1 ↔ tytree_interp tid l (Uniq κ') t2
  }.

  Global Instance unblock_tctx_nil κ : UnblockTctx κ [] [].
  Proof. by iIntros (tid) "_ $". Qed.

  Global Instance unblock_tctx_cons_unblock T1 T2 p κ t1 t2 :
    UnblockTctx κ T1 T2 →
    UnblockTyTree κ t1 t2 →
    UnblockTctx κ ((p ◁ₗ t1)::T1) ((p ◁ₗ t2)::T2).
  Proof.
    iIntros (H12 Ht tid) "#H†". rewrite !tctx_interp_cons.
    iIntros "[[Ht Hf] HT1]".
    iMod (H12 with "H† HT1") as "$".
    iSplitR "Hf"; last by rewrite unblock_tytree_sz.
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
    constructor => //. iIntros (tid l) "Hκ H". by iMod ("H" with "Hκ").
  Qed.

  Global Instance unblock_tytree_unblocked_uniq κ ty :
    UnblockTyTreeUniq κ (◁{κ} ty) (◁ ty).
  Proof.
    constructor. iIntros (tid l κ') "#Hκ".
    iSplit; iIntros "H"; last by iIntros "?".
      by iApply "H".
  Qed.

  Global Instance unblock_tytree_uniq_deref κ t1 t2 b :
    UnblockTyTreeUniq κ t1 t2 →
    UnblockTyTreeUniq κ (!{b}t1) (!{b}t2).
  Proof.
    move => H12. constructor => //. iIntros (tid l). move: b => [|κ2|κ2].
    - iIntros "#Hκ H". iDestruct "H" as (l') "(Hl & Hf & Hbor)".
      (* TODO: get rid of this refolding. Why is it necessary? *)
      rewrite -/tytree_interp.
      iExists _. iFrame. rewrite -/tytree_interp.
      rewrite unblock_tytree_sz. iFrame.
      by iApply unblock_tytree.
    - iIntros "#Hκ".
      iSplit; iIntros ">Hm"; iModIntro; iApply (bor_iff with "[] Hm"); iIntros "!# !#";
      iSplit; iDestruct 1 as (?) "[? ?]"; iExists _; iFrame; by iApply unblock_tytree.
    - done.
  Qed.

  (* Global Instance unblock_tytree_uniq κ κ' t1 t2 b : *)
  (*   UnblockTyTree (Uniq κ') κ t1 t2 → *)
  (*   UnblockTyTree b κ (!{Uniq κ'}t1) (!{Uniq κ'}t2). *)
  (* Proof. *)
  (*   move => H12. constructor => //. iIntros (tid l). move: b => [|κ2|κ2]. *)
  (*   - iIntros "#Hκ H". iDestruct "H" as (l') "(Hl & Hf & Hbor)". *)
  (*     (* TODO: get rid of this refolding. Why is it necessary? *) *)
  (*     rewrite -/tytree_interp. *)
  (*     iExists _. iFrame. rewrite -/tytree_interp. *)
  (*     rewrite unblock_tytree_sz. iFrame. *)
  (*     by iApply unblock_tytree. *)
  (*   - iIntros "#Hκ". *)
  (*     iSplit; iIntros ">Hm"; iModIntro; iApply (bor_iff with "[] Hm"); iIntros "!# !#"; *)
  (*     iSplit; iDestruct 1 as (?) "[? ?]"; iExists _; iFrame; by iApply unblock_tytree. *)
  (*   - done. *)
  (* Qed. *)

  (* Global Instance unblock_tytree_owned κ t1 t2 b : *)
  (*   UnblockTyTree Owned κ t1 t2 → *)
  (*   UnblockTyTree b κ (!{Owned}t1) (!{Owned}t2). *)
  (* Proof. *)
  (*   move => H12. constructor => //. iIntros (tid l). move: b => [|κ2|κ2]. *)
  (*   - iIntros "#Hκ H". iDestruct "H" as (l') "(Hl & Hf & Hbor)". *)
  (*     (* TODO: get rid of this refolding. Why is it necessary? *) *)
  (*     rewrite -/tytree_interp. *)
  (*     iExists _. iFrame. rewrite -/tytree_interp. *)
  (*     rewrite unblock_tytree_sz. iFrame. *)
  (*     by iApply unblock_tytree. *)
  (*   - iIntros "#Hκ". *)
  (*     iSplit; iIntros ">Hm"; iModIntro; iApply (bor_iff with "[] Hm"); iIntros "!# !#"; *)
  (*     iSplit; iDestruct 1 as (?) "[? ?]"; iExists _; iFrame; by iApply unblock_tytree. *)
  (*   - done. *)
  (* Qed. *)

  Global Instance unblock_tytree_deref κ t1 t2 b b':
    UnblockTyTree (min_borrow b' b) κ t1 t2 →
    UnblockTyTree b' κ (!{b}t1) (!{b}t2).
  Proof.
    move => H12. constructor => // tid l. destruct b' as [|κ2|κ2].
    - iIntros "#Hκ H". iDestruct "H" as (l') "(Hl & Hf & Hbor)".
      (* TODO: get rid of this refolding. Why is it necessary? *)
      rewrite -/tytree_interp.
      iExists _. iFrame. rewrite -/tytree_interp.
      rewrite unblock_tytree_sz. iFrame. simpl in H12.
      admit.
    - iIntros "#Hκ".
      iSplit; iIntros ">Hm"; iModIntro; iApply (bor_iff with "[] Hm"); iIntros "!# !#"; rewrite -/tytree_interp; iSplit; iDestruct 1 as (?) "[? ?]"; iExists _; iFrame; destruct b; simpl in *; try by iApply unblock_tytree.
      admit. admit. admit. admit.
    - done.
  Admitted.

  Global Instance unblock_tytree_prod b κ t1 t1' t2 t2' :
    UnblockTyTree b κ t1 t1' →
    UnblockTyTree b κ t2 t2' →
    UnblockTyTree b κ ([!t1, t2]) ([!t1', t2']).
  Proof.
    move => H1 H2. constructor.
    2: by rewrite /= (@unblock_tytree_sz _ _ t1) (@unblock_tytree_sz _ _ t2).
    move => tid l. destruct b as [|κ2|κ2].
    - iIntros "#Hκ H".
      iMod (fupd_intro_mask' _ lftE) as "Hc"; first done.
      iMod "H" as "[HT1 HT2]". rewrite -/tytree_interp /=.
      iMod "Hc" as "_".
      iMod (@unblock_tytree _ _ _ _ H1 with "Hκ HT1").
      iMod (@unblock_tytree _ _ _ _ H2 with "Hκ HT2").
      do 3 iModIntro.  iFrame.
      rewrite -/tytree_interp.
        by rewrite unblock_tytree_sz.
    -
  Qed.

  Global Instance unblock_tytree_trivial κ t :
    UnblockTyTree κ t t | 100.
  Proof. constructor => //. by iIntros (???) "??". Qed.

End type_context.

(* Hint Resolve tctx_extract_hasty_here_copy | 1 : lrust_typing. *)
Hint Resolve tctx_extract_val_here_copy | 1 : lrust_typing.
Hint Resolve tctx_extract_tytree_here tctx_extract_val_here | 20 : lrust_typing.
Hint Resolve tctx_extract_tytree_further tctx_extract_val_further | 50 : lrust_typing.
Hint Resolve tctx_extract_ctx_nil tctx_extract_ctx_tytree
             tctx_extract_ctx_incl : lrust_typing.
Hint Opaque tctx_extract_ctx tctx_extract_tytree
            tctx_incl : lrust_typing.

(* (* In general, we want reborrowing to be tried before subtyping, so *)
(*    that we get the extraction. However, in the case the types match *)
(*    exactly, we want to NOT use reborrowing. Therefore, we add *)
(*    [tctx_extract_hasty_here_eq] as a hint with a very low cost. *) *)
(* Hint Resolve tctx_extract_hasty_here_eq | 2 : lrust_typing. *)
Hint Resolve tctx_extract_tytree_here_eq | 2 : lrust_typing.
