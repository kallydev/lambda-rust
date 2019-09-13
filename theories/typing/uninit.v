From iris.proofmode Require Import tactics.
From lrust.typing Require Export type.
From lrust.typing Require Import product.
Set Default Proof Using "Type".

Section uninit.
  Context `{!typeG Σ}.

  Program Definition uninit_1 : type :=
    {| st_own tid vl := ⌜length vl = 1%nat⌝%I |}.
  Next Obligation. done. Qed.

  Global Instance uninit_1_send : Send uninit_1.
  Proof. iIntros (tid1 tid2 vl) "H". done. Qed.

  Definition uninit0 (n : nat) : type :=
    Π (replicate n uninit_1).

  Lemma uninit0_sz n : ty_size (uninit0 n) = n.
  Proof. induction n=>//=. by f_equal. Qed.

  (* Lemma uninit0_own_val n tid vl : *)
  (*   ty_own_val (uninit0 n) tid vl ⊣⊢ ⌜length vl = n⌝. *)
  (* Proof. *)
  (*   iSplit. *)
  (*   - iIntros "Hvl". *)
  (*     iInduction n as [|n] "IH" forall (vl); simpl. *)
  (*     + iDestruct "Hvl" as "%". subst vl. done. *)
  (*     + iDestruct "Hvl" as (vl1 vl2) "(% & % & Hprod)". *)
  (*       destruct vl1 as [|v [|]]; try done. subst vl. simpl. *)
  (*       iDestruct ("IH" with "Hprod") as "%". iPureIntro. by f_equal. *)
  (*   - iIntros "%". subst n. iInduction vl as [|v vl] "IH"; first done. *)
  (*     simpl. iExists [v], vl. auto. *)
  (* Qed. *)

  Lemma uninit0_own_val n tid vl :
      ty_own_val (uninit0 n) tid vl -∗ ⌜length vl = n⌝.
  Proof.
    by iIntros "Hvl"; iDestruct (ty_size_eq with "Hvl") as "->"; rewrite uninit0_sz.
  Qed.

  Lemma uninit0_own_place n tid l :
    ty_own_place (uninit0 n) tid l ⊣⊢ (∃ vl : list val, l ↦∗ vl ∗ ⌜length vl = n⌝).
  Proof.
    iSplit.
    - iIntros "Hop".
      iInduction n as [|n] "IH" forall (l).
      + by iExists []; rewrite heap_mapsto_vec_nil.
      + simpl. iDestruct "Hop" as "[Hv Hop]".
        iDestruct "Hv" as ([|v [|v' vl]]) "[Hv %]"=>//.
        iDestruct ("IH" with "Hop") as (vl) "[Hvl %]".
        iExists (v :: vl).
        rewrite heap_mapsto_vec_singleton heap_mapsto_vec_cons. iSplitL "Hv Hvl".
        by iFrame.
        by iPureIntro; apply eq_S.
    - iDestruct 1 as (vl) "[Hl %]". subst n.
      iInduction vl as [|v vl] "IH" forall (l); first done.
      rewrite heap_mapsto_vec_cons. iDestruct "Hl" as "[Hv Hvl]".
      simpl. iSplitL "Hv".
      by iExists [v]; rewrite heap_mapsto_vec_singleton; iFrame.
      by iApply "IH".
  Qed.

  (* We redefine uninit as an alias of uninit0, so that ty_size and ty_own
     compute directly.  We re-use the sharing from the product as that saves a whole
     lot of work. *)
  Program Definition uninit (n : nat) : type :=
    {| ty_size := n;
       ty_own_val tid vl := ⌜length vl = n⌝%I;
       ty_own_place tid l := (l ↦∗: λ vl, ⌜length vl = n⌝ )%I;
       ty_uniq := (uninit0 n).(ty_uniq);
       ty_shr := (uninit0 n).(ty_shr);
       ty_min_lfts := (uninit0 n).(ty_min_lfts) |}.
  Next Obligation. iIntros (???) "%". done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. iIntros (????) "??". iExists vl. by iFrame. Qed.
  Next Obligation. setoid_rewrite <-uninit0_own_place. move => n. by apply (ty_to_uniq (uninit0 n)). Qed.
  Next Obligation. setoid_rewrite <-uninit0_own_place. move => n. by apply (ty_from_uniq (uninit0 n)). Qed.
  Next Obligation. move => n. by apply (ty_uniq_mono (uninit0 n)). Qed.
  Next Obligation. move => n. by apply (ty_uniq_mask (uninit0 n)). Qed.
  Next Obligation. move => n. by apply (ty_share (uninit0 n)). Qed.
  Next Obligation. move => n. by apply (ty_shr_mono (uninit0 n)). Qed.

  Global Instance uninit_wf n : TyWf (uninit n) :=
    { ty_lfts := []; ty_wf_E := [] }.

  Global Instance uninit_copy n : Copy (uninit n).
  Proof.
    assert (Copy (uninit0 n)) as [A B].
    { apply product_copy. by apply Forall_replicate, _. }
    split.
    - iIntros (tid l). iDestruct 1 as (vl) "[Hvl #Len]". by iExists vl; iFrame.
    - iIntros (κ tid E F l q' H1 H2) "#Lft #Shr Hno Hκ".
      rewrite uninit0_sz in B. iPoseProof (B with "Lft Shr Hno Hκ") as "B"; try done.
      iMod "B" as (q vl) "B". iModIntro. iExists q, vl.
      iDestruct "B" as "($ & $ & Hov & $)".
      by rewrite uninit0_own_val.
  Qed.

  Global Instance uninit_send n : Send (uninit n).
  Proof. iIntros (???) "?". done. Qed.

  Global Instance uninit_sync n : Sync (uninit n).
  Proof. apply product_sync, Forall_replicate, _. Qed.

  (* Unfolding lemma, kep only for backwards compatibility. *)
  Lemma uninit_own_val n tid vl :
    (uninit n).(ty_own_val) tid vl ⊣⊢ ⌜length vl = n⌝.
  Proof. done. Qed.

  Lemma uninit_uninit0_eqtype E L n :
    eqtype E L (uninit0 n) (uninit n).
  Proof.
    apply eqtype_unfold. iIntros (q) "_ !> _".
    iSplit; first by rewrite uninit0_sz. iSplit.
    by iIntros (tid vl) "!>"; iApply bi.equiv_iff; rewrite uninit0_own_place.
    by iIntros (κ tid vl) "!>"; iApply bi.equiv_iff.
  Qed.

  Lemma uninit_product_subtype_cons_r {E L} (n : nat) ty tyl :
    ty.(ty_size) ≤ n →
    subtype E L (uninit ty.(ty_size)) ty →
    subtype E L (uninit (n-ty.(ty_size))) (Π tyl) →
    subtype E L (uninit n) (Π(ty :: tyl)).
  Proof.
    intros ?%Nat2Z.inj_le. rewrite -!uninit_uninit0_eqtype /uninit0=>Hty Htyl.
    rewrite (le_plus_minus ty.(ty_size) n) // replicate_plus
           -(prod_flatten_r _ _ [_]) /= -prod_app. repeat (done || f_equiv).
  Qed.
  Lemma uninit_product_subtype_cons_l {E L} (n : nat) ty tyl :
    ty.(ty_size) ≤ n →
    subtype E L ty (uninit ty.(ty_size)) →
    subtype E L (Π tyl) (uninit (n-ty.(ty_size))) →
    subtype E L (Π(ty :: tyl)) (uninit n).
  Proof.
    intros ?%Nat2Z.inj_le. rewrite -!uninit_uninit0_eqtype /uninit0=>Hty Htyl.
    rewrite (le_plus_minus ty.(ty_size) n) // replicate_plus
           -(prod_flatten_r _ _ [_]) /= -prod_app. repeat (done || f_equiv).
  Qed.
  Lemma uninit_product_eqtype_cons_r {E L} (n : nat) ty tyl :
    ty.(ty_size) ≤ n →
    eqtype E L (uninit ty.(ty_size)) ty →
    eqtype E L (uninit (n-ty.(ty_size))) (Π tyl) →
    eqtype E L (uninit n) (Π(ty :: tyl)).
  Proof.
    intros ? [] []. split.
    - by apply uninit_product_subtype_cons_r.
    - by apply uninit_product_subtype_cons_l.
  Qed.
  Lemma uninit_product_eqtype_cons_l {E L} (n : nat) ty tyl :
    ty.(ty_size) ≤ n →
    eqtype E L ty (uninit ty.(ty_size)) →
    eqtype E L (Π tyl) (uninit (n-ty.(ty_size))) →
    eqtype E L (Π(ty :: tyl)) (uninit n).
  Proof. symmetry. by apply uninit_product_eqtype_cons_r. Qed.

  Lemma uninit_unit_eqtype E L n :
    n = 0%nat →
    eqtype E L (uninit n) unit.
  Proof. rewrite -uninit_uninit0_eqtype=>->//. Qed.
  Lemma uninit_unit_eqtype' E L n :
    n = 0%nat →
    eqtype E L unit (uninit n).
  Proof. rewrite -uninit_uninit0_eqtype=>->//. Qed.
  Lemma uninit_unit_subtype E L n :
    n = 0%nat →
    subtype E L (uninit n) unit.
  Proof. rewrite -uninit_uninit0_eqtype=>->//. Qed.
  Lemma uninit_unit_subtype' E L n :
    n = 0%nat →
    subtype E L unit (uninit n).
  Proof. rewrite -uninit_uninit0_eqtype=>->//. Qed.
End uninit.

Hint Resolve uninit_product_eqtype_cons_l uninit_product_eqtype_cons_r
             uninit_product_subtype_cons_l uninit_product_subtype_cons_r
             uninit_unit_eqtype uninit_unit_eqtype'
             uninit_unit_subtype uninit_unit_subtype' : lrust_typing.
