From iris.proofmode Require Import tactics.
From lrust.lang.lib Require Import new_delete.
From iris.algebra Require Import list numbers.
From lrust.typing Require Import lft_contexts.
From lrust.typing Require Export type.
Set Default Proof Using "Type".

Section product.
  Context `{!typeG Σ}.

  (* TODO: Find a better spot for this. *)
  Lemma Z_nat_add (n1 n2 : nat) : Z.to_nat (n1 + n2) = (n1 + n2)%nat.
  Proof. rewrite Z2Nat.inj_add; [|lia..]. rewrite !Nat2Z.id //. Qed.

  (* "Pre"-unit.  We later define the full unit as the empty product.  That's
     convertible, but products are opaque in some hint DBs, so this does make a
     difference. *)
 Program Definition unit0 : type :=
   {| ty_size := 0; ty_own_val tid vl := ⌜vl = []⌝%I;
      ty_own_place tid ps l := (l ↦∗ [])%I;
      ty_shr κ tid ps l := True%I |}.
  Next Obligation. iIntros (tid vl) "%". by subst. Qed.
  Next Obligation. by iIntros; iExists []; iFrame. Qed.
  Next Obligation. by iIntros (???) "? ->". Qed.
  Next Obligation. done. Qed.
  Next Obligation. by iIntros (???????) "_ _ $". Qed.
  Next Obligation. by iIntros (?????) "_ $". Qed.
  Next Obligation. done. Qed.

  Global Instance unit0_copy : Copy unit0.
  Proof.
    split.
    { iIntros (??) "Hop".
      iDestruct (unit0.(ty_deref) with "Hop") as (vl) "[Hmt Hown]".
      iExists vl. by iFrame. }
    iIntros (?????????) "_ _ Htok $".
    iDestruct (na_own_acc with "Htok") as "[$ Htok]"; first solve_ndisj.
    iExists 1%Qp. iModIntro. 
    iExists []. rewrite heap_mapsto_vec_nil. iSplitR=>//=.
    iSplitR=>//=. iIntros "Htok2 _". iApply "Htok". done.
  Qed.

  Global Instance unit0_send : Send unit0.
  Proof. split; by iIntros. Qed.

  Global Instance unit0_sync : Sync unit0.
  Proof. iIntros (?????) "_". done. Qed.

  Global Instance unit0_unpin : Unpin unit0.
  Proof. done. Qed.

  Lemma split_prod_val tid ty1 ty2 q l :
    (l ↦∗{q}: λ vl,
       ∃ vl1 vl2, ⌜vl = vl1 ++ vl2⌝ ∗ ty1.(ty_own_val) tid vl1 ∗ ty2.(ty_own_val) tid vl2)%I
       ⊣⊢ l ↦∗{q}: ty1.(ty_own_val) tid ∗ (l +ₗ ty1.(ty_size)) ↦∗{q}: ty2.(ty_own_val) tid.
  Proof.
    iSplit; iIntros "H".
    - iDestruct "H" as (vl) "[H↦ H]". iDestruct "H" as (vl1 vl2) "(% & H1 & H2)".
      subst. rewrite heap_mapsto_vec_app. iDestruct "H↦" as "[H↦1 H↦2]".
      iDestruct (ty_size_eq with "H1") as %->.
      iSplitL "H1 H↦1"; iExists _; iFrame.
    - iDestruct "H" as "[H1 H2]". iDestruct "H1" as (vl1) "[H↦1 H1]".
      iDestruct "H2" as (vl2) "[H↦2 H2]". iExists (vl1 ++ vl2).
      rewrite heap_mapsto_vec_app. iDestruct (ty_size_eq with "H1") as %->.
      iFrame. iExists _, _. by iFrame.
  Qed.

  (* Only goes in one direction; not a split *)
  Lemma construct_prod_val' tid ty1 ty2 q l :
    l ↦∗{q}: ty1.(ty_own_val) tid ∗ (l +ₗ ty1.(ty_size)) ↦∗{q}: ty2.(ty_own_val) tid ⊢
    ∃ vl : list val, l ↦∗{q} vl
    ∗ (⌜length vl = (ty_size ty1 + ty_size ty2)%nat⌝
        ∗ (∀ l0 : loc, l0 ↦∗ vl
            -∗ ty_own_place ty1 tid NotPinned l0 ∗ ty_own_place ty2 tid NotPinned (l0 +ₗ ty_size ty1))).
  Proof.
    iIntros "[P1 P2]". iDestruct "P1" as (vl1) "[P1 O1]".
    iDestruct "P2" as (vl2) "[P2 O2]".
    iExists (vl1 ++ vl2).
    iPoseProof (ty1.(ty_size_eq) with "O1") as "%".
    iPoseProof (ty2.(ty_size_eq) with "O2") as "%".
    rewrite heap_mapsto_vec_app app_length H H0. iFrame. iSplit; first by iPureIntro.
    iIntros (l'). rewrite heap_mapsto_vec_app H. iIntros "[P1 P2]".
    iSplitL "P1 O1". by iApply (ty1.(ty_ref) with "P1 O1").
    by iApply (ty2.(ty_ref) with "P2 O2").
  Qed.

  Lemma split_prod_place tid ty1 ty2 l :
    ty_own_place ty1 tid NotPinned l ∗ ty_own_place ty2 tid NotPinned (l +ₗ ty_size ty1) ⊣⊢
    ∃ vl : list val, l ↦∗ vl
    ∗ (⌜length vl = (ty_size ty1 + ty_size ty2)%nat⌝
         ∗ (∀ l0 : loc, l0 ↦∗ vl
              -∗ ty_own_place ty1 tid NotPinned l0 ∗ ty_own_place ty2 tid NotPinned (l0 +ₗ ty_size ty1))).
  Proof.
    iSplit.
    - rewrite -construct_prod_val'. iIntros "[P1 P2]". iSplitL "P1".
      by iApply (ty1.(ty_deref) with "P1").
      by iApply (ty2.(ty_deref) with "P2").
    - by iDestruct 1 as (vl) "(Hl & % & Hp)"; iApply "Hp".
  Qed.

  Program Definition product2 (ty1 ty2 : type) : type :=
    {| ty_size := ty1.(ty_size) + ty2.(ty_size);
       ty_own_val tid vl := (∃ vl1 vl2,
          ⌜vl = vl1 ++ vl2⌝ ∗ ty1.(ty_own_val) tid vl1 ∗ ty2.(ty_own_val) tid vl2)%I;
       ty_own_place tid ps l := (ty1.(ty_own_place) tid ps l ∗
                          ty2.(ty_own_place) tid ps (l +ₗ ty1.(ty_size)))%I;
       ty_shr κ tid ps l := (ty1.(ty_shr) κ tid ps l ∗
                            ty2.(ty_shr) κ tid ps (l +ₗ ty1.(ty_size)))%I |}.
  Next Obligation.
    iIntros (ty1 ty2 tid vl). iDestruct 1 as (vl1 vl2) "(-> & H0 & H1)".
    rewrite !ty_size_eq. iDestruct "H0" as "<-". iDestruct "H1" as "<-".
    by rewrite app_length.
  Qed.
  Next Obligation.
    iIntros (ty1 ty2 tid l) "[P1 P2]".
    iDestruct (ty_deref with "P1") as (vl1) "[M1 V1]".
    iDestruct (ty_deref with "P2") as (vl2) "[M2 V2]".
    iPoseProof (ty_size_eq with "V1") as "#<-".
    iExists (vl1 ++ vl2). iSplitL "M1 M2".
    by rewrite heap_mapsto_vec_app; iFrame.
    by iExists vl1, vl2; iFrame.
  Qed.
  Next Obligation.
    iIntros (ty1 ty2 tid l vl) "H↦".
    iDestruct 1 as (vl1 vl2) "(-> & V1 & V2)".
    iPoseProof (ty_size_eq with "V1") as "#<-".
    rewrite heap_mapsto_vec_app. iDestruct "H↦" as "[H1 H2]".
    iSplitL "H1 V1"; first by iApply (ty_ref with "H1").
    by iApply (ty_ref with "H2").
  Qed.

  Next Obligation. iIntros (ty1 ty2 tid l) "[P1 P2]". iSplitL "P1"; by iApply ty_pin. Qed.
  Next Obligation.
    intros ty1 ty2 E κ l tid ps q ?. iIntros "#LFT /=H Htok".
    iMod (bor_sep with "LFT H") as "[H1 H2]"; first solve_ndisj.
    iMod (ty1.(ty_share) with "LFT H1 Htok") as "[? Htok]"; first solve_ndisj.
    iMod (ty2.(ty_share) with "LFT H2 Htok") as "[? Htok]"; first solve_ndisj.
    iModIntro. iFrame "Htok". iFrame.
  Qed.
  Next Obligation.
    intros ty1 ty2 κ κ' tid ps l. iIntros "/= #H⊑ [H1 H2]".
    iSplitL "H1"; by iApply (ty_shr_mono with "H⊑").
  Qed.
  Next Obligation. iIntros (ty1 ty2 κ tid l) "[S1 S2]". iSplitL "S1"; by iApply ty_shr_unpin. Qed.

  Global Instance product2_ne : NonExpansive2 product2.
  Proof.
    repeat intros ?; constructor=>/=.
    by rewrite (ty_size_ne _ _ _ H) (ty_size_ne _ _ _ H0).
    admit.
    by intros; setoid_rewrite ty_own_place_ne=>//=; rewrite (ty_size_ne _ _ _ H).
    by intros; setoid_rewrite ty_shr_ne=>//=; rewrite (ty_size_ne _ _ _ H).
    (* FIXME: this used to work just with: *)
    (* solve_type_proper. *)
  Admitted.

  Global Instance product2_mono E L:
    Proper (subtype E L ==> subtype E L ==> subtype E L) product2.
  Proof.
    iIntros (ty11 ty12 H1 ty21 ty22 H2). iIntros (qL) "HL".
    iDestruct (H1 with "HL") as "#H1". iDestruct (H2 with "HL") as "#H2".
    iIntros "!# #HE".
    iDestruct ("H1" with "HE") as (Hsz1) "(#O1 & #S1)".
    iDestruct ("H2" with "HE") as (Hsz2) "(#O2 & #S2)". iClear "H1 H2 HE".
    rewrite/type_incl/= Hsz1 Hsz2. iSplitL=>//. iSplit; iModIntro.
    - iIntros (??) "H". iDestruct "H" as (vl1 vl2) "(% & Hown1 & Hown2)".
      iExists _, _. iSplit. done. iSplitL "Hown1".
      + by iApply "O1".
      + by iApply "O2".
    - iIntros (κ tid ps l) "#[Hshr1 Hshr2]". iSplitL "Hshr1".
      by iApply ("S1" with "Hshr1"). by iApply ("S2" with "Hshr2").
  Qed.

  Global Instance product2_proper E L:
    Proper (eqtype E L ==> eqtype E L ==> eqtype E L) product2.
  Proof. by intros ??[]??[]; split; apply product2_mono. Qed.

  Global Instance product2_copy `{!Copy ty1} `{!Copy ty2} :
    Copy (product2 ty1 ty2).
  Proof.
    split.
    {
      (* TODO: this is almost the same as construct_prod_val' *)
      iIntros (tid l) "[Hop1 Hop2]".
      iDestruct (copy_own with "Hop1") as (vl1) "(Hl1 & #O1)".
      iDestruct (copy_own with "Hop2") as (vl2) "(Hl2 & #O2)".
      iExists (vl1 ++ vl2).
      iPoseProof (ty1.(ty_size_eq) with "O1") as "#<-".
      rewrite heap_mapsto_vec_app /=.
      iFrame. iModIntro. iExists vl1, vl2.
      iSplit; first by iPureIntro.
      by iFrame "#".
    }
    intros κ tid ps E F l q ? HF. iIntros "#LFT /= [H1 H2] Htl [Htok1 Htok2]".
    iMod (@copy_shr_acc with "LFT H1 Htl Htok1") as (q1 vl1) "(Htl & H↦1 & H1 & Hclose1)"; first solve_ndisj.
    { rewrite <-HF. apply shr_locsE_subseteq. simpl. clear. lia. }
    iMod (@copy_shr_acc with "LFT H2 Htl Htok2") as (q2 vl2) "(Htl & H↦2 & H2 & Hclose2)"; first solve_ndisj.
    { move: HF. rewrite /= -plus_assoc shr_locsE_shift.
      assert (shr_locsE l (ty_size ty1) ## shr_locsE (l +ₗ (ty_size ty1)) (ty_size ty2 + 1))
             by exact: shr_locsE_disj.
      set_solver. }
    iDestruct (na_own_acc with "Htl") as "[$ Htlclose]".
    { generalize (shr_locsE_shift l ty1.(ty_size) ty2.(ty_size)). simpl. set_solver+. }
    destruct (Qp_lower_bound q1 q2) as (qq & q'1 & q'2 & -> & ->). iExists qq.
    iDestruct (ty_size_eq with "H1") as "#>%".
    iDestruct (ty_size_eq with "H2") as "#>%".
    iDestruct "H↦1" as "[H↦1 H↦1f]". iDestruct "H↦2" as "[H↦2 H↦2f]".
    iExists (vl1 ++ vl2). iIntros "!>". iSplitL "H↦1 H↦2".
    by rewrite heap_mapsto_vec_app H0; iFrame.
    iSplitL "H1 H2".
    - by iModIntro; iExists vl1, vl2; iFrame. 
    - rewrite heap_mapsto_vec_app H0. iIntros "Htl [H↦1 H↦2]".
      iSpecialize ("Htlclose" with "Htl").
      iAssert (▷ l ↦∗{q'1} vl1)%I with "H↦1f" as "H↦1f".
      iAssert (▷ (l +ₗ ty_size ty1) ↦∗{q'2} vl2)%I with "H↦2f" as "H↦2f".
      iCombine "H↦1" "H↦1f" as "H↦1". iCombine "H↦2" "H↦2f" as "H↦2".
      iMod ("Hclose2" with "Htlclose H↦2") as "[Htl $]".
      by iMod ("Hclose1" with "Htl H↦1") as "[$$]".
  Qed.

  Global Instance product2_unpin `{!Unpin ty1} `{!Unpin ty2} :
    Unpin (product2 ty1 ty2).
  Proof.
    split.
    iIntros (tid ps1 ps2 l) "/=[H1 H2]". iSplitL "H1"; by iApply @unpin_own_change_ps.
    iIntros (κ tid ps1 ps2 l) "/=[H1 H2]". iSplitL "H1"; by iApply @unpin_shr_change_ps.
  Qed.

  Global Instance product2_send `{!Send ty1} `{!Send ty2} :
    Send (product2 ty1 ty2).
  Proof.
    split.
    - iIntros (tid1 tid2 vl). iDestruct 1 as (vl1 vl2) "(H & V1 & V2)".
      iExists vl1, vl2; iFrame. iSplitL "V1"; by iApply @send_val_change_tid.
    - iIntros (tid1 tid2 ps l) "/=[H1 H2]". iSplitL "H1"; by iApply @send_place_change_tid.
  Qed.

  Global Instance product2_sync `{!Sync ty1} `{!Sync ty2} :
    Sync (product2 ty1 ty2).
  Proof.
    iIntros (κ tid1 tid2 ps l) "/=[#Hshr1 #Hshr2]". iSplit; by iApply @sync_change_tid.
  Qed.

  Global Program Instance product2_drop `{!Drop ty1} `{!Drop ty2} : Drop (product2 ty1 ty2) :=
  {| drop_in_place :=
        funrec: <> ["p"] :=
          letcall: "_" := (drop_in_place ty1) ["p"]%E in
          letcall: "_" := (drop_in_place ty2) ["p" +ₗ #(ty_size ty1)]%E in
          return: [ #☠ ];
  |}.
  Next Obligation.
    iIntros (???????? [?<-]) "#LFT #HE Htl [Hop1 Hop2] Hk /=".
    do 2 wp_rec. iApply (drop_spec with "LFT HE Htl Hop1").
    iIntros "Htl Hp↦". do 2 wp_rec. wp_op.
    iApply (drop_spec with "LFT HE Htl Hop2").
    iIntros "Htl Hp2↦". do 4 wp_seq.
    iDestruct "Hp↦" as (vl1) "[Hl1↦ #H1]".
    iDestruct "Hp2↦" as (vl2) "[Hl2↦ #H2]".
    iApply ("Hk" with "Htl [Hl1↦ Hl2↦]").
    iExists (vl1 ++ vl2). iDestruct "H1" as %H1. iDestruct "H2" as %H2.
    by rewrite heap_mapsto_vec_app app_length H1 H2; iSplitL=>//=; iFrame.
  Qed.

  Definition product := foldr product2 unit0.
  Definition unit := product [].

  Global Instance product_wf tyl `{!TyWfLst tyl} : TyWf (product tyl) :=
    { ty_lfts := tyl_lfts tyl; ty_wf_E := tyl_wf_E tyl }.

  Lemma outlives_product ty1 ty2 ϝ `{!TyWf ty1, !TyWf ty2} :
    ty_outlives_E (product [ty1; ty2]) ϝ = ty_outlives_E ty1 ϝ ++ ty_outlives_E ty2 ϝ.
  Proof. rewrite /product /ty_outlives_E /= fmap_app //. Qed.

  Global Instance product_ne : NonExpansive product.
  Proof. intros ??. induction 1=>//=. by f_equiv. Qed.
  Global Instance product_mono E L:
    Proper (Forall2 (subtype E L) ==> subtype E L) product.
  Proof. intros ??. induction 1=>//=. by f_equiv. Qed.
  Lemma product_mono' E L tyl1 tyl2 :
    Forall2 (subtype E L) tyl1 tyl2 → subtype E L (product tyl1) (product tyl2).
  Proof. apply product_mono. Qed.
  Global Instance product_proper E L:
    Proper (Forall2 (eqtype E L) ==> eqtype E L) product.
  Proof. intros ??. induction 1=>//=. by f_equiv. Qed.
  Lemma product_proper' E L tyl1 tyl2 :
    Forall2 (eqtype E L) tyl1 tyl2 → eqtype E L (product tyl1) (product tyl2).
  Proof. apply product_proper. Qed.
  Global Instance product_copy tys : LstCopy tys → Copy (product tys).
  Proof. induction 1; apply _. Qed.
  Global Instance product_unpin tys : LstUnpin tys → Unpin (product tys).
  Proof. induction 1; apply _. Qed.
  Global Instance product_send tys : LstSend tys → Send (product tys).
  Proof. induction 1; apply _. Qed.
  Global Instance product_sync tys : LstSync tys → Sync (product tys).
  Proof. induction 1; apply _. Qed.

  Definition product_cons ty tyl :
    product (ty :: tyl) = product2 ty (product tyl) := eq_refl _.
  Definition product_nil :
    product [] = unit0 := eq_refl _.
End product.

Notation Π := product.

Section typing.
  Context `{!typeG Σ}.

  Global Instance prod2_assoc E L : Assoc (eqtype E L) product2.
  Proof.
    intros ???. apply eqtype_unfold. iIntros (?) "_ !# _".
    iSplit; first by rewrite /= assoc. iSplit; iIntros "!# *"; iSplit; iIntros "H".
    - iDestruct "H" as (vl1 vl') "(% & Ho1 & H)".
      iDestruct "H" as (vl2 vl3) "(% & Ho2 & Ho3)". subst.
      iExists _, _. iSplit. by rewrite assoc. iFrame. iExists _, _. by iFrame.
    - iDestruct "H" as (vl1 vl') "(% & H & Ho3)".
      iDestruct "H" as (vl2 vl3) "(% & Ho1 & Ho2)". subst.
      iExists _, _. iSplit. by rewrite -assoc. iFrame. iExists _, _. by iFrame.
    - iDestruct "H" as "(Hs1 & Hs2 & Hs3)". rewrite shift_loc_assoc_nat.
      by iFrame.
    - iDestruct "H" as "[[Hs1 Hs2] Hs3]". rewrite /= shift_loc_assoc_nat.
      by iFrame.
  Qed.

  Global Instance prod2_unit_leftid E L : LeftId (eqtype E L) unit product2.
  Proof.
    intros ty. apply eqtype_unfold. iIntros (?) "_ !# _". iSplit; first done.
    iSplit; iIntros "!# *"; iSplit; iIntros "H";
    try by [iDestruct "H" as "[_ H]"; rewrite shift_loc_0 |
        iSplit=>//; rewrite shift_loc_0].
    by iDestruct "H" as (vl1 vl2) "(-> & -> & H)".
    by iExists [], vl; iFrame.
  Qed.

  Global Instance prod2_unit_rightid E L : RightId (eqtype E L) unit product2.
  Proof.
    intros ty. apply eqtype_unfold. iIntros (?) "_ !# _".
    iSplit; first by rewrite /= -plus_n_O. iSplit; iIntros "!# *"; iSplit; iIntros "H";
    try by [iDestruct "H" as "[H _]" | iSplit].
    by iDestruct "H" as (vl1 vl2) "(-> & Hb & ->)"; rewrite app_nil_r.
    by iExists vl, []; iFrame; rewrite app_nil_r.
  Qed.

  Lemma prod_flatten E L tyl1 tyl2 tyl3 :
    eqtype E L (Π(tyl1 ++ Π tyl2 :: tyl3)) (Π(tyl1 ++ tyl2 ++ tyl3)).
  Proof.
    unfold product. induction tyl1; simpl; last by f_equiv.
    induction tyl2. by rewrite left_id. by rewrite /= -assoc; f_equiv.
  Qed.

  Lemma prod_flatten_l E L tyl1 tyl2 :
    eqtype E L (Π(Π tyl1 :: tyl2)) (Π(tyl1 ++ tyl2)).
  Proof. apply (prod_flatten _ _ []). Qed.
  Lemma prod_flatten_r E L tyl1 tyl2 :
    eqtype E L (Π(tyl1 ++ [Π tyl2])) (Π(tyl1 ++ tyl2)).
  Proof. by rewrite (prod_flatten E L tyl1 tyl2 []) app_nil_r. Qed.
  Lemma prod_app E L tyl1 tyl2 :
    eqtype E L (Π[Π tyl1; Π tyl2]) (Π(tyl1 ++ tyl2)).
  Proof. by rewrite -prod_flatten_r -prod_flatten_l. Qed.

  Lemma ty_outlives_E_elctx_sat_product E L tyl {Wf : TyWfLst tyl} α:
    elctx_sat E L (tyl_outlives_E tyl α) →
    elctx_sat E L (ty_outlives_E (Π tyl) α).
  Proof.
    intro Hsat. eapply eq_ind; first done. clear Hsat. rewrite /ty_outlives_E /=.
    induction Wf as [|ty [] ?? IH]=>//=. rewrite IH fmap_app //.
  Qed.
End typing.

Arguments product : simpl never.
Hint Opaque product : lrust_typing lrust_typing_merge.
Hint Resolve product_mono' product_proper' ty_outlives_E_elctx_sat_product
  : lrust_typing.
