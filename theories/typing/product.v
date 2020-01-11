From iris.proofmode Require Import tactics.
From iris.algebra Require Import list.
From lrust.lang.lib Require Import new_delete.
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
    {| ct_size := 0;  ct_own tid ps l := True%I; ct_shr κ tid ps l := True%I |}.
  Next Obligation.
    iIntros (tid l) "_". iExists []. rewrite heap_mapsto_vec_nil. auto.
  Qed.
  Next Obligation. done. Qed.
  Next Obligation. by iIntros (???????) "_ _ $". Qed.
  Next Obligation. by iIntros (?????) "_ $". Qed.
  Next Obligation. done. Qed.

  Global Instance unit0_copy : Copy unit0.
  Proof.
    split.
    { iIntros (??) "#Hop".
      iDestruct (unit0.(ty_deref) with "Hop") as (vl) "[Hmt Hown]".
      iExists vl. by iSplit. }
    iIntros (?????????) "_ _ Htok $".
    iDestruct (na_own_acc with "Htok") as "[$ Htok]"; first solve_ndisj.
    iExists 1%Qp. iModIntro.
    iAssert (unit0.(ty_own_place) tid NotPinned l) as "#Hop"=>//; rewrite ty_own_place_val_equiv.
    iDestruct "Hop" as (vl) "[Hmt Hown]". iExists vl. iSplitR "Htok"=>//.
    iSplitR "Htok"=>//. by iIntros "Htok2 _"; iApply "Htok".
  Qed.

  Global Instance unit0_send : Send unit0.
  Proof. split; by iIntros. Qed.

  Global Instance unit0_sync : Sync unit0.
  Proof. iIntros (?????) "_". done. Qed.

  Global Instance unit0_unpin : Unpin unit0.
  Proof. done. Qed.

  Program Definition product2_tyl (ty1 ty2:typelike) : typelike :=
    {| tyl_size := ty1.(tyl_size) + ty2.(tyl_size);
       tyl_own b tid l :=
         match b with
         | Owned wl => ty1.(tyl_own) (Owned wl) tid l ∗ ty2.(tyl_own) (Owned wl) tid (l +ₗ ty1.(tyl_size))
         | Uniq κ => |={lftE}=> ty1.(tyl_own) (Uniq κ) tid l ∗ ty2.(tyl_own) (Uniq κ) tid (l +ₗ ty1.(tyl_size))
         | Shr κ => ty1.(tyl_own) (Shr κ) tid l ∗ ty2.(tyl_own) (Shr κ) tid (l +ₗ ty1.(tyl_size))
         end%I;
    |}%I.
  Next Obligation.
    iIntros (ty1 ty2 tid l) "[H1 H2]".
    iDestruct (tyl_own_to_later with "H1") as "$".
    iDestruct (tyl_own_to_later with "H2") as "$".
  Qed.
  Next Obligation.
    iIntros (ty1 ty2 tid l) "[H1 H2]".
    iDestruct (tyl_own_from_later with "H1") as "$".
    iDestruct (tyl_own_from_later with "H2") as "$".
  Qed.
  Next Obligation.
    intros ty1 ty2 κ κ' tid l. iIntros "/= #H⊑ [H1 H2]".
    iSplitL "H1"; by iApply (tyl_shr_mono with "H⊑").
  Qed.

  Lemma product2_tyl_split E ty1 ty2 b tid l:
    lftE ⊆ E →
    tyl_own (product2_tyl ty1 ty2) b tid l ={E}=∗ tyl_own ty1 b tid l ∗ tyl_own ty2 b tid (l +ₗ ty1.(tyl_size)).
  Proof.
    move: b => [?|κ|κ] ?; iIntros "Hown /="; try by iFrame.
    iMod (fupd_mask_mono with "Hown") as "Hown"; first solve_ndisj.
    by iFrame.
  Qed.

  Lemma product2_tyl_combine ty1 ty2 b tid l:
    tyl_own ty1 b tid l -∗ tyl_own ty2 b tid (l +ₗ ty1.(tyl_size)) -∗ tyl_own (product2_tyl ty1 ty2) b tid l.
  Proof. move: b => [?|κ|κ]; by iIntros "$ $". Qed.

  Lemma product2_tyl_split_eq ty1 ty2 ty1' ty2' b tid l:
    (□((tyl_own ty1 b tid l ∗ tyl_own ty2 b tid (l +ₗ ty1.(tyl_size))) ↔ (tyl_own ty1' b tid l ∗ tyl_own ty2' b tid (l +ₗ ty1'.(tyl_size)))) -∗
    tyl_own (product2_tyl ty1 ty2) b tid l ↔ tyl_own (product2_tyl ty1' ty2') b tid l)%I.
  Proof. iIntros "#Heq". move: b => [?|κ|κ] //. by iSplit; iIntros ">H"; iModIntro; iApply "Heq". Qed.

  Lemma product2_tyl_mono' ty1 ty1' ty2 ty2':
    typelike_eq ty1 ty1' -∗ typelike_eq ty2 ty2' -∗ typelike_eq (product2_tyl ty1 ty2) (product2_tyl ty1' ty2').
  Proof.
    iDestruct 1 as (Hsz1) "#Ho1". iDestruct 1 as (Hsz2) "#Ho2".
    iSplit; first by rewrite /= Hsz1 Hsz2.
    iIntros "!#" (b tid l).
    iApply product2_tyl_split_eq. iModIntro. rewrite Hsz1.
    iSplit; iDestruct 1 as "[H1 H2]"; iSplitL "H1"; try by [iApply "Ho1"]; by iApply "Ho2".
  Qed.

  Global Instance product2_tyl_mono E L :
    Proper (eqtypelike E L ==> eqtypelike E L ==> eqtypelike E L) product2_tyl.
  Proof.
    move => ty1 ty1' Hty1 ty2 ty2' Hty2. iIntros (?) "HL".
    iDestruct (Hty1 with "HL") as "#Hty1". iDestruct (Hty2 with "HL") as "#Hty2".
    iIntros "!# #LFT #HE". iApply product2_tyl_mono'. by iApply "Hty1". by iApply "Hty2".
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
    {| ct_size := ty1.(ty_size) + ty2.(ty_size);
       ct_own tid ps l := (ty1.(ty_own_place) tid ps l ∗
                          ty2.(ty_own_place) tid ps (l +ₗ ty1.(ty_size)))%I;
       ct_shr κ tid ps l := (ty1.(ty_shr) κ tid ps l ∗
                            ty2.(ty_shr) κ tid ps (l +ₗ ty1.(ty_size)))%I |}.
  Next Obligation. iIntros (ty1 ty2 tid l) "[P1 P2]". iApply split_prod_place. iFrame. Qed.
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
  Proof. solve_type_proper. Qed.

  Global Instance product2_mono E L:
    Proper (subtype E L ==> subtype E L ==> subtype E L) product2.
  Proof.
    iIntros (ty11 ty12 H1 ty21 ty22 H2). iIntros (qL) "HL".
    iDestruct (H1 with "HL") as "#H1". iDestruct (H2 with "HL") as "#H2".
    iIntros "!# #HE".
    iDestruct ("H1" with "HE") as (Hsz1) "(#O1 & #S1)".
    iDestruct ("H2" with "HE") as (Hsz2) "(#O2 & #S2)". iClear "H1 H2 HE".
    rewrite/type_incl/= Hsz1 Hsz2. iSplitL=>//. iSplit.
    - iIntros (tid ps vl) "!> [Hop1 Hop2]". iSplitL "Hop1".
      by iApply ("O1" with "Hop1"). by iApply ("O2" with "Hop2").
    - iIntros (κ tid ps l) "!> #[Hshr1 Hshr2]". iSplitL "Hshr1".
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
      iPoseProof (ty1.(ty_size_eq) with "O1") as "%".
      iPoseProof (ty2.(ty_size_eq) with "O2") as "%".
      rewrite heap_mapsto_vec_app /ty_own_val/= /ct_own_val /= app_length H H0.
      iFrame. iModIntro. iSplit; first by iPureIntro.
      iIntros (l'). rewrite heap_mapsto_vec_app. iIntros "(Hl1 & Hl2)".
      iSplitL "Hl1". by iApply (ty_ref with "Hl1 O1").
      by rewrite H; iApply (ty_ref with "Hl2 O2").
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
    - rewrite/ct_own_val/= app_length H0 H1.
      iSplitR=>//. iIntros (l'). rewrite heap_mapsto_vec_app.
      iIntros "!> [Hl1 Hl2]". iSplitL "Hl1 H1".
      by iApply (ty_ref with "Hl1 H1").
      by rewrite H0; iApply (ty_ref with "Hl2 H2").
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
    apply unpin_ct.
    iIntros (tid ps1 ps2 l) "/=[H1 H2]". iSplitL "H1"; by iApply @unpin_own_change_ps.
    iIntros (κ tid ps1 ps2 l) "/=[H1 H2]". iSplitL "H1"; by iApply @unpin_shr_change_ps.
  Qed.

  Global Instance product2_send `{!Send ty1} `{!Send ty2} :
    Send (product2 ty1 ty2).
  Proof.
    apply send_ct.
    iIntros (tid1 tid2 ps l) "/=[H1 H2]". iSplitL "H1"; by iApply @send_place_change_tid.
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

  Lemma product2_fold ty1 ty2 :
    lft_ctx -∗
    typelike_eq (◁ (product2 ty1 ty2)) (product2_tyl (◁ ty1) (◁ ty2)).
  Proof.
    iIntros "#LFT". iSplit => //. iIntros "!#" ([|κ'|κ'] tid l); try by iSplit; iIntros.
    - iSplit => /=.
      + by iIntros "[$ $]".
      + iIntros "[H1 H2] !#". by iFrame.
    - iSplit => /=.
      + iIntros ">H". by iMod (bor_sep with "LFT H") as "[$ $]".
      + iIntros ">[>H1 >H2]". by iMod (bor_combine with "LFT H1 H2") as "?".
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
    iSplit; first by rewrite /= assoc.
    iSplit; iIntros "!# *"; rewrite /= assoc; iSplit;
      by iDestruct 1 as "[[A B] C]";
        rewrite shift_loc_assoc_nat; iFrame.
  Qed.

  Global Instance prod2_unit_leftid E L : LeftId (eqtype E L) unit product2.
  Proof.
    intros ty. apply eqtype_unfold. iIntros (?) "_ !# _". iSplit; first done.
    iSplit; iIntros "!# *"; iSplit; iIntros "H";
    by [iDestruct "H" as "[_ H]"; rewrite shift_loc_0 |
        iSplit=>//; rewrite shift_loc_0].
  Qed.

  Global Instance prod2_unit_rightid E L : RightId (eqtype E L) unit product2.
  Proof.
    intros ty. apply eqtype_unfold. iIntros (?) "_ !# _".
    iSplit; first by rewrite /= -plus_n_O. iSplit; iIntros "!# *"; iSplit; iIntros "H";
    by [iDestruct "H" as "[H _]" | iSplit].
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
(* Otherwise class search for FoldTypelike diverges. *)
Hint Opaque product2 product2_tyl : typeclass_instances lrust_typing.

Arguments product : simpl never.
Hint Opaque product : lrust_typing lrust_typing_merge.
Hint Resolve product_mono' product_proper' ty_outlives_E_elctx_sat_product
  : lrust_typing.
