From iris.proofmode Require Import tactics.
From iris.algebra Require Import list.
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
    {| ct_size := 0;  ct_own tid l := True%I; ct_shr κ tid l := True%I |}.
  Next Obligation.
    iIntros (tid vl) "_". iExists []. rewrite heap_mapsto_vec_nil. auto.
  Qed.
  Next Obligation. by iIntros (??????) "_ _ $". Qed.
  Next Obligation. by iIntros (????) "_ $". Qed.

  Global Instance unit0_copy : Copy unit0.
  Proof.
    split.
    { iIntros (??) "#Hop".
      iDestruct (unit0.(ty_deref) with "Hop") as (vl) "[Hmt Hown]".
      iExists vl. by iSplit. }
    iIntros (????????) "_ _ Htok $".
    iDestruct (na_own_acc with "Htok") as "[$ Htok]"; first solve_ndisj.
    iExists 1%Qp. iModIntro.
    iAssert (unit0.(ty_own_place) tid l) as "#Hop"=>//; rewrite ty_own_place_val_equiv.
    iDestruct "Hop" as (vl) "[Hmt Hown]". iExists vl. iSplitR "Htok"=>//.
    iSplitR "Htok"=>//. by iIntros "Htok2 _"; iApply "Htok".
  Qed.

  Global Instance unit0_send : Send unit0.
  Proof. iIntros (tid1 tid2 vl) "H". done. Qed.

  Global Instance unit0_sync : Sync unit0.
  Proof. iIntros (????) "_". done. Qed.

  (* Only goes in one direction; not a split *)
  Lemma construct_prod_val' tid ty1 ty2 q l :
    l ↦∗{q}: ty1.(ty_own_val) tid ∗ (l +ₗ ty1.(ty_size)) ↦∗{q}: ty2.(ty_own_val) tid ⊢
    ∃ vl : list val, l ↦∗{q} vl
    ∗ (⌜length vl = (ty_size ty1 + ty_size ty2)%nat⌝
        ∗ (∀ l0 : loc, l0 ↦∗ vl
            -∗ ty_own_place ty1 tid l0 ∗ ty_own_place ty2 tid (l0 +ₗ ty_size ty1))).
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
    ty_own_place ty1 tid l ∗ ty_own_place ty2 tid (l +ₗ ty_size ty1) ⊣⊢
    ∃ vl : list val, l ↦∗ vl
    ∗ (⌜length vl = (ty_size ty1 + ty_size ty2)%nat⌝
         ∗ (∀ l0 : loc, l0 ↦∗ vl
              -∗ ty_own_place ty1 tid l0 ∗ ty_own_place ty2 tid (l0 +ₗ ty_size ty1))).
  Proof.
    iSplit.
    - rewrite -construct_prod_val'. iIntros "[P1 P2]". iSplitL "P1".
      by iApply (ty1.(ty_deref) with "P1").
      by iApply (ty2.(ty_deref) with "P2").
    - by iDestruct 1 as (vl) "(Hl & % & Hp)"; iApply "Hp".
  Qed.

  Program Definition product2 (ty1 ty2 : type) :=
    {| ct_size := ty1.(ty_size) + ty2.(ty_size);
       ct_own tid l := (ty1.(ty_own_place) tid l ∗ ty2.(ty_own_place) tid (l +ₗ ty1.(ty_size)))%I;
       ct_shr κ tid l :=
         (ty1.(ty_shr) κ tid l ∗
          ty2.(ty_shr) κ tid (l +ₗ ty1.(ty_size)))%I |}.
  Next Obligation. iIntros (ty1 ty2 tid l) "(P1 & P2)". iApply split_prod_place. iFrame. Qed.
  Next Obligation.
    intros ty1 ty2 E κ l tid q ?. iIntros "#LFT /=H Htok".
    iMod (bor_sep with "LFT H") as "[H1 H2]"; first solve_ndisj.
    iMod (ty1.(ty_share) with "LFT H1 Htok") as "[? Htok]"; first solve_ndisj.
    iMod (ty2.(ty_share) with "LFT H2 Htok") as "[? Htok]"; first solve_ndisj.
    iModIntro. iFrame "Htok". iFrame.
  Qed.
  Next Obligation.
    intros ty1 ty2 κ κ' tid l. iIntros "/= #H⊑ [H1 H2]".
    iSplitL "H1"; by iApply (ty_shr_mono with "H⊑").
  Qed.

  (* Global Instance product2_type_ne n: *)
  (*   Proper (type_dist2 n ==> type_dist2 n ==> type_dist2 n) product2. *)
  (* Proof. solve_type_proper. Qed. *)

  (* Global Instance product2_ne : *)
  (*   NonExpansive2 product2. *)
  (* Proof. *)
  (*   constructor; *)
  (*     solve_proper_core ltac:(fun _ => (eapply ty_size_ne; try reflexivity) || f_equiv). *)
  (* Qed. *)

  Global Instance product2_mono E L:
    Proper (subtype E L ==> subtype E L ==> subtype E L) product2.
  Proof.
    iIntros (ty11 ty12 H1 ty21 ty22 H2). iIntros (qL) "HL".
    iDestruct (H1 with "HL") as "#H1". iDestruct (H2 with "HL") as "#H2".
    iClear "∗". iIntros "!# #HE".
    iSpecialize ("H1" with "HE"); iSpecialize ("H2" with "HE").
    iPoseProof (type_incl_unfold_place with "H1") as "(% & #O1 & #S1)".
    iPoseProof (type_incl_unfold_place with "H2") as "(% & #O2 & #S2)".
    iApply type_incl_ct.
    by rewrite /= H H0.
    (* TODO: fix this so it doesn't require simpl before intros *)
    - iIntros (tid l) "!>".
      rewrite/ty_own_place/=. iIntros "(Hop1 & Hop2)".
      iSplitL "Hop1".
      by iApply ("O1" with "Hop1").
      by rewrite H; iApply ("O2" with "Hop2").
    - iIntros (κ tid l) "!>".
      rewrite/ty_shr//=. iIntros "#(Hshr1 & Hshr2)".
      iSplitL "Hshr1".
      by iApply ("S1" with "Hshr1").
      by rewrite H; iApply ("S2" with "Hshr2").
  Qed.

  Global Instance product2_proper E L:
    Proper (eqtype E L ==> eqtype E L ==> eqtype E L) product2.
  Proof. by intros ??[]??[]; split; apply product2_mono. Qed.

  Global Instance product2_copy `{!Copy ty1} `{!Copy ty2} :
    Copy (product2 ty1 ty2).
  Proof.
    split.
    {
      iIntros (tid l) "/= [Hop1 Hop2]".
      iDestruct (copy_own with "Hop1") as (vl1) "(Hl1 & #O1)".
      iDestruct (copy_own with "Hop2") as (vl2) "(Hl2 & #O2)".
      iExists (vl1 ++ vl2).
      iPoseProof (ty1.(ty_size_eq) with "O1") as "%".
      iPoseProof (ty2.(ty_size_eq) with "O2") as "%".
      rewrite heap_mapsto_vec_app /ct_own_val /= app_length H H0.
      iFrame. iModIntro. iSplit; first by iPureIntro.
      iIntros (l'). rewrite heap_mapsto_vec_app. iIntros "(Hl1 & Hl2)".
      iSplitL "Hl1". by iApply (ty_ref with "Hl1 O1").
      by rewrite H; iApply (ty_ref with "Hl2 O2").
    }
    intros κ tid E F l q ? HF. iIntros "#LFT /= [H1 H2] Htl [Htok1 Htok2]".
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

  (* TODO: rewrite using lemmas for ct *)
  Global Instance product2_send `{!Send ty1} `{!Send ty2} :
    Send (product2 ty1 ty2).
  Proof.
    apply send_ct.
    iIntros (tid1 tid2 l) "/=[H1 H2]". iSplitL "H1"; by iApply @send_place_change_tid.
  Qed.

  Global Instance product2_sync `{!Sync ty1} `{!Sync ty2} :
    Sync (product2 ty1 ty2).
  Proof.

    iIntros (κ tid1 ti2 l) "/=[#Hshr1 #Hshr2]". iSplit; by iApply @sync_change_tid.
  Qed.

  Definition product := foldr product2 unit0.
  Definition unit := product [].

  Global Instance product_wf tyl `{!TyWfLst tyl} : TyWf (product tyl) :=
    { ty_lfts := tyl_lfts tyl; ty_wf_E := tyl_wf_E tyl }.

  Lemma outlives_product ty1 ty2 ϝ `{!TyWf ty1, !TyWf ty2} :
    ty_outlives_E (product [ty1; ty2]) ϝ = ty_outlives_E ty1 ϝ ++ ty_outlives_E ty2 ϝ.
  Proof. rewrite /product /ty_outlives_E /= fmap_app //. Qed.

  (* TODO: check why f_equiv fails *)
  (* Global Instance product_type_ne n: Proper (Forall2 (type_dist2 n) ==> type_dist2 n) product. *)
  (* Proof. intros ??. induction 1=>//=. by f_equiv. Qed. *)
  (* Global Instance product_ne : NonExpansive product. *)
  (* Proof. intros ??. induction 1=>//=. by f_equiv. Qed. *)
  (* Global Instance product_mono E L: *)
  (*   Proper (Forall2 (subtype E L) ==> subtype E L) product. *)
  (* Proof. intros ??. induction 1=>//=. by f_equiv. Qed. *)
  (* Lemma product_mono' E L tyl1 tyl2 : *)
  (*   Forall2 (subtype E L) tyl1 tyl2 → subtype E L (product tyl1) (product tyl2). *)
  (* Proof. apply product_mono. Qed. *)
  (* Global Instance product_proper E L: *)
  (*   Proper (Forall2 (eqtype E L) ==> eqtype E L) product. *)
  (* Proof. intros ??. induction 1=>//=. by f_equiv. Qed. *)
  (* Lemma product_proper' E L tyl1 tyl2 : *)
  (*   Forall2 (eqtype E L) tyl1 tyl2 → eqtype E L (product tyl1) (product tyl2). *)
  (* Proof. apply product_proper. Qed. *)
  Global Instance product_copy tys : LstCopy tys → Copy (product tys).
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
    iSplit; first by rewrite /= assoc. iSplit; iIntros "!# *";
    rewrite/ty_own_val/=/ct_own_val/= assoc; iSplit; try iIntros "[$ H]" (l) "Hmt".
    by iDestruct ("H" with "Hmt") as "(A & B & C)";
        rewrite shift_loc_assoc_nat; iFrame.
    by iDestruct ("H" with "Hmt") as "((A & B) & C)";
        rewrite shift_loc_assoc_nat; iFrame.
    by iDestruct 1 as "((A & B) & C)";
        rewrite shift_loc_assoc_nat; iFrame.
    by iDestruct 1 as "((A & B) & C)";
        rewrite shift_loc_assoc_nat; iFrame.
  Qed.

  Global Instance prod2_unit_leftid E L : LeftId (eqtype E L) unit product2.
  Proof.
    intros ty. apply eqtype_unfold. iIntros (?) "_ !# _". iSplit; first done.
    iSplit; iIntros "!# *"; iSplit; iIntros "H".
    - iDestruct "H" as (? ?) "(% & % & ?)". by subst.
    - iExists [], _. eauto.
    - iDestruct "H" as "(? & ?)". rewrite shift_loc_0.
      iApply ty_shr_mono; last done.
      iApply lft_incl_refl.
    - simpl. rewrite shift_loc_0. by iFrame.
  Qed.

  Global Instance prod2_unit_rightid E L : RightId (eqtype E L) unit product2.
  Proof.
    intros ty. apply eqtype_unfold. iIntros (?) "_ !# _".
    iSplit; first by rewrite /= -plus_n_O. iSplit; iIntros "!# *"; iSplit; iIntros "H".
    - iDestruct "H" as (? ?) "(% & ? & %)". subst. by rewrite app_nil_r.
    - iExists _, []. rewrite app_nil_r. eauto.
    - iDestruct "H" as "(? & _)". done.
    - simpl. iFrame.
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
