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
    {| ty_size := 0; ty_copy := true; ty_own tid l := True%I; ty_shr κ tid l := True%I |}.
  Next Obligation. iIntros (tid l) "Hmt". iExists [# ]. rewrite heap_mapsto_vec_nil. eauto. Qed.
  Next Obligation. by iIntros (??????) "_ _ $". Qed.
  Next Obligation. by iIntros (????) "_ $". Qed.
  Next Obligation.
    iIntros (?????????) "_ _ Htok $".
    iDestruct (na_own_acc with "Htok") as "[$ Htok]"; first solve_ndisj.
    iExists 1%Qp, [# ]. iModIntro. rewrite heap_mapsto_vec_nil.
    do 2 (iSplitR; eauto).
    iIntros "Htok2 _". by iApply "Htok".
  Qed.

  Global Instance unit0_copy : Copy unit0.
  Proof. done. Qed.

  Global Instance unit0_send : Send unit0.
  Proof. done. Qed.

  Global Instance unit0_sync : Sync unit0.
  Proof. done. Qed.

  Program Definition product2 (ty1 ty2 : type) :=
    {| ty_size := ty1.(ty_size) + ty2.(ty_size);
       ty_copy := ty1.(ty_copy) && ty2.(ty_copy);
       ty_own tid l := (ty1.(ty_own) tid l ∗ ty2.(ty_own) tid (l +ₗ ty1.(ty_size)))%I;
       ty_shr κ tid l :=
         (ty1.(ty_shr) κ tid l ∗
          ty2.(ty_shr) κ tid (l +ₗ ty1.(ty_size)))%I |}.
  Next Obligation.
    iIntros (ty1 ty2 tid l) "[Hty1 Hty2]".
    iDestruct (ty_move with "Hty1") as (vl1) "[Hvl1 Hty1]".
    iDestruct (ty_move with "Hty2") as (vl2) "[Hvl2 Hty2]".
    iExists (vl1 +++ vl2). rewrite vec_to_list_app heap_mapsto_vec_app vec_to_list_length.
    iFrame.
    (* TODO is there a nicer way to do this? *)
    destruct (ty_copy ty1), (ty_copy ty2) => /=;
      try (iRevert "Hty1"; iIntros "#Hty1"); try (iRevert "Hty2"; iIntros "#Hty2"); try iModIntro;
    iIntros (l'); rewrite heap_mapsto_vec_app vec_to_list_length; iDestruct 1 as "[Hl1 Hl2]";
    by iSplitL "Hl1 Hty1"; [ iApply "Hty1" | iApply "Hty2" ].
  Qed.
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
  Next Obligation.
    intros ty1 ty2 κ tid E F l q ? ? HF. iIntros "#LFT [H1 H2] Htl [Htok1 Htok2]".
    destruct_and?.
    iMod (@ty_copy_shr_acc with "LFT H1 Htl Htok1") as (q1 vl1) "(Htl & Hmt1 & Hown1 & Hclose1)"; [done | solve_ndisj | |].
    { rewrite <-HF. apply shr_locsE_subseteq. simpl. clear. lia. }
    iMod (@ty_copy_shr_acc with "LFT H2 Htl Htok2") as (q2 vl2) "(Htl & Hmt2 & Hown2 & Hclose2)"; [done | solve_ndisj | |].
    { move: HF. rewrite /= -plus_assoc shr_locsE_shift.
      assert (shr_locsE l (ty_size ty1) ## shr_locsE (l +ₗ (ty_size ty1)) (ty_size ty2 + 1))
             by exact: shr_locsE_disj.
      set_solver. }
    iDestruct (na_own_acc with "Htl") as "[$ Htlclose]".
    { generalize (shr_locsE_shift l ty1.(ty_size) ty2.(ty_size)). simpl. set_solver+. }
    destruct (Qp_lower_bound q1 q2) as (qq & q'1 & q'2 & -> & ->). iExists qq, (vl1 +++ vl2).
    iModIntro. rewrite vec_to_list_app heap_mapsto_vec_app vec_to_list_length.
    iDestruct "Hmt1" as "[H↦1 H↦1f]". iDestruct "Hmt2" as "[H↦2 H↦2f]".
    iFrame.
    iSplitL "Hown1 Hown2".
    { iIntros "!#" (l'). rewrite heap_mapsto_vec_app vec_to_list_length.
      iDestruct 1 as "[Hmt1 Hmt2]". iSplitL "Hown1 Hmt1"; by [ iApply "Hown1" | iApply "Hown2" ]. }
    iIntros "Htl [H1 H2]".
    iDestruct ("Htlclose" with "Htl") as "Htl".
    iCombine "H1" "H↦1f" as "H↦1". iCombine "H2" "H↦2f" as "H↦2".
    iMod ("Hclose2" with "Htl H↦2") as "[Htl $]".
    by iMod ("Hclose1" with "Htl H↦1") as "[Htl $]".
  Qed.
  (* Global Instance product2_type_ne n: *)
    (* Proper (type_dist2 n ==> type_dist2 n ==> type_dist2 n) product2. *)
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
    iDestruct ("H1" with "HE") as (Hs1) "#(#Ho1 & #Hs1)". clear H1.
    iDestruct ("H2" with "HE") as "#(% & #Ho2 & #Hs2)". clear H2.
    iSplit; first by (iPureIntro; simpl; f_equal). iSplit; iAlways.
    - iIntros (??) "[Hown1 Hown2]".
      iSplitL "Hown1".
      + by iApply "Ho1".
      + rewrite Hs1. by iApply "Ho2".
    - iIntros (???) "#[Hshr1 Hshr2]". iSplit.
      + by iApply "Hs1".
      + rewrite Hs1. by iApply "Hs2".
  Qed.
  Global Instance product2_proper E L:
    Proper (eqtype E L ==> eqtype E L ==> eqtype E L) product2.
  Proof. by intros ??[]??[]; split; apply product2_mono. Qed.

  Global Instance product2_copy `{!Copy ty1} `{!Copy ty2} :
    Copy (product2 ty1 ty2).
  Proof. split => /=. by rewrite ! copy_ty_copy.  Qed.

  Global Instance product2_send `{!Send ty1} `{!Send ty2} :
    Send (product2 ty1 ty2).
  Proof.
    iIntros (tid1 tid2 vl) "[Hown1 Hown2]". iSplitL "Hown1"; by iApply @send_change_tid.
  Qed.

  Global Instance product2_sync `{!Sync ty1} `{!Sync ty2} :
    Sync (product2 ty1 ty2).
  Proof.
    iIntros (κ tid1 ti2 l) "[#Hshr1 #Hshr2]". iSplit; by iApply @sync_change_tid.
  Qed.

  Definition product := foldr product2 unit0.
  Definition unit := product [].

  Global Instance product_wf tyl `{!TyWfLst tyl} : TyWf (product tyl) :=
    { ty_lfts := tyl_lfts tyl; ty_wf_E := tyl_wf_E tyl }.

  Lemma outlives_product ty1 ty2 ϝ `{!TyWf ty1, !TyWf ty2} :
    ty_outlives_E (product [ty1; ty2]) ϝ = ty_outlives_E ty1 ϝ ++ ty_outlives_E ty2 ϝ.
  Proof. rewrite /product /ty_outlives_E /= fmap_app //. Qed.

  (* Global Instance product_type_ne n: Proper (Forall2 (type_dist2 n) ==> type_dist2 n) product. *)
  (* Proof. intros ??. induction 1=>//=. by f_equiv. Qed. *)
  (* Global Instance product_ne : NonExpansive product. *)
  (* Proof. intros ??. induction 1=>//=. by f_equiv. Qed. *)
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
    iSplit; iIntros "!# *"; iSplit;
      try iIntros "(Hs1 & Hs2 & Hs3)"; try iIntros "[[Hs1 Hs2] Hs3]";
        rewrite /= shift_loc_assoc_nat;iFrame.
  Qed.

  Global Instance prod2_unit_leftid E L : LeftId (eqtype E L) unit product2.
  Proof.
    intros ty. apply eqtype_unfold. iIntros (?) "_ !# _". iSplit; first done.
    iSplit; iIntros "!# *"; iSplit; iIntros "H".
    - iDestruct "H" as "(% & ?)". by rewrite shift_loc_0.
    - rewrite /= shift_loc_0. by iFrame.
    - iDestruct "H" as "(? & ?)". rewrite shift_loc_0.
      iApply ty_shr_mono; last done.
      iApply lft_incl_refl.
    - simpl. rewrite shift_loc_0. by iFrame.
  Qed.

  Global Instance prod2_unit_rightid E L : RightId (eqtype E L) unit product2.
  Proof.
    intros ty. apply eqtype_unfold. iIntros (?) "_ !# _".
    iSplit; first by rewrite /= -plus_n_O. iSplit; iIntros "!# *"; iSplit; iIntros "H".
    - by iDestruct "H" as "(? & %)".
    - iFrame.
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
