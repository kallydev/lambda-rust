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

  Program Definition product2 (ty1 ty2 : type) : type :=
    {| ty_size := ty1.(ty_size) + ty2.(ty_size);
       ty_own_val tid vl := False%I;
       ty_own_place tid l := (ty1.(ty_own_place) tid l ∗ ty2.(ty_own_place) tid (l +ₗ ty1.(ty_size)))%I;
       ty_uniq κ tid γ := (∃ γ1 γ2, &{κ} (∃ l, (1/2).@[l@γ] ∗ (1/2).@[l@γ1] ∗ (1/2).@[(l +ₗ ty1.(ty_size))@γ2])
                                         ∗ ty1.(ty_uniq) κ tid γ1 ∗ ty2.(ty_uniq) κ tid γ2)%I;
       ty_shr κ tid l :=
         (ty1.(ty_shr) κ tid l ∗
          ty2.(ty_shr) κ tid (l +ₗ ty1.(ty_size)))%I |}.
  Next Obligation. admit. (* iIntros (ty1 ty2 tid l) "(P1 & P2)". iApply split_prod_place. iFrame. Qed. *) Admitted.
  Next Obligation. admit. Admitted.
  Next Obligation. admit. Admitted.
  Next Obligation.
    iIntros (ty1 ty2 E l γ κ tid ?) "#LFT [H1 H2] Hγ".
    iMod (frac_loc_alloc l) as (γ1) "[Hγ11 Hγ12]".
    iMod (frac_loc_alloc (l +ₗ ty_size ty1)) as (γ2) "[Hγ21 Hγ22]".
    iMod (ty_borrow with "LFT H1 Hγ12") as "[Hbor1 Hinh1]"; first solve_ndisj.
    iMod (ty_borrow with "LFT H2 Hγ22") as "[Hbor2 Hinh2]"; first solve_ndisj.
    iMod (bor_create _ _ (∃ l, (_).@[l@γ] ∗ (_).@[l@γ1] ∗ (_).@[_@γ2])%I with "LFT [Hγ Hγ11 Hγ21]") as "[Hborγ Hinhγ]"; [solve_ndisj | iExists l; iFrame |].
    iModIntro. iSplitL "Hbor1 Hbor2 Hborγ"; first by iExists _, _; iFrame.
    iIntros "#Hκ". iMod ("Hinh1" with "Hκ") as (l1) "[Hγ1 Hown1]". iMod ("Hinh2" with "Hκ") as (l2) "[Hγ2 Hown2]".
    iMod ("Hinhγ" with "Hκ") as (l3) "(Hγ & Hγ11 & Hγ22)". do 2 iModIntro.
    iDestruct (frac_loc_agree with "[$Hγ1 $Hγ11]") as %<-.
    iDestruct (frac_loc_agree with "[$Hγ2 $Hγ22]") as %->.
    iExists _. by iFrame.
  Qed.
  Next Obligation.
    iIntros (ty1 ty2 E γ κ κ' tid ?) "#LFT".
    iDestruct 1 as (γ1 γ2) "(Hγ & H1 & H2)".
    iMod (rebor with "LFT Hγ") as "[Hborγ Hinhγ]"; first solve_ndisj.
    iMod (ty_reborrow with "LFT H1") as "[Hbor1 Hinh1]"; first solve_ndisj.
    iMod (ty_reborrow with "LFT H2") as "[Hbor2 Hinh2]"; first solve_ndisj.
    iModIntro. iSplitL "Hbor1 Hbor2 Hborγ"; first by iExists _, _; iFrame.
    iIntros "#Hκ". iExists _, _.
    iMod ("Hinh1" with "Hκ") as "$". iMod ("Hinh2" with "Hκ") as "$".
      by iMod ("Hinhγ" with "Hκ") as "$".
  Qed.
  Next Obligation.
    iIntros (ty1 ty2 E tid γ κ q ?) "#LFT Hbor (Htok1 & Htok2 & Htok3)".
    iDestruct "Hbor" as (γ1 γ2) "(Hγ & H1 & H2)".
    iMod (bor_acc with "LFT Hγ Htok1") as "[Hγ Hcγ]"; first solve_ndisj.
    iDestruct "Hγ" as (l) "(Hγ & >Hγ1 & >Hγ2)".
    iMod (ty_uniq_acc with "LFT H1 Htok2") as (l1) "(H1 & >Hγ1' & Hc1)"; first solve_ndisj.
    iMod (ty_uniq_acc with "LFT H2 Htok3") as (l2) "(H2 & >Hγ2' & Hc2)"; first solve_ndisj.
    iDestruct (frac_loc_agree with "[$Hγ1 $Hγ1']") as %<-.
    iDestruct (frac_loc_agree with "[$Hγ2 $Hγ2']") as %<-.
    iExists _. iFrame. iIntros "!#". iDestruct 1 as (l') "(>Hγ & H1 & H2)".
    iMod (frac_loc_upd _ _ l' with "[$Hγ1 $Hγ1']") as "[Hγ1 Hγ1']".
    iMod (frac_loc_upd _ _ (l' +ₗ ty_size ty1) with "[$Hγ2 $Hγ2']") as "[Hγ2 Hγ2']".
    iMod ("Hcγ" with "[Hγ Hγ1 Hγ2]") as "[? $]"; first by iExists _; iFrame.
    iMod ("Hc1" with "[Hγ1' H1]") as "[? $]"; first by iExists _; iFrame.
    iMod ("Hc2" with "[Hγ2' H2]") as "[? $]"; first by iExists _; iFrame.
    iExists _, _. by iFrame.
  Qed.
  Next Obligation.
    iIntros (ty1 ty2 κ κ' tid γ) "#Hlft".
    iDestruct 1 as (γ1 γ2) "(Hγ & H1 & H2)".
    iExists _, _. iSplitL "Hγ"; last iSplitL "H1".
    - by iApply bor_shorten.
    - by iApply ty_uniq_mono.
    - by iApply ty_uniq_mono.
  Qed.
  Next Obligation.
    intros ty1 ty2 E κ γ tid q ?. iIntros "#LFT /=Hbor [Htok Htok2]".
    iDestruct "Hbor" as (γ1 γ2) "(Hγ & H1 & H2)".
    iMod (ty1.(ty_share) with "LFT H1 Htok") as (l1) "(Hγ1 & ? & Htok)"; first solve_ndisj.
    iMod (ty2.(ty_share) with "LFT H2 Htok") as (l2) "(Hγ2 & ? & Htok)"; first solve_ndisj.
    iMod (bor_exists with "LFT Hγ") as (l) "Hγ"; first solve_ndisj.
    iMod (bor_sep with "LFT Hγ") as "[Hγ Hγ12]"; first solve_ndisj.
    iMod (bor_acc with "LFT Hγ12 Htok") as "[[>H1 >H2] Hc1]"; first solve_ndisj.
    iMod (frac_bor_acc with "LFT Hγ1 Htok2") as (q') "[>Hq Hc2]"; first solve_ndisj.
    iDestruct (frac_loc_agree with "[$Hq $H1]") as %->.
    iMod ("Hc2" with "Hq") as "Htok2".
    iMod (frac_bor_acc with "LFT Hγ2 Htok2") as (?) "[>Hq Hc2]"; first solve_ndisj.
    iDestruct (frac_loc_agree with "[$Hq $H2]") as %->.
    iMod ("Hc2" with "Hq") as "$".
    iMod ("Hc1" with "[$H1 $H2]") as "[Hbor $]".
    iExists _. iFrame. by iApply bor_fracture.
  Qed.
  Next Obligation.
    intros ty1 ty2 κ κ' tid l. iIntros "/= #H⊑ [H1 H2]".
    iSplitL "H1"; by iApply (ty_shr_mono with "H⊑").
  Qed.

  (* Global Instance product2_ne : NonExpansive2 product2. *)
  (* Proof. solve_type_proper. Qed. *)

  Global Instance product2_mono E L:
    Proper (subtype E L ==> subtype E L ==> subtype E L) product2.
  Proof.
    iIntros (ty11 ty12 H1 ty21 ty22 H2). iIntros (qL) "HL".
    iDestruct (H1 with "HL") as "#H1". iDestruct (H2 with "HL") as "#H2".
    iIntros "!# #HE".
    iDestruct ("H1" with "HE") as (Hsz1) "(#O1 & #S1)".
    iDestruct ("H2" with "HE") as (Hsz2) "(#O2 & #S2)". iClear "H1 H2 HE".
    rewrite/type_incl/= Hsz1 Hsz2. iSplitL=>//. iSplit.
    - iIntros (tid vl) "!> [Hop1 Hop2]". iSplitL "Hop1".
      by iApply ("O1" with "Hop1"). by iApply ("O2" with "Hop2").
    - iIntros (κ tid l) "!> #[Hshr1 Hshr2]". iSplitL "Hshr1".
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
      admit.
      (* rewrite heap_mapsto_vec_app /ty_own_val/= /ct_own_val /= app_length H H0. *)
      (* iFrame. iModIntro. iSplit; first by iPureIntro. *)
      (* iIntros (l'). rewrite heap_mapsto_vec_app. iIntros "(Hl1 & Hl2)". *)
      (* iSplitL "Hl1". by iApply (ty_ref with "Hl1 O1"). *)
      (* by rewrite H; iApply (ty_ref with "Hl2 O2"). *)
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
      admit.
    (* iSplitL "H1 H2". *)
    (* - rewrite/ct_own_val/= app_length H0 H1. *)
    (*   iSplitR=>//. iIntros (l'). rewrite heap_mapsto_vec_app. *)
    (*   iIntros "!> [Hl1 Hl2]". iSplitL "Hl1 H1". *)
    (*   by iApply (ty_ref with "Hl1 H1"). *)
    (*   by rewrite H0; iApply (ty_ref with "Hl2 H2"). *)
    (* - rewrite heap_mapsto_vec_app H0. iIntros "Htl [H↦1 H↦2]". *)
    (*   iSpecialize ("Htlclose" with "Htl"). *)
    (*   iAssert (▷ l ↦∗{q'1} vl1)%I with "H↦1f" as "H↦1f". *)
    (*   iAssert (▷ (l +ₗ ty_size ty1) ↦∗{q'2} vl2)%I with "H↦2f" as "H↦2f". *)
    (*   iCombine "H↦1" "H↦1f" as "H↦1". iCombine "H↦2" "H↦2f" as "H↦2". *)
    (*   iMod ("Hclose2" with "Htlclose H↦2") as "[Htl $]". *)
    (*   by iMod ("Hclose1" with "Htl H↦1") as "[$$]". *)
  (* Qed. *)
  Admitted.

  Global Instance product2_send `{!Send ty1} `{!Send ty2} :
    Send (product2 ty1 ty2).
  Proof. Admitted.
    (* apply send_ct. *)
    (* iIntros (tid1 tid2 l) "/=[H1 H2]". iSplitL "H1"; by iApply @send_place_change_tid. *)
  (* Qed. *)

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

Arguments product : simpl never.
Hint Opaque product : lrust_typing lrust_typing_merge.
Hint Resolve product_mono' product_proper' ty_outlives_E_elctx_sat_product
  : lrust_typing.
