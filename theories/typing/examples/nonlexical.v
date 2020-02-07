From iris.proofmode Require Import tactics.
From lrust.typing Require Import typing lib.option.
From lrust.typing Require Import shr_bor.

(* Typing "problem case #3" from:
     http://smallcultfollowing.com/babysteps/blog/2016/04/27/non-lexical-lifetimes-introduction/

  Differences with the original implementation:

   We ignore dropping.
   We have to add a Copy bound on the key type.
   We do not support panic, hence we do not support option::unwrap. We use
   unwrap_or as a replacement.
*)

Section non_lexical.
  Context `{typeG Σ} (HashMap K V : type)
          `{!TyWf hashmap, !TyWf K, !TyWf V, !Copy K}
          (defaultv get_mut insert: val).

  Hypothesis defaultv_type :
    typed_val defaultv (fn(∅) → V).

  Hypothesis get_mut_type :
    typed_val get_mut (fn(∀ '(α, β), ∅; &uniq{α} hashmap, &shr{β} K) →
                       option (&uniq{α} V)).

  Hypothesis insert_type :
    typed_val insert (fn(∀ α, ∅; &uniq{α} hashmap, K, V) → option V).

  (* Lemma lctx_equalize_lft qL κ1 κ2 `{!frac_borG Σ} :
    lft_ctx -∗ llctx_elt_interp (κ1 ⊑ₗ [κ2]%list) qL ={⊤}=∗
      elctx_elt_interp (κ1 ⊑ₑ κ2) ∗ elctx_elt_interp (κ2 ⊑ₑ κ1).
  *)

  (* Lemma lctx_equalize_lft qL κ1 κ2 κs qκs `{!frac_borG Σ} :
    lft_ctx -∗ llctx_elt_interp ((κ1,(qκs,κs)) ⊑ₗ [κ2]%list) qL ={⊤}=∗
      elctx_elt_interp (κ1 ⊑ₑ κ2) ∗ elctx_elt_interp (κ2 ⊑ₑ κ1). *)

  Lemma lctx_equalize_lft qL κ1 κ2 `{!frac_borG Σ} :
    lft_ctx -∗ llctx_elt_interp (κ1 ⊑ₗ [κ2]%list) qL ={⊤}=∗
      elctx_elt_interp (κ1.1 ⊑ₑ κ2) ∗ (*elctx_elt_interp (κ2 ⊑ₑ κ1.1)*)κ2 ⊑ κ1.1.
  Proof.
    iIntros "#LFT". iDestruct 1 as (κ) "(% & Hκ & Hκ' & _)"; simplify_eq/=.
    iMod (lft_eternalize with "Hκ") as "#Hincl".
    iMod (lft_eternalize with "Hκ'") as "#Hincl'".
    rewrite /elctx_elt_interp.
    simpl.
    (*rewrite lft_incl_syntactic_static.*)
    iModIntro. iSplit.
    - iPureIntro.
      rewrite right_id -assoc in H0.
      rewrite H0.
      apply lft_intersect_incl_syntactic_l.
      (* eapply lft_incl_syntactic_trans; last apply lft_intersect_incl_syntactic_l.
      rewrite H0.
      apply lft_incl_syntactic_refl.
      congruence.
      iApply H0.
      done.
.
      eapply lft_incl_syntactic_trans.
      apply lft_intersect_incl_syntactic_l. *)
      (*eapply lft_incl_syntactic_trans; eapply lft_intersect_incl_l.*)
    - rewrite right_id -assoc in H0.
      rewrite H0.
      iApply lft_incl_glb; first iApply lft_incl_refl.
      iApply lft_incl_glb; by (iApply lft_incl_trans; first iApply lft_incl_static).
      (* iApply (lft_incl_glb); first iApply lft_incl_static.
      reflexivity.
      apply (lft_incl_glb); first apply (lft_incl_syntactic_glb).


      rewrite "Hincl".
      apply lft_
      rewrite /lft_incl_syntactic /=.
      rewrite {1}lft_intersect_assoc.
      rewrite lft_incl_syntactic_static.
      rewrite idemp.
      rewrite -(lft_intersect_right_id κ2).
      
      f_equal.
      
      rewrite lft_incl_syntactic_assoc.
    iModIntro.
    
    iRewrite -"Hincl".
    iAssert ().
    iRewrite "Hincl".
    setoid_rewrite -> (lft_incl_syntactic_semantic _ κ2).
    iModIntro. iSplit.
    
    - iPureIntro.
      eapply lft_incl_syntactic_trans; apply lft_intersect_incl_syntactic_l.
      (*eapply lft_incl_syntactic_trans; eapply lft_intersect_incl_l.*)
    - rewrite /elctx_elt_interp /=.
      rewrite lft_intersect_right_id.
      apply 
      rewrite /lft
      /lft_incl_syntactic.
      iPureIntro.
      apply (lft_incl_syntactic_glb); first apply (lft_incl_syntactic_glb).
      + apply lft_incl_syntactic_refl.
      + apply lft_incl_syntactic_static.
      + rewrite !/lft_incl_syntactic.
        simpl.
        eapply (lft_incl_syntactic_trans). rewrite  eauto.
        last apply lft_incl_syntactic_refl. apply lft_incl_syntactic_static.*)
  Qed.

  (*Lemma type_equivalize_lft (*p*) E L C (T : (*type*)tctx) (*(κ : lft)*) κ1 κ2 κs qκs e :
    typed_body ((κ1 ⊑ₑ κ2) :: (κ2 ⊑ₑ κ1) :: E) L C (*(&shr{κ} T)%T*)(*[p ◁ &uniq{κ2} T]*)T e →
    typed_body E (((κ1,(κs,qκs)) ⊑ₗ [κ2]) :: L) C (*(&shr{κ} T)%T*)(*[p ◁ &uniq{κ2} T]*)T e.
  Proof.
    iIntros (He tid) "#LFT #HE Htl [Hκ HL] HC HT".
    iApply (He with "LFT [Hκ HE] Htl HL HC HT").
  Qed.*)

  Lemma type_equivalize_lft' (*p*) E L C (T : (*type*)tctx) (*(κ : lft)*) κ1 κ2 κs qκs e :
    (κ2 ⊑ κ1 -∗ typed_body ((κ1 ⊑ₑ κ2) :: E) L C (*(&shr{κ} T)%T*)(*[p ◁ &uniq{κ2} T]*)T e) →
    typed_body E (((κ1,(κs,qκs)) ⊑ₗ [κ2]) :: L) C (*(&shr{κ} T)%T*)(*[p ◁ &uniq{κ2} T]*)T e.
  Proof.
    iIntros (He tid) "#LFT #HE Htl [Hκ HL] HC HT".
    iMod (lctx_equalize_lft with "LFT Hκ") as "[#Hκ1 #Hκ2]".
    rewrite /=.
    iApply (He with "Hκ2 LFT [Hκ1 HE] Htl HL HC HT").
    rewrite /elctx_interp /=. iFrame "∗#".
  Qed.

    (* iMod (lctx_equalize_lft with "LFT Hκ") as "[#Hκ1 #Hκ2]".
    iAssert (ktyped_body (*((κ1 ⊑ₑ κ2) :: (κ2 ⊑ₑ κ1) :: E)*)E L C [p ◁ &uniq{κ1} T] e).
    iApply (He with "LFT [Hκ1 Hκ2 HE] Htl HL HC HT").
    rewrite /elctx_interp /=. iFrame "∗#".
    


    iPoseProof (He $! tid with "LFT [HE] Htl HL HC [HT]") as "He".

    iApply 
  
  (* Lemma lctx_equalize_lft qL κ1 κ2 `{!frac_borG Σ} :
    lft_ctx -∗ llctx_elt_interp (κ1 ⊑ₗ [κ2]%list) qL ={⊤}=∗
      elctx_elt_interp (κ1.1 ⊑ₑ κ2) ∗ (*elctx_elt_interp (κ2 ⊑ₑ κ1.1)*)κ2 ⊑ κ1.1.
  Proof.
    iIntros "#LFT". iDestruct 1 as (κ) "(% & Hκ & Hκ' & _)"; simplify_eq/=.
    iMod (lft_eternalize with "Hκ") as "#Hincl".
    iMod (lft_eternalize with "Hκ'") as "#Hincl'".
    rewrite /elctx_elt_interp.
    simpl.
    (*rewrite lft_incl_syntactic_static.*)
    iModIntro. iSplit.
    - iPureIntro.
      rewrite right_id -assoc in H0.
      rewrite H0.
      apply lft_intersect_incl_syntactic_l.
      (* eapply lft_incl_syntactic_trans; last apply lft_intersect_incl_syntactic_l.
      rewrite H0.
      apply lft_incl_syntactic_refl.
      congruence.
      iApply H0.
      done.
.
      eapply lft_incl_syntactic_trans.
      apply lft_intersect_incl_syntactic_l. *)
      (*eapply lft_incl_syntactic_trans; eapply lft_intersect_incl_l.*)
    - rewrite right_id -assoc in H0.
      rewrite H0.
      iApply lft_incl_glb; first iApply lft_incl_refl.
      iApply lft_incl_glb; by (iApply lft_incl_trans; first iApply lft_incl_static).
      (* iApply (lft_incl_glb); first iApply lft_incl_static.
      reflexivity.
      apply (lft_incl_glb); first apply (lft_incl_syntactic_glb).


      rewrite "Hincl".
      apply lft_
      rewrite /lft_incl_syntactic /=.
      rewrite {1}lft_intersect_assoc.
      rewrite lft_incl_syntactic_static.
      rewrite idemp.
      rewrite -(lft_intersect_right_id κ2).
      
      f_equal.
      
      rewrite lft_incl_syntactic_assoc.
    iModIntro.
    
    iRewrite -"Hincl".
    iAssert ().
    iRewrite "Hincl".
    setoid_rewrite -> (lft_incl_syntactic_semantic _ κ2).
    iModIntro. iSplit.
    
    - iPureIntro.
      eapply lft_incl_syntactic_trans; apply lft_intersect_incl_syntactic_l.
      (*eapply lft_incl_syntactic_trans; eapply lft_intersect_incl_l.*)
    - rewrite /elctx_elt_interp /=.
      rewrite lft_intersect_right_id.
      apply 
      rewrite /lft
      /lft_incl_syntactic.
      iPureIntro.
      apply (lft_incl_syntactic_glb); first apply (lft_incl_syntactic_glb).
      + apply lft_incl_syntactic_refl.
      + apply lft_incl_syntactic_static.
      + rewrite !/lft_incl_syntactic.
        simpl.
        eapply (lft_incl_syntactic_trans). rewrite  eauto.
        last apply lft_incl_syntactic_refl. apply lft_incl_syntactic_static.*)*)
  Qed. *)

  (* Lemma own_type_incl κ1 κ2 ty :
(*
    typed_body ((κ1 ⊑ₑ κ2) :: (κ2 ⊑ₑ κ1) :: E) L C (*(&shr{κ} T)%T*)[p ◁ &shr{κ1} T] e →
    typed_body E (((κ1,(κs,qκs)) ⊑ₗ [κ2]) :: L) C (*(&shr{κ} T)%T*)[p ◁ &shr{κ2} T] e.
*)
    κ2 ⊑ κ1 -∗ κ1 ⊑ κ2 -∗ lft_ctx -∗ (*type_incl ty1 ty2 -∗ *)type_incl (uniq_bor κ1 ty) (uniq_bor κ2 ty).
  Proof.
    iIntros "#Heq #Heq' #LFT". (*(#Hsz & #Ho & #Hs).*) iSplit; first done. iSplit; iAlways.
    - iIntros (?[|[[| |]|][]]) "H"; try done.
      by iApply bor_shorten.
    - iIntros (???) "H".
      iDestruct "H" as (l') "H".
      iExists l'. (*iIntros (κ').*)
      iDestruct ("H" (*$! κ'*)) as "[#Hfb #Hvs]".
      iSplit; first by iFrame "#".
      iIntros "!>" (F q) "% Htok".
      iPoseProof (frac_bor_acc with "LFT [] Htok") as "Hbor"; first done.
      frac_bor_lft_incl
      iExists l'. (*iIntros (κ').*)
      iDestruct ("H" (*$! κ'*)) as "[Hfb #Hvs]".
      iFrame. iIntros "!#". iIntros (F' q) (*"Hκ % Htok"*)"% Htok".
      iMod ("Hvs" with (*"Hκ [%] Htok"*)"[%] Htok") as "Hvs'"; first done.
      iModIntro. iNext.
      iMod "Hvs'" as "[Hshr $]". iApply ("Hs" with "Hshr").
      iIntros (???) "H".
      (* iApply ty_shr_mono.
      iApply lft_incl_refl. *)
      (*iPoseProof (shr_type_incl _ _ (&uniq{κ1} ty) (&uniq{κ2} ty)%T with "Heq []") as "[_ [_ #Hshr]]".
      { 
        first by iApply ty_shr_mono.
      iApply ("Hshr" $! a a0 a1 with "H").

      iApply shr_type_incl.

      iApply ty_s*)
      (* iIntros (???) "H". *)
      iDestruct "H" as (l') "H".
      iExists l'. (*iIntros (κ').*)
      iDestruct ("H" (*$! κ'*)) as "[Hfb #Hvs]".
      iFrame. iIntros "!#". iIntros (F' q) (*"Hκ % Htok"*)"% Htok".
      iMod ("Hvs" with (*"Hκ [%] Htok"*)"[%] Htok") as "Hvs'".
      first done.
      iModIntro. iNext.
      iMod "Hvs'" as "[Hshr $]". iApply ("Hs" with "Hshr").

    - iIntros.
      iApply ty_shr_mono.
      
      rewrite /uniq_bor /=.
      rewrite /=.
      iApply bor_shorten.
      pose proof bor_contractive.
      rewrite /=.
      iApply bor_shorten; first done.
      iApply bor_iff; last done.
      iIntros "!> !>".
      iSplit.
      iIntros "H".
      iDestruct "H" as (vl) "[Hvl H]".
      iExists vl.
      iFrame.
      by iApply "Ho".

      
      iExists (#l::nil).
      
      
      iSplit; first done.
      iApply "Ho".
      iRewrite "Ho".
      rewrite /ty_own /=.
      iRewrite "Ho".
      iRewrite "Ho".
      
      iExists (#l::nil).
    iIntros "#Hst". iSplit; first done. iSplit; iAlways.
    - iIntros. iApply "Hst"; done.
    - iIntros (???). iDestruct 1 as (vl) "[Hf Hown]". iExists vl. iFrame "Hf".
      by iApply "Hst".

      pose proof (λ n HPP', bor_contractive κ1 n (l ↦∗: ty_own ty1 a)%I (l ↦∗: ty_own ty2 a)%I HPP').
      assert ((∀ (tid : thread_id) (vl : list val), ty_own ty1 tid vl -∗ ty_own ty2 tid vl) → ∀ n : nat,
         dist_later n (l ↦∗: ty_own ty1 a)%I (l ↦∗: ty_own ty2 a)%I).
      { iIntros (Ho n).
        (* "l ↦∗: P " := bi_exist (fun vl => bi_sep (heap_mapsto_vec l Qp_one vl) (P vl)) : bi_scope
 *)
        rewrite /heap_mapsto_vec.
        rewrite /dist_later.
        destruct n; first done.
        apply bi.exist_ne.
        iIntros (vl).
        specialize (Ho a vl).
        f_equiv.
        apply uPred_primitive.internal_eq_rewrite.
        apply bi.wand_ne.
        
        rewrite /dist.
        intros ?.
        rewrite Ho.
        setoid_rewrite Ho.
        rewrite /=.
        rewrite Ho.
        rewrite Ho
        f_equiv.
        iFrame.
        rewrite -heap_mapsto_pred_wand.
        f_equiv.
        rewrite /=.
      rewrite H1.
      rewrite (bor_contractive κ1).
      rewrite H0.

      iDestruct "H" as "[? ?]".
      iPoseProof (heap_mapsto_pred_wand with "[H] [Ho]") as "H".
     {  
      
      iApply (heap_mapsto_pred_wand with "[Ho]").
      bor_contractive.
      rewrite bor_proper.
      f_equiv.
      iApply idx_bor_shorten; first done.
      iApply idx_bor_proper.

      iApply bor_shorten; first done.

      iApply ("Ho" $! a (#l::nil) with "[H]").
      iApply bor_shorten; first done.
      iApply ("Ho" $! a [#l]) with "H").
      
      
      rewrite bor_unfold_idx.
      rewrite bor_unfold_idx.
      iDestruct "H" as (i) "[H1 H2]".
      iExists (i).
      iFrame.
      iApply idx_bor_shorten; first done.
      iApply idx_bor_proper; last done.
      
      
      rewrite Ho.
      iApply "Ho".
      iFrame.
      iApply idx_bor_unnest.
      iApply idx_bor_unnest.
      rewrite idx_bor_unnest.
      iMod (bor_later_tok with "LFT [Hbtok] Htok") as "Hdelay"; first solve_ndisj.
      { rewrite bor_unfold_idx.
        iExists i; iFrame.
        done.
        (*by iApply idx_bor_shorten.*) }
      iModIntro. iNext. iMod "Hdelay" as "[Hb Htok]".
      iMod (ty.(ty_share) with "LFT Hb Htok") as "[#$ $]"; first solve_ndisj.

      iApply util.delay_sharing_later.

      iApply (heap_mapsto_pred_wand with "H").
      iApply 
      iApply reborrow.
      iDestruct "H" as "[Hmt H†]". iNext. iDestruct ("Hsz") as %<-.
      iDestruct "Heq" as %->. iFrame. iApply (heap_mapsto_pred_wand with "Hmt").
      iApply "Ho".
    - iIntros (???) "H".
      iDestruct "H" as (l') "H".
      iExists l'. (*iIntros (κ').*)
      iDestruct ("H" (*$! κ'*)) as "[Hfb #Hvs]".
      iFrame. iIntros "!#". iIntros (F' q) (*"Hκ % Htok"*)"% Htok".
      iMod ("Hvs" with (*"Hκ [%] Htok"*)"[%] Htok") as "Hvs'"; first done.
      iModIntro. iNext.
      iMod "Hvs'" as "[Hshr $]". iApply ("Hs" with "Hshr").

    iIntros "#Hκ #[_ [_ #Hty]]". (*rewrite /uniq_bor /=. iApply type_incl_simple_type. *)
    simpl.
    iSplit; first done.
    iSplit.

    rewrite /type_incl.

    iIntros "H".
    iIntros "!#" (tid [|[[]|][]]) "#H"; try done.
    (*iIntros "!>" (κ') "#Hκ'".*)
    iApply "Hty".
    iApply (ty1.(ty_shr_mono)(* _ _ _ _ 0*)); last first.
    iApply "H".
    done.
    (* iApply lft_incl_trans; last by iApply "Hκ"; done.
    iApply "Hκ'".
    apply lft_incl_syntactic_refl. *)
  Qed.
  (* Lemma type_equivalize_lft p E L C (T : type) (κ : lft) κ1 κ2 κs qκs e :
    typed_body ((κ1 ⊑ₑ κ2) :: (κ2 ⊑ₑ κ1) :: E) L C (*(&shr{κ} T)%T*)[p ◁ &shr{κ1} T] e →
    typed_body E (((κ1,(κs,qκs)) ⊑ₗ [κ2]) :: L) C (*(&shr{κ} T)%T*)[p ◁ &shr{κ2} T] e.
  Proof.
    iIntros (He tid) "#LFT #HE Htl [Hκ HL] HC HT".
    (* iMod (lctx_equalize_lft with "LFT Hκ") as "[#Hκ1 #Hκ2]". *)
(*⌜(x.1).1 = κ' ⊓ κ0 ⊓ ((x.1).2).2⌝*)
    iAssert ((*□ *)((*elctx_interp E -∗*) [∗ list] tys ∈ zip [&shr{κ1} T]%T [&shr{κ2} T]%T, type_incl (tys.1) (tys.2)))%I with "[]" as "Hincl".
    { (*iModIntro.
      iIntros "HE'".*)
      (* iModIntro.
      iIntros "HE'". *)
      rewrite /=.
      iSplitL; last done.
      admit.
      (* iApply shr_type_incl; first done.
      iApply type_incl_refl.*) }
    rewrite /type_incl.
    rewrite /typed_body in He.
    rewrite /tctx_interp.
    rewrite /tctx_elt_interp.
    rewrite /=.
    iPoseProof (He $! tid with "LFT [HE] Htl HL HC [HT]") as "He".
    iPoseProof (He $! tid with "LFT [HE Hκ1] Htl HL HC") as "He".
      iApply (subtype_Forall2_llctx E1 L with "HL").
      f_equiv.
    iPoseProof (□ (∀ qL L' E', subtype_Forall2_llctx ((κ1 ⊑ₑ κ2) :: (κ2 ⊑ₑ κ1) :: E)  (((κ1, (κs, qκs)) ⊑ₗ [κ2]) :: L) [&shr{κ1} T]%T [&shr{κ2} T]%T qL L' E)%I with "[HL]")%I as "HL'".
    f_equiv.
    iIntros (qL) "[Hκ HL]".
    
    iMod (lctx_equalize_lft with "[] Hκ") as "[Hκ1 #Hκ2]".
    iIntros "!> HE".
    iApply shr_type_incl.
    
    rewrite -Forall2_same_length_lookup.
    rewrite Forall2_last.
    f_equal.
    rewrite /Forall2.
    rewrite /=.
    apply shr_type_incl.
    rewrite /typed_body in He.
    iApply (He with "LFT [HE] Htl [HL] HC HT").
    
    solve_typing.
    done.
    iApply 
    rewrite subtype_Forall2_llctx.

    iIntros (He tid) "#LFT #HE Htl [Hκ HL] HC HT".
    iApply (He with "LFT [Hκ HE] Htl HL HC HT").


    iMod (lctx_equalize_lft with "LFT Hκ") as "[Hκ1 Hκ2]".
    iApply (He with "LFT [Hκ1 Hκ2 HE] Htl HL HC HT").
    rewrite /elctx_interp /=.
    iFrame.
  Qed. *)*)

  Definition get_default : val :=
    funrec: <> ["map"; "key"] :=
      let: "get_mut" := get_mut in
      let: "map'" := !"map" in

      Newlft;;

      Newlft;;
      letalloc: "map0" <- "map'" in
      letalloc: "key0" <- "key" in
      letcall: "o" := "get_mut" ["map0"; "key0"]%E in
      Endlft;;
    withcont: "k":
      case: !"o" of
      [ (* None *)
        Endlft;;

        let: "insert" := insert in
        Newlft;;
        letalloc: "map0" <- "map'" in
        letalloc: "key0" <-{K.(ty_size)} !"key" in
        let: "defaultv" := defaultv in
        letcall: "default0" := "defaultv" [] in
        letcall: "old" := "insert" ["map0"; "key0"; "default0"]%E in
        Endlft;;
        delete [ #(option V).(ty_size); "old"];; (* We should drop here. *)

        Newlft;;
        letalloc: "map0" <- "map'" in
        letalloc: "key0" <- "key" in
        letcall: "r'" := "get_mut" ["map0"; "key0"]%E in
        Endlft;;
        let: "unwrap" := option_unwrap (&uniq{static}V) in
        letcall: "r" := "unwrap" ["r'"]%E in
        "k" ["r"];

        (* Some *)
        letalloc: "r" <-{1} !("o" +ₗ #1) in
        "k" ["r"]
      ]
    cont: "k" ["r"] :=
      delete [ #(option (&uniq{static}V)).(ty_size); "o"];;
      delete [ #1; "map"];; delete [ #K.(ty_size); "key"];; (* We should drop key here *)
      return: ["r"].

Definition tctx_incl' := 
λ (*(Σ : gFunctors) (H : typeG Σ) *)(E : elctx) (L : llctx) (T1 T2 : tctx),
  (∀ (tid : thread_id) (q2 : Qp),
    lft_ctx
    -∗ elctx_interp E
       -∗ llctx_interp L q2 -∗ tctx_interp tid T1 ={⊤}=∗ llctx_interp L q2 ∗ tctx_interp tid T2)%I.

  Global Instance tctx_incl_subrelation E L :
    subrelation (tctx_incl' E L) (tctx_incl E L).
  Proof.
    intros ??.
    rewrite /tctx_incl' /tctx_incl.
    iIntros (Hincl tid q) "#LFT #E L Ht".
    by iApply (Hincl with "[] [] [L]").
  Qed.

  Global Instance tctx_incl_subrelation' E L :
    subrelation (tctx_incl E L) (tctx_incl' E L).
  Proof.
    intros ??.
    rewrite /tctx_incl' /tctx_incl.
    iIntros (Hincl tid q) "#LFT #E L Ht".
    by iApply (Hincl with "[] [] [L]").
  Qed.

  
(*  Lemma tctx_incl_subrelation' E L T1 T2:
(*⌜(x.1).1 = κ' ⊓ κ0 ⊓ ((x.1).2).2⌝*)
(*⌜⌝*)

    (((*∀ tid q2, *)(*LFT E L T1'*) tctx_incl' E L T1 T2 (*tid q2 *)(*LFT E L T1'*)) -∗ ⌜tctx_incl E L T1 T2 (*tid q2 (*LFT E L T1'*))*)⌝)%I.
  Proof.
        rewrite /tctx_incl' /tctx_incl.
    iIntros "Hincl".
    iIntros (tid q2).
    iSpecialize ("Hincl" $! tid q2).
    iIntros (HLF).
    iIntros "#HLFT".
    intros Hincl.
    iIntros (Hincl).
    iIntros (Hincl tid q2) "#LFT #E L Ht".
    specialize (@Hincl tid q2).
    pose proof (Hincl $! tid q2) as "Hincl".
    iApply Hincl.
    eapply Hincl.
    iApply (Hincl (*tid q2 *) with "[] [] [L]").

    rewrite /tctx_incl' /tctx_incl.
    iIntros (Hincl tid q) "#LFT #E L Ht".
    by iApply (Hincl with "[] [] [L]").
  Qed.*)

  (*Global Instance tctx_incl_preorder E L : PreOrder (tctx_incl E L).
  Proof.
    split.
    - by iIntros (???) "_ _ $ $".
    - iIntros (??? H1 H2 ??) "#LFT #HE HL H".
      iMod (H1 with "LFT HE HL H") as "(HL & H)".
      by iMod (H2 with "LFT HE HL H") as "($ & $)".
  Qed.*)

  Global Instance tctx_incl'_preorder E L : PreOrder (tctx_incl' E L).
  Proof.
    split.
    - by iIntros (???) "_ _ $ $".
    - iIntros (??? H1 H2 ??) "#LFT #HE HL H".
      iMod (H1 with "LFT HE HL H") as "(HL & H)".
      by iMod (H2 with "LFT HE HL H") as "($ & $)".
  Qed.

  Lemma tctx_incl'_trans E L T1 T2 T3 : tctx_incl' E L T1 T2 -∗ tctx_incl' E L T2 T3 -∗ tctx_incl' E L T1 T3.
  Proof.
    iIntros "H1 H2" (??) "#LFT #HE HL H".
    iMod ("H1" with "LFT HE HL H") as "(HL & H)".
    by iMod ("H2" with "LFT HE HL H") as "($ & $)".
  Qed.

  (*Lemma contains_tctx_incl E L T1 T2 : T1 ⊆+ T2 → tctx_incl E L T2 T1.
  Proof.
    rewrite /tctx_incl. iIntros (Hc ??) "_ _ $ H". by iApply big_sepL_submseteq.
  Qed.*)
  Lemma contains_tctx_incl' E L T1 T2 : T1 ⊆+ T2 → tctx_incl' E L T2 T1.
  Proof.
    rewrite /tctx_incl.
    iIntros (Hc ??) "_ _ $ H". by iApply big_sepL_submseteq.
  Qed.

  (*Global Instance tctx_incl_app E L :
    Proper (tctx_incl E L ==> tctx_incl E L ==> tctx_incl E L) app.
  Proof.
    intros ?? Hincl1 ?? Hincl2 ??. rewrite /tctx_interp !big_sepL_app.
    iIntros "#LFT #HE HL [H1 H2]".
    iMod (Hincl1 with "LFT HE HL H1") as "(HL & $)".
    iApply (Hincl2 with "LFT HE HL H2").
  Qed.*)

  Global Instance tctx_incl'_app E L :
    Proper (tctx_incl' E L ==> tctx_incl' E L ==> tctx_incl' E L) app.
  Proof.
    intros ?? Hincl1 ?? Hincl2.
    (*iIntros "?".*) rewrite /tctx_incl'.
    iIntros (??).
    rewrite /tctx_interp !big_sepL_app.
    iIntros "#LFT #HE HL [H1 H2]".
    iMod (Hincl1 with "LFT HE HL H1") as "(HL & $)".
    iApply (Hincl2 with "LFT HE HL H2").
  Qed.

  Lemma tctx_incl'_app' E L x y x' y' :
    tctx_incl' E L x y -∗ tctx_incl' E L x' y' -∗ tctx_incl' E L (x ++ x') (y ++ y').
  Proof.
    rewrite /tctx_incl'.
    iIntros "Hincl1 Hincl2" (??).
    rewrite /tctx_interp !big_sepL_app.
    iIntros "#LFT #HE HL [H1 H2]".
    iMod ("Hincl1" with "LFT HE HL H1") as "(HL & $)".
    iApply ("Hincl2" with "LFT HE HL H2").
  Qed.

  (*Global Instance tctx_incl_cons E L x :
    Proper (tctx_incl E L ==> tctx_incl E L) (cons x).
  Proof. by apply (tctx_incl_app E L [_] [_]). Qed.*)

  Global Instance tctx_incl'_cons E L x :
    Proper (tctx_incl' E L ==> tctx_incl' E L) (cons x).
  Proof.
    apply (tctx_incl'_app E L [_] [_]).
    by iApply tctx_incl_subrelation'.
  Qed.

  Lemma tctx_incl'_cons' E L x a b :
    tctx_incl' E L a b -∗ tctx_incl' E L (x::a) (x::b).
  Proof.
    iIntros "H".
    iApply (tctx_incl'_app' E L [x] [x] a b with "[] [H]"); last done.
    by iApply tctx_incl_subrelation'.
  Qed.

  (*Lemma tctx_incl_frame_l {E L} T T1 T2 :
    tctx_incl E L T1 T2 → tctx_incl E L (T++T1) (T++T2).
  Proof. by apply tctx_incl_app. Qed.*)
  Lemma tctx_incl'_frame_l {E L} T T1 T2 :
    tctx_incl' E L T1 T2 -∗ tctx_incl' E L (T++T1) (T++T2).
  Proof. iApply tctx_incl'_app'. by iApply tctx_incl_subrelation'. Qed.
  (*Lemma tctx_incl_frame_r {E L} T T1 T2 :
    tctx_incl E L T1 T2 → tctx_incl E L (T1++T) (T2++T).
  Proof. by intros; apply tctx_incl_app. Qed.*)
  Lemma tctx_incl'_frame_r {E L} T T1 T2 :
    tctx_incl' E L T1 T2 -∗ tctx_incl' E L (T1++T) (T2++T).
  Proof. iIntros "H"; iApply (tctx_incl'_app' with "[H]"); first done.
         by iApply tctx_incl_subrelation'. Qed.


  (*Lemma copy_tctx_incl E L p `{!Copy ty} :
    tctx_incl E L [p ◁ ty] [p ◁ ty; p ◁ ty].
  Proof. iIntros (??) "_ _ $ * [#$ $] //". Qed.*)

  Lemma copy_tctx_incl' E L p `{!Copy ty} :
    tctx_incl' E L [p ◁ ty] [p ◁ ty; p ◁ ty].
  Proof. apply tctx_incl_subrelation'. by apply copy_tctx_incl. Qed.

  (*Lemma copy_elem_of_tctx_incl E L T p `{!Copy ty} :
    p ◁ ty ∈ T → tctx_incl E L T ((p ◁ ty) :: T).
  Proof.
    remember (p ◁ ty). induction 1 as [|???? IH]; subst.
    - apply (tctx_incl_frame_r _ [_] [_;_]), copy_tctx_incl, _.
    - etrans. by apply (tctx_incl_frame_l [_]), IH, reflexivity.
      apply contains_tctx_incl, submseteq_swap.
  Qed.*)

  Lemma copy_elem_of_tctx_incl' E L T p `{!Copy ty} :
    p ◁ ty ∈ T → tctx_incl' E L T ((p ◁ ty) :: T).
  Proof.
    iIntros.
    iApply tctx_incl_subrelation'.
    by apply copy_elem_of_tctx_incl.
    (* apply _.
    remember (p ◁ ty). induction 1 as [|???? IH]; subst.
    - apply (tctx_incl_frame_r _ [_] [_;_]), copy_tctx_incl, _.
    - etrans. by apply (tctx_incl_frame_l [_]), IH, reflexivity.
      apply contains_tctx_incl, submseteq_swap. *)
  Qed.

  (*Lemma subtype_tctx_incl E L p ty1 ty2 :
    subtype E L ty1 ty2 → tctx_incl E L [p ◁ ty1] [p ◁ ty2].
  Proof.
    iIntros (Hst ??) "#LFT #HE HL [H _]".
    iDestruct "H" as (v) "[% H]". iDestruct (Hst with "HL HE") as "#(_ & Ho & _)". 
    iFrame "HL". iApply big_sepL_singleton. iExists _. iFrame "%". by iApply "Ho".
  Qed.*)

  Lemma subtype_tctx_incl' E L p ty1 ty2 :
    subtype E L ty1 ty2 → tctx_incl' E L [p ◁ ty1] [p ◁ ty2].
  Proof.
    iIntros.
    iApply tctx_incl_subrelation'.
    by apply subtype_tctx_incl.
  Qed.

  Lemma subtype'_tctx_incl' E L p ty1 ty2 :
    (∀ qL, llctx_interp L qL -∗ □ (elctx_interp E -∗ type_incl ty1 ty2)) -∗ tctx_incl' E L [p ◁ ty1] [p ◁ ty2].
  Proof.
    iIntros "Hst" (??) "#LFT #HE HL [H _]".
    iDestruct "H" as (v) "[% H]". iDestruct ("Hst" with "HL HE") as "#(_ & Ho & _)". 
    iFrame "HL". iApply big_sepL_singleton. iExists _. iFrame "%". by iApply "Ho".
  Qed.

  (*Global Instance typed_body_mono E L:
    Proper (flip (cctx_incl E) ==> flip (tctx_incl E L) ==> eq ==> (⊢))
           (typed_body E L).
  Proof.
    rewrite /Proper.
    rewrite /pointwise_relation.
    rewrite /respectful.
    intros C1 C2 HC T1 T2 HT e ? <-. iIntros "H".
    iIntros (tid) "#LFT #HE Htl HL HC HT".
    iMod (HT with "LFT HE HL HT") as "(HL & HT)".
    iApply ("H" with "LFT HE Htl HL [HC] HT").
    by iApply (HC with "LFT HE HC").
  Qed.*)

  Global Instance typed_body_mono' E L:
    Proper (flip (cctx_incl E) ==> flip (tctx_incl' E L) ==> eq ==> (⊢))
           (typed_body E L).
  Proof.
    intros C1 C2 HC T1 T2 HT e ? <-.
    iIntros "H".
    (* intros C1 C2 HC T1 T2 HT e ? <-. iIntros "H". *)
    iIntros (tid) "#LFT #HE Htl HL HC HT".
    iMod (HT with "LFT HE HL HT") as "(HL & HT)".
    iApply ("H" with "LFT HE Htl HL [HC] HT").
    by iApply (HC with "LFT HE HC").
    (* rewrite /= in HC.
    rewrite /=.
    rewrite /cctx_incl' in HC.
    apply (HC with "LFT HE [HC").

    


    rewrite /= in e.
    iSpecialize (e with "LFT").
    iMod (HT with "LFT HE HL HT") as "(HL & HT)".
    iApply ("H" with "LFT HE Htl HL [HC] HT").
    by iApply (HC with "LFT HE HC"). *)
  Qed.

  Lemma typed_body'_mono' E L x y x1 y1 x2 y2 :
    flip (cctx_incl E) x y →
    tctx_incl' E L y1 x1 -∗
    ⌜x2 = y2⌝ -∗
    typed_body E L x x1 x2 -∗ typed_body E L y y1 y2.
  Proof.
    rewrite /=.
    iIntros (HC) "HT1 % HT2".
    subst y2.
    iIntros (tid) "#LFT #HE Htl HL HC HT".
    iMod ("HT1" with "LFT HE HL HT") as "(HL & HT)".
    iApply ("HT2" with "LFT HE Htl HL [HC] HT").
    by iApply (HC with "LFT HE HC").
  Qed.
    
  (*Global Instance typed_body_mono_flip E L:
    Proper (cctx_incl E ==> tctx_incl E L ==> eq ==> flip (⊢))
           (typed_body E L).
  Proof. intros ?????????. by eapply typed_body_mono. Qed.*)

  Global Instance typed_body_mono_flip' E L:
    Proper (cctx_incl E ==> tctx_incl' E L ==> eq ==> flip (⊢))
           (typed_body E L).
  Proof. intros ?????????. by eapply typed_body_mono'. Qed.

  Lemma typed_body_mono'_flip' E L x y x1 y1 x2 y2 :
    cctx_incl E x y →
    tctx_incl' E L x1 y1 -∗
    ⌜x2 = y2⌝ -∗
            (typed_body E L y y1 y2) -∗
            (typed_body E L x x1 x2).
  Proof.
    iIntros (HC) "HT % Hb".
    subst.
    by iApply (typed_body'_mono' with "HT [%] Hb").
  Qed.

  (* Definition tctx_extract_hasty E L p ty T T' : Prop :=
    tctx_incl E L T ((p ◁ ty)::T'). *)

  (*Definition tctx_extract_hasty' :=
    λ (*(Σ : gFunctors) (H : typeG Σ)*) (E : elctx) (L : llctx) (p : path) (ty : type) (T T' : tctx),
  tctx_incl' E L T ((p ◁ ty) :: T').*)

  Definition tctx_extract_hasty' E L p ty T T' : iProp Σ :=
    tctx_incl' E L T ((p ◁ ty)::T').

  Global Instance tctx_extract_hasty_subrelation :
    subrelation (tctx_extract_hasty' E L p ty) (tctx_extract_hasty E L p ty).
  Proof.
    intros ??????.
    by apply tctx_incl_subrelation.
  Qed.

  Global Instance tctx_extract_hasty_subrelation' :
    subrelation (tctx_extract_hasty E L p ty) (tctx_extract_hasty' E L p ty).
  Proof.
    intros ??????.
    by apply tctx_incl_subrelation'.
  Qed.

  (* iIntros (Hincl ? ?) "#LFT E L Ht".
    iFrame.
    by iApply (Hincl with "[] [] [L]").

    "#LFT #E L Ht".
  Qed. *)

  (*Lemma tctx_extract_hasty_further E L p ty T T' x :
    tctx_extract_hasty E L p ty T T' →
    tctx_extract_hasty E L p ty (x::T) (x::T').
  Proof. unfold tctx_extract_hasty=>->. apply contains_tctx_incl, submseteq_swap. Qed.*)

  Lemma tctx_extract_hasty'_further E L p ty T T' x :
    tctx_extract_hasty' E L p ty T T' -∗
    tctx_extract_hasty' E L p ty (x::T) (x::T').
  Proof. unfold tctx_extract_hasty'.
         iIntros "Htctx".
         (*   tctx_incl E L (x :: (p ◁ ty) :: T') ((p ◁ ty) :: x :: T') *)
         iApply (tctx_incl'_trans with "[Htctx]").
         iApply (tctx_incl'_cons' with "Htctx").
         iApply contains_tctx_incl'.
         apply submseteq_swap.
  Qed.

  (*Lemma tctx_extract_hasty_here_copy E L p1 p2 ty ty' T :
    p1 = p2 → Copy ty → subtype E L ty ty' →
    tctx_extract_hasty E L p1 ty' ((p2 ◁ ty)::T) ((p2 ◁ ty)::T).
  Proof.
    intros -> ??. apply (tctx_incl_frame_r _ [_] [_;_]).
    etrans; first by apply copy_tctx_incl, _.
    by apply (tctx_incl_frame_r _ [_] [_]), subtype_tctx_incl.
  Qed.*)
  Lemma tctx_extract_hasty'_here_copy E L p1 p2 ty ty' T :
    p1 = p2 → Copy ty → (*subtype E L ty ty'*)(*type_incl ty ty'*)
    (∀ qL, llctx_interp L qL -∗ □ (elctx_interp E -∗ type_incl ty ty')) -∗
    tctx_extract_hasty' E L p1 ty' ((p2 ◁ ty)::T) ((p2 ◁ ty)::T).
  Proof.
    intros -> ?.
    iIntros "Ht".
    rewrite /tctx_extract_hasty'.
    iApply (tctx_incl'_frame_r _ [_] [_;_]).
    iApply tctx_incl'_trans; first by iApply copy_tctx_incl'.
    iApply (tctx_incl'_frame_r _ [_] [_]).
    by iApply subtype'_tctx_incl'.
  Qed.

  (*Lemma tctx_extract_hasty_here E L p1 p2 ty ty' T :
    p1 = p2 → subtype E L ty ty' → tctx_extract_hasty E L p1 ty' ((p2 ◁ ty)::T) T.
  Proof.
    intros -> ?. by apply (tctx_incl_frame_r _ [_] [_]), subtype_tctx_incl.
  Qed.*)
  Lemma tctx_extract_hasty'_here E L p1 p2 ty ty' T :
    p1 = p2 → subtype E L ty ty' → tctx_extract_hasty' E L p1 ty' ((p2 ◁ ty)::T) T.
  Proof.
    intros -> ?.
    apply tctx_extract_hasty_subrelation'.
    by apply tctx_extract_hasty_here.
  Qed.
  Lemma tctx_extract_hasty'_here' E L p1 p2 ty ty' T :
    p1 = p2 → (*type_incl ty ty'*)
    (∀ qL, llctx_interp L qL -∗ □ (elctx_interp E -∗ type_incl ty ty')) -∗
    tctx_extract_hasty' E L p1 ty' ((p2 ◁ ty)::T) T.
  Proof.
    intros ->.
    iIntros "Hincl".
    iApply (tctx_incl'_frame_r _ [_] [_] with "[Hincl]").
    by iApply subtype'_tctx_incl'.
  Qed.

  (*Lemma tctx_extract_hasty_here_eq E L p1 p2 ty T :
    p1 = p2 → tctx_extract_hasty E L p1 ty ((p2 ◁ ty)::T) T.
  Proof. intros ->. by apply tctx_extract_hasty_here. Qed.*)
  Lemma tctx_extract_hasty'_here_eq E L p1 p2 ty T :
    p1 = p2 → tctx_extract_hasty' E L p1 ty ((p2 ◁ ty)::T) T.
  Proof. intros ->. by apply tctx_extract_hasty_subrelation', tctx_extract_hasty_here_eq. Qed.

  (*Definition tctx_extract_blocked E L p κ ty T T' : Prop :=
    tctx_incl E L T ((p ◁{κ} ty)::T').*)
  Definition tctx_extract_blocked' E L p κ ty T T' : iProp Σ :=
    tctx_incl' E L T ((p ◁{κ} ty)::T').

  Global Instance tctx_extract_blocked_subrelation E L p κ ty :
    subrelation (tctx_extract_blocked' E L p κ ty) (tctx_extract_blocked E L p κ ty).
  Proof.
    intros ???.
    by apply tctx_incl_subrelation.
  Qed.

  Global Instance tctx_extract_blocked_subrelation' E L p κ ty :
    subrelation (tctx_extract_blocked E L p κ ty) (tctx_extract_blocked' E L p κ ty).
  Proof.
    intros ??.
    by apply tctx_incl_subrelation'.
  Qed.

  (*Lemma tctx_extract_blocked_cons E L p κ ty T T' x :
    tctx_extract_blocked E L p κ ty T T' →
    tctx_extract_blocked E L p κ ty (x::T) (x::T').
  Proof.
    move=> /(tctx_incl_frame_l [x]) /= Hincl. rewrite /tctx_extract_blocked.
    etrans; first done. apply contains_tctx_incl, submseteq_swap.
  Qed.*)
  Lemma tctx_extract_blocked'_cons E L p κ ty T T' x :
    tctx_extract_blocked' E L p κ ty T T' -∗
    tctx_extract_blocked' E L p κ ty (x::T) (x::T').
  Proof.
    iIntros "Hb".
    rewrite /tctx_extract_blocked'.
    rewrite (tctx_incl'_frame_l [x]) /=.
    iApply (tctx_incl'_trans with "Hb").
    iApply contains_tctx_incl'.
    apply submseteq_swap.
    (* rewrite (tctx_incl'_frame_l [x]).

    move=> /(tctx_incl'_frame_l [x]) /= Hincl. rewrite /tctx_extract_blocked.
    etrans; first done. apply contains_tctx_incl, submseteq_swap. *)
  Qed.

  (*Lemma tctx_extract_blocked_here E L p κ ty T :
    tctx_extract_blocked E L p κ ty ((p ◁{κ} ty)::T) T.
  Proof. intros. by apply (tctx_incl_frame_r _ [_] [_]). Qed.*)
  Lemma tctx_extract_blocked'_here E L p κ ty T :
    tctx_extract_blocked' E L p κ ty ((p ◁{κ} ty)::T) T.
  Proof. intros. iApply tctx_extract_blocked_subrelation'. apply tctx_extract_blocked_here. Qed.

  Definition tctx_extract_ctx' :=
    λ (*(Σ : gFunctors) (H : typeG Σ)*) (E : elctx) (L : llctx) (T T1 T2 : tctx),
    tctx_incl' E L T1 (T ++ T2).

  Global Instance tctx_extract_ctx_subrelation T :
    subrelation (tctx_extract_ctx' E L T) (tctx_extract_ctx E L T).
  Proof.
    intros ??????.
    by apply tctx_incl_subrelation.
  Qed.

  Global Instance tctx_extract_ctx_subrelation' E L T:
    subrelation (tctx_extract_ctx E L T) (tctx_extract_ctx' E L T).
  Proof.
    intros ???.
    by apply tctx_incl_subrelation'.
  Qed.

  (*Lemma tctx_extract_ctx_nil E L T:
    tctx_extract_ctx E L [] T T.
  Proof. by unfold tctx_extract_ctx. Qed.*)
  Lemma tctx_extract_ctx'_nil E L T:
    tctx_extract_ctx' E L [] T T.
  Proof. apply tctx_incl_subrelation', tctx_extract_ctx_nil. Qed.

  (*Lemma tctx_extract_ctx_hasty E L T T1 T2 T3 p ty:
    tctx_extract_hasty E L p ty T1 T2 → tctx_extract_ctx E L T T2 T3 →
    tctx_extract_ctx E L ((p ◁ ty)::T) T1 T3.
  Proof. unfold tctx_extract_ctx, tctx_extract_hasty=>->->//. Qed.*)
  Lemma tctx_extract_ctx_hasty' E L T T1 T2 T3 p ty:
    tctx_extract_hasty' E L p ty T1 T2 -∗ tctx_extract_ctx' E L T T2 T3 -∗
    tctx_extract_ctx' E L ((p ◁ ty)::T) T1 T3.
  Proof.
    unfold tctx_extract_ctx', tctx_extract_hasty'.
    iIntros "HT1 HT2".
    iApply (tctx_incl'_trans with "HT1").
    iApply (tctx_incl'_trans with "[HT2]").
    iApply (tctx_incl'_cons' with "HT2").
    by iApply tctx_incl_subrelation'.
  Qed.

  (*Lemma type_let E L T T' T1 T2 C xb e e' :
    Closed (xb :b: []) e' →
    typed_instruction E L T1 e T2 →
    tctx_extract_ctx E L T1 T T' →
    (∀ v : val, typed_body E L C (T2 v ++ T') (subst' xb v e')) -∗
    typed_body E L C T (let: xb := e in e').
  Proof.
    unfold tctx_extract_ctx.
    iIntros (? He).
    iIntros (->).
    iIntros "?". iApply type_let'.
    iApply He.
    done.
  Qed.*)

  Lemma type_let'' E L T T' T1 T2 C xb e e' :
    Closed (xb :b: []) e' →
    typed_instruction E L T1 e T2 →
    tctx_extract_ctx' E L T1 T T' -∗
    (∀ v : val, typed_body E L C (T2 v ++ T') (subst' xb v e')) -∗
    typed_body E L C T (let: xb := e in e').
  Proof.
    unfold tctx_extract_ctx'.
    iIntros (??) "Hincl Hval".
(*⌜(x.1).1 = κ' ⊓ κ0 ⊓ ((x.1).2).2⌝ *)
    iApply (typed_body'_mono' E L with "Hincl [] [Hval]").
    done.
    done.
    iApply type_let'; last done.
    iApply H1.
  Qed.

    (*iApply He.
    iAssert (⌜tctx_incl E L T (T1 ++ T')⌝)%I as "%".
    { iApply (typed_body_mono E L).
      tctx_incl_subrelation.
    iPoseProof (∀ LFT, tctx_incl_subrelation E L LFT) as "Hincl'".
    iPoseProof (tctx_incl_subrelation with "Hincl") as "%".
    iApply (typed_body_mono E L with "[Hincl]"); first done.
    done.
    done.
    try done.
    iIntros (?)(* ->)*) "He Hincl Hval".
    (* rewrite -He.
    iApply He in 
    rewrite -He. *)
    
    iRewrite "Hincl".
    pose proof (typed_body_mono E L).
    

    iApply (type_let' E L _ _ _ C xb e e' with "[Hincl] [Hval]"); last done.
    iApply (type_let' E L nil T2 T C xb e e' with "[Hincl] [Hval He]"); last first.
    - iIntros (v).
      simpl.
       iSpecialize ("Hval" $! v).
       solve_typing.
      Set Printing All.
    iFrame "Hval".
    done.
    iFrame.
    iApply "Hval".
    iApply (type_let' $! E L (T2 v) T).
    ; last done.
    iApply He.
  Qed.*)

  (*Lemma type_seq E L T T' T1 T2 C e e' :
    Closed [] e' →
    typed_instruction E L T1 e (λ _, T2) →
    tctx_extract_ctx E L T1 T T' →
    typed_body E L C (T2 ++ T') e' -∗
    typed_body E L C T (e ;; e').
  Proof. iIntros. iApply (type_let E L T T' T1 (λ _, T2)).
         auto.
         auto.
         iIntros (v).
         auto.
  Qed.*)

  Lemma type_seq' E L T T' T1 T2 C e e' :
    Closed [] e' →
    typed_instruction E L T1 e (λ _, T2) →
    tctx_extract_ctx' E L T1 T T' -∗
    typed_body E L C (T2 ++ T') e' -∗
    typed_body E L C T (e ;; e').
  Proof. iIntros (??) "T' T''".
         iApply (type_let'' E L T T' T1 (λ _, T2) with "[T']"); auto.
(*         (*  <> v e' *)
         (*   typed_instruction E L T1 e (λ _ : val, T2) *)
         iPoseProof (type_let'' E L T1 (λ _, T2) T' C (<>) e e' with "[] [T']") as "Hlet'".
         iApply H1.
         (*   tctx_extract_ctx E L T1 T T' *)
         (*   _ : typed_body E L C (T2 ++ T') e'
  --------------------------------------∗
  ∀ v : val, typed_body E L C (T2 ++ T') (subst' <> v e') *)

         iIntros (v).
         rewrite /=.
         iApply "T'".
         
         
         
         auto.
         auto.
         auto.
         iApply 
         iApply H1.
         done.
         admit.
         iApply H1.
         iIntros.
         iApply "T'".
         iApply "T'".
         auto.
         iApply "T'".
         iApply "Hlet'".
         iApply "Hlet".
         

         first by iApply H0.
         iApply (type_let' E L T (λ _, T2) T1  with "T'").
         iApply (type_let' E L T T' T1 (λ _, T2)); auto. Qed. *)
  Qed.


  (* Lemma type_memcpy {E L} ty ty1 ty2 (n : Z) C T T' ty1' ty2' p1 p2 e:
    Closed [] e →
    tctx_extract_ctx E L [p1 ◁ ty1; p2 ◁ ty2] T T' →
    typed_write E L ty1 ty ty1' →
    typed_read E L ty2 ty ty2' →
    Z.of_nat (ty.(ty_size)) = n →
    typed_body E L C ((p1 ◁ ty1') :: (p2 ◁ ty2') :: T') e -∗
    typed_body E L C T (p1 <-{n} !p2;; e).
  Proof. iIntros.
         iApply type_seq; first eapply (type_memcpy_instr ty ty1 ty1').
         done.
         done.
         done.
         done.
         done.
  Qed. *)

  Lemma type_memcpy' {E L} ty ty1 ty2 (n : Z) C T T' ty1' ty2' p1 p2 e:
    Closed [] e →
    typed_write E L ty1 ty ty1' →
    typed_read E L ty2 ty ty2' →
    Z.of_nat (ty.(ty_size)) = n →
    tctx_extract_ctx' E L [p1 ◁ ty1; p2 ◁ ty2] T T' -∗
    typed_body E L C ((p1 ◁ ty1') :: (p2 ◁ ty2') :: T') e -∗
    typed_body E L C T (p1 <-{n} !p2;; e).
  Proof. iIntros (????) "Ht Hb".
         iApply (type_seq' _ _ _ T' with "[Ht]"). eapply (type_memcpy_instr ty ty1 ty1')=>//. 
         (* tctx_extract_ctx E L [p1 ◁ ty1; p2 ◁ ty2] T ?H8 *)
         (* typed_body E L C ((p1 ◁ ty1') :: (p2 ◁ ty2') :: T') e *)
         done.
         solve_typing.
  Qed.

  (*Lemma type_letalloc_n {E L} ty ty1 ty2 C T T' (x : string) p e :
    Closed [] p → Closed (x :b: []) e →
    tctx_extract_hasty E L p ty1 T T' →
    typed_read E L ty1 ty ty2 →
    (∀ (v : val),
        typed_body E L C ((v ◁ own_ptr (ty.(ty_size)) ty)::(p ◁ ty2)::T') (subst x v e)) -∗
    typed_body E L C T (letalloc: x <-{ty.(ty_size)} !p in e).
  Proof.
    iIntros. iApply type_new.
    - rewrite /Closed /=. rewrite !andb_True.
      eauto 10 using is_closed_of_val, is_closed_weaken with set_solver.
    - lia.
    - done.
    - iIntros (xv) "/=".
      assert (subst x xv (x <-{ty.(ty_size)} !p ;; e)%E =
              (xv <-{ty.(ty_size)} !p ;; subst x xv e)%E) as ->.
      { (* TODO : simpl_subst should be able to do this. *)
        unfold subst=>/=. repeat f_equal.
        - eapply (is_closed_subst []). apply is_closed_of_val. set_solver.
        - by rewrite bool_decide_true.
        - eapply is_closed_subst. done. set_solver. }
      rewrite Nat2Z.id. iApply type_memcpy.
      + apply subst_is_closed; last done. apply is_closed_of_val.
      + solve_typing.
      + (* TODO: Doing "eassumption" here shows that unification takes *forever* to fail.
           I guess that's caused by it trying to unify typed_read and typed_write,
           but considering that the Iris connectives are all sealed, why does
           that take so long? *)
        by eapply (write_own ty (uninit _)).
      + solve_typing.
      + done.
      + done.
  Qed.*)

  Lemma type_letalloc_n' {E L} ty ty1 ty2 C T T' (x : string) p e :
    Closed [] p → Closed (x :b: []) e →
    typed_read E L ty1 ty ty2 →
    tctx_extract_hasty' E L p ty1 T T' -∗
    (∀ (v : val),
        typed_body E L C ((v ◁ own_ptr (ty.(ty_size)) ty)::(p ◁ ty2)::T') (subst x v e)) -∗
    typed_body E L C T (letalloc: x <-{ty.(ty_size)} !p in e).
  Proof.
    iIntros (H0 H1 H2) "Ht TB". iApply type_new.
    - rewrite /Closed /=. rewrite !andb_True.
      eauto 10 using is_closed_of_val, is_closed_weaken with set_solver.
    - lia.
    - done.
    - iIntros (xv) "/=".
      assert (subst x xv (x <-{ty.(ty_size)} !p ;; e)%E =
              (xv <-{ty.(ty_size)} !p ;; subst x xv e)%E) as ->.
      { (* TODO : simpl_subst should be able to do this. *)
        unfold subst=>/=. repeat f_equal.
        - eapply (is_closed_subst []). apply is_closed_of_val. set_solver.
        - by rewrite bool_decide_true.
        - eapply is_closed_subst. done. set_solver. }
      rewrite Nat2Z.id. iApply (type_memcpy' with "[Ht]").
      + apply subst_is_closed; last done. apply is_closed_of_val.
      + by eapply (write_own ty (uninit _)).
      + solve_typing.
      + solve_typing.
      + iApply (tctx_extract_ctx_hasty' with "[]").
        by iApply tctx_extract_hasty'_here.
        iApply (tctx_extract_ctx_hasty' with "[Ht]"); first done.
        iApply tctx_extract_ctx'_nil.
        (* done.


        

        iApply (tctx_extract_ctx_hasty' _ _ _ _ T' _ _ ty1). try solve_typing.

        rewrite /tctx_extract_ctx' /tctx_incl'.
3       iApply tctx_extract_ctx_hasty.
        solve_typing.
        eapply (tctx_extract_ctx_hasty _ _ _ _ T' _ _ ty1); try solve_typing.
        (*rewrite /tctx_extract_hasty.
        rewrite /tctx_extract_ctx_hasty.
        
        eapply tctx_extract_hasty_here.
        eapply tctx_extract_hasty_here_eq.*)
        (* typed_read E L ty1 ty ?H12 *)
      (*solve_typing.*)
        admit.*)
        
        (*iApply (tctx_extract_ctx_hasty with "[]").
        admit.*) (* solve_typing. *)
      (*+ (* TODO: Doing "eassumption" here shows that unification takes *forever* to fail.
           I guess that's caused by it trying to unify typed_read and typed_write,
           but considering that the Iris connectives are all sealed, why does
           that take so long? *)
        by eapply (write_own ty (uninit _)).*)
      + (*
  Σ : gFunctors
  H : typeG Σ
  HashMap, K, V, hashmap : type
  TyWf0 : TyWf hashmap
  TyWf1 : TyWf K
  TyWf2 : TyWf V
  Copy0 : Copy K
  defaultv, get_mut, insert : val
  defaultv_type : typed_val defaultv (fn(∅) → V)
  get_mut_type : typed_val get_mut
                   (fn(∀ '(α, β), ∅; &uniq{α} hashmap, &shr{β} K) → option (&uniq{α} V))
  insert_type : typed_val insert (fn(∀ α : lft, ∅; &uniq{α} hashmap, K, V) → option V)
  E : elctx
  L : llctx
  ty, ty1, ty2 : type
  C : cctx
  T, T' : tctx
  x : string
  p, e : expr
  H0 : Closed [] p
  H1 : Closed (x :b: []) e
  H2 : tctx_extract_hasty E L p ty1 T T'
  H3 : typed_read E L ty1 ty ty2
  xv : val*)

        (* typed_read E L ty1 ty ?H12 *)
        done.
        (*solve_typing.
      + done.
      + iClear "Ht".
        done. (*typed_body E L C ((xv ◁ own_ptr (ty_size ty) ty) :: (p ◁ ty2) :: T') (subst x xv e)*)*)

  Qed.

  (*Global Instance uniq_mono E L :
    Proper (flip (lctx_lft_incl E L) ==> eqtype E L ==> subtype E L) uniq_bor.
  Proof.
    intros κ1 κ2 Hκ ty1 ty2. rewrite eqtype_unfold=>Hty. iIntros (?) "HL".
    iDestruct (Hty with "HL") as "#Hty". iDestruct (Hκ with "HL") as "#Hκ".
    iIntros "!# #HE". iSplit; first done.
    iDestruct ("Hty" with "HE") as "(_ & #Ho & #Hs)"; [done..|clear Hty].
    iDestruct ("Hκ" with "HE") as "%". iSplit; iAlways.
    - iIntros (? [|[[]|][]]) "H"; try done.
      apply lft_incl_syntactic_semantic in H0.
      iPoseProof H0 as "Hκ'".
      iApply (bor_shorten with "Hκ'"). iApply bor_iff; last done.
      iNext. iAlways. iSplit; iIntros "H"; iDestruct "H" as (vl) "[??]";
      iExists vl; iFrame; by iApply "Ho".
    - iIntros (κ ??) "H". iAssert (κ2 ⊓ κ ⊑ κ1 ⊓ κ)%I as "#Hincl'".
      { iApply lft_intersect_mono. by rewrite -lft_incl_syntactic_semantic. iApply lft_incl_refl. }
      iDestruct "H" as (l') "[Hbor #Hupd]". iExists l'. iIntros "{$Hbor}!# %%% Htok".
      iMod (lft_incl_acc with "Hincl' Htok") as (q') "[Htok Hclose]"; first solve_ndisj.
      iMod ("Hupd" with "[%] Htok") as "Hupd'"; try done. iModIntro. iNext.
      iMod "Hupd'" as "[H Htok]". iMod ("Hclose" with "Htok") as "$".
      iApply ty_shr_mono; last by iApply "Hs".
      iApply lft_intersect_mono; by [iApply lft_incl_refl|iApply lft_incl_syntactic_semantic].
      (*by apply (lft_syntactic'_intersect_mono _ _ _ _ 0 0);
          last by apply lft_incl_syntactic_refl.*)
  Qed.*)


  Lemma uniq_mono_2 E L κ1 κ2 ty1 ty2:
    eqtype E L ty1 ty2 →
    flip lft_incl κ1 κ2 -∗
    (∀ qL, llctx_interp L qL -∗ □ (elctx_interp E -∗ type_incl (&uniq{κ1} ty1) (&uniq{κ2} ty2)%T)).
  Proof.
    rewrite eqtype_unfold=>Hty.
    iIntros "#Hκ" (?) "HL".
    iDestruct (Hty with "HL") as "#Hty". (*iDestruct ("Hκ" with "HL") as "#Hκ".*)
    iIntros "!# #HE". iSplit; first done.
    iDestruct ("Hty" with "HE") as "(_ & #Ho & #Hs)"; [done..|clear Hty].
    (*iDestruct ("Hκ" with "HE") as "%".*)
    iSplit; iAlways.
    - iIntros (? [|[[]|][]]) "H"; try done.
      (*apply lft_incl_syntactic_semantic in "Hκ".*)
      (*iPoseProof H0 as "Hκ'".*)
      iApply (bor_shorten with "Hκ"). iApply bor_iff; last done.
      iNext. iAlways. iSplit; iIntros "H"; iDestruct "H" as (vl) "[??]";
      iExists vl; iFrame; by iApply "Ho".
    - iIntros (κ ??) "H". iAssert (κ2 ⊓ κ ⊑ κ1 ⊓ κ)%I as "#Hincl'".
      { iApply lft_intersect_mono. done. iApply lft_incl_refl. }
      iDestruct "H" as (l') "[Hbor #Hupd]". iExists l'. iIntros "{$Hbor}!# %%% Htok".
      iMod (lft_incl_acc with "Hincl' Htok") as (q') "[Htok Hclose]"; first solve_ndisj.
      iMod ("Hupd" with "[%] Htok") as "Hupd'"; try done. iModIntro. iNext.
      iMod "Hupd'" as "[H Htok]". iMod ("Hclose" with "Htok") as "$".
      iApply ty_shr_mono; last by iApply "Hs".
      iApply lft_intersect_mono; by [iApply lft_incl_refl|done].
      (*by apply (lft_syntactic'_intersect_mono _ _ _ _ 0 0);
          last by apply lft_incl_syntactic_refl.*)
  Qed.

  (*Global Instance own_mono E L n :
    Proper (subtype E L ==> subtype E L) (own_ptr n).
  Proof.
    intros ty1 ty2 Hincl. iIntros (qL) "HL".
    iDestruct (Hincl with "HL") as "#Hincl".
    iClear "∗". iIntros "!# #HE".
    iApply own_type_incl; first by auto. iApply "Hincl"; auto.
  Qed.*)

  Lemma own_mono_2 E L n ty1 ty2 :
    (∀ qL, llctx_interp L qL -∗ □ (elctx_interp E -∗ type_incl ty1 ty2)) -∗
    (∀ qL, llctx_interp L qL -∗ □ (elctx_interp E -∗ type_incl (own_ptr n ty1) (own_ptr n ty2))).
  Proof.
    iIntros "Hincl" (qL) "HL".
    iDestruct ("Hincl" with "HL") as "#Hincl".
    iClear "∗". iIntros "!# #HE".
    iApply own_type_incl; first by auto. iApply "Hincl"; auto.
  Qed.

    Lemma get_default_type :
      typed_val get_default (fn(∀ m, ∅; &uniq{m} hashmap, K) → &uniq{m} V).
    Proof.
      intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
        iIntros (m ϝ ϝl qϝl ret p). inv_vec p=>map key. simpl_subst.
      iApply type_let; [iApply get_mut_type|solve_typing|].
        iIntros (get_mut'). simpl_subst.
      iApply type_deref; [solve_typing..|]. iIntros (map'). simpl_subst.
      iApply (type_newlft [m]). iIntros ([κ [? ?]]).
      iApply (type_newlft [ϝ ⊓ lft_intersect_list ϝl]). iIntros ([α [? ?]]).
      iApply (type_letalloc_1 (&uniq{κ}_)); [solve_typing..|]. iIntros (map0). simpl_subst.
      iApply (type_letalloc_1 (&shr{α}K)); [solve_typing..|]. iIntros (key0). simpl_subst.
      iApply (type_letcall (κ, α)); [solve_typing..|]. iIntros (o). simpl_subst.
      iApply type_endlft.
      iApply (type_cont [_] [(ϝ ⊓ lft_intersect_list ϝl, (qϝl, lft_intersect_list ϝl)) ⊑ₗ []]
            (λ r, [o ◁ box (Π[uninit 1;uninit 1]); map ◁ box (uninit 1);
                   key ◁ box K; r!!!0 ◁ box (&uniq{m} V)])).
      { iIntros (k). simpl_subst.
        iApply type_case_own;
          [solve_typing| constructor; [|constructor; [|constructor]]; left].
        - iApply type_endlft.
          iApply type_let; [iApply insert_type|solve_typing|].
            iIntros (insert'). simpl_subst.
          iApply (type_newlft [ϝ ⊓ lft_intersect_list ϝl]). iIntros ([β [? ?]]). clear map0 key0.
          iApply (type_letalloc_1 (&uniq{β}_)); [solve_typing..|].
            iIntros (map0). simpl_subst.
          iApply (type_letalloc_n _(box K)); [solve_typing..|]. iIntros (key0). simpl_subst.
          iApply type_let; [iApply defaultv_type|solve_typing|].
            iIntros (defaultv'). simpl_subst.
          iApply (type_letcall ()); [solve_typing..|]. iIntros (default0). simpl_subst.
          iApply (type_letcall β); [solve_typing..|]. iIntros (old). simpl_subst.
          iApply type_endlft.
          iApply type_delete; [solve_typing..|].
          iApply (type_newlft [ϝ ⊓ lft_intersect_list ϝl]). iIntros ([γ [? ?]]). clear map0 key0.
          iApply (type_letalloc_1 (&uniq{m}_)); [solve_typing..|].
            iIntros (map0). simpl_subst.
          iApply (type_letalloc_1 (&shr{γ}K)); [solve_typing..|].
            iIntros (key0). simpl_subst.
          iApply (type_letcall (m, γ)); [solve_typing..|]. iIntros (r'). simpl_subst.
          iApply type_endlft.
          iApply type_let; [iApply (option_unwrap_type (&uniq{m}V))|solve_typing|].
            iIntros (unwrap'). simpl_subst.
          iApply (type_letcall ()); [solve_typing..|]. iIntros (r). simpl_subst.
          iApply type_jump; solve_typing.
        - (*iApply type_equivalize_lft.
          iApply (type_letalloc_n (&uniq{m}V) (own_ptr _ (&uniq{m}V))); [try solve_typing..|].
          admit.*)
          iApply type_equivalize_lft'.
          iIntros "#Hmκ".
          iApply (type_letalloc_n' (&uniq{m}V) (own_ptr _ (&uniq{m}V))); [try solve_typing..|].
          iApply tctx_extract_hasty'_further.
          iApply tctx_extract_hasty'_here'; first done.
          iApply own_mono_2.
          by iApply uniq_mono_2.
          iIntros (r). simpl_subst.
          iApply type_jump; solve_typing.


          (*iApply 

          iApply type_letalloc_n'.
          iApply (type_letalloc_n' (&uniq{m}V) (own_ptr (ty_size (option (&uniq{κ} V)))  (&uniq{m}V)) _ _ _
                                  [o +ₗ #0 ◁ own_ptr (ty_size (option (&uniq{κ} V))) (uninit 1);
      o +ₗ #(S (ty_size (&uniq{κ} V)))
      ◁ own_ptr (ty_size (option (&uniq{κ} V)))
          (uninit (max_list_with ty_size [unit; &uniq{κ} V] - ty_size (&uniq{κ} V)));
      map ◁ own_ptr 1 (uninit 1); map' ◁{κ} &uniq{m} hashmap;
      get_mut' ◁ (fn(∀ '(α0, β), ∅; &uniq{α0} hashmap, &shr{β} K) → option (&uniq{α0} V));
      key ◁ &shr{α} K; key ◁ own_ptr (ty_size K) K](* _ _ _ _ _*) with "[] []"); [try solve_typing..|].
          (* iIntros "#Hmκ". *)
          iApply tctx_extract_hasty'_further.
          iApply tctx_extract_hasty'_here'; first done.
          iApply own_mono_2.
          by iApply uniq_mono_2.
          (* iIntros (qL) "L".
          "!> E".
          rewrite /=.
          iApply own_type_incl; first done.
          iApply uniq_mono_2=>//.
          done.
          iApply uniq_proper.
          iAppy 
          rewrite /=.
          iApply uniq_mono'.
          
          solve_typing.
          
          
          rewrite /tctx_extract_hasty'.
          iA
          iApply (tctx_extract_blocked'_cons []).

          iApply tctx_extract_hasty'_here.

          iApply tctx_extract_hasty'_here; first done.
          iApply (tctx_extract_hasty'_here with "[]").
          rewrite /=.
          iApply tctx_extract_hasty'_here.
          rewrite /tctx_extract_hasty' /=.
          rewrite /tctx_incl'.
          iIntros (tid q') "#LFT #E L Ht".
          iFrame.
          rewrite tctx_interp_permut; first done.
          
          set_solver.
          set_solver.
          solve_typing.
          iApply contains_tctx_incl.
          f_equiv; try done.
          admit. *)
          iIntros (r). simpl_subst.
          (* iApply type_equivalize_lft.*)
          (*Typeclasses eauto := debug.*)
          (*iApply (type_jump _ [r]); [solve_typing|try solve_typing|try solve_typing].*)
          (*iApply type_equivalize_lft'.*)
          iApply type_jump; solve_typing.
          (*(*(* iApply (type_jump _ [r] _ _ _ _ _ ((λ r0 (*: vec val 1*),
        [o ◁ box (Π [uninit 1; uninit 1]); map ◁ box (uninit 1); key ◁ box K;
         r0 !!! 0 ◁ box (&uniq{m} V)]))); try solve_typing.
          rewrite /=.
          (*CCtx_iscont*)
          apply @elem_of_list_here.

          apply type_equivalize_lft.
          [try solve_typing..|].
          admit.
          rewrite /=.
          solve_typing. *)
          (* (λ r0 : vec val 1,
        [o ◁ box (Π [uninit 1; uninit 1]); map ◁ box (uninit 1); key ◁ box K;
        r0 !!! 0 ◁ box (&uniq{m} V)]) *)


(λ v, 
    typed_body
      ((κ ⊑ₑ m)
       :: (m ⊑ₑ κ)
          :: ((ty_wf_E hashmap ++ ty_outlives_E hashmap m) ++ ty_wf_E K) ++
             (ϝ ⊓ lft_intersect_list ϝl ⊑ₑ m)
             :: ty_outlives_E K (ϝ ⊓ lft_intersect_list ϝl) ++
                (ty_wf_E V ++ ty_outlives_E V m) ++
                ty_outlives_E (&uniq{m} V) (ϝ ⊓ lft_intersect_list ϝl))
      [(ϝ ⊓ lft_intersect_list ϝl, (qϝl, lft_intersect_list ϝl)) ⊑ₗ []]
      [k ◁cont([(ϝ ⊓ lft_intersect_list ϝl, (qϝl, lft_intersect_list ϝl)) ⊑ₗ []], 
      λ r : vec val 1,
        [o ◁ box (Π [uninit 1; uninit 1]); map ◁ box (uninit 1); key ◁ box K;
        r !!! 0 ◁ box (&uniq{m} V)]);
      ret ◁cont([(ϝ ⊓ lft_intersect_list ϝl, (qϝl, lft_intersect_list ϝl)) ⊑ₗ []], 
      λ v0 : vec val 1, [v0 !!! 0 ◁ box (&uniq{m} V)])]
      [v ◁ own_ptr (ty_size (&uniq{m} V)) (&uniq{m} V);
      o +ₗ #1 ◁ own_ptr 2 (uninit (ty_size (&uniq{m} V)));
      o +ₗ #0 ◁ own_ptr (ty_size (option (&uniq{κ} V))) (uninit 1);
      o +ₗ #(S (ty_size (&uniq{κ} V)))
      ◁ own_ptr (ty_size (option (&uniq{κ} V)))
          (uninit (max_list_with ty_size [unit; &uniq{κ} V] - ty_size (&uniq{κ} V)));
      map ◁ own_ptr 1 (uninit 1); map' ◁{κ} &uniq{m} hashmap;
      get_mut' ◁ (fn(∀ '(α0, β), ∅; &uniq{α0} hashmap, &shr{β} K) → option (&uniq{α0} V));
      key ◁ &shr{α} K; key ◁ own_ptr (ty_size K) K] (subst "r" v (k ["r"]%E)))).
                                    (λ v,
                                                                                                                             typed_body
      ((κ ⊑ₑ m)
       :: (m ⊑ₑ κ)
          :: ((ty_wf_E hashmap ++ ty_outlives_E hashmap m) ++ ty_wf_E K) ++
             (ϝ ⊓ lft_intersect_list ϝl ⊑ₑ m)
             :: ty_outlives_E K (ϝ ⊓ lft_intersect_list ϝl) ++
                (ty_wf_E V ++ ty_outlives_E V m) ++
                ty_outlives_E (&uniq{m} V) (ϝ ⊓ lft_intersect_list ϝl))
      [(ϝ ⊓ lft_intersect_list ϝl, (qϝl, lft_intersect_list ϝl)) ⊑ₗ []]
      [k ◁cont([(ϝ ⊓ lft_intersect_list ϝl, (qϝl, lft_intersect_list ϝl)) ⊑ₗ []], 
      λ r : vec val 1,
        [o ◁ box (Π [uninit 1; uninit 1]); map ◁ box (uninit 1); key ◁ box K;
        r !!! 0 ◁ box (&uniq{m} V)]);
      ret ◁cont([(ϝ ⊓ lft_intersect_list ϝl, (qϝl, lft_intersect_list ϝl)) ⊑ₗ []], 
      λ v : vec val 1, [v !!! 0 ◁ box (&uniq{m} V)])])).
      [v ◁ own_ptr (ty_size (&uniq{m} V)) (&uniq{m} V);
      o +ₗ #1 ◁ own_ptr 2 (uninit (ty_size (&uniq{m} V)));
      o +ₗ #0 ◁ own_ptr (ty_size (option (&uniq{κ} V))) (uninit 1);
      o +ₗ #(S (ty_size (&uniq{κ} V)))
      ◁ own_ptr (ty_size (option (&uniq{κ} V)))
          (uninit (max_list_with ty_size [unit; &uniq{κ} V] - ty_size (&uniq{κ} V)));
      map ◁ own_ptr 1 (uninit 1); map' ◁{κ} &uniq{m} hashmap;
      get_mut' ◁ (fn(∀ '(α0, β), ∅; &uniq{α0} hashmap, &shr{β} K) → option (&uniq{α0} V));
      key ◁ &shr{α} K; key ◁ own_ptr (ty_size K) K] (subst "r" v (k ["r"]%E))
 )).
                                                                                                                          [v ◁ own_ptr (ty_size (&uniq{m} V)) (&uniq{m} V);
      o +ₗ #1 ◁ own_ptr 2 (uninit (ty_size (&uniq{m} V)));
      o +ₗ #0 ◁ own_ptr (ty_size (option (&uniq{κ} V))) (uninit 1);
      o +ₗ #(S (ty_size (&uniq{κ} V)))
      ◁ own_ptr (ty_size (option (&uniq{κ} V)))
          (uninit (max_list_with ty_size [unit; &uniq{κ} V] - ty_size (&uniq{κ} V)));o +ₗ #(S (ty_size (&uniq{κ} V)))
      ◁ own_ptr (ty_size (option (&uniq{κ} V)))
          (uninit (max_list_with ty_size [unit; &uniq{κ} V] - ty_size (&uniq{κ} V)));
      map ◁ own_ptr 1 (uninit 1); map' ◁{κ} &uniq{m} hashmap;
      get_mut' ◁ (fn(∀ '(α0, β), ∅; &uniq{α0} hashmap, &shr{β} K) → option (&uniq{α0} V));
      key ◁ &shr{α} K; key ◁ own_ptr (ty_size K) K])); [try solve_typing..|].
          admit.
          (*
      [v ◁ own_ptr (ty_size (&uniq{m} V)) (&uniq{m} V);
      o +ₗ #1 ◁ own_ptr 2 (uninit (ty_size (&uniq{m} V)));
      o +ₗ #0 ◁ own_ptr (ty_size (option (&uniq{κ} V))) (uninit 1);
      o +ₗ #(S (ty_size (&uniq{κ} V)))
      ◁ own_ptr (ty_size (option (&uniq{κ} V)))
          (uninit (max_list_with ty_size [unit; &uniq{κ} V] - ty_size (&uniq{κ} V)));
      map ◁ own_ptr 1 (uninit 1); map' ◁{κ} &uniq{m} hashmap;
      get_mut' ◁ (fn(∀ '(α0, β), ∅; &uniq{α0} hashmap, &shr{β} K) → option (&uniq{α0} V));
      key ◁ &shr{α} K; key ◁ own_ptr (ty_size K) K] (subst "r" v (k ["r"]%E))*)

          (*           (uninit (max_list_with ty_size [unit; &uniq{κ} V] - ty_size (&uniq{κ} V)));
      map ◁ own_ptr 1 (uninit 1); map' ◁{κ} &uniq{m} hashmap;
      get_mut' ◁ (fn(∀ '(α0, β), ∅; &uniq{α0} hashmap, &shr{β} K) → option (&uniq{α0} V));
      key ◁ &shr{α} K; key ◁ own_ptr (ty_size K) K] (subst "r" v (k ["r"]%E))
*)

          admit.
          iIntros (r). simpl_subst.
          iApply type_jump; solve_typing. 

          (* rewrite /=.
          rewrite /tctx_extract_hasty.
          rewrite subtype_tctx_incl; last first.
          rewrite /subtype /=.
          apply shr_type_incl.
          rewrite /=.
          
          
          iIntros (tid) "#LFT #HE Htl HL HC HT".
          (* rewrite shr_type_incl.
          iApply (type_letalloc_n (&uniq{m}V) (own_ptr _ (&uniq{m}V))); [try solve_typing..|].
          rewrite /=. *)*)
          iApply type_equivalize_lft.
          iApply (type_letalloc_n (&uniq{m}V) (own_ptr _ (&uniq{m}V))); [try solve_typing..|].
          iApply type_jump; solve_typing. *)
          
          admit.
          (*iApply (type_letalloc_n (&uniq{m}V) (own_ptr _ (&uniq{m}V))); [solve_typing..|].
            iIntros (r). simpl_subst.
          iApply type_jump; solve_typing. *)*)*) }
      iIntros "!# *". inv_vec args=>r. simpl_subst.
      iApply type_delete; [solve_typing..|].
      iApply type_delete; [solve_typing..|].
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.
    Qed.
End non_lexical.
