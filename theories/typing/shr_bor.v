From iris.proofmode Require Import tactics.
From lrust.typing Require Export type.
From lrust.typing Require Import lft_contexts type_context programs.
Set Default Proof Using "Type".

Section shr_bor.
  Context `{!typeG Σ}.

  Program Definition shr_bor (qp : pin_state) (κ : lft) (ty : type) : type :=
    {| st_own tid vl :=
         match vl return _ with
         | [ #(LitLoc l) ] => ▷ ty.(ty_shr) κ tid qp l
         | _ => False
         end%I |}.
  Next Obligation. by iIntros (qp κ ty tid [|[[]|][]]) "H". Qed.
  Next Obligation. intros qp κ ty tid [|[[]|][]]; apply _. Qed.

  Global Instance shr_bor_wf qp κ ty `{!TyWf ty} : TyWf (shr_bor qp κ ty) :=
    { ty_lfts := [κ]; ty_wf_E := ty.(ty_wf_E) ++ ty_outlives_E ty κ }.

  Lemma shr_type_incl qp κ1 κ2 ty1 ty2 :
    κ2 ⊑ κ1 -∗ type_incl ty1 ty2 -∗ type_incl (shr_bor qp κ1 ty1) (shr_bor qp κ2 ty2).
  Proof.
    iIntros "#Hκ #[_ [_ Hty]]". iApply type_incl_simple_type. simpl.
    iIntros "!#" (tid [|[[]|][]]) "H"; try done. iApply "Hty".
    iApply (ty1.(ty_shr_mono) with "Hκ"). done.
  Qed.

  Global Instance shr_mono E L :
    Proper (eq ==> flip (lctx_lft_incl E L) ==> subtype E L ==> subtype E L) shr_bor.
  Proof.
    intros qp1 qp2 -> κ1 κ2 Hκ ty1 ty2 Hty.
    iIntros (?) "/= HL". iDestruct (Hκ with "HL") as "#Hincl".
    iDestruct (Hty with "HL") as "#Hty". iIntros "!# #HE".
    iApply shr_type_incl.
    - by iApply "Hincl".
    - by iApply "Hty".
  Qed.
  Global Instance shr_mono_flip E L :
    Proper (eq ==> lctx_lft_incl E L ==> flip (subtype E L) ==> flip (subtype E L)) shr_bor.
  Proof. intros ??->??????. by apply shr_mono. Qed.
  Global Instance shr_proper E L :
    Proper (eq ==> lctx_lft_eq E L ==> eqtype E L ==> eqtype E L) shr_bor.
  Proof. intros ??[] ??[] ??[]. by split; apply shr_mono. Qed.

  Global Instance shr_type_contractive qp κ : Contractive (shr_bor qp κ).
  Proof. (* solve_type_proper. Qed. *) Admitted.

  Global Instance shr_send qp κ ty :
    Sync ty → Send (shr_bor qp κ ty).
  Proof.
    split.
    by iIntros (tid1 tid2 [|[[]|][]])=>//=; rewrite sync_change_tid.
    by iIntros (tid1 tid2 ps l)=>//=; iDestruct 1 as ([|[[]|][]]) "[Hmt F]"=>//=;
       iExists _; iFrame; rewrite sync_change_tid.
  Qed.

  Global Instance shr_unpin qp κ ty : Unpin (shr_bor qp κ ty).
  Proof. done. Qed.

End shr_bor.

Notation "&shr{ κ }" := (shr_bor NotPinned κ) (format "&shr{ κ }") : lrust_type_scope.
Notation "&pin_shr{ κ }" := (shr_bor Pinned κ) (format "&pin_shr{ κ }") : lrust_type_scope.

Section typing.
  Context `{!typeG Σ}.

  Lemma shr_mono' E L κ1 κ2 ty1 ty2 :
    lctx_lft_incl E L κ2 κ1 → subtype E L ty1 ty2 →
    subtype E L (&shr{κ1}ty1) (&shr{κ2}ty2).
  Proof. by intros; apply shr_mono. Qed.
  Lemma shr_proper' E L κ ty1 ty2 :
    eqtype E L ty1 ty2 → eqtype E L (&shr{κ}ty1) (&shr{κ}ty2).
  Proof. by intros; apply shr_proper. Qed.

  Lemma read_shr E L κ ty p:
    Copy ty → lctx_lft_alive E L κ →
    ⊢ typed_read E L [p ◁ &shr{κ}ty] (!p) ty [p ◁ &shr{κ}ty].
  Proof.
    move => Hcopy Halive. apply typed_read_deref => //.
    iIntros (tid F qL l ?) "#LFT #HE Htl HL Hl".
    iDestruct "Hl" as ([|[[|l'|]|] []]) "/= [Hmt #Hshr]" => //.
    iMod (Halive with "HE HL") as (q) "[Hκ Hclose]"; first solve_ndisj.
    rewrite heap_mapsto_vec_singleton. iModIntro. iExists _, _. iFrame "Hmt". do 2 iModIntro.
    iMod (copy_shr_acc with "LFT Hshr [$Htl] [$Hκ]") as (q' vl) "(Htl & H↦ & Hvl & Hcl)"; first solve_ndisj.
    { rewrite ->shr_locsE_shrN. solve_ndisj. }
    iModIntro. iExists _,_. iFrame. iIntros "Hl !# !# Hl'".
    iMod ("Hcl" with "Htl [$]") as "[$ Hκ]".
    iMod ("Hclose" with "Hκ") as "$". iModIntro.
    rewrite -heap_mapsto_vec_singleton. iExists _. by iFrame.
  Qed.

  Definition typed_borrow_shr (E : elctx) (L : llctx) (T1 : tctx) (p : place) (κ : lft) (ty : type) (T2 : tctx) : iProp Σ :=
    (□ ∀ Φ tid F qL, ⌜lftE ∪ ↑lrustN ⊆ F⌝ →
      lft_ctx -∗ elctx_interp E -∗ na_own tid F -∗ llctx_interp L qL -∗ tctx_interp tid T1 -∗
       (∀ (l : loc), ▷ ty.(ty_shr) κ tid NotPinned l -∗ na_own tid F -∗
                              llctx_interp L qL -∗ tctx_interp tid T2 -∗ Φ #l) -∗
       WP p @ F {{ Φ }})%I.

  Lemma type_borrow_shr {E L} p ty T T' T1 T2 κ:
    (⊢ typed_borrow_shr E L T1 p κ ty T2) →
    tctx_extract_ctx E L T1 T T' →
    ⊢ typed_val_expr E L T p (&shr{κ} ty) (T2 ++ T').
  Proof.
    unfold tctx_extract_ctx. iIntros (Hbor -> Φ tid qL) "#HLFT #HE Htl HL HT HΦ".
    rewrite tctx_interp_app. iDestruct "HT" as "[HT1 HT']".
    iApply (Hbor with "[] [$] [$] [$] [$] [$]") => //. iIntros (l) "Hl Htl HL HT2".
    iApply ("HΦ" with "[$] [$] [Hl]") => //. rewrite tctx_interp_app; by iFrame.
  Qed.

  Lemma type_reborrow_shr E L κ κ' ty p:
    lctx_lft_incl E L κ' κ →
    ⊢ typed_borrow_shr E L [p ◁ &shr{κ}ty] !p κ' ty [p ◁ &shr{κ}ty].
  Proof.
    iIntros (Hκκ' Φ tid F qL ?) "!# #LFT #HE Htl HL HT HΦ".
    iDestruct (Hκκ' with "HL HE") as "#Hκκ'".
    rewrite ->tctx_interp_singleton. wp_bind p.
    iApply (wp_hasty with "[$]"). iIntros (l) "% Hv Hf".
    iDestruct "Hv" as ([|[[|l'|]|] []]) "[Hl' #Hb]" => //=. rewrite heap_mapsto_vec_singleton.
    iApply wp_fupd. wp_read.
    iDestruct (ty_shr_mono with "Hκκ' Hb") as "Hκ'".
    iModIntro. iApply ("HΦ" with "[$] [$] [$]").
    rewrite tctx_interp_singleton. iExists _. iSplit => //. iFrame.
    iExists _. rewrite -heap_mapsto_vec_singleton. by iFrame.
  Qed.
End typing.

Hint Resolve shr_mono' shr_proper' type_reborrow_shr read_shr : lrust_typing.
