From iris.proofmode Require Import tactics.
From lrust.typing Require Export type.
From lrust.typing Require Import lft_contexts.
Set Default Proof Using "Type".

Section shr_bor.
  Context `{!typeG Σ}.

  Program Definition shr_bor_tyl (κ:lft) (ty:typelike) : typelike :=
    {| tyl_size := 1;
       tyl_own b tid l :=
         match b with
         | Owned wl => ▷?wl ∃ (l' : loc), l ↦#l' ∗ ▷ ty.(tyl_own) (Shr κ) tid l'
         | Uniq κ' => |={lftE}=> &{κ'}(∃ (l' : loc), l ↦#l' ∗ ▷ ty.(tyl_own) (Shr κ) tid l')
         (* TODO this double later seems like it will be a problem, can we avoid it ?*)
         | Shr κ' => ∃ (l' : loc), &frac{κ'}(λ q, l↦{q}#l') ∗ ▷ ▷ ty.(tyl_own) (Shr κ) tid l'
         end%I;
    |}%I.
  Next Obligation. done. Qed.
  Next Obligation. by iIntros (????) "?". Qed.
  Next Obligation.
    intros κ0 ty κ κ' tid l => /=. iIntros "#Hκ #H".
    iDestruct "H" as (l') "[Hfb Hvs]".
    iExists _. iFrame "Hvs".
    by iApply frac_bor_shorten.
  Qed.

  Lemma shr_tyl_mono' κ ty1 ty2:
    typelike_eq ty1 ty2 -∗ typelike_eq (shr_bor_tyl κ ty1) (shr_bor_tyl κ ty2).
  Proof.
    iDestruct 1 as "(_ & #Ho)".
    iSplit => //. iIntros "!#" (b tid l). move: b => [wl|κ'|κ'] /=.
    (* TODO: these proofs are horrible, find a nicer way to do them *)
    - by iSplit; iDestruct 1 as (?) "[? ?]"; iExists _; iFrame; iApply "Ho".
    - iSplit; iIntros ">H"; iApply (bor_iff with "[] H"); iIntros "!# !#"; iSplit; iDestruct 1 as (?) "[? ?]"; iExists _; iFrame; by iApply "Ho".
    - iSplit; iDestruct 1 as (?) "[H Hshr]"; iExists _; iFrame "H"; by iApply "Ho".
  Qed.

  Global Instance shr_tyl_mono κ E L :
    Proper (eqtypelike E L ==> eqtypelike E L) (shr_bor_tyl κ).
  Proof.
    move => ty1 ty2 Hty. iIntros (?) "HL".
    iDestruct (Hty with "HL") as "#Hty".
    iIntros "!# #LFT #HE". iApply shr_tyl_mono'. by iApply "Hty".
  Qed.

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
    iIntros "#Hκ #[_ [_ #Hty]]".
    iApply type_incl_simple_type => /=.
    iIntros "!#" (tid [|[[|l|]|] []]) => //.
    iIntros "Hshr !#". iApply "Hty".
      by iApply (ty1.(ty_shr_mono) with "Hκ").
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
  Proof. solve_type_proper. Qed.

  Lemma shr_bor_fold κ ty :
    lft_ctx -∗
    typelike_eq (◁ (shr_bor NotPinned κ ty)) (shr_bor_tyl κ (◁  ty)).
  Proof.
    iIntros "#LFT". iSplit => //.
    iIntros "!#" ([|κ'|κ'] tid l) => /=.
    - iSplit.
      all: iIntros "H !#".
      1: iDestruct "H" as ([|[[|l'|]|] []]) "[Hl Hm]" => //.
      2: iDestruct "H" as (l') "[Hl Hm]" => //.
      1: iExists _.
      2: iExists [_].
      all: rewrite heap_mapsto_vec_singleton.
      all: by iFrame.
    - iSplit.
      all: iIntros ">H !#".
      all: iApply (bor_iff with "[] H").
      all: iIntros "!# !#".
      all: admit.
    - admit.
  Admitted.

  Global Instance shr_send qp κ ty :
    Sync ty → Send (shr_bor qp κ ty).
  Proof. Admitted.

  (* Global Instance shr_sync κ ty : *)
  (*   Sync ty → Sync (shr_bor κ ty). *)
  (* Proof. *)
  (*   move => Hsync κ' tid1 tid2 l. *)
  (*   iDestruct 1 as (?) "[? ?]". iExists _. iFrame. *)
  (*   by iApply Hsync. *)
  (* Qed. *)

End shr_bor.
(* Otherwise class search for FoldTypelike diverges. *)
Hint Opaque shr_bor shr_bor_tyl : typeclass_instances lrust_typing.

Notation "&shr{ κ }" := (shr_bor NotPinned κ) (format "&shr{ κ }") : lrust_type_scope.
Notation "&pin_shr{ κ }" := (shr_bor Pinned κ) (format "&pin_shr{ κ }") : lrust_type_scope.
Notation "!shr{ κ }" := (shr_bor_tyl κ) (format "!shr{ κ }") : lrust_type_scope.
