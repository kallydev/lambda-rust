From Coq Require Import Qcanon.
From iris.proofmode Require Import tactics.
From lrust.lang.lib Require Import new_delete memcpy.
From lrust.typing Require Export type.
From lrust.typing Require Import util.
Set Default Proof Using "Type".

Section own.
  Context `{!typeG Σ}.

  Program Definition box_tyl (ty:typelike) : typelike :=
    {| tyl_size := 1;
       tyl_own b tid l :=
         match b with
         | Owned wl => ▷?wl ∃ (l' : loc),
           l ↦ #l' ∗ ▷ freeable l' ty.(tyl_size) ∗ |={lftE}=> ty.(tyl_own) (Owned true) tid l'
         | Uniq κ => |={lftE}=> &{κ}(∃ (l' : loc), l ↦#l' ∗ ▷ freeable l' ty.(tyl_size) ∗ |={lftE}=> ty.(tyl_own) (Owned true) tid l')
         | Shr κ => ∃ (l' : loc), &frac{κ}(λ q, l↦{q}#l') ∗
         □ ∀ (F : coPset) (q : Qp),
             ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ (q).[κ] ={F,F ∖ ↑shrN}▷=∗ ty.(tyl_own) (Shr (κ)) tid l' ∗ (q).[κ]
         end%I;
    |}%I.
  Next Obligation. done. Qed.
  Next Obligation. by iIntros (???) "?". Qed.
  Next Obligation.
    intros ty κ κ' tid l. iIntros "#Hκ #H".
    iDestruct "H" as (l') "[Hfb #Hvs]".
    iExists l'. iSplit. by iApply (frac_bor_shorten with "[]"). iIntros "!# *% Htok".
    iApply (step_fupd_mask_mono F _ _ (F∖↑shrN)); [solve_ndisj..|].
    iMod (lft_incl_acc with "Hκ Htok") as (q') "[Htok Hclose]"; first solve_ndisj.
    iMod ("Hvs" with "[%] Htok") as "Hvs'"; first solve_ndisj. iModIntro. iNext.
    iMod "Hvs'" as "[Hshr Htok]". iMod ("Hclose" with "Htok") as "$".
    by iApply (ty.(tyl_shr_mono) with "Hκ").
  Qed.

  Program Definition box' (qp : pin_state) (ty : type) : type :=
    {| ct_size := 1;
       ct_own tid ps l := (∃ (l' : loc),
         (* We put a later in front of the †{q}, because we cannot use
            [ty_size_eq] on [ty] at step index 0, which would in turn
            prevent us to prove [subtype_own].

            Since this assertion is timeless, this should not cause
            problems. *)
           l ↦ #l' ∗
             ▷ freeable l' ty.(ty_size) ∗ |={lftE}=> ▷ ty.(ty_own_place) tid qp l' )%I;
       ct_shr κ tid ps l :=
         (∃ l':loc, &frac{κ}(λ q', l ↦{q'} #l') ∗
            □ (∀ F q, ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ q.[κ] ={F,F∖↑shrN}▷=∗
                            ty.(ty_shr) κ tid qp l' ∗ q.[κ]))%I |}.
  Next Obligation.
    iIntros (????) "Hl /=". iDestruct "Hl" as (?) "[? ?]". iExists [_].
    rewrite heap_mapsto_vec_singleton. iFrame. iSplit => //.
    iIntros (?) "?". iExists _. rewrite heap_mapsto_vec_singleton. by iFrame.
  Qed.
  Next Obligation. done. Qed.
  Next Obligation.
    move=> qp ty N κ l tid ps ?? /=. iIntros "#LFT Hshr Htok".
    iMod (bor_exists with "LFT Hshr") as (l') "Hb"; first solve_ndisj.
    iMod (bor_sep with "LFT Hb") as "[Hb1 Hb2]"; first solve_ndisj.
    iMod (bor_sep with "LFT Hb2") as "[_ Hb2]"; first solve_ndisj.
    iFrame. iExists l'.
    iMod (bor_fracture (λ q, l ↦{q} #l')%I with "LFT Hb1") as "$"; first solve_ndisj.
    iApply delay_sharing_later; done.
  Qed.
  Next Obligation.
    intros qp ty κ κ' tid ps l. iIntros "#Hκ #H".
    iDestruct "H" as (l') "[Hfb #Hvs]".
    iExists l'. iSplit. by iApply (frac_bor_shorten with "[]"). iIntros "!# *% Htok".
    iApply (step_fupd_mask_mono F _ _ (F∖↑shrN)); [solve_ndisj..|].
    iMod (lft_incl_acc with "Hκ Htok") as (q') "[Htok Hclose]"; first solve_ndisj.
    iMod ("Hvs" with "[%] Htok") as "Hvs'"; first solve_ndisj. iModIntro. iNext.
    iMod "Hvs'" as "[Hshr Htok]". iMod ("Hclose" with "Htok") as "$".
    by iApply (ty.(ty_shr_mono) with "Hκ").
  Qed.
  Next Obligation. done. Qed.

  Lemma box_tyl_mono' ty1 ty2 :
    typelike_eq ty1 ty2 -∗
    typelike_eq (box_tyl ty1) (box_tyl ty2).
  Proof.
    iDestruct 1 as (Hsz) "#Ho".
    iSplit => //. iIntros "!#" (b tid l). move: b => [wl|κ'|κ'] /=; rewrite ?Hsz.
    (* TODO: these proofs are horrible, find a nicer way to do them *)
    - iSplit; iDestruct 1 as (?) "[? [? ?]]"; iExists _; iFrame; by iApply "Ho".
    - iSplit; iIntros ">H"; iApply (bor_iff with "[] H"); iIntros "!# !#"; iSplit; iDestruct 1 as (?) "[? [? ?]]"; iExists _; iFrame; by iApply "Ho".
    - iSplit; iDestruct 1 as (?) "[H #Hshr]"; iExists _; iFrame "H";
        iIntros "!#" (F q ?) "Hq"; iMod ("Hshr" with "[//] Hq") as "Hshr2";
         iIntros "!# !#"; iMod "Hshr2" as "[? $]"; by iApply "Ho".
  Qed.

  Global Instance box_tyl_mono E L :
    Proper (eqtypelike E L ==> eqtypelike E L) box_tyl.
  Proof.
    move => ty1 ty2  Hty. iIntros (?) "HL". iDestruct (Hty with "HL") as "#Hty".
    iIntros "!# #LFT #HE". iApply box_tyl_mono'. by iApply "Hty".
  Qed.

  Global Instance box_wf ty `{!TyWf ty} : TyWf (box ty) :=
    { ty_lfts := ty.(ty_lfts); ty_wf_E := ty.(ty_wf_E) }.

  Lemma box_type_incl qp ty1 ty2 :
    ▷ type_incl ty1 ty2 -∗ type_incl (box' qp ty1) (box' qp ty2).
  Proof.
    iIntros "(#Hsz & #Hp & #Hs)".
    iSplit => //=. iSplit; iModIntro.
    - iIntros (? l).
      iDestruct 1 as (l') "[Hmt [H† Hmt2]]". iExists _. iFrame.
      iSplitL "H†"; first by iModIntro; iDestruct ("Hsz") as %<-.
      iMod "Hmt2". do 2 iModIntro. by iApply "Hp".
    - iIntros (????) "H". iDestruct "H" as (l') "[Hfb #Hvs]".
      iExists l'. iFrame. iIntros "!#". iIntros (F' q) "% Htok".
      iMod ("Hvs" with "[%] Htok") as "Hvs'" => //. iModIntro. iNext.
      iMod "Hvs'" as "[Hshr $]". iApply ("Hs" with "Hshr").
  Qed.

  Global Instance box_mono E L :
    Proper (eq ==> subtype E L ==> subtype E L) box'.
  Proof.
    intros qp1 qp2 -> ty1 ty2 Hincl. iIntros (qL) "HL".
    iDestruct (Hincl with "HL") as "#Hincl".
    iClear "∗". iIntros "!# #HE".
    iApply box_type_incl. iApply "Hincl"; auto.
  Qed.

  Global Instance box_proper E L :
    Proper (eq ==> eqtype E L ==> eqtype E L) box'.
  Proof. intros ??->??[]; split; by apply box_mono. Qed.

  Global Instance box_contractive qp : Contractive (box' qp).
  Proof. solve_type_proper. Qed.

  Global Instance box'_send qp ty :
    Send ty → Send (box' qp ty).
  Proof.
    move => Hsend. apply send_ct => /=.
    iIntros (tid1 tid2 l). iDestruct 1 as (?) "[?[? Hm]]".
    iExists _. iFrame. iMod "Hm". do 2 iModIntro. by iApply send_place_change_tid.
  Qed.

  Global Instance box_sync qp ty:
    Sync ty → Sync (box' qp ty).
  Proof.
    iIntros (Hsync κ tid1 tid2 ps l) "H".
    iDestruct "H" as (l') "[Hm #Hshr]".
    iExists _. iFrame "Hm". iAlways. iIntros (F q) "% Htok".
    iMod ("Hshr" with "[] Htok") as "Hfin"; first done. iModIntro. iNext.
    iMod "Hfin" as "{Hshr} [Hshr $]". by iApply Hsync.
  Qed.

  Definition box ty := box' NotPinned ty.
  Definition pin_box ty := box' Pinned ty.

End own.

(* Otherwise class search for FoldTypelike diverges. *)
Hint Opaque box box_tyl : typeclass_instances lrust_typing.

Notation "!box" := (box_tyl) (format "!box") : lrust_type_scope.
