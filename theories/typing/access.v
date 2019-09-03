From iris.proofmode Require Import tactics.
From lrust.lang Require Import heap.
From lrust.typing Require Export type.
From lrust.typing Require Import lft_contexts type_context programs uniq_bor shr_bor own product.
Set Default Proof Using "Type".

Section access.
  Context `{!typeG Σ}.

  Lemma tytree_incl_fold_own E L ty b :
    (* TODO: add uniq invariant to type to remove this or*)
    (b = Owned ∨ ∃ κ, b = Shr κ) →
    tytree_incl E L b (!{Owned} ◁ ty) (◁ box ty).
  Proof.
    iIntros (Hb tid γ q) "#LFT #HE HL HT".
    iDestruct ("HT") as (γ') "[HT Hl]". rewrite right_id.
    iSplitR => //. iFrame. iModIntro. move: Hb => [-> | [κ ->]].
    - iDestruct "Hl" as (l l') "(Hγ & Hγ' & Hl & Hf)".
      iDestruct "HT" as (l2) "[Hl' HT]".
      iDestruct (frac_loc_agree with "[$Hγ' $Hl']") as %<-.
      iExists _ => /=. iFrame. iExists _. rewrite freeable_sz_full'.
      by iFrame.
    - iDestruct "Hl" as (l l') "(Hγ & Hγ' & Hl)".
      iDestruct "HT" as (l2) "[Hl' HT]".
      iDestruct (frac_loc_agree with "[$Hγ' $Hl']") as %<-.
      iExists _ => /=. iFrame. iExists _. iFrame. iRevert "HT".
      iIntros "#HT !#" (???) "$". iFrame "HT".
      by iApply step_fupd_intro; first solve_ndisj.
  Qed.

  (* Lemma tytree_incl_fold_own_uniq E L ty κ : *)
  (*   (* TODO: add uniq invariant to type to merge this lemma with the previous *) *)
  (*   tytree_incl E L (Uniq κ) (!{Owned} ◁ ty) (◁ &uniq{κ} ty). *)
  (* Proof. *)
  (*   iIntros (tid γ q) "#LFT #HE HL HT". *)
  (*   iDestruct ("HT") as (γ') "[HT Hbor]". rewrite right_id. *)
  (*   iSplitR => //. iFrame. *)
  (*   iMod (bor_combine with "LFT HT Hbor") as "Ht"; first done. *)
  (*   iMod (bor_acc_atomic_cons with "LFT Ht") as "[[[Hl Hl'] HQ]|[Hκ' Hclose]]"; first done. *)
  (*   2: iMod "Hclose"; by iApply bor_fake. *)
  (*   iDestruct "Hl" as (l) "[>Hl Hp]". *)
  (*   iDestruct "Hl'" as (l1 l2) "(>Hl' & >Hl'' & Hmt)". *)
  (*   iDestruct (frac_loc_agree with "[$Hl $Hl'']") as %<-. *)
  (*   iApply ("HQ"). 2: { *)
  (*      iExists _. iFrame. iExists _. iFrame. *)
  (*   } *)
  (*   iModIntro. iApply (bor_iff with "[] Ht"). do 2 iModIntro. *)
  (*   iSplitL. *)
  (* Qed. *)



  Lemma tytree_incl_fold_uniq E L ty κ b :
    tytree_incl E L b (!{Uniq κ} ◁ ty) (◁ &uniq{κ} ty).
  Proof.
    iIntros (tid γ q) "#LFT #HE HL HT".
    iDestruct ("HT") as (γ') "[HT Hbor]".
    iSplitR => //. iFrame. move: b => [|κ'|κ'].
    - iDestruct "Hbor" as (l l') "(Hγ & Hγ' & Hl & Hf)".
      iDestruct "HT" as (l2) "[Hl' Ht]".
      iDestruct (frac_loc_agree with "[$Hγ' $Hl']") as %<-.
      iExists _. iFrame => /=. iExists _. by iFrame.
    - rewrite /tytree_interp /=.
      iDestruct "Hbor" as (l) "[Hl Hbor]".
      iExists _. iFrame.
      iDestruct "HT" as (l2) "[Hl2 Hown]".


    iMod (bor_combine with "LFT HT Hbor") as "Ht"; first done.
    iMod (bor_acc_atomic_cons with "LFT Ht") as "[[[Hl Hl'] HQ]|[Hκ' Hclose]]"; first done.
    2: iMod "Hclose"; by iApply bor_fake.
    iDestruct "Hl" as (l) "[>Hl Hp]".
    iDestruct "Hl'" as (l1 l2) "(>Hl' & >Hl'' & Hmt)".
    iDestruct (frac_loc_agree with "[$Hl $Hl'']") as %<-.
    iApply ("HQ"). 2: {
       iExists _. iFrame. iExists _. iFrame.
    }
    iModIntro. iApply (bor_iff with "[] Ht"). do 2 iModIntro.
    iSplitL.
  Qed.


End access.
