From Coq Require Import Qcanon.
From iris.proofmode Require Import tactics.
From lrust.typing Require Export type.
Set Default Proof Using "Type".

Section util.
  Context `{!typeG Σ}.

  (* Delayed sharing is used by various types; in particular own and uniq. *)
(*      It comes in two flavors: Borrows of "later something" and borrows of *)
(*      "borrowed something". *)
(*      TODO: Figure out a nice way to generalize that; the two proofs below are too *)
(*      similar. *)

  (* This is somewhat the general pattern here... but it doesn't seem *)
(*      easy to make this usable in Coq, with the arbitrary quantifiers *)
(*      and things.  Also, it actually works not just for borrows but for *)
(*      anything that you can split into a timeless and a persistent *)
(*      part. *)

(*   Lemma delay_borrow_step : *)
(*     lfeE ⊆ N → (∀ x, Persistent (Post x)) → *)
(*     lft_ctx -∗ &{κ} P -∗ *)
(*       □ (∀ x, &{κ} P -∗ Pre x -∗ Frame x ={F1 x,F2 x}▷=∗ Post x ∗ Frame x) ={N}=∗  *)
(*       □ (∀ x, Pre x -∗ Frame x ={F1 x,F2 x}▷=∗ Post x ∗ Frame x). *)
(*    *)

  (* Lemma delay_sharing_later N κ l ty tid : *)
  (*   lftE ⊆ N → *)
  (*   lft_ctx -∗ &{κ}(▷ ty_own_place ty tid l) ={N}=∗ *)
  (*      □ ∀ (F : coPset) (q : Qp), *)
  (*      ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ (q).[κ] ={F,F ∖ ↑shrN}▷=∗ ty.(ty_shr) κ tid l ∗ (q).[κ]. *)
  (* Proof. *)
  (*   iIntros (?) "#LFT Hbor". rewrite bor_unfold_idx. *)
  (*   iDestruct "Hbor" as (i) "(#Hpb&Hpbown)". *)
  (*   iMod (inv_alloc shrN _ (idx_bor_own 1 i ∨ ty_shr ty κ tid l)%I *)
  (*         with "[Hpbown]") as "#Hinv"; first by eauto. *)
  (*   iIntros "!> !# * % Htok". *)
  (*   iMod (inv_open with "Hinv") as "[INV Hclose]"; first solve_ndisj. *)
  (*   iDestruct "INV" as "[>Hbtok|#Hshr]". *)
  (*   - iMod (bor_later_tok with "LFT [Hbtok] Htok") as "Hdelay"; first solve_ndisj. *)
  (*     { rewrite bor_unfold_idx. eauto. } *)
  (*     iModIntro. iNext. iMod "Hdelay" as "[Hb Htok]". *)
  (*     iMod (ty.(ty_share) with "LFT Hb Htok") as "[#$ $]"; first solve_ndisj. *)
  (*     iApply "Hclose". auto. *)
  (*   - iMod fupd_intro_mask' as "Hclose'"; first solve_ndisj. iModIntro. *)
  (*     iNext. iMod "Hclose'" as "_". iMod ("Hclose" with "[]") as "_"; by eauto. *)
  (* Qed. *)

  Lemma delay_sharing_nested N κ κ' l ty tid :
    lftE ⊆ N →
    lft_ctx -∗ (κ ⊑ κ') -∗ &{κ'} (ty_uniq ty κ tid l) ={N}=∗
       □ ∀ (F : coPset) (q : Qp),
       ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ (q).[κ] ={F,F ∖ ↑shrN}▷=∗ ty.(ty_shr) κ tid l ∗ (q).[κ].
  Proof.
    iIntros (?) "#LFT #Hincl Hbor". rewrite bor_unfold_idx.
    iDestruct "Hbor" as (i) "(#Hpb&Hpbown)".
    iMod (inv_alloc shrN _ (idx_bor_own 1 i ∨ ty_shr ty κ tid l)%I
          with "[Hpbown]") as "#Hinv"; first by eauto.
    iIntros "!> !# * % Htok".
    iMod (inv_open with "Hinv") as "[INV Hclose]"; first solve_ndisj.
    iDestruct "INV" as "[>Hbtok|#Hshr]".
    - iAssert (&{κ'} (ty_uniq ty κ tid l))%I with "[Hbtok]" as "Hbor".
      { iApply bor_unfold_idx. eauto. }
      iMod (lft_incl_acc _ _ κ' with "[] Htok") as (q') "[Hq2 Hclose2]"; first solve_ndisj. done.
      iMod (bor_acc_strong with "LFT Hbor Hq2") as (κ3) "(#Hκ3 & Huniq & Hclose3)"; first solve_ndisj.
      iDestruct (ty.(ty_from_uniq) lftE with "LFT Huniq") as "Huniq"; first solve_ndisj.
      do 2 iModIntro. iMod (fupd_intro_mask' _ lftE) as "Hclose4"; first solve_ndisj.
      iMod "Huniq" as "[Huniq #Hlfts]". iMod "Hclose4" as "_". rewrite bor_unfold_idx.
      iDestruct "Huniq" as (i') "[#HP Hbor]".
      iMod ("Hclose3" with "[] Hbor") as "[Hbor Htok]".
      { iIntros "!# ? Hdead !# !#". iApply (ty_uniq_dead with "LFT Hlfts Hdead"). by iApply lft_incl_trans. }
      iMod ("Hclose2" with "Htok") as "Htok".
      iMod (idx_bor_unnest with "LFT HP Hbor") as "Hbor"; first solve_ndisj.
      iDestruct (bor_shorten κ with "[] Hbor") as "Hbor".
      { iApply lft_incl_glb; first by iApply lft_incl_refl. by iApply lft_incl_trans; first done. }
      iMod (ty.(ty_to_uniq) with "LFT Hlfts Hbor") as "Hbor"; first solve_ndisj.
      iMod (ty.(ty_share) with "LFT Hbor Htok") as "[#Hshr $]"; first solve_ndisj.
      iMod ("Hclose" with "[]") as "_"; auto.
    - iMod fupd_intro_mask' as "Hclose'"; last iModIntro; first solve_ndisj.
      iNext. iMod "Hclose'" as "_". iMod ("Hclose" with "[]") as "_"; by eauto.
  Qed.
End util.
