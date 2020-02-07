From Coq Require Import Qcanon.
From iris.proofmode Require Import tactics.
From lrust.typing Require Export type.
From lrust.lifetime Require Import lifetime.
Set Default Proof Using "Type".

Section util.
  Context `{!typeG Σ}.

  (* Delayed sharing is used by various types; in particular own and uniq.
     It comes in two flavors: Borrows of "later something" and borrows of
     "borrowed something".
     TODO: Figure out a nice way to generalize that; the two proofs below are too
     similar. *)

  (* This is somewhat the general pattern here... but it doesn't seem
     easy to make this usable in Coq, with the arbitrary quantifiers
     and things.  Also, it actually works not just for borrows but for
     anything that you can split into a timeless and a persistent
     part.

  Lemma delay_borrow_step :
    lfeE ⊆ N → (∀ x, Persistent (Post x)) →
    lft_ctx -∗ &{κ} P -∗
      □ (∀ x, &{κ} P -∗ Pre x -∗ Frame x ={F1 x,F2 x}▷=∗ Post x ∗ Frame x) ={N}=∗ 
      □ (∀ x, Pre x -∗ Frame x ={F1 x,F2 x}▷=∗ Post x ∗ Frame x).
   *)

  Lemma delay_sharing_later N κ l ty tid :
    lftE ⊆ N →
    lft_ctx -∗ &{κ}(▷ l ↦∗: ty_own ty tid) -∗
       |={N}=>
       (*∀ κ',*)
       □ ∀ (F : coPset) (q : Qp),
       (*κ' ⊑ κ → *)⌜↑shrN ∪ lftE ⊆ F⌝ -∗ (q).[κ(*'*)] ={F,F ∖ ↑shrN}▷=∗ ty.(ty_shr) κ(*'*) tid l ∗ (q).[κ(*'*)].
  Proof.
    iIntros (Hlft) "#LFT Hbor". (*(κ').*)
    (*iIntros "Hbor" (κ'). *)rewrite bor_unfold_idx.
    (* iApply fupd_trans.
    iApply (fupd_mask_mono).
    rfupd_mask_frame_r.
    iApply (fupd_mask_mono ∅ _ ∅).
    iApply (fupd_elim ∅ ∅).
    iDestruct "Hbor" as (i) "(#Hpb&Hpbown)".
    rewrite fupd_plain_mask_empty. *)
    iDestruct "Hbor" as (i) "(#Hpb&Hpbown)".

    (* (*□ (∀ q κ',  (q).[κ'] -∗ (□ (∀ κ', κ' ⊑ κ → ⌜(lft_incl_syntactic κ κ')%I⌝)%I*) (*→ *)ty_shr ty κ' tid l *)

    iMod (inv_alloc shrN _ (idx_bor_own 1 i ∨ (*∃ κ', *)ty_shr ty κ tid l)%I
            with "[Hpbown]") as "#Hinv"; first by eauto.
    iIntros "!>" (*(κ')*).
    iIntros "!> * % Htok".
    (*iIntros "!> * #Hκ % Htok".*)
    (*iIntros "Hκ * H% Htok".*)
    iMod (inv_open with "Hinv") as "[INV Hclose]"; first solve_ndisj.
    iDestruct ("INV") as "[>Hbtok|#Hshr]".
    - iMod (bor_later_tok with "LFT [Hbtok] Htok") as "Hdelay"; first solve_ndisj.
      { rewrite bor_unfold_idx.
        iExists i; iFrame.
        done.
        (*by iApply idx_bor_shorten.*) }
      iModIntro. iNext. iMod "Hdelay" as "[Hb Htok]".
      iMod (ty.(ty_share) with "LFT Hb Htok") as "[#$ $]"; first solve_ndisj.
      iApply "Hclose". auto.
      (*iFrame.
      iRight.
      iIntros "!> !>".
      iIntros.
      iApply (ty_shr_mono _ _ _ _ _ 0).
      
      done.
      

      iApply a0.
      done.
      auto.
      iFrame.
      iRight.
      iModIntro
      iIntros (κ'0) "Hκ'0".
      (*rewrite idx_bor_unnest.
      rewrite bor_unfold_idx.*)admit.

      (* iNext.
      iIntros (κ'0).
      iRight.
      iFrame.
      eauto.
      iIntros k'.
      iFrame. *)*)
    - iMod fupd_intro_mask' as "Hclose'"; first solve_ndisj. iModIntro.
      iNext. iMod "Hclose'" as "_".
      iMod ("Hclose" with "[Hshr]") as "_"; first eauto.
      (* iNext.
      iRight.
      iFrame. *)
      iFrame.
      by eauto.
  Qed.

  Lemma delay_sharing_nested N κ κ' κ'' l ty tid :
    lftE ⊆ N →
    lft_ctx -∗ ▷ (κ'' ⊑ κ ⊓ κ') -∗ &{κ'}(&{κ}(l ↦∗: ty_own ty tid)) ={N}=∗
       □ ∀ (F : coPset) (q : Qp),
       ⌜↑shrN ∪ lftE ⊆ F⌝ -∗ (q).[κ''] ={F,F ∖ ↑shrN}▷=∗ ty.(ty_shr) κ'' tid l ∗ (q).[κ''].
  Proof.
    iIntros (?) "#LFT #Hincl Hbor". rewrite bor_unfold_idx.
    iDestruct "Hbor" as (i) "(#Hpb&Hpbown)".
    iMod (inv_alloc shrN _ (idx_bor_own 1 i ∨ ty_shr ty κ'' tid l)%I
          with "[Hpbown]") as "#Hinv"; first by eauto.
    iIntros "!> !# * % Htok".
    iMod (inv_open with "Hinv") as "[INV Hclose]"; first solve_ndisj.
    iDestruct "INV" as "[>Hbtok|#Hshr]".
    - iMod (bor_unnest with "LFT [Hbtok]") as "Hb"; first solve_ndisj.
      { iApply bor_unfold_idx. eauto. }
      iModIntro. iNext. iMod "Hb".
      iMod (ty.(ty_share) with "LFT [Hb] Htok") as "[#Hshr $]"; first solve_ndisj.
      { iApply bor_shorten; done. }
      iMod ("Hclose" with "[]") as "_"; auto.
    - iMod fupd_intro_mask' as "Hclose'"; last iModIntro; first solve_ndisj.
      iNext. iMod "Hclose'" as "_". iMod ("Hclose" with "[]") as "_"; by eauto.
  Qed.
End util.
