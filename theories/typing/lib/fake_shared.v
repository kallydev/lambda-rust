From iris.proofmode Require Import tactics.
From lrust.typing Require Import typing.
Set Default Proof Using "Type".

Section fake_shared.
  Context `{!typeG Σ}.

  Definition fake_shared_box : val :=
    funrec: <> ["x"] := Skip ;; return: ["x"].

  Lemma fake_shared_box_type ty `{!TyWf ty} :
    typed_val fake_shared_box
      (fn(∀ '(α, β), ∅; &shr{α}(&shr{β} ty)) → &shr{α}(box ty)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros ([α β] ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk HT".
    rewrite tctx_interp_singleton.
    iDestruct (lctx_lft_incl_incl α β with "HL HE") as "#Hαβ"; [solve_typing..|].
    iDestruct "HT" as "[HT Hf]".
    iAssert (▷ ty_own_place (&shr{α}(box ty)) tid x)%I with "[HT]" as "HT".
    { simpl. iDestruct "HT" as (l') "[Hl' H]".
      iNext.
      iDestruct "H" as (l'') "[#Hf #H]".
      iExists _. iFrame. iNext.
      iExists _. iFrame "Hf". iIntros "!#" (???) "$".
      iApply step_fupd_intro; first solve_ndisj.
      by iApply ty_shr_mono. }
    rewrite (lock ty_own_place).
    do 2 wp_seq.
    iApply (type_type [] _ _ [ x ◁ₗ ◁ &shr{α}(box ty) ]
            with "[] LFT [] Hna HL Hk [HT Hf]"); last first.
    { unlock. rewrite tctx_interp_singleton /tctx_elt_interp /=. by iFrame. }
    { by rewrite /elctx_interp. }
    iApply type_jump; simpl; solve_typing.
  Qed.

  Definition fake_shared_uniq : val :=
    funrec: <> ["x"] := Skip ;; return: ["x"].

  Lemma fake_shared_uniq_type ty `{!TyWf ty} :
    typed_val fake_shared_uniq
      (fn(∀ '(α, β), ∅; &shr{α}(&shr{β} ty)) → &shr{α}(&uniq{β} ty)).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros ([α β] ϝ ret arg). inv_vec arg=>x. simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk HT".
    rewrite tctx_interp_singleton. iDestruct "HT" as "[HT Hf]".
    iDestruct (lctx_lft_incl_incl α β with "HL HE") as "#Hαβ"; [solve_typing..|].
    (* FIXME: WTF, using &uniq{β} here does not work. *)
    iAssert (▷ ty_own_place (&shr{α} (uniq_bor β ty)) tid x)%I with "[HT]" as "HT".
    { simpl. iDestruct "HT" as (l') "[Hl' H]".
      iNext.
      iDestruct "H" as (l'') "[#Hf #H]".
      iExists _. iFrame. iNext.
      iExists _. iFrame "Hf". iIntros "!#" (???) "$".
      iApply step_fupd_intro; first solve_ndisj.
      iApply ty_shr_mono; last done.
      iApply lft_intersect_incl_l. }
    rewrite (lock ty_own_place).
    do 2 wp_seq.
    iApply (type_type [] _ _ [ x ◁ₗ ◁ &shr{α}(&uniq{β} ty) ]
            with "[] LFT [] Hna HL Hk [HT Hf]"); last first.
    { unlock. rewrite tctx_interp_singleton. by iFrame => /=. }
    { by rewrite /elctx_interp. }
    iApply type_jump; simpl; solve_typing.
  Qed.
End fake_shared.
