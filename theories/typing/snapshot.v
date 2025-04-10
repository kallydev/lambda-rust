From lrust.typing Require Import programs type typing.
Set Default Proof Using "Type".

Section snapshot.
  Context `{!typeG Σ}.

  Program Definition snapshot {𝔄} (ty: type 𝔄) : type 𝔄 := {|
    ty_size := 0;  ty_lfts := ty.(ty_lfts);  ty_E := ty.(ty_E);

    ty_own vπ d tid vl := ⌜vl = []⌝ ∗ ⌜vπ ./ []⌝;

    ty_shr vπ d κ tid l := ⌜vπ ./ []⌝
  |}%I.
  Next Obligation.
    by iIntros (?????? [-> ?]).
  Qed.
  Next Obligation.
    done.
  Qed.
  Next Obligation.
    done.
  Qed.
  Next Obligation.
    by iIntros (????????) "_".
  Qed.
  Next Obligation.
    iIntros (??????????) "LFT ? Hbor Hκ".

    iMod (bor_acc with "LFT Hbor Hκ") as "[Hbor Hborcl]"; [ done |].
    iDestruct "Hbor" as (vl) "[↦ >[% %]]".

    iMod ("Hborcl" with "[↦]") as "[Hbor Hκ]".
    { iExists vl. by iFrame. }

    iApply step_fupdN_full_intro.
    by iFrame.
  Qed.
  Next Obligation.
    iIntros "*". iIntros (?) "?? [% %] ?".
    iApply step_fupdN_full_intro.
    iIntros "!> !>".
    iExists [], q.
    iFrame.
    iSplit; first done.
    iSplit; first done.
    by iIntros.
  Qed.
  Next Obligation.
    iIntros.
    iApply step_fupdN_full_intro.
    iIntros "!> !> !> !>".
    iExists [], q.
    iFrame.
    iSplit; first done.
    iSplit; first done.
    by iIntros.
  Qed.

  Global Instance snapshot_copy {𝔄} (ty: type 𝔄) :
    Copy (snapshot ty).
  Proof.
    split; [ by apply _ |].

    iIntros "* _ _ _ ? Htok ? !>"; simpl.
    iDestruct (na_own_acc with "Htok") as "[$ Htok]"; first solve_ndisj.

    iExists 1%Qp, [].
    rewrite heap_mapsto_vec_nil left_id.
    iSplit; [ iSplit; done |].
    iIntros "? _"; iFrame.
    by iApply "Htok".
  Qed.

  Lemma ty_take_snapshot {𝔄: syn_type} E L (v: 𝔄) (ty: type 𝔄):
    (λ _, v) ./ [] →
    typed_instr E L +[] (new [ #0])%E (λ r, +[r ◁ box (snapshot ty)]) (λ post '-[], post -[v]).
  Proof.
    iIntros (????) "_ TIME _ _ _ $ $ _ Obs"; simpl.

    iMod persistent_time_receipt_0 as "⧖".
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|].

    iApply wp_new; [ done.. |].

    iNext; iIntros (l) "(Hfree & Hl) ⧖"; simpl.

    iExists -[(λ _, v)].
    iFrame.

    iExists #l.
    by iFrame.
  Qed.

  (* TODO: Create a notation *)
  (* TODO: Send + Sync *)
End snapshot.
