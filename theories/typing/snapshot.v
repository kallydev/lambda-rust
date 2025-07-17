From lrust.typing Require Import programs never type own.
Set Default Proof Using "Type".

Notation mapping 𝔄 := (never_ty (𝔄 := funₛ 𝔄 Propₛ)).
Notation "snapshot!" := (new [ #0])%E.

Section snapshot.
  Context `{!typeG Σ}.

  Program Definition snapshot {𝔄} (ty: type 𝔄) : type 𝔄 := {|
    ty_size := 0;  ty_lfts := ty.(ty_lfts);  ty_E := ty.(ty_E);

    ty_own vπ d tid vl := ⌜vl = []⌝;

    ty_shr vπ d κ tid l := True
  |}%I.
  Next Obligation. by iIntros (?????? ->). Qed.
  Next Obligation. done. Qed.
  Next Obligation. done. Qed.
  Next Obligation. by iIntros (????????) "_". Qed.
  Next Obligation.
    iIntros (??????????) "LFT ? Hbor Hκ".
    iMod (bor_acc with "LFT Hbor Hκ") as "[Hbor Hborcl]"; [ done |].
    iDestruct "Hbor" as (vl) "[↦ >%]".
    iMod ("Hborcl" with "[↦]") as "[Hbor Hκ]".
    { iExists vl. by iFrame. }
    iApply step_fupdN_full_intro.
    by iFrame.
  Qed.

  Global Instance snapshot_copy {𝔄} (ty: type 𝔄) :
    Copy (snapshot ty).
  Proof.
    split; [ by apply _ |].
    iIntros "* _ _ _ ? Htok ? !>"; simpl.
    iDestruct (na_own_acc with "Htok") as "[$ Htok]"; first solve_ndisj.
    iExists 1%Qp, [].
    rewrite heap_mapsto_vec_nil left_id.
    iSplit; [ done |].
    iIntros "? _"; iFrame.
    by iApply "Htok".
  Qed.

  Lemma ty_take_snapshot {𝔄: syn_type} {𝔄bl} E L (T: tctx 𝔄bl) (f: plist tctx_elt_type 𝔄bl → 𝔄) (ty: type 𝔄):
    typed_instr E L T (new [ #0])%E (λ r, r ◁ box (snapshot ty) +:: T) (λ _ post vT, post ((f vT) -:: vT)).
  Proof.
    iIntros (???) "_ TIME _ _ _ $ $ T Obs"; simpl.
    iMod persistent_time_receipt_0 as "⧖".
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|].
    iApply wp_new; [ done.. |].
    iNext; iIntros (l) "(Hfree & Hl) ⧖"; simpl.
    iExists (f vπl -:: _); iFrame.
    by iExists #l; iFrame.
  Qed.

  Lemma type_take_snapshot {𝔄: syn_type} {𝔄bl 𝔅bl ℭbl 𝔇} (Tx: tctx 𝔄bl) (ty: type 𝔄) (f: _ → 𝔄) (x: string)
      E L (T: tctx 𝔅bl) (T': tctx ℭbl) (C: cctx 𝔇) e trx tr :
    Closed [x] e → tctx_extract_ctx E L Tx T T' trx →
    (∀ v: val, typed_body E L C (v ◁ box (snapshot ty) +:: Tx h++ T') (subst x v e) tr) -∗
    typed_body E L C T (let: x := new [ #0] in e)%E (λ π, (trx π) ∘ (λ post acl,
      let a := f (psepl acl) in tr π post (a -:: acl)))%type.
  Proof.
    iIntros (??) "e". iApply (typed_body_tctx_incl trx); [done|].
    iIntros (? acπl ?) "#LFT #TIME #PROPH UNIQ #E Na L C T Obs".
    wp_bind (new _).
    iMod persistent_time_receipt_0 as "⧖".
    iApply (wp_persistent_time_receipt with "TIME ⧖"); [done|].
    iApply wp_new; [ done.. |]. iIntros "!>" (?) "(H† & Hown) H⧖". wp_let.
    iApply ("e" $! #l _ (_ -:: _) _ with "LFT TIME PROPH UNIQ E Na L C [-Obs] [Obs]").
    { iFrame. iExists #l. by iFrame. }
    iApply "Obs".
  Qed.

End snapshot.
