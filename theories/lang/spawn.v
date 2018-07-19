From iris.base_logic.lib Require Import invariants.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import excl.
From lrust.lang Require Import notation.
From gpfsl.lang Require Import view_invariants.
From gpfsl.gps Require Import middleware protocols escrows.

Set Default Proof Using "Type".

Definition spawn : val :=
  λ: ["f"],
    let: "c" := Alloc #2 in
    "c" <- #0;; (* Initialize "sent" field to 0 (non-atomically). *)
    Fork ("f" ["c"]);;
    "c".
Definition finish : val :=
  λ: ["c"; "v"],
    "c" +ₗ #1 <- "v";; (* Store data (non-atomically). *)
    "c" <-ʳᵉˡ #1;; (* Signal that we finished (atomically!) *)
    #☠.
Definition join : val :=
  rec: "join" ["c"] :=
    if: !ᵃᶜ"c" then
      (* The thread finished, we can non-atomically load the data. *)
      let: "v" := !("c" +ₗ #1) in
      Free #2 "c";;
      "v"
    else
      "join" ["c"].

(** The CMRA & functor we need. *)
Class spawnG Σ := SpawnG {
  spawn_tokG :> inG Σ (exclR unitC);
  spawn_gpsG :> gpsG Σ unitProtocol; }.

Definition spawnΣ : gFunctors := #[GFunctor (exclR unitC); gpsΣ unitProtocol].

Instance subG_spawnΣ {Σ} : subG spawnΣ Σ → spawnG Σ.
Proof. solve_inG. Qed.

(** Now we come to the Iris part of the proof. *)
Section proof.
Context `{!noprolG Σ, !spawnG Σ, !view_invG Σ} (N : namespace).
Local Notation vProp := (vProp Σ).
Local Notation tok γ := (own γ (Excl ())).
Implicit Types (c: loc) (Ψ : val → vProp) (v: val).

Definition finishEscrow γc γe γi c Ψ :=
  ([es ⎡ tok γe ⎤ ⇝ ((∃ t, GPS_SWRawWriter c t () #1 γc) ∗ view_tok γi (1/2)%Qp ∗
                            ∃ v, (c >> 1) ↦ v ∗ Ψ v)])%I.

(* GPS protocol interpretation *)
Definition spawn_interp γe γi Ψ : interpC Σ unitProtocol :=
  (λ _ c γc _ _ v, ∃ b : bool, ⌜v = #b⌝ ∗
       if b then finishEscrow γc γe γi c Ψ else True)%I.

Let IW : loc → gname → Qp → unitProtocol → val → vProp :=
  (λ _ _ _ _ v, ⌜v = #false⌝)%I.

(* Accessor content for the GPS invariant *)
Definition spawn_inv γc γe γi c Ψ : vProp :=
  (GPS_INV (spawn_interp γe γi Ψ) c IW γc)%I.

Definition finish_handle γc γe c Ψ : vProp :=
  (∃ γi t v, (c >> 1) ↦ v ∗ GPS_SWRawWriter c t () #0 γc
    ∗ view_tok γi (1/2)%Qp ∗ view_inv γi N (spawn_inv γc γe γi c Ψ))%I.

Definition join_handle γc γe c Ψ : vProp :=
  (∃ γi (Ψ': val → vProp) t, GPS_SWRawReader c t () #0 γc
    ∗ ⎡ † c … 2 ∗ tok γe ⎤
    ∗ view_tok γi (1/2)%Qp ∗ view_inv γi N (spawn_inv γc γe γi c Ψ')
    ∗ □ (∀ v, Ψ' v -∗ Ψ v))%I.

Global Instance spawn_inv_contractive n γc γe γi c :
  Proper (pointwise_relation val (dist_later n) ==> dist n) (spawn_inv γc γe γi c).
Proof.
  move => ???. apply GPS_INV_ne => b ?????. apply bi.exist_ne => b'.
  apply bi.sep_ne; [done|]. destruct b'; [|done].
  solve_contractive.
Qed.

Global Instance finish_handle_contractive n γc γe c :
  Proper (pointwise_relation val (dist_later n) ==> dist n) (finish_handle γc γe c).
Proof. solve_proper. Qed.
Global Instance join_handle_ne n γc γe c :
  Proper (pointwise_relation val (dist n) ==> dist n) (join_handle γc γe c).
Proof. solve_proper. Qed.

(** The main proofs. *)
Lemma spawn_spec Ψ e (f : val) tid :
  IntoVal e f →
  {{{ ∀ γc γe c tid', finish_handle γc γe c Ψ -∗ WP f [ #c] in tid' {{ _, True }} }}}
    spawn [e] in tid
  {{{ γc γe c, RET #c; join_handle γc γe c Ψ }}}.
Proof.
  iIntros (<- Φ) "Hf HΦ". rewrite /spawn /=.
  wp_let. wp_alloc l as "Hl" "H†". wp_let.
  iMod (own_alloc (Excl ())) as (γe) "Hγe"; first done.
  rewrite own_loc_na_vec_cons own_loc_na_vec_singleton.
  iDestruct "Hl" as "[Hc Hd]". wp_write.
  iMod (view_inv_alloc N _) as (γi) "VI".
  iMod (GPS_SWRaw_Init_vs (spawn_interp γe γi Ψ) _ _ false () with "Hc []")
    as (γc t) "[SW gpsI]". { iIntros (??). by iExists false. }
  iDestruct (GPS_SWRawWriter_RawReader with "SW") as "#R". simpl.
  iMod ("VI" $! (spawn_inv γc γe γi l Ψ) with "[$gpsI]") as "[#Inv [tok1 tok2]]".
  wp_apply (wp_fork with "[SW tok1 Hf Hd]"); [done|..].
  - iNext. iIntros (tid'). iApply "Hf". iExists _, _, _. by iFrame.
  - iIntros "_". wp_seq. iApply ("HΦ" $! γc γe). iExists _, _, _.
    iFrame "Inv R ∗". auto.
Qed.

Lemma finish_spec Ψ c v γc γe tid
  (DISJ1: (↑histN) ## (↑N : coPset)) (DISJ2: (↑escrowN) ## (↑N : coPset)) :
  {{{ finish_handle γc γe c Ψ ∗ Ψ v }}}
    finish [ #c; v] in tid
  {{{ RET #☠; True }}}.
Proof.
  iIntros (Φ) "[Hfin HΨ] HΦ".
  iDestruct "Hfin" as (γi t v0) "(Hd & SW & Hf & #Inv)".
  wp_lam. wp_op. wp_write. wp_bind (_ <-ʳᵉˡ _)%E.
  iMod (view_inv_acc_base γi N with "[$Inv $Hf]") as "[Hf VI]"; [done|].
  iDestruct "VI" as (Vb) "[HInv Closed]".
  rewrite bi.and_elim_r bi.and_elim_l.
  iApply (GPS_SWRawWriter_rel_write (spawn_interp γe γi Ψ) _ IW (λ _, True)%I
            True%I (spawn_interp γe γi Ψ true c γc t tt #0)
            t () () _ #1  _ _ Vb
            with "[$SW $HInv Hf HΨ Hd]"); [done|solve_ndisj|..].
  { iSplitL "HInv"; last iSplitR "".
    - iIntros "mb". iNext. by iApply (monPred_in_elim with "mb HInv").
    - iIntros "!>" (t' Ext') "SW _ !>". iSplitL ""; [by iIntros "!> _"|].
      iSplitR ""; [|done]. iExists true.
      iSplitL ""; [done|]. iApply escrow_alloc; [solve_ndisj|]. iFrame.
      iSplitL "SW"; iExists _; by iFrame.
    - by iIntros "!> !> $". }
  iIntros "!>" (t') "(_ & _ & HInv & _)".
  iMod ("Hclose" with "[-HΦ]").
  - iRight. iDestruct (monPred_in_elim_vProp with "HInv") as (V') "HInv".
    iExists V'. rewrite monPred_at_later. by iFrame "HInv".
  - iModIntro. wp_seq. by iApply "HΦ".
Qed.

Lemma join_spec Ψ c γc γe tid
  (DISJ1: (↑histN) ## (↑N : coPset)) (DISJ2: (↑escrowN) ## (↑N : coPset)) :
  {{{ join_handle γc γe c Ψ }}} join [ #c] in tid {{{ v, RET v; Ψ v }}}.
Proof.
  iIntros (Φ) "H HΦ".
  iDestruct "H" as (γf γj Ψ' t) "(R & (H† & Hj & He & #Inv) & #HΨ')".
  iLöb as "IH" forall (t). wp_rec. wp_bind (!ᵃᶜ _)%E.
  iMod (inv_open _ N with "Inv") as "[[[_ >Hj']|Hinv] Hclose]"; [done|..].
  { iExFalso. iCombine "Hj" "Hj'" as "Hj". iDestruct (own_valid with "Hj") as "%".
    auto. }
  iDestruct "Hinv" as (Vb) "HInv".
  iApply (GPS_SWRawReader_read (spawn_interp γe γf Ψ') _ IW
            (spawn_interp γe γf Ψ' false c γc) _ t () _ _ _ Vb
            with "[$R HInv]"); [solve_ndisj|by right|..].
  { iSplitL "HInv".
    - iIntros "mb". iNext. by iApply (monPred_in_elim with "mb HInv").
    - iIntros "!>" (t' [] v' [_ Ext']) "!>". iSplit; last iSplit.
      + iDestruct 1 as (b) "[#Eq ES]".
        destruct b; simpl; [iDestruct "ES" as "#ES"|];
          iModIntro; iSplitL ""; iExists _; by iFrame "Eq".
      + iDestruct 1 as (b) "[#Eq ES]".
        destruct b; simpl; [iDestruct "ES" as "#ES"|];
          iModIntro; iSplitL ""; iExists _; by iFrame "Eq".
      + iDestruct 1 as %?. subst v'. iIntros "!>"; iSplit; [done|by iExists false]. }
  iNext. iIntros (t' [] v') "(_ & R & HInv & res)".
  iDestruct "res" as (b) "[% Es]". subst v'. destruct b; last first.
  { iMod ("Hclose" with "[HInv]").
    - iRight. iDestruct (monPred_in_elim_vProp with "HInv") as (V') "HInv".
      iExists V'. rewrite monPred_at_later. by iFrame "HInv".
    - iModIntro. wp_if. iApply ("IH" with "R H† Hj He"). auto. }
  iMod (escrow_elim with "[] Es [$He]") as "(SW & Hf & Ho)"; [solve_ndisj|..].
  { iIntros "[He1 He2]". iCombine "He1" "He2" as "He".
     iDestruct (own_valid with "He") as "%". auto. }
  iDestruct "Ho" as (v) "[Hd HΨ]". iDestruct "SW" as (?) "SW".
  iMod ("Hclose" with "[Hj Hf]") as "_". { iNext. iLeft. iFrame. }
  iModIntro. wp_if. wp_op. wp_read. wp_let.
  iApply (wp_hist_inv); [done|]. iIntros "Hist".
  iMod (GPS_SWRawWriter_dealloc _ _ _ true with "Hist HInv SW") as "[Hc _]";
    [done|].
  iAssert (c ↦∗ [ #1 ; v])%I with "[Hc Hd]" as "Hc".
  { rewrite own_loc_na_vec_cons own_loc_na_vec_singleton. iFrame. }
  wp_free; first done. iApply "HΦ". iApply "HΨ'". done.
Qed.

Lemma join_handle_impl Ψ1 Ψ2 γc γe c :
  □ (∀ v, Ψ1 v -∗ Ψ2 v) -∗ join_handle γc γe c Ψ1 -∗ join_handle γc γe c Ψ2.
Proof.
  iIntros "#HΨ Hdl". iDestruct "Hdl" as (γf γj Ψ' t) "(? & (? & ? & ? & ?) & #HΨ')".
  iExists γf, γj, Ψ', t. iFrame "#∗". iIntros "!# * ?".
  iApply "HΨ". iApply "HΨ'". done.
Qed.

End proof.

Typeclasses Opaque finish_handle join_handle.
