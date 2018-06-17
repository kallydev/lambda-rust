From iris.base_logic.lib Require Import invariants.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import excl.
From lrust.lang Require Import notation.
From gpfsl.gps Require Import middleware protocols escrows.

Lemma monPred_in_elim_vProp `{Σ: gFunctors}  (P : vProp Σ) (V : view):
  (monPred_in V → P) -∗ ⎡ ∃ V', P V' ⎤.
Proof.
  split=> Vx. iIntros "H". iExists (V ⊔ Vx). iApply "H". iPureIntro. solve_lat.
Qed.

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
Context `{!noprolG Σ, !spawnG Σ} (N : namespace).
Local Notation vProp := (vProp Σ).
Local Notation tok γ := (own γ (Excl ())).
Implicit Types (c: loc) (Ψ : val → vProp) (v: val).

Definition finishEscrow γc γe γf c Ψ :=
  ([es ⎡ tok γe ⎤ ⇝ ((∃ t, GPS_SWRawWriter c t () #1 γc) ∗ ⎡ tok γf ⎤ ∗
                            ∃ v, (c >> 1) ↦ v ∗ Ψ v)])%I.

(* GPS protocol interpretation *)
Definition spawn_interp γe γf Ψ : interpC Σ unitProtocol :=
  (λ _ c γc _ _ v, ∃ b : bool, ⌜v = #b⌝ ∗
       if b then finishEscrow γc γe γf c Ψ else True)%I.

Let IW : loc → gname → Qp → unitProtocol → val → vProp :=
  (λ _ _ _ _ v, ⌜v = #false⌝)%I.

(* Accessor content for the GPS invariant *)
Definition spawn_inv γc γe γf γj c Ψ :=
  (tok γf ∗ tok γj
    ∨ (∃ V, GPS_INV (spawn_interp γe γf Ψ) c IW γc V))%I.

Definition finish_handle γc γe c Ψ : vProp :=
  (∃ γf γj t v, (c >> 1) ↦ v ∗ GPS_SWRawWriter c t () #0 γc
    ∗ ⎡ tok γf ∗ inv N (spawn_inv γc γe γf γj c Ψ)  ⎤ )%I.

Definition join_handle γc γe c Ψ : vProp :=
  (∃ γf γj (Ψ': val → vProp) t, GPS_SWRawReader c t () #0 γc
    ∗ ⎡ † c … 2 ∗ tok γj ∗ tok γe ∗ inv N (spawn_inv γc γe γf γj c Ψ') ⎤
    ∗ □ (∀ v, Ψ' v -∗ Ψ v))%I.

Global Instance spawn_inv_constractive n γc γe γf γj c :
  Proper (pointwise_relation val (dist_later n) ==> dist n) (spawn_inv γc γe γf γj c).
Proof.
  move => ???. apply bi.or_ne; [done|].
  apply bi.exist_ne => ?. apply GPS_INV_ne.
  move => b ?????. apply bi.exist_ne => b'.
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
  to_val e = Some f →
  {{{ ∀ γc γe c tid', finish_handle γc γe c Ψ -∗ WP f [ #c] in tid' {{ _, True }} }}}
    spawn [e] in tid
  {{{ γc γe c, RET #c; join_handle γc γe c Ψ }}}.
Proof.
  iIntros (<-%of_to_val Φ) "Hf HΦ". rewrite /spawn /=.
  wp_let. wp_alloc l as "Hl" "H†". wp_let.
  iMod (own_alloc (Excl ())) as (γf) "Hγf"; first done.
  iMod (own_alloc (Excl ())) as (γj) "Hγj"; first done.
  iMod (own_alloc (Excl ())) as (γe) "Hγe"; first done.
  rewrite own_loc_na_vec_cons own_loc_na_vec_singleton.
  iDestruct "Hl" as "[Hc Hd]". wp_write.
  iMod (GPS_SWRaw_Init_vs (spawn_interp γe γf Ψ) _ _ false () with "Hc []")
    as (γc t) "[SW gpsI]". { iIntros (??). by iExists false. }
  iDestruct (GPS_SWRawWriter_RawReader with "SW") as "#R". simpl.
  iMod (inv_alloc N _ (spawn_inv γc γe γf γj l Ψ) with "[gpsI]") as "#Inv".
  { iNext. iRight. iDestruct (monPred_in_intro with "gpsI") as (V) "[_ gpsI]".
    by iExists V. }
  wp_apply (wp_fork with "[SW Hγf Hf Hd]"); [done|..].
  - iNext. iIntros (tid'). iApply "Hf". iExists _, _, _, _. by iFrame.
  - iIntros "_". wp_seq. iApply ("HΦ" $! γc γe). iExists _, _, _, _.
    iFrame "Inv R ∗". auto.
Qed.

Lemma finish_spec Ψ c v γc γe tid
  (DISJ1: (↑histN) ## (↑N : coPset)) (DISJ2: (↑escrowN) ## (↑N : coPset)) :
  {{{ finish_handle γc γe c Ψ ∗ Ψ v }}}
    finish [ #c; v] in tid
  {{{ RET #☠; True }}}.
Proof.
  iIntros (Φ) "[Hfin HΨ] HΦ".
  iDestruct "Hfin" as (γf γj t v0) "(Hd & SW & Hf & #Inv)".
  wp_lam. wp_op. wp_write. wp_bind (_ <-ʳᵉˡ _)%E.
  iMod (inv_open _ N with "Inv") as "[[[>Hf' _]|Hinv] Hclose]"; [done|..].
  { iExFalso. iCombine "Hf" "Hf'" as "Hf". iDestruct (own_valid with "Hf") as "%".
    auto. }
  iDestruct "Hinv" as (Vb) "HInv".
  iApply (GPS_SWRawWriter_rel_write (spawn_interp γe γf Ψ)
            _ IW True%I (λ _, True)%I t () () _ #1  _ _ Vb
            with "[$SW HInv Hf HΨ Hd]"); [done|solve_ndisj|..].
  { iSplitL "HInv"; last iSplitR "".
    - iIntros "mb". iNext. by iApply (monPred_in_elim with "mb HInv").
    - iIntros "!>" (t' Ext') "SW _". iSplitR ""; [|done]. iExists true.
      iSplitL ""; [done|]. iApply escrow_alloc; [solve_ndisj|]. iFrame.
      iSplitL "SW"; iExists _; by iFrame.
    - by iIntros "!> !> _". }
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
