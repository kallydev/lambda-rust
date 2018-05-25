From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import excl.
From lrust.lang Require Import notation.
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
Context `{!noprolG Σ, !spawnG Σ}.
Local Notation vProp := (vProp Σ).
Local Notation tok γ := (own γ (Excl ())).
Implicit Types (c: loc) (Ψ : val → vProp) (v: val).

Definition finishEscrow γc γe γf c Ψ :=
  ([es ⎡ tok γe ⎤ ⇝ (GPS_SWRawWriter c () γc ∗ ⎡ tok γf ⎤ ∗ ∃ v, (c >> 1) ↦ v ∗ Ψ v)])%I.

Definition spawn_interp γc γe γf Ψ : interpC Σ unitProtocol :=
  (λ pb c _ v, ∃ b : bool, ⌜v = #b⌝ ∗
               if pb then (if b then finishEscrow γc γe γf c Ψ else True) else True)%I.

Definition spawn_inv γc γe γf γj c Ψ :=
  (tok γf ∗ tok γj ∨ ∃ V, GPS_INV (spawn_interp γc γe γf Ψ) c γc V)%I.

Definition finish_handle γc γe c Ψ N :=
  (∃ γf γj v, (c >> 1) ↦ v ∗ GPS_SWRawWriter c () γc
    ∗ ⎡ own γf (Excl ()) ∗ invariants.inv N (spawn_inv γc γe γf γj c Ψ)⎤ )%I.

Definition join_handle γc γe c Ψ N : vProp :=
  (∃ γf γj (Ψ': val → vProp), GPS_SWRawReader c () γc
    ∗ ⎡ † c … 2 ∗ own γj (Excl ()) ∗ invariants.inv N (spawn_inv γc γe γf γj c Ψ')⎤
    ∗ □ (∀ v, Ψ' v -∗ Ψ v))%I.

(* 
Global Instance spawn_inv_ne n γf γj c :
  Proper (pointwise_relation val (dist n) ==> dist n) (spawn_inv γf γj c).
Proof. solve_proper. Qed.
Global Instance finish_handle_ne n c :
  Proper (pointwise_relation val (dist n) ==> dist n) (finish_handle c).
Proof. solve_proper. Qed.
Global Instance join_handle_ne n c :
  Proper (pointwise_relation val (dist n) ==> dist n) (join_handle c).
Proof. solve_proper. Qed. *)

(** The main proofs. *)
Lemma spawn_spec Ψ e (f : val) N tid :
  to_val e = Some f →
  {{{ ∀ γc γe c tid',
        finish_handle γc γe c Ψ N -∗ WP f [ #c] in tid' {{ _, True }} }}}
    spawn [e] in tid
  {{{ γc γe c, RET #c; join_handle γc γe c Ψ N }}}.
Proof.
  iIntros (<-%of_to_val Φ) "Hf HΦ". rewrite /spawn /=.
  wp_let. wp_alloc l as "Hl" "H†". wp_let.
  iMod (own_alloc (Excl ())) as (γf) "Hγf"; first done.
  iMod (own_alloc (Excl ())) as (γj) "Hγj"; first done.
  rewrite own_loc_na_vec_cons own_loc_na_vec_singleton.
  iDestruct "Hl" as "[Hc Hd]". wp_write.
  iMod (GPS_SWRaw_Init_vs (spawn_interp γc γe γf Ψ)).
  iMod (inv_alloc N _ (spawn_inv γf γj l Ψ) with "[Hc]") as "#?".
  { iNext. iRight. iExists false. auto. }
  wp_apply (wp_fork with "[Hγf Hf Hd]").
  - iApply "Hf". iExists _, _, _. iFrame. auto.
  - iIntros "_". wp_seq. iApply "HΦ". iExists _, _.
    iFrame. auto.
Qed.

Lemma finish_spec (Ψ : val → iProp Σ) c v :
  {{{ finish_handle c Ψ ∗ Ψ v }}} finish [ #c; v] {{{ RET #☠; True }}}.
Proof.
  iIntros (Φ) "[Hfin HΨ] HΦ". iDestruct "Hfin" as (γf γj v0) "(Hf & Hd & #?)".
  wp_lam. wp_op. wp_write.
  wp_bind (_ <-ˢᶜ _)%E. iInv N as "[[>Hf' _]|Hinv]" "Hclose".
  { iExFalso. iCombine "Hf" "Hf'" as "Hf". iDestruct (own_valid with "Hf") as "%".
    auto. }
  iDestruct "Hinv" as (b) "[>Hc _]". wp_write.
  iMod ("Hclose" with "[-HΦ]").
  - iNext. iRight. iExists true. iFrame. iExists _. iFrame.
  - iModIntro. wp_seq. by iApply "HΦ".
Qed.

Lemma join_spec (Ψ : val → iProp Σ) c :
  {{{ join_handle c Ψ }}} join [ #c] {{{ v, RET v; Ψ v }}}.
Proof.
  iIntros (Φ) "H HΦ". iDestruct "H" as (γf γj Ψ') "(Hj & H† & #? & #HΨ')".
  iLöb as "IH". wp_rec.
  wp_bind (!ˢᶜ _)%E. iInv N as "[[_ >Hj']|Hinv]" "Hclose".
  { iExFalso. iCombine "Hj" "Hj'" as "Hj". iDestruct (own_valid with "Hj") as "%".
    auto. }
  iDestruct "Hinv" as (b) "[>Hc Ho]". wp_read. destruct b; last first.
  { iMod ("Hclose" with "[Hc]").
    - iNext. iRight. iExists _. iFrame.
    - iModIntro. wp_if. iApply ("IH" with "Hj H†"). auto. }
  iDestruct "Ho" as (v) "(Hd & HΨ & Hf)".
  iMod ("Hclose" with "[Hj Hf]") as "_".
  { iNext. iLeft. iFrame. }
  iModIntro. wp_if. wp_op. wp_read. wp_let.
  iAssert (c ↦∗ [ #true; v])%I with "[Hc Hd]" as "Hc".
  { rewrite heap_mapsto_vec_cons heap_mapsto_vec_singleton. iFrame. }
  wp_free; first done. iApply "HΦ". iApply "HΨ'". done.
Qed.

Lemma join_handle_impl (Ψ1 Ψ2 : val → iProp Σ) c :
  □ (∀ v, Ψ1 v -∗ Ψ2 v) -∗ join_handle c Ψ1 -∗ join_handle c Ψ2.
Proof.
  iIntros "#HΨ Hhdl". iDestruct "Hhdl" as (γf γj Ψ') "(Hj & H† & #? & #HΨ')".
  iExists γf, γj, Ψ'. iFrame "#∗". iIntros "!# * ?".
  iApply "HΨ". iApply "HΨ'". done.
Qed.

End proof.

Typeclasses Opaque finish_handle join_handle.
