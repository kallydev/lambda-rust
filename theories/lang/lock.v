From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import excl.
From lrust.lang Require Import notation.
From gpfsl.gps Require Import middleware protocols.

Set Default Proof Using "Type".

Definition mklock_unlocked : val := λ: ["l"], "l" <- #false.
Definition mklock_locked : val := λ: ["l"], "l" <- #true.
Definition try_acquire : val := λ: ["l"], CAS "l" #false #true AcqRel Relaxed.
Definition acquire : val :=
  rec: "acquire" ["l"] := if: try_acquire ["l"] then #☠ else "acquire" ["l"].
Definition release : val := λ: ["l"], "l" <-ʳᵉˡ #false.

Section proof.
  Context `{noprolG Σ, gpsG Σ unitProtocol, gpsExAgG Σ}.
  Local Notation vProp := (vProp Σ).

  Definition lock_interp (R: vProp) : interpC Σ unitProtocol :=
    (λ pb _ _ v, ∃ b : bool, ⌜v = #b⌝
                 ∗ if pb then (if b then True else R) else True)%I.

  Definition lock_proto l γ R : vProp := (GPS_PPInv (lock_interp R) l γ)%I.

  Lemma lock_proto_iff_proper l γ R R' :
    □ (R ↔ R') -∗ □ (lock_proto l γ R ↔ lock_proto l γ R').
  Proof.
    iIntros "#HR". rewrite /lock_proto.
    iApply (GPS_PPInv_iff_proper l γ (lock_interp R) (lock_interp R')).
    iIntros "!#".
    rewrite bi.ofe_fun_equivI. do 3 setoid_rewrite bi.ofe_fun_equivI.
    rewrite /lock_interp /=. iIntros (? _ _ ?).
    SearchAbout sbi_internal_eq.
    SearchAbout  monPred_internal_eq.
    iIntros "?".
    iApply (monPred_subjectively_mono' _ _).
    rewrite monPred_subjectively_proper.
    rewrite GPS_PPInv_iff_proper.



  monPred