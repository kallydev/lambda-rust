From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import excl.
From iris.base_logic.lib Require Import saved_prop.
From lrust.lang Require Import notation.
From gpfsl.gps Require Import middleware protocols.
Set Default Proof Using "Type".

Definition mklock_unlocked : val := λ: ["l"], "l" <- #false.
Definition mklock_locked : val := λ: ["l"], "l" <- #true.
Definition try_acquire : val := λ: ["l"], CAS "l" #false #true AcqRel Relaxed.
Definition acquire : val :=
  rec: "acquire" ["l"] := if: try_acquire ["l"] then #☠ else "acquire" ["l"].
Definition release : val := λ: ["l"], "l" <-ʳᵉˡ #false.


Class lockG Σ := LockG {
  lock_gpsG :> gpsG Σ unitProtocol;
  lock_gpsExAgG :> gpsExAgG Σ;
  lock_savedG :> savedAnythingG Σ (▶ (view -c> ∙))
}.

Definition lockΣ : gFunctors :=
  #[gpsΣ unitProtocol;
    GFunctor (agreeR (leibnizC Qp));
    savedAnythingΣ (▶ (view -c> ∙))].

Instance subG_lockΣ {Σ} : subG lockΣ Σ → lockG Σ.
Proof. solve_inG. Qed.

Section proof.
  Context `{noprolG Σ, lockG Σ}.

  Implicit Types (l : loc).
  Local Notation vProp := (vProp Σ).

  Definition lock_interp (R : vProp) : interpC Σ unitProtocol :=
    (λ pb _ _ v, ∃ b : bool, ⌜v = #b⌝ ∗
                 if pb then True else (if b then True else R))%I.

  Definition lock_proto_inv l jγ (R : vProp): vProp :=
    (∃ (j γ: gname), ⌜jγ = encode (j,γ)⌝
      ∗ ⎡ saved_anything_own j (Next (R : _ → _)) ⎤
      ∗ GPS_PPInv (lock_interp R) l γ)%I.

  Definition lock_proto_lc l jγ (R : vProp): vProp :=
    (∃ (j γ: gname) (R': vProp), ⌜jγ = encode (j,γ)⌝
      ∗ □ (R ↔ R')
      ∗ ⎡ saved_anything_own j (Next (R' : _ → _)) ⎤
      ∗ GPS_PPRaw l () γ)%I.

  Global Instance lock_proto_inv_ne l γ: NonExpansive (lock_proto_inv l γ).
  Proof. move => n R1 R2 DIST.
    do 2 (apply bi.exist_ne => ?).
    apply bi.sep_ne; [done|]. apply bi.sep_ne.
    - apply embed_ne, saved_anything_ne, Next_contractive, dist_dist_later.
      move => ?. by apply (monPred_at_ne _ _ _ _ _ _ DIST).
    - apply GPS_PPInv_ne. solve_proper.
  Qed.

  Lemma lock_proto_lc_iff l jγ R R' :
    □ (R ↔ R') -∗ lock_proto_lc l jγ R -∗ lock_proto_lc l jγ R'.
  Proof.
    iIntros "#Eq1".
    iDestruct 1 as (j γ Ro) "(Eq & #Eq2 & S & GPS)".
    iExists j, γ, Ro. iFrame "Eq GPS S".
    iIntros "!#". iSplit; iIntros "?".
    - iApply "Eq2". by iApply "Eq1".
    - iApply "Eq1". by iApply "Eq2".
  Qed.

  Lemma lock_proto_lc_iff_proper l jγ R R' :
    □ (R ↔ R') -∗ □ (lock_proto_lc l jγ R ↔ lock_proto_lc l jγ R').
  Proof.
    iIntros "#HR !#".
    iSplit; iIntros "Hlck"; iApply (lock_proto_lc_iff with "[HR] Hlck"); [done|].
    iAlways; iSplit; iIntros; by iApply "HR".
  Qed.

  (** The main proofs. *)
  Lemma lock_proto_create (R : vProp) l (b : bool) tid E:
    {{{ l ↦ ? ∗ (if b then True else ▷ R) }}}
        #l <- #b in tid @ E
    {{{ jγ, RET #☠; lock_proto_lc l jγ R ∗ ▷ lock_proto_inv l jγ R }}}.
  Proof.
    iIntros (Φ) "[Hl R] Post".
    iApply wp_fupd.
    iApply (GPS_PPRaw_Init (lock_interp R) _ #b () with "[$Hl R]").
    { rewrite /lock_interp /=. destruct b.
      - iSplit; iNext; iExists true; done.
      - iSplitR "R"; iNext; iExists false; by iFrame. }
    iNext. iIntros (γ) "[lc inv]".
    iMod (saved_anything_alloc (F:=▶ (_ -c> ∙)) (Next (R : _ → _))) as (j) "#Sj".
    iApply ("Post" $! (encode (j,γ))).
    iModIntro. iSplitL "lc".
    - iExists j, γ, R. iFrame "Sj lc". iSplit; [done|].
      iIntros "!#". by iApply (bi.iff_refl True%I).
    - iExists j,γ. by iFrame "Sj inv".
  Qed.

  Lemma mklock_unlocked_spec l R tid E :
    {{{ l ↦ ? ∗ ▷ R }}}
      mklock_unlocked [ #l ] in tid @ E
    {{{ jγ, RET #☠; lock_proto_lc l jγ R ∗ ▷ lock_proto_inv l jγ R }}}.
  Proof.
    iIntros (Φ) "[Hl HR] HΦ". wp_lam.
    iApply (lock_proto_create R _ false with "[$Hl $HR]").
    iMod (lock_proto_create with "Hl HR") as "Hproto".
    iApply "HΦ". by iFrame.
  Qed.

  Lemma mklock_locked_spec (R : iProp Σ) (l : loc) v :
    {{{ l ↦ v }}} mklock_locked [ #l ] {{{ RET #☠; ▷ lock_proto l R }}}.
  Proof.
    iIntros (Φ) "Hl HΦ". wp_lam. rewrite -wp_fupd. wp_write.
    iMod (lock_proto_create with "Hl [//]") as "Hproto".
    iApply "HΦ". by iFrame.
  Qed.

  Lemma lock_proto_destroy l R :
    lock_proto l R -∗ ∃ (b : bool), l ↦ #b ∗ if b then True else R.
  Proof.
    iIntros "Hlck". iDestruct "Hlck" as (b) "[Hl HR]". auto with iFrame.
  Qed.

  Lemma mklock_unlocked_spec (R : iProp Σ) (l : loc) v :
    {{{ l ↦ v ∗ ▷ R }}} mklock_unlocked [ #l ] {{{ RET #☠; ▷ lock_proto l R }}}.
  Proof.
    iIntros (Φ) "[Hl HR] HΦ". wp_lam. rewrite -wp_fupd. wp_write.
    iMod (lock_proto_create with "Hl HR") as "Hproto".
    iApply "HΦ". by iFrame.
  Qed.

  Lemma mklock_locked_spec (R : iProp Σ) (l : loc) v :
    {{{ l ↦ v }}} mklock_locked [ #l ] {{{ RET #☠; ▷ lock_proto l R }}}.
  Proof.
    iIntros (Φ) "Hl HΦ". wp_lam. rewrite -wp_fupd. wp_write.
    iMod (lock_proto_create with "Hl [//]") as "Hproto".
    iApply "HΦ". by iFrame.
  Qed.

  (* At this point, it'd be really nice to have some sugar for symmetric
     accessors. *)
  Lemma try_acquire_spec E l R P :
    □ (P ={E,∅}=∗ ▷ lock_proto l R ∗ (▷ lock_proto l R ={∅,E}=∗ P)) -∗
    {{{ P }}} try_acquire [ #l ] @ E
    {{{ b, RET #b; (if b is true then R else True) ∗ P }}}.
  Proof.
    iIntros "#Hproto !# * HP HΦ".
    wp_rec. iMod ("Hproto" with "HP") as "(Hinv & Hclose)".
    iDestruct "Hinv" as ([]) "[Hl HR]".
    - wp_apply (wp_cas_int_fail with "Hl"); [done..|]. iIntros "Hl".
      iMod ("Hclose" with "[Hl]"); first (iExists true; by eauto).
      iModIntro. iApply ("HΦ" $! false). auto.
    - wp_apply (wp_cas_int_suc with "Hl"); [done..|]. iIntros "Hl".
      iMod ("Hclose" with "[Hl]") as "HP"; first (iExists true; by eauto).
      iModIntro. iApply ("HΦ" $! true); iFrame.
  Qed.

  Lemma acquire_spec E l R P :
    □ (P ={E,∅}=∗ ▷ lock_proto l R ∗ (▷ lock_proto l R ={∅,E}=∗ P)) -∗
    {{{ P }}} acquire [ #l ] @ E {{{ RET #☠; R ∗ P }}}.
  Proof.
    iIntros "#Hproto !# * HP HΦ". iLöb as "IH". wp_rec.
    wp_apply (try_acquire_spec with "Hproto HP"). iIntros ([]).
    - iIntros "[HR Hown]". wp_if. iApply "HΦ"; iFrame.
    - iIntros "[_ Hown]". wp_if. iApply ("IH" with "Hown HΦ").
  Qed.

  Lemma release_spec E l R P :
    □ (P ={E,∅}=∗ ▷ lock_proto l R ∗ (▷ lock_proto l R ={∅,E}=∗ P)) -∗
    {{{ R ∗ P }}} release [ #l ] @ E {{{ RET #☠; P }}}.
  Proof.
    iIntros "#Hproto !# * (HR & HP) HΦ". wp_let.
    iMod ("Hproto" with "HP") as "(Hinv & Hclose)".
    iDestruct "Hinv" as (b) "[? _]". wp_write. iApply "HΦ".
    iApply "Hclose". iExists false. by iFrame.
  Qed.
End proof.

Typeclasses Opaque lock_proto.
