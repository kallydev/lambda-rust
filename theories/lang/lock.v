From iris.proofmode Require Import tactics.
From iris.algebra Require Import excl.
From lrust.lang Require Import notation.
From gpfsl.gps Require Import middleware protocols.

Set Default Proof Using "Type".

Definition mklock_unlocked : val := λ: ["l"], "l" <- #false.
Definition mklock_locked : val := λ: ["l"], "l" <- #true.
(* If the CAS fails, it's a relaxed-read.
   If the CAS succeeds, it's a acq-read and relaxed-write *)
Definition try_acquire : val := λ: ["l"], CAS "l" #false #true Relaxed AcqRel Relaxed.
Definition acquire : val :=
  rec: "acquire" ["l"] := if: try_acquire ["l"] then #☠ else "acquire" ["l"].
Definition release : val := λ: ["l"], "l" <-ʳᵉˡ #false.

Class lockG Σ := LockG {
  lock_gpsG :> gpsG Σ unitProtocol;
  lock_gpsExAgG :> gpsExAgG Σ;
}.

Definition lockΣ : gFunctors :=
  #[gpsΣ unitProtocol; GFunctor (agreeR (leibnizC time))].

Instance subG_lockΣ {Σ} : subG lockΣ Σ → lockG Σ.
Proof. solve_inG. Qed.

Section proof.
  Context `{noprolG Σ, lockG Σ}.

  Implicit Types (l : loc).
  Local Notation vProp := (vProp Σ).

  Definition lock_interp (R : vProp) : interpC Σ unitProtocol :=
    (λ pb _ _ _ _ v, ∃ b : bool, ⌜v = #b⌝ ∗
                 if pb then (if b then True else R) else True)%I.

  Definition lock_proto_inv l γ (R0 : vProp): vProp :=
    (GPS_PPInv (lock_interp R0) l γ)%I.

  Definition lock_proto_lc l γ (R0 R : vProp): vProp :=
    (□ (R ↔ R0) ∗ ∃ t v, GPS_PP_Local l t () v γ)%I.

  Global Instance lock_proto_inv_ne l γ: NonExpansive (lock_proto_inv l γ).
  Proof. rewrite /lock_proto_inv =>????. apply GPS_PPInv_ne. solve_proper. Qed.
  Global Instance lock_proto_lc_ne l γ R: NonExpansive (lock_proto_lc l γ R).
  Proof. rewrite /lock_proto_lc =>????. solve_proper. Qed.

  Global Instance lock_proto_lc_persistent: Persistent (lock_proto_lc l γ R0 R) := _.

  Lemma lock_proto_lc_iff l γ R0 R R' :
    □ (R ↔ R') -∗ lock_proto_lc l γ R0 R -∗ lock_proto_lc l γ R0 R'.
  Proof.
    iIntros "#Eq1". iDestruct 1 as "[#Eq2 $]".
    iIntros "!#". iSplit; iIntros "?".
    - iApply "Eq2". by iApply "Eq1".
    - iApply "Eq1". by iApply "Eq2".
  Qed.

  Lemma lock_proto_lc_iff_proper l γ R0 R R' :
    □ (R ↔ R') -∗ □ (lock_proto_lc l γ R0 R ↔ lock_proto_lc l γ R0 R').
  Proof.
    iIntros "#HR !#".
    iSplit; iIntros "Hlck"; iApply (lock_proto_lc_iff with "[HR] Hlck"); [done|].
    iAlways; iSplit; iIntros; by iApply "HR".
  Qed.

  Lemma lock_interp_comparable l γ t s v R:
    lock_interp R true l γ t s v ∨ lock_interp R false l γ t s v
    -∗ ⌜∃ vl : lit, v = #vl ∧ lit_comparable (Z_of_bool false) vl⌝.
  Proof.
    iDestruct 1 as "[F|F]"; iDestruct "F" as (b) "[% _]"; subst v; iExists b;
      iPureIntro; (split; [done|by constructor]).
  Qed.

  Lemma lock_interp_false l γ t s v R b:
    lock_interp R b l γ t s v -∗ □ lock_interp R false l γ t s v.
  Proof. iDestruct (1) as (b') "[#Eq _]". iExists b'. iFrame "Eq". Qed.

  (** The main proofs. *)
  Lemma lock_proto_create (R : vProp) l (b bl : bool) :
    l ↦ #b -∗ (if b then True else ▷?bl R) ==∗
      ∃ γ, lock_proto_lc l γ R R ∗ ▷?bl lock_proto_inv l γ R.
  Proof.
    iIntros "Hl R".
    iMod (GPS_PPRaw_Init_vs (lock_interp R) _ bl _ () with "Hl [R]")
      as (γ t) "[lc inv]".
    { iIntros (??). rewrite /lock_interp. iExists b.
      iSplit; [done|by destruct b]. }
    iExists γ. iFrame "inv". iSplitR "lc"; [|by iExists _, _].
    iIntros "!> !#". by iApply (bi.iff_refl True%I).
  Qed.

  Lemma lock_proto_destroy bl l jγ R E (SUB: ↑histN ⊆ E) :
    ⎡ hist_inv ⎤ -∗ ▷?bl lock_proto_inv l jγ R
    ={E}=∗ ∃ (b : bool), l ↦ #b ∗ if b then True else ▷?bl R.
  Proof.
    iIntros "#hInv inv".
    iMod (GPS_PPInv_dealloc with "hInv inv") as (t s v) "[Hl F]"; [done|].
    iDestruct "F" as (b) "[>% R]". subst v. iExists b. iFrame "Hl". by destruct b.
  Qed.

  Lemma mklock_unlocked_spec b l R tid E :
    ↑histN ⊆ E →
    {{{ l ↦ ? ∗ ▷?b R }}}
      mklock_unlocked [ #l ] in tid @ E
    {{{ γ, RET #☠; lock_proto_lc l γ R R ∗ ▷?b lock_proto_inv l γ R }}}.
  Proof.
    iIntros (? Φ) "[Hl HR] HΦ". wp_lam. rewrite -wp_fupd. wp_write.
    iMod (lock_proto_create R _ false b with "Hl [$HR]") as (γ) "?".
    by iApply "HΦ".
  Qed.

  Lemma mklock_locked_spec b l R tid E :
    ↑histN ⊆ E →
    {{{ l ↦ ? }}}
      mklock_locked [ #l ] in tid @ E
    {{{ γ, RET #☠; lock_proto_lc l γ R R ∗ ▷?b lock_proto_inv l γ R }}}.
  Proof.
    iIntros (? Φ) "Hl HΦ". wp_lam. rewrite -wp_fupd. wp_write.
    iMod (lock_proto_create R _ true with "Hl [//]") as (γ) "?".
    by iApply "HΦ".
  Qed.

  (* At this point, it'd be really nice to have some sugar for symmetric
     accessors. *)
  Lemma try_acquire_spec l (R P: vProp) tid E1 E2 :
    ↑histN ⊆ E1 → E1 ⊆ E2 →
    □ (P ={E2,E1}=∗ ∃ γ R0 Vb, lock_proto_lc l γ R0 R
                  ∗ (monPred_in Vb → ▷ lock_proto_inv l γ R0)
                  ∗ ((monPred_in Vb → ▷ lock_proto_inv l γ R0) ={E1,E2}=∗ P)) -∗
    {{{ P }}} try_acquire [ #l ] in tid @ E2
    {{{ b, RET #b; (if b is true then R else True) ∗ P }}}.
  Proof.
    iIntros (??) "#Hproto !# * HP HΦ".
    wp_rec. iMod ("Hproto" with "HP") as (γ R0 Vb) "(#[Eq lc] & inv & Hclose)".
    iDestruct "lc" as (t ?) "lc".
    iMod (rel_True_intro True%I tid with "[//]") as "#rTrue".
    iApply (GPS_PPRaw_Local_CAS_int_simple (lock_interp R0) _ _ _ _ _
                (Z_of_bool false) #true t () True%I (λ _ _, R0)%I
                (λ t _, lock_interp R0 false l γ t () #false)
                (λ _ _, R0)%I (λ _ _ _, True)%I
        with "[$lc $inv]");[done|by left|by right|by left|..].
    { iSplitL ""; [iNext; iModIntro..|].
      - iIntros (??? _). by iApply lock_interp_comparable.
      - simpl. iFrame "rTrue". rewrite /= -(bi.True_sep' (∀ _, _)%I).
        iApply (rel_sep_objectively with "[$rTrue]").
        iModIntro. iIntros (t' [] [_ Ext]). iSplit; last first.
        { iIntros "!>" (?) "? !>". by iSplit; iIntros "$". } iSplitL "".
        { iIntros "!>". iDestruct 1 as (b) "[>Eqb R]". iDestruct "Eqb" as %Eqb.
          destruct b; [by inversion Eqb|]. iFrame "R". by iExists _. }
        iIntros "_ R0". iExists (). iSplitL ""; [done|].
        iIntros "!>" (t'' Ext'') "PP' !>". iSplitL ""; [by iIntros "!> $"|].
        iIntros "!> !> !>". iFrame "R0". by iExists true. }
    iNext. iIntros (b t' v' s') "(inv & _ & CASE)"; simpl.
    iMod ("Hclose" with "inv") as "P".
    iModIntro. iApply "HΦ". iFrame "P".
    iDestruct "CASE" as "[[[% _] [_ ?]]|[[% _]_]]"; subst b; [by iApply "Eq"|done].
  Qed.

  Lemma acquire_spec l (R P: vProp) tid E1 E2 :
    ↑histN ⊆ E1 → E1 ⊆ E2 →
    □ (P ={E2,E1}=∗ ∃ γ R0 Vb, lock_proto_lc l γ R0 R
                  ∗ (monPred_in Vb → ▷ lock_proto_inv l γ R0)
                  ∗ ((monPred_in Vb → ▷ lock_proto_inv l γ R0) ={E1,E2}=∗ P)) -∗
    {{{ P }}} acquire [ #l ] in tid @ E2 {{{ RET #☠; R ∗ P }}}.
  Proof.
    iIntros (??) "#Hproto !# * HP HΦ". iLöb as "IH". wp_rec.
    wp_apply (try_acquire_spec with "Hproto HP"); [done..|by etrans|].
    iIntros ([]).
    - iIntros "[HR Hown]". wp_if. iApply "HΦ"; iFrame.
    - iIntros "[_ Hown]". wp_if. iApply ("IH" with "Hown HΦ").
  Qed.

  Lemma release_spec l (R P: vProp) tid E1 E2 :
    ↑histN ⊆ E1 → E1 ⊆ E2 →
    □ (P ={E2,E1}=∗ ∃ γ R0 Vb, lock_proto_lc l γ R0 R
                  ∗ (monPred_in Vb → ▷ lock_proto_inv l γ R0)
                  ∗ ((monPred_in Vb → ▷ lock_proto_inv l γ R0) ={E1,E2}=∗ P)) -∗
    {{{ R ∗ P }}} release [ #l ] in tid @ E2 {{{ RET #☠; P }}}.
  Proof.
    iIntros (??) "#Hproto !# * (HR & HP) HΦ". wp_let.
    iMod ("Hproto" with "HP") as (γ R0 Vb) "(#[Eq lc] & inv & Hclose)".
    iDestruct "lc" as (t v) "lc".
    iApply (GPS_PPRaw_Local_Write (lock_interp R0) _ _ t _ #(Z_of_bool false)
              _ () with "[$lc $inv HR]"); [by move => []|done|by right|..].
    { simpl. iIntros "!>" (t' Ext') "PP' !>". iExists false.
      iSplit; [done|by iApply "Eq"]. }
    iIntros "!>" (t') "[? inv]". iMod ("Hclose" with "inv"). by iApply "HΦ".
  Qed.
End proof.

Typeclasses Opaque lock_proto_inv lock_proto_lc.
