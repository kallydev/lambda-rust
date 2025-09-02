From iris.proofmode Require Import proofmode.

From lrust.lang Require Import notation.
From gpfsl.logic Require Import proofmode atomics view_invariants.

From iris.prelude Require Import options.

Definition spawn : val :=
  λ: ["f"],
    let: "c" := Alloc #2 in
    "c" <- #0;; (* Initialize "sent" field to 0 (non-atomically). *)
    Fork ("f" ["c"]);;
    "c".
Definition finish : val :=
  λ: ["c"; "v"],
    "c" +ₗ #1 <- "v";; (* Store data (non-atomically). *)
    "c" <-ʳᵉˡ #1 (* Signal that we finished (atomically!) *)
    .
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
  spawn_atomG : atomicG Σ;
  spawn_viewG : view_invG Σ }.
#[global] Existing Instances spawn_atomG spawn_viewG.

Definition spawnΣ : gFunctors := #[atomicΣ; view_invΣ].

Global Instance subG_spawnΣ {Σ} : subG spawnΣ Σ → spawnG Σ.
Proof. solve_inG. Qed.

Section proof.
Context `{!noprolG Σ, !spawnG Σ} (N : namespace).
Local Notation vProp := (vProp Σ).
Implicit Types (c: loc) (Ψ : val → vProp) (v: val).

Local Definition mp_inv_reclaim'_def γc γi c Ψ : vProp :=
  (∃ ζ (b : bool) t0 V0,
    c sw↦{γc} ζ ∗
    let ζ0 : absHist := {[t0 := (#0, V0)]} in
    match b with
    | false => ⌜ζ = ζ0⌝
    | true => ∃ t1 V1, ⌜(t0 < t1)%positive ∧ ζ = <[t1 := (#1, V1)]>ζ0⌝ ∗
              @{V1} (∃ v, (c >> 1) ↦ v ∗ Ψ v ∗ view_tok γi (1/2))
    end
  )%I.
Local Definition mp_inv_reclaim'_aux : seal (@mp_inv_reclaim'_def). Proof. by eexists. Qed.
Local Definition mp_inv_reclaim' := unseal (@mp_inv_reclaim'_aux).
Local Definition mp_inv_reclaim'_eq : @mp_inv_reclaim' = _ := seal_eq _.

(* We don't care about objectivity when using view_inv *)
Local Definition mp_inv_reclaim γc γi c Ψ :=
  view_inv γi N (mp_inv_reclaim' γc γi c Ψ).

Definition finish_handle c Ψ : vProp :=
  (∃ γc γi t V, (c >> 1) ↦ #☠ ∗
    c sw⊒{γc} {[t := (#0, V)]} ∗
    mp_inv_reclaim γc γi c Ψ  ∗
    view_tok γi (1/2)%Qp)%I.

Definition join_handle c Ψ : vProp :=
  (∃ γc γi (Ψ': val → vProp) t V,
    c sn⊒{γc} {[t := (#0, V)]}
    ∗ mp_inv_reclaim γc γi c Ψ'
    ∗ ⎡ † c … 2 ⎤
    ∗ view_tok γi (1/2)%Qp
    ∗ □ (∀ v, Ψ' v -∗ Ψ v))%I.

Global Instance finish_handle_contractive n c :
  Proper (pointwise_relation val (dist_later n) ==> dist n) (finish_handle c).
Proof.
  rewrite /finish_handle /mp_inv_reclaim mp_inv_reclaim'_eq /mp_inv_reclaim'_def.
  solve_contractive.
Qed.
Global Instance join_handle_ne n c :
  Proper (pointwise_relation val (dist n) ==> dist n) (join_handle c).
Proof. solve_proper. Qed.

(** The main proofs. *)
Lemma spawn_spec Ψ e (f : val) tid :
  IntoVal e f →
  {{{ ∀ c tid', finish_handle c Ψ -∗ WP f [ #c] @ tid'; ⊤ {{ _, True }} }}}
    spawn [e] @ tid; ⊤
  {{{ c, RET #c; join_handle c Ψ }}}.
Proof.
  iIntros (<- Φ) "Hf HΦ". rewrite /spawn /=.
  wp_let. wp_alloc c as "Hm" "Hl" "H†". wp_let.
  rewrite own_loc_na_vec_cons own_loc_na_vec_singleton.
  iDestruct "Hl" as "[Hc Hd]". wp_write.
  iMod (AtomicPtsTo_from_na with "Hc") as (γc t Vc) "(sVc & SW & SP)".
  iMod (view_inv_alloc N) as (γi) "VS".
  iMod ("VS" $! (mp_inv_reclaim' γc γi c Ψ) with "[SP]") as "[#Inv [Htok1 Htok2]]".
  { iNext. rewrite mp_inv_reclaim'_eq. iExists _, false, t, Vc. by iFrame. }
  iDestruct (AtomicSWriter_AtomicSeen with "SW") as "#R".
  wp_apply (wp_fork with "[SW Htok1 Hf Hd]"); [done|..].
  - iNext. iIntros (tid'). iApply "Hf". iExists _, _, _, _. by iFrame.
  - iIntros "_". wp_seq. iApply "HΦ". iExists _, _, _, _, _.
    iFrame "Inv R ∗". auto.
Qed.

Lemma finish_spec Ψ c v tid
  (DISJ1: (↑histN) ## (↑N : coPset)) :
  {{{ finish_handle c Ψ ∗ Ψ v }}}
    finish [ #c; v] @ tid; ⊤
  {{{ RET #☠; True }}}.
Proof.
  iIntros (Φ) "[Hfin HΨ] HΦ".
  iDestruct "Hfin" as (γc γi t V) "(Hd & SW & #Inv & vTok1)".
  wp_lam. wp_op. wp_write.
  iMod (view_inv_acc_base' with "[$Inv $vTok1]") as "(vTok1 & INV) {Inv}"; [done|].
  iDestruct "INV" as (Vb) "[INV Close]".
  rewrite {1}mp_inv_reclaim'_eq.
  iDestruct "INV" as (ζ' b t0 V0) "[Pts _]".
  rewrite view_join_later. iDestruct "Pts" as ">Pts".
  iDestruct (monPred_in_bot) as "#sV0".
  iDestruct (view_join_elim' with "Pts sV0") as (V') "(#sV' & _ & Pts)".
  iDestruct (AtomicPtsTo_AtomicSWriter_agree_1 with "Pts SW") as %->.

  iApply (AtomicSWriter_release_write _ _ _ _ V' _ #1
              (view_tok γi (1 / 2) ∗ (c >> 1) ↦ v ∗ Ψ v)%I
    with "[$SW $Pts $Hd $HΨ $vTok1 $sV']"); [solve_ndisj|..].
  iIntros "!>" (t1 V1) "((%MAX & %LeV1 & _) & SeenV1 & [[vTok1 Hm] SW'] & Pts')".
  (* reestablishing the invariant *)
  rewrite bi.and_elim_r bi.and_elim_l.
  iMod ("Close" $! V1 True%I with "vTok1 [-HΦ]").
  { iIntros "vTok1 !>". iSplit; [|done].
    rewrite view_at_view_join. iNext. rewrite mp_inv_reclaim'_eq.
    iExists _, true, t, _. iSplitL "Pts'"; first by iFrame.
    iExists t1, V1. iSplit.
    { iPureIntro. split; [|done]. apply MAX. rewrite lookup_insert_eq. by eexists. }
    iExists v. by iFrame. }
  iIntros "!>". by iApply "HΦ".
Qed.

Lemma join_spec Ψ c tid
  (DISJ1: (↑histN) ## (↑N : coPset)) :
  {{{ join_handle c Ψ }}} join [ #c] @ tid; ⊤ {{{ v, RET v; Ψ v }}}.
Proof.
  iIntros (Φ) "H HΦ".
  iDestruct "H" as (γc γi Ψ' t V) "(#R & #Inv & H† & vTok2 & #HΨ')".
  iLöb as "IH". wp_rec. wp_bind (!ᵃᶜ _)%E.

  (* open shared invariant *)
  iMod (view_inv_acc_base' with "[$Inv $vTok2]") as "(vTok2 & INV) {Inv}"; [done|].
  iDestruct "INV" as (Vb) "[INV Close]".
  rewrite {1}mp_inv_reclaim'_eq.
  iDestruct "INV" as (ζ' b t0 V0) "[Pts Own]".
  (* TODO: IntoLater for view join *)
  rewrite view_join_later. iDestruct "Pts" as ">Pts".
  iDestruct (monPred_in_bot) as "#sV0".
  (* actual read *)
  iApply (AtomicSeen_acquire_read_vj with "[$Pts $R $sV0]"); [solve_ndisj|..].
  iIntros "!>" (t' v' V' V'' ζ'') "(HF & #SV' & SN' & Pts)".
  iDestruct "HF" as %([Sub1 Sub2] & Eqt' & MAX' & LeV'').

  case (decide (t' = t0)) => [?|NEqt'].
  + subst t'.
    (* we must have read the flag to be 0 (i.e. z = 0). *)
    iAssert (⌜v' = #0⌝)%I as %Eq0.
    { destruct b.
      - iDestruct "Own" as (t1 V1 [Lt1 Eqζ']) "_".
        iPureIntro.
        rewrite Eqζ' in Sub2. apply (lookup_weaken _ _ _ _ Eqt') in Sub2.
        rewrite lookup_insert_ne in Sub2.
        + rewrite lookup_insert_eq in Sub2. by inversion Sub2.
        + clear -Lt1. intros ?. subst. lia.
      - iDestruct "Own" as %Eqζ'. iPureIntro.
        rewrite Eqζ' in Sub2. apply (lookup_weaken _ _ _ _ Eqt') in Sub2.
        rewrite lookup_insert_eq in Sub2. by inversion Sub2. }
    (* then simply keep looping *)
    (* first close the invariant *)
    rewrite bi.and_elim_l.
    iMod ("Close" with "vTok2 [Pts Own]") as "vTok2".
    { iClear "IH". iNext. rewrite mp_inv_reclaim'_eq.
      iExists ζ', b, t0, V0. iSplitL "Pts"; by iFrame. }
    iIntros "!>". rewrite Eq0. wp_if.
    (* then apply the Löb IH *)
    by iApply ("IH" with "H† vTok2 HΦ").

  + destruct b; last first.
    { (* b cannot be false *)
      iDestruct "Own" as %Eqζ'. exfalso.
      rewrite Eqζ' in Sub2.
      apply (lookup_weaken _ _ _ _ Eqt'), lookup_singleton_Some in Sub2 as [].
      by apply NEqt'. }
    iClear "IH".
    (* we read 1, the destruct Own to get data. *)
    iDestruct "Own" as (t1 V1 [Lt1 Eqζ']) "Own".
    rewrite Eqζ' in Sub2. apply (lookup_weaken _ _ _ _ Eqt') in Sub2.
    have ? : t' = t1.
    { case (decide (t' = t1)) => [//|NEqt1].
      exfalso. by rewrite !lookup_insert_ne // in Sub2. }
    subst t'. rewrite lookup_insert_eq in Sub2. inversion Sub2. subst v' V'.

    rewrite view_join_view_at.
    iDestruct (view_at_elim with "[SV'] Own") as (v) "(Hc1 & HΨ & vTok1)".
    { iApply (monPred_in_mono with "SV'"). simpl. solve_lat. }

    (* cancel the invariant *)
    iCombine "vTok1" "vTok2" as "vTok".
    rewrite 2!bi.and_elim_r.
    iDestruct ("Close" with "vTok") as "[#LeVb >_]".
    iDestruct (view_join_elim with "Pts LeVb") as "Pts".
    iIntros "!>". wp_if. wp_op. wp_read. wp_let.

    iApply wp_hist_inv; [done|]. iIntros "HINV".
    iMod (AtomicPtsTo_to_na with "HINV Pts") as (t' v') "[Hc _]"; [done|].
    iAssert (c ↦∗ [ v' ; v])%I with "[Hc Hc1]" as "Hc".
    { rewrite own_loc_na_vec_cons own_loc_na_vec_singleton. iFrame. }
    wp_free; first done. iApply "HΦ". by iApply "HΨ'".
Qed.

Lemma join_handle_impl Ψ1 Ψ2 c :
  □ (∀ v, Ψ1 v -∗ Ψ2 v) -∗ join_handle c Ψ1 -∗ join_handle c Ψ2.
Proof.
  iIntros "#HΨ Hdl". iDestruct "Hdl" as (γc γi Ψ' t V) "(? & ? & ? & ? & #HΨ')".
  iExists γc, γi, Ψ', t, _. iFrame "#∗". iIntros "!# * ?".
  iApply "HΨ". iApply "HΨ'". done.
Qed.
End proof.

Global Typeclasses Opaque finish_handle join_handle.
