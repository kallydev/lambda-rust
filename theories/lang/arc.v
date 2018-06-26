From Coq.QArith Require Import Qcanon.
From iris.base_logic.lib Require Import invariants.
From iris.proofmode Require Import tactics.
From iris.bi Require Import fractional.
From iris.algebra Require Import excl csum frac auth agree.
From lrust.lang Require Import notation new_delete.
From gpfsl.gps Require Import middleware protocols.
Set Default Proof Using "Type".

(* Rust Arc has a maximum number of clones to prevent overflow. We currently
  don't support this. *)

Definition strong_count : val :=
  λ: ["l"], !ᵃᶜ"l".

Definition weak_count : val :=
  λ: ["l"], !ᵃᶜ("l" +ₗ #1).

Definition clone_arc : val :=
  rec: "clone" ["l"] :=
    let: "strong" := !ʳˡˣ"l" in
    (* fully relaxed CAS *)
    if: CAS "l" "strong" ("strong" + #1) Relaxed Relaxed Relaxed then #☠ else "clone" ["l"].

Definition clone_weak : val :=
  rec: "clone" ["l"] :=
    let: "weak" := !ʳˡˣ("l" +ₗ #1) in
    if: CAS ("l" +ₗ #1) "weak" ("weak" + #1) Relaxed Relaxed Relaxed then #☠ else "clone" ["l"].

(*  // the value usize::MAX acts as a sentinel for temporarily "locking" the
    // ability to upgrade weak pointers or downgrade strong ones; this is used
    // to avoid races in `make_mut` and `get_mut`.
    Her we use -1 for usize::MAX.
*)
Definition downgrade : val :=
  rec: "downgrade" ["l"] :=
    let: "weak" := !ʳˡˣ("l" +ₗ #1) in
    if: "weak" = #(-1) then
      (* -1 in weak indicates that somebody locked the counts; let's spin. *)
      "downgrade" ["l"]
    else
      (*
        // Unlike with Clone(), we need this to be an Acquire read to
        // synchronize with the write coming from `is_unique`, so that the
        // events prior to that write happen before this read.
      *)
      (* acquire CAS, i.e. relaxed fail read, acquire success read, relaxed write *)
      if: CAS ("l" +ₗ #1) "weak" ("weak" + #1) Relaxed AcqRel Relaxed then #☠
      else "downgrade" ["l"].

Definition upgrade : val :=
  rec: "upgrade" ["l"] :=
    let: "strong" := !ʳˡˣ"l" in
    if: "strong" = #0 then #false
    else
      if: CAS "l" "strong" ("strong" + #1) Relaxed Relaxed Relaxed then #true
      else "upgrade" ["l"].

Definition drop_weak : val :=
  rec: "drop" ["l"] :=
    (* This can ignore the lock because the lock is only held when there
       are no other weak refs in existence, so this code will never be called
       with the lock held. *)
    let: "weak" := !ʳˡˣ("l" +ₗ #1) in
    (* release CAS, i.e. relaxed fail read, relaxed success read, release write *)
    if: CAS ("l" +ₗ #1) "weak" ("weak" - #1) Relaxed Relaxed AcqRel
    then if: "weak" = #1 then FenceAcq ;; #true else #false
    else "drop" ["l"].

Definition drop_arc : val :=
  rec: "drop" ["l"] :=
    let: "strong" := !ʳˡˣ"l" in
    if: CAS "l" "strong" ("strong" - #1) Relaxed Relaxed AcqRel
    then if: "strong" = #1 then FenceAcq ;; #true else #false
    else "drop" ["l"].

Definition try_unwrap : val :=
  λ: ["l"],
    (* release CAS *)
    if: CAS "l" #1 #0 Relaxed Relaxed AcqRel
    then FenceAcq ;; #true
    else #false.

(* A bug was discovered where the read of strong was relaxed.
  It can be fixed by using an acquire read.
  See https://github.com/rust-lang/rust/issues/51780 *)
Definition is_unique : val :=
  λ: ["l"],
    (* Try to acquire the lock for the last ref by CASing weak count from 1 to -1. *)
    (* acquire CAS *)
    if: CAS ("l" +ₗ #1) #1 #(-1) Relaxed AcqRel Relaxed then
      let: "strong" := !ᵃᶜ"l" in
      let: "unique" := "strong" = #1 in
      "l" +ₗ #1 <-ʳᵉˡ #1;;
      "unique"
    else
      #false.

(* to be used in make_mut *)
(*// Note that we hold both a strong reference and a weak reference.
  // Thus, releasing our strong reference only will not, by itself, cause
  // the memory to be deallocated.
  //
  // Use Acquire to ensure that we see any writes to `weak` that happen
  // before release writes (i.e., decrements) to `strong`. Since we hold a
  // weak count, there's no chance the ArcInner itself could be
  // deallocated. *)
(* - Returns #2 to signal that there is another strong pointer, and trigger a deep copy.
   - Returns #1 to signal that we have collected the last strong pointer and
   the main content, but there are more than 1 weak pointers left, so its the job
   of the last weak pointer to drop the remain resources.
   - Returns #0 to signal that we have collected both the last strong and weak pointer,
   so it's time to clean up everything. To call drop we reset "strong" back to 1.
   The write "l" <- #1 seems to be good enough (TODO: really?), but C/Rust
   uses a release write, may be because the strict distinction between atomics
   and non-atomics. (TODO: is a relaxed write enough?) *)
Definition try_unwrap_full : val :=
  λ: ["l"],
    (* acquire CAS *)
    if: CAS "l" #1 #0 Relaxed AcqRel Relaxed then
      if: !ʳˡˣ("l" +ₗ #1) = #1 then "l" <- #1;; #0
      else #1
    else #2.

(* Lattice of sets with subseteq *)
Program Canonical Structure gset_Lat (A: Type) `{Countable A} := 
  Make_Lat (gset A) (≡) subseteq union intersection
           _ _ _ _ _ _ _ _ _ _ _ _ _.
Next Obligation. move => ???. by apply union_subseteq_l. Qed.
Next Obligation. move => ???. by apply union_subseteq_r. Qed.
Next Obligation. move => ???. by apply union_least. Qed.
Next Obligation. move => ???. by apply intersection_subseteq_l. Qed.
Next Obligation. move => ???. by apply intersection_subseteq_r. Qed.
Next Obligation. move => ??????. by apply intersection_greatest. Qed.

Instance gset_Lat_bot `{Countable A} : LatBottom (∅ : gset_Lat A).
Proof. done. Qed.

(** The CMRAs we need. *)

(* This cmra tracks what the arc must have done by itself when it is the unique clone.

  Self here means that the cmra is updated when the caller moves its own counter,
  e.g. the strong arc modifying the strong counter, or the weak arc modifying
  the weak counter.
  For the strong counter, it tracks the actions: moving 1 to 0
  (the last release/drop), and 1 to 2 (the unique clone).
  For the weak counter, it tracks the self actions: moving 1 to -1 (locking),
  moving 1 to 0 (the last drop), and 1 to 2 (the unique clone).

  The authority should only be updated when having full fraction,
  i.e. the caller being unique. A persistent certificate is issued when the
  authority is updated. A fraction of the authority must have seen all certificates. *)
Definition move_selfUR :=
  prodUR (authUR (optionUR (prodR fracR (agreeR (latC (gset_Lat time))))))
        (authUR (latUR (gset_Lat time))).

(* This cmra tracks what the arc has asked the other to do, e.g., the weak arc
  asks the strong counter to increment when upgrading, or the strong arc asks
  the weak counter to increment when downgrading.

  The authority part is owned by the caller, and issue a certificate for
  the callee to store in its update. There can be multiple authorities,
  each is owned by one caller. A fraction of the authority can issue certificates,
  while only the full fraction authority is guaranteed to have seen all certificates. *)
Definition move_otherUR :=
  prodUR (authUR (optionUR (prodR fracR (latR (gset_Lat time)))))
        (authUR (latUR (gset_Lat time))).

(* This cmra tracks states of the weak counter:
  - (None, None) : no strong or weak arc, v = 0.
  - (None, Some Cinl (q,n)) : no strong arc, n weak arcs that use q permission,
    v = n.
  - (None, Some Cinr q) : no strong arc, no weak arc, the weak counter is locked
    with a payload of q from a strong arc, v = -1. This state is IMPOSSIBLE.
  - (Some 1, None) : some strong arcs, no weak arcs, v = 1.
  - (Some 1, Some Cinl (q,n)) : some strong arcs, n weak arcs that use q, v = S n.
  - (Some 1, Some Cinr q) : some strong arcs, no weak arc, the weak counter is
    locked with a payload of q from a strong arc, v = -1.
*)

Definition weak_stUR :=
  prodUR (optionUR fracR)
         (optionUR (csumR (prodR fracR positiveR) (prodR (exclR unitC) (agreeR fracC)))).

(* This cmra tracks states of the strong counter:
  - None: no strong arc, v = 0.
  - Some (q,n): n strong arcs that took out q, v = n. *)
Definition strong_stUR :=
  optionUR (prodR fracR positiveR).

(* The final cmra has 6 components
  (strong arc states, weak arc states),
  (strong arc self, strong arc downgrade),
  (weak arc self, weak arc upgrade) *)
Definition arcUR :=
  prodUR (prodUR (authUR strong_stUR) (authUR weak_stUR))
        (prodUR (prodUR move_selfUR move_otherUR) (prodUR move_selfUR move_otherUR)).

Class arcG Σ := {
  ArcStG :> inG Σ arcUR;
  ArcPrt_gpsG :> gpsG Σ unitProtocol;
}.
Definition arcΣ : gFunctors := #[GFunctor arcUR; gpsΣ unitProtocol].
Instance subG_arcΣ {Σ} : subG arcΣ Σ → arcG Σ.
Proof. solve_inG. Qed.

Definition Z_of_arcweak_st (st : weak_stUR) : Z :=
  match st with
  | (None, None) => 0
  | (Some _, None) => 1
  | (None, Some (Cinl (_, n))) => Zpos n
  | (Some _, Some (Cinl (_, n))) => Zpos n +1
  | (_, Some _) => -1
  end.

Definition Z_of_arcstrong_st (st : strong_stUR) : Z :=
  match st with
  | None => 0
  | Some (_, n) =>  Zpos n
  end.


Lemma strong_stUR_value st: 0 ≤ Z_of_arcstrong_st st.
Proof. destruct st as [[]|]; simpl; lia. Qed.

Lemma weak_stUR_value st: -1 ≤ Z_of_arcweak_st st.
Proof. destruct st as [[|] [[[]| |]|]]; simpl; lia. Qed.

Notation agown γ st := (⎡ own γ (st : arcUR) ⎤ : vProp _)%I.
Notation awk_n st   := ((ε, ◯ (st : weak_stUR)), ε).

Section ArcGhost.
  Context `{inG Σ arcUR}.
  Local Notation vProp := (vProp Σ).
  Implicit Types (Mt Ut Dt: gset time).

  Definition StrongAuth γ (st : strong_stUR) :=
    agown γ ((● st, ε), ε).
  Definition StrongTok γ q :=
    agown γ ((◯ Some (q, xH), ε), ε).
  Definition StrongMoveAuth γ Mt :=
    agown γ (ε, (((● Some (1%Qp, to_agree $ to_latT Mt), ● to_latT Mt) : move_selfUR, ε), ε)).
  Definition StrMoves γ (q: frac) Mt :=
    agown γ (ε, (((◯ Some (q, to_agree $ to_latT Mt), ε) : move_selfUR, ε), ε)).
  Definition StrongDownAuth γ Dt :=
    agown γ (ε, ((ε, (● Some (1%Qp, to_latT Dt), ● to_latT Dt) : move_otherUR), ε)).
  Definition StrDowns γ (q: frac) Dt :=
    agown γ (ε, ((ε, (◯ Some (q, to_latT Dt), ε) : move_otherUR), ε)).
  Definition StrMoveCertS γ Mt : vProp :=
    agown γ (ε, (((ε, ◯ to_latT Mt) : move_selfUR, ε), ε)).
  Definition StrDownCertS γ Mt : vProp :=
    agown γ (ε, ((ε, (ε, ◯ to_latT Mt) : move_otherUR), ε)).
  Definition StrMoveCert γ t := StrMoveCertS γ {[t : time]}.
  Definition StrDownCert γ t := StrDownCertS γ {[t : time]}.

  Definition WeakAuth γ (st : weak_stUR) :=
    agown γ ((ε, ● st), ε).
  Definition WeakTok γ q :=
    agown γ ((ε, ◯ (ε, Some (Cinl (q, xH)))), ε).
  Definition WeakMoveAuth γ Mt :=
    agown γ (ε, (ε, ((● Some (1%Qp, to_agree $ to_latT Mt), ● to_latT Mt) : move_selfUR, ε))).
  Definition WkMoves γ (q: frac) Mt : vProp :=
    agown γ (ε, (ε, ((◯ Some (q, to_agree $ to_latT Mt), ε) : move_selfUR, ε))).
  Definition WeakUpAuth γ Ut :=
    agown γ (ε, (ε, (ε, (● Some (1%Qp, to_latT Ut), ● to_latT Ut) : move_otherUR))).
  Definition WkUps γ (q: frac) Ut :=
    agown γ (ε, (ε, (ε, (◯ Some (q, to_latT Ut), ε) : move_otherUR))).
  Definition WkMoveCertS γ Mt : vProp :=
    agown γ (ε, (ε, ((ε,◯ to_latT Mt) : move_selfUR, ε))).
  Definition WkUpCertS γ Mt :=
    agown γ (ε, (ε, (ε, (ε, ◯ to_latT Mt) : move_otherUR))).
  Definition WkMoveCert γ t := WkMoveCertS γ {[t : time]}.
  Definition WkUpCert γ t := WkUpCertS γ {[t : time]}.
  Definition WkLock γ q :=
    agown γ (ε, ◯ (ε, Some $ Cinr (Excl(), to_agree q)),ε) .

  Global Instance StrMoveCertS_persistent γ Mt : Persistent (StrMoveCertS γ Mt).
  Proof. apply embed_persistent, own_core_persistent, pair_core_id; by apply _. Qed.
  Global Instance StrDownCertS_persistent γ Mt : Persistent (StrDownCertS γ Mt).
  Proof. apply embed_persistent, own_core_persistent, pair_core_id; by apply _. Qed.
  Global Instance WkMoveCertS_persistent γ Mt : Persistent (WkMoveCertS γ Mt).
  Proof. apply embed_persistent, own_core_persistent, pair_core_id; by apply _. Qed.
  Global Instance WkUpCertS_persistent γ Mt : Persistent (WkUpCertS γ Mt).
  Proof. apply embed_persistent, own_core_persistent, pair_core_id; by apply _. Qed.
  Global Instance StrMoves_fractional γ Mt : Fractional (λ q, StrMoves γ q Mt).
  Proof.
    rewrite /Fractional => p q. rewrite -embed_sep -own_op.
    apply embed_proper, own.own_proper.
    apply pair_proper; [done|]. do 3 (apply pair_proper; [|done]). simpl.
    by rewrite -auth_frag_op -Some_op pair_op frac_op' agree_idemp.
  Qed.
  Global Instance StrMoves_asfractional γ q Mt :
    AsFractional (StrMoves γ q Mt) (λ q, StrMoves γ q Mt) q.
  Proof. split. done. apply _. Qed.
  Global Instance StrDowns_fractional γ Dt : Fractional (λ q, StrDowns γ q Dt).
  Proof.
    rewrite /Fractional => p q. rewrite -embed_sep -own_op.
    apply embed_proper, own.own_proper.
    apply pair_proper; [done|]. apply pair_proper; [|done].
    rewrite /=. setoid_rewrite pair_op. apply pair_proper; [done|].
    rewrite pair_op. apply pair_proper; [|done].
    by rewrite -auth_frag_op -Some_op pair_op frac_op' lat_op_join' lat_join_idem_L.
  Qed.
  Global Instance StrDowns_asfractional γ q Dt :
    AsFractional (StrDowns γ q Dt) (λ q, StrDowns γ q Dt) q.
  Proof. split. done. apply _. Qed.
  Global Instance WkMoves_fractional γ Mt : Fractional (λ q, WkMoves γ q Mt).
  Proof.
    rewrite /Fractional => p q. rewrite -embed_sep -own_op.
    apply embed_proper, own.own_proper.
    do 2 (apply pair_proper; [done|]). apply pair_proper; [|done].
    by rewrite /= pair_op -auth_frag_op -Some_op pair_op frac_op' agree_idemp.
  Qed.
  Global Instance WkMoves_asfractional γ q Mt :
    AsFractional (WkMoves γ q Mt) (λ q, WkMoves γ q Mt) q.
  Proof. split. done. apply _. Qed.
  Global Instance WkUps_fractional γ Ut : Fractional (λ q, WkUps γ q Ut).
  Proof.
    rewrite /Fractional => p q. rewrite -embed_sep -own_op.
    apply embed_proper, own.own_proper.
    do 2 (apply pair_proper; [done|]).
    rewrite /=. setoid_rewrite pair_op. apply pair_proper; [done|].
    rewrite pair_op. apply pair_proper; [|done].
    by rewrite -auth_frag_op -Some_op pair_op frac_op' lat_op_join' lat_join_idem_L.
  Qed.
  Global Instance WkUps_asfractional γ q Ut :
    AsFractional (WkUps γ q Ut) (λ q, WkUps γ q Ut) q.
  Proof. split. done. apply _. Qed.

  (* move_self *)
  Local Notation moveSAuth Mt
    := ((● Some (1%Qp, to_agree $ to_latT Mt), ● to_latT Mt) : move_selfUR).
  Local Notation moveSMain q Mt
    := ((◯ Some (q, to_agree $ to_latT Mt), ε) : move_selfUR).
  Local Notation certS Mt
    := ((ε, ◯ to_latT Mt) : move_selfUR).

  Lemma arc_ghost_move_self_main_valid Mt1 Mt2 q:
    ✓ (moveSAuth Mt1 ⋅ moveSMain q Mt2) → Mt2 = Mt1.
  Proof.
    rewrite pair_op right_id_L.
    move => [/= /auth_valid_discrete_2 [/Some_included
            [[_ /= /to_agree_inj /to_latT_inj /leibniz_equiv_iff //]|
              /prod_included[_ /to_agree_included /to_latT_inj /leibniz_equiv_iff //]]_]_].
  Qed.

  Lemma arc_ghost_move_self_cert_valid Mt1 Mt2:
    ✓ (moveSAuth Mt1 ⋅ certS Mt2) → Mt2 ⊆ Mt1.
  Proof. rewrite pair_op => [[_ /auth_valid_discrete_2 [/latT_included // _]]]. Qed.

  Lemma StrongMoveAuth_agree γ Mt q Mt':
    StrongMoveAuth γ Mt ∗ StrMoves γ q Mt' -∗ ⌜Mt = Mt'⌝.
  Proof.
    rewrite -embed_sep -own_op.
    iIntros "own". iDestruct (own_valid with "own") as %VALID. iPureIntro.
    move : VALID => [/=_ [/= ]]. rewrite pair_op.
    move => [/= /arc_ghost_move_self_main_valid //].
  Qed.

  Lemma StrMoves_agree γ Mt Mt' q q':
    StrMoves γ q Mt ∗ StrMoves γ q' Mt' -∗ ⌜Mt = Mt'⌝.
  Proof.
    rewrite -embed_sep -own_op.
    iIntros "own". iDestruct (own_valid with "own") as %VAL. iPureIntro.
    move : VAL => [/=_ [/= [[VAL  _]_]_]]. move :VAL.
    rewrite /= -auth_frag_op -Some_op pair_op auth_valid_discrete /= Some_valid.
    move => [_ /agree_op_inv' /to_latT_inj /leibniz_equiv_iff // ].
  Qed.

  Lemma StrongMoveAuth_Cert_include γ Mt Mt':
    StrongMoveAuth γ Mt ∗ StrMoveCertS γ Mt' -∗ ⌜Mt' ⊆ Mt⌝.
  Proof.
    rewrite -embed_sep -own_op.
    iIntros "own". iDestruct (own_valid with "own") as %VALID. iPureIntro.
    move :VALID => [/= _ [/= ]]. rewrite pair_op.
    move => [/= /arc_ghost_move_self_cert_valid //].
  Qed.

  Lemma WeakMoveAuth_agree γ Mt q Mt':
    WeakMoveAuth γ Mt ∗ WkMoves γ q Mt' -∗ ⌜Mt = Mt'⌝.
  Proof.
    rewrite -embed_sep -own_op.
    iIntros "own". iDestruct (own_valid with "own") as %VALID. iPureIntro.
    move : VALID => [/=_ [/= _ ]]. rewrite pair_op.
    move => [/= /arc_ghost_move_self_main_valid //].
  Qed.

  Lemma WkMoves_agree γ Mt Mt' q q':
    WkMoves γ q Mt ∗ WkMoves γ q' Mt' -∗ ⌜Mt = Mt'⌝.
  Proof.
    rewrite -embed_sep -own_op.
    iIntros "own". iDestruct (own_valid with "own") as %VAL. iPureIntro.
    move : VAL => [/=_ [/=_ [ [VAL _]_]]]. move :VAL.
    rewrite /= -auth_frag_op -Some_op pair_op auth_valid_discrete /= Some_valid.
    move => [_ /agree_op_inv' /to_latT_inj /leibniz_equiv_iff // ].
  Qed.

  Lemma WeakMoveAuth_Cert_include γ Mt Mt':
    WeakMoveAuth γ Mt ∗ WkMoveCertS γ Mt' -∗ ⌜Mt' ⊆ Mt⌝.
  Proof.
    rewrite -embed_sep -own_op.
    iIntros "own". iDestruct (own_valid with "own") as %VALID. iPureIntro.
    move :VALID => [/= _ [/= _ ]]. rewrite pair_op.
    move => [/= /arc_ghost_move_self_cert_valid //].
  Qed.

  Lemma StrMoves_update γ Mt Mt':
    StrongMoveAuth γ Mt ∗ StrMoves γ 1%Qp Mt ==∗
      StrongMoveAuth γ (Mt ∪ Mt') ∗ StrMoves γ 1%Qp (Mt ∪ Mt') ∗ StrMoveCertS γ Mt'.
  Proof.
    rewrite -3!embed_sep -3!own_op. iIntros "own".
    iMod (own_update with "own") as "$"; [|done].
    apply prod_update; [done|].
    apply prod_update; [|rewrite /= left_id right_id //].
    setoid_rewrite pair_op. rewrite /=.
    apply prod_update; [|rewrite /= left_id right_id //].
    rewrite /= 2!pair_op /= 2!right_id left_id.
    apply prod_update; simpl.
    - by apply auth_update, option_local_update, exclusive_local_update.
    - apply auth_update_alloc.
      rewrite -(right_id_L ε op (to_latT Mt')) -lat_op_join' cmra_comm.
      by apply op_local_update_discrete.
  Qed.

  Lemma WkMoves_update γ Mt Mt':
    WeakMoveAuth γ Mt ∗ WkMoves γ 1%Qp Mt ==∗
      WeakMoveAuth γ (Mt ∪ Mt') ∗ WkMoves γ 1%Qp (Mt ∪ Mt') ∗ WkMoveCertS γ Mt'.
  Proof.
    rewrite -3!embed_sep -3!own_op. iIntros "own".
    iMod (own_update with "own") as "$"; [|done].
    apply prod_update; [done|]. simpl.
    apply prod_update; [rewrite /= !right_id //|].
    setoid_rewrite pair_op. rewrite /=.
    apply prod_update; [|rewrite /= !right_id //].
    rewrite /= 2!pair_op /= 2!right_id left_id.
    apply prod_update; simpl.
    - by apply auth_update, option_local_update, exclusive_local_update.
    - apply auth_update_alloc.
      rewrite -(right_id_L ε op (to_latT Mt')) -lat_op_join' cmra_comm.
      by apply op_local_update_discrete.
  Qed.

  (* move_other *)
  Local Notation moveOAuth Mt   := ((● Some (1%Qp, to_latT Mt), ● to_latT Mt) : move_otherUR).
  Local Notation moveOMain q Mt := ((◯ Some (q, to_latT Mt), ε) : move_otherUR).
  Local Notation certO Mt       := ((ε, ◯ to_latT Mt) : move_otherUR).

  Lemma arc_ghost_move_other_main_valid Mt1 Mt2:
    ✓ (moveOAuth Mt1 ⋅ moveOMain 1%Qp Mt2) → Mt2 = Mt1.
  Proof.
    rewrite pair_op.
    move => [/= /auth_valid_discrete_2 [/Some_included
              [[/= _ /to_latT_inj /leibniz_equiv_iff //]|
              /prod_included [/= /frac_included /= // _]]]].
  Qed.

  Lemma arc_ghost_move_other_cert_valid Mt1 Mt2:
    ✓ (moveOAuth Mt1 ⋅ certO Mt2) → Mt2 ⊆ Mt1.
  Proof.
    rewrite pair_op right_id_L.
    move => [/= _ /auth_valid_discrete_2 [/latT_included // ]].
  Qed.

  Lemma StrongDownAuth_agree γ Dt Dt':
    StrongDownAuth γ Dt ∗ StrDowns γ 1%Qp Dt' -∗ ⌜Dt = Dt'⌝.
  Proof.
    rewrite -embed_sep -own_op.
    iIntros "own". iDestruct (own_valid with "own") as %VALID. iPureIntro.
    move : VALID => [/=_ [/= [/= _ /arc_ghost_move_other_main_valid //]]].
  Qed.

  Lemma StrongDownAuth_Cert_include γ Dt Dt':
    StrongDownAuth γ Dt ∗ StrDownCertS γ Dt' -∗ ⌜Dt' ⊆ Dt⌝.
  Proof.
    rewrite -embed_sep -own_op.
    iIntros "own". iDestruct (own_valid with "own") as %VALID. iPureIntro.
    move :VALID => [/= _ [/= [/= _ /arc_ghost_move_other_cert_valid //]]].
  Qed.

  Lemma StrDowns_forget γ q q' Dt Dt':
    StrDowns γ (q + q')%Qp (Dt ∪ Dt') ≡
    (StrDowns γ q (Dt ∪ Dt') ∗ StrDowns γ q' Dt')%I.
  Proof.
    rewrite -embed_sep -own_op. apply embed_proper, own.own_proper.
    do 2 (apply pair_proper; [done|]; apply pair_proper; [|done]).
    simpl. rewrite -auth_frag_op -Some_op pair_op -frac_op' lat_op_join'.
    rewrite (lat_le_join_l_L (Dt ∪ Dt') Dt'); [done|solve_lat].
  Qed.

  Lemma WeakUpAuth_agree γ Ut Ut':
    WeakUpAuth γ Ut ∗ WkUps γ 1%Qp Ut' -∗ ⌜Ut = Ut'⌝.
  Proof.
    rewrite -embed_sep -own_op.
    iIntros "own". iDestruct (own_valid with "own") as %VALID. iPureIntro.
    move : VALID => [/=_ [/= _ [/= _ /arc_ghost_move_other_main_valid //]]].
  Qed.

  Lemma WeakUpAuth_Cert_include γ Ut Ut':
    WeakUpAuth γ Ut ∗ WkUpCertS γ Ut' -∗ ⌜Ut' ⊆ Ut⌝.
  Proof.
    rewrite -embed_sep -own_op.
    iIntros "own". iDestruct (own_valid with "own") as %VALID. iPureIntro.
    move :VALID => [/= _ [/= _ [/= _ /arc_ghost_move_other_cert_valid //]]].
  Qed.

  Lemma WkUps_forget γ q q' Ut Ut':
    WkUps γ (q + q')%Qp (Ut ∪ Ut') ≡
    (WkUps γ q (Ut ∪ Ut') ∗ WkUps γ q' Ut')%I.
  Proof.
    rewrite -embed_sep -own_op. apply embed_proper, own.own_proper.
    do 3 (apply pair_proper; [done|]). apply pair_proper; [|done]. simpl.
    rewrite -auth_frag_op -Some_op pair_op -frac_op' lat_op_join'.
    rewrite (lat_le_join_l_L (Ut ∪ Ut') Ut'); [done|solve_lat].
  Qed.

  Lemma StrDowns_join γ Dt Dt' q q' :
    StrDowns γ (q + q')%Qp (Dt ∪ Dt') ≡
    (StrDowns γ q Dt ∗ StrDowns γ q' Dt')%I.
  Proof.
    rewrite -embed_sep -own_op. apply embed_proper, own.own_proper.
    do 2 (apply pair_proper; [done|]; apply pair_proper; [|done]).
    simpl. by rewrite -auth_frag_op -Some_op pair_op -frac_op' lat_op_join'.
  Qed.

  Lemma StrDowns_update γ Dt1 Dt2 Dt' q :
    StrongDownAuth γ Dt1 ∗ StrDowns γ q Dt2 ==∗
      StrongDownAuth γ (Dt1 ⊔ Dt') ∗ StrDowns γ q (Dt2 ⊔ Dt') ∗ StrDownCertS γ Dt'.
  Proof.
    rewrite -3!embed_sep -3!own_op. iIntros "own".
    iMod (own_update with "own") as "$"; [|done].
    apply prod_update; [done|]. simpl.
    apply prod_update; [|rewrite /= !right_id //].
    setoid_rewrite pair_op. rewrite /=.
    apply prod_update; [rewrite /= !right_id //|].
    rewrite /= 2!pair_op /= 2!right_id_L left_id_L. rewrite -2!lat_op_join'.
    apply prod_update; simpl.
    - apply auth_update, option_local_update, prod_local_update_2.
      rewrite (cmra_comm_L (to_latT Dt1)) (cmra_comm_L (to_latT Dt2)).
      by apply op_local_update_discrete.
    - apply auth_update_alloc.
      rewrite cmra_comm_L -{2}(right_id_L ε op (to_latT Dt')).
      by apply op_local_update_discrete.
  Qed.

  Lemma WkUps_join γ Ut Ut' q q' :
    WkUps γ (q + q')%Qp (Ut ∪ Ut') ≡
    (WkUps γ q Ut ∗ WkUps γ q' Ut')%I.
  Proof.
    rewrite -embed_sep -own_op. apply embed_proper, own.own_proper.
    do 3 (apply pair_proper; [done|]). apply pair_proper; [|done]. simpl.
    by rewrite -auth_frag_op -Some_op pair_op -frac_op' lat_op_join'.
  Qed.

  Lemma WkUps_update γ Ut1 Ut2 Ut' q :
    WeakUpAuth γ Ut1 ∗ WkUps γ q Ut2 ==∗
      WeakUpAuth γ (Ut1 ⊔ Ut') ∗ WkUps γ q (Ut2 ⊔ Ut') ∗ WkUpCertS γ Ut'.
  Proof.
    rewrite -3!embed_sep -3!own_op. iIntros "own".
    iMod (own_update with "own") as "$"; [|done].
    apply prod_update; [done|]. simpl.
    apply prod_update; [rewrite /= !right_id //|].
    setoid_rewrite pair_op. rewrite /=.
    apply prod_update; [rewrite /= !right_id //|].
    rewrite /= 2!pair_op /= 2!right_id_L left_id_L. rewrite -2!lat_op_join'.
    apply prod_update; simpl.
    - apply auth_update, option_local_update, prod_local_update_2.
      rewrite (cmra_comm_L (to_latT Ut1)) (cmra_comm_L (to_latT Ut2)).
      by apply op_local_update_discrete.
    - apply auth_update_alloc.
      rewrite cmra_comm_L -{2}(right_id_L ε op (to_latT Ut')).
      by apply op_local_update_discrete.
  Qed.

  Lemma StrongTok_Auth_agree γ st q :
    StrongAuth γ st ∗ StrongTok γ q -∗
    ⌜∃ q' strong, st = Some (q', strong) ∧
        if decide (strong = xH) then q = q' else ∃ q'', q' = (q + q'')%Qp⌝.
  Proof.
    rewrite -embed_sep -own_op. iIntros "oA".
    iDestruct (own_valid with "oA")
      as %[[[[|INCL]%option_included _]%auth_valid_discrete_2 _] _]; [done|].
    iPureIntro. destruct INCL as [q1 [[q' n] [Eq1 [Eq2 Eq3]]]].
    inversion Eq1. subst q1. exists q', n. split; [done|].
    destruct Eq3 as [[Eq3 Eq4]|[[q'' Le1] Le2%pos_included]%prod_included].
    - inversion Eq3. inversion Eq4. simpl in *. by subst.
    - simpl in *. rewrite decide_False. exists q''. by rewrite Le1 frac_op'.
      move => ?. by subst n.
  Qed.

  Lemma WeakTok_Auth_agree γ st q :
    WeakAuth γ st ∗ WeakTok γ q -∗
    ⌜∃ q' weak isStr, st = (isStr, Some $ Cinl (q', weak)) ∧
        if decide (weak = xH) then q = q' else ∃ q'', q' = (q + q'')%Qp⌝.
  Proof.
    rewrite -embed_sep -own_op. iIntros "oA".
    iDestruct (own_valid with "oA")
      as %[[_ [[_ INCL]%prod_included VALID]%auth_valid_discrete_2] _].
    iPureIntro. destruct st as [st' st]. simpl in *.
    apply option_included in INCL as [|[q1 [qn [Eq1 [Eq2 Eq3]]]]]; [done|].
    subst st. inversion Eq1. subst q1. destruct Eq3 as [Eq3|INCL].
    - exists q, xH, st'. inversion Eq3 as [? ? Eq4| |]. subst.
       apply leibniz_equiv_iff in Eq4. by subst.
    - destruct VALID as [? ?]. simpl in *.
      apply csum_included in INCL as [?|[([??]&[q' weak]&Eq2&?&INCL)|(?&?&?&?)]];
        [by subst qn|..|done].
      subst qn. exists q', weak, st'. split; [done|]. inversion Eq2. subst.
      apply prod_included in INCL as [[q'' Eq] INCLs%pos_included]. simpl in *.
      rewrite decide_False.
      exists q''. by rewrite Eq frac_op'. move => ?. by subst weak.
  Qed.

  Lemma StrongAuth_first_tok γ :
    StrongAuth γ None ==∗
    StrongAuth γ (Some ((1/2)%Qp, 1%positive)) ∗ StrongTok γ (1/2)%Qp.
  Proof.
    iIntros "own". rewrite -embed_sep -own_op.
    iMod (@own_update _ arcUR with "own") as "$"; [|done].
    apply prod_update; simpl; [|by rewrite right_id].
    apply prod_update; simpl; [|done]. apply auth_update_alloc.
    rewrite /= -(right_id None op (Some _)). by apply op_local_update_discrete.
  Qed.

  Lemma StrongAuth_new_tok γ (q q': frac) n (Hqq' : (q + q')%Qp = 1%Qp):
    StrongAuth γ (Some (q,n)) ==∗
    StrongAuth γ (Some ((q + (q'/2)%Qp)%Qp, (n + 1)%positive)) ∗
    StrongTok γ (q'/2)%Qp.
  Proof.
    iIntros "own". rewrite -embed_sep -own_op.
    iMod (@own_update _ arcUR with "own") as "$"; [|done].
    apply prod_update; simpl; [|by rewrite right_id].
    apply prod_update; simpl; [|done]. apply auth_update_alloc.
    rewrite Pos.add_comm Qp_plus_comm -pos_op_plus /= -frac_op' -pair_op Some_op.
    rewrite -{2}(right_id None op (Some ((q' /2)%Qp, _))).
    apply op_local_update_discrete => _ /=. split; simpl; [|done].
    apply frac_valid'. rewrite -Hqq' comm -{2}(Qp_div_2 q').
    apply Qcplus_le_mono_l. rewrite -{1}(Qcanon.Qcplus_0_l (q'/2)%Qp).
    apply Qcplus_le_mono_r, Qp_ge_0.
  Qed.

  Lemma WeakAuth_first_tok γ iS :
    WeakAuth γ (iS, None) ==∗
    WeakAuth γ (iS, Some $ Cinl ((1/2)%Qp, 1%positive)) ∗ WeakTok γ (1/2)%Qp.
  Proof.
    iIntros "own". rewrite -embed_sep -own_op.
    iMod (@own_update _ arcUR with "own") as "$"; [|done].
    apply prod_update; simpl; [|by rewrite right_id].
    apply prod_update; simpl; [done|]. apply auth_update_alloc.
    apply prod_local_update; simpl; [done|].
    rewrite /= -(right_id None op (Some _)). by apply op_local_update_discrete.
  Qed.

  Lemma WeakAuth_new_tok γ iS (q q': frac) n (Hqq' : (q + q')%Qp = 1%Qp):
    WeakAuth γ (iS, Some (Cinl (q, n))) ==∗
    WeakAuth γ (iS, Some (Cinl ((q + (q'/2)%Qp)%Qp, (n + 1)%positive))) ∗
    WeakTok γ (q'/2)%Qp.
  Proof.
    iIntros "own". rewrite -embed_sep -own_op.
    iMod (@own_update _ arcUR with "own") as "$"; [|done].
    apply prod_update; simpl; [|by rewrite right_id].
    apply prod_update; simpl; [done|]. apply auth_update_alloc.
    apply prod_local_update; simpl; [done|].
    rewrite Pos.add_comm Qp_plus_comm -pos_op_plus /=
            -frac_op' -pair_op -Cinl_op Some_op.
    rewrite -{2}(right_id None op (Some $ Cinl ((q' /2)%Qp, _))).
    apply op_local_update_discrete => _ /=. split; simpl; [|done].
    apply frac_valid'. rewrite -Hqq' comm -{2}(Qp_div_2 q').
    apply Qcplus_le_mono_l. rewrite -{1}(Qcanon.Qcplus_0_l (q'/2)%Qp).
    apply Qcplus_le_mono_r, Qp_ge_0.
  Qed.

  Lemma StrongAuth_drop_last γ q:
    StrongAuth γ (Some (q,1%positive)) ∗ StrongTok γ q ==∗
    StrongAuth γ None.
  Proof.
    rewrite -embed_sep -own_op. iIntros "own".
    iMod (@own_update _ arcUR with "own") as "$"; [|done].
    apply prod_update; simpl; [|by rewrite right_id].
    apply prod_update; simpl; [|done].
    apply auth_update_dealloc. rewrite /= -(right_id None op (Some _)).
    apply cancel_local_update_unit, _.
  Qed.

  Lemma StrongAuth_drop γ q q' n:
    StrongAuth γ (Some ((q + q')%Qp,(1 + n)%positive)) ∗ StrongTok γ q' ==∗
    StrongAuth γ (Some (q,n)).
  Proof.
    rewrite -embed_sep -own_op. iIntros "own".
    iMod (@own_update _ arcUR with "own") as "$"; [|done].
    apply prod_update; [|simpl; by rewrite right_id]. apply prod_update; [|done].
    apply auth_update_dealloc.
    rewrite -frac_op' -pos_op_plus /= (cmra_comm_L q) -pair_op Some_op.
    by apply (cancel_local_update_unit (Some _)), _.
  Qed.

  Lemma WeakAuth_drop_last γ iS q:
    WeakAuth γ (iS, Some $ Cinl (q,1%positive)) ∗ WeakTok γ q ==∗
    WeakAuth γ (iS, None).
  Proof.
    rewrite -embed_sep -own_op. iIntros "own".
    iMod (@own_update _ arcUR with "own") as "$"; [|done].
    apply prod_update; [|by rewrite /= right_id]. apply prod_update; [done|].
    apply auth_update_dealloc. apply prod_local_update; [done|].
    rewrite /= -(right_id None op (Some _)). apply cancel_local_update_unit, _.
  Qed.

  Lemma WeakAuth_drop γ iS (q q': frac) n:
    WeakAuth γ (iS, Some (Cinl ((q + q')%Qp,(1 + n)%positive))) ∗
    WeakTok γ q' ==∗
    WeakAuth γ (iS, Some (Cinl (q,n))).
  Proof.
    rewrite -embed_sep -own_op. iIntros "own".
    iMod (@own_update _ arcUR with "own") as "$"; [|done].
    apply prod_update; [|simpl; by rewrite right_id]. apply prod_update; [done|].
    apply auth_update_dealloc. apply prod_local_update; [done|].
    rewrite -frac_op' -pos_op_plus /= (cmra_comm_L q) -pair_op -Cinl_op Some_op.
    by apply (cancel_local_update_unit (Some _)), _.
  Qed.

  Lemma WeakAuth_strong γ iS st q :
    WeakAuth γ (iS, st) ∗ agown γ (awk_n ((Some q, ε))) -∗ ∃ q', ⌜iS = Some q'⌝.
  Proof.
    rewrite -embed_sep -own_op. iIntros "own".
    iDestruct (own_valid with "own") as %[[_ [VAL _]%auth_valid_discrete_2] _].
    iPureIntro. move : VAL => /prod_included /= [/option_included [//|[?[? [?[??]]]]] _].
    subst iS. by eexists.
  Qed.

  Lemma WeakAuth_valid γ iS st :
    WeakAuth γ (iS, st) -∗ ⌜st ≠ Some CsumBot⌝.
  Proof.
    iIntros "own".
    iDestruct (@own_valid _ arcUR with "own") as %[[_ [_ [_ VAL]]%auth_valid_discrete] _].
    simpl in VAL. iPureIntro. by destruct st as [[| |]|].
  Qed.

  Lemma WeakAuth_drop_strong γ st:
    WeakAuth γ (Some 1%Qp, st) ∗ agown γ (awk_n ((Some 1%Qp, ε))) ==∗
    WeakAuth γ (None, st).
  Proof.
    rewrite -embed_sep -own_op. iIntros "own".
    iMod (@own_update _ arcUR with "own") as "$"; [|done].
    apply prod_update; [|by rewrite /= right_id]. apply prod_update; [done|].
    apply auth_update_dealloc. apply prod_local_update; [|done].
    rewrite /= -{1}(right_id None op (Some _)).
    by apply (cancel_local_update_unit (Some _)), _.
  Qed.

  Lemma StrWkTok_exclusive γ q :
    agown γ (awk_n ((Some 1%Qp, ε))) ∗ agown γ (awk_n ((Some q, ε))) -∗ False.
  Proof.
    rewrite -embed_sep -own_op. iIntros "own".
    iDestruct (@own_valid _ arcUR with "own") as %[[_ VAL] _]. simpl in VAL.
    iPureIntro. move : VAL. rewrite -auth_frag_op pair_op -Some_op frac_op'.
    move => /auth_valid_discrete /= [/= ? _].
    have Lt: (1%Qp < (1%Qp + q)%Qp)%Qc. apply Qp_lt_sum. by eexists.
    apply (irreflexive_eq (R:= Qclt) 1%Qp 1%Qp); [done|].
    eapply Qclt_le_trans; [apply Lt|done].
  Qed.

  Lemma StrMoves_full_exclusive γ q Mt' :
    (∃ Mt, StrMoves γ 1%Qp Mt) -∗ StrMoves γ q Mt' -∗ False.
  Proof.
    iDestruct 1 as (Mt) "SM". iIntros "SM'".
    iDestruct (StrMoves_agree with "[$SM $SM']") as %?. subst Mt'.
    iDestruct (StrMoves_fractional with "[$SM $SM']") as "SM".
    iDestruct (@own_valid _ arcUR with "SM") as %[_ [[[[VAL _] _] _] _]].
    iPureIntro. simpl in VAL.
    have Lt: (1%Qp < (1%Qp + q)%Qp)%Qc. apply Qp_lt_sum. by eexists.
    apply (irreflexive_eq (R:= Qclt) 1%Qp 1%Qp); [done|].
    eapply Qclt_le_trans; [apply Lt|done].
  Qed.

  Lemma WkMoves_full_exclusive γ q Mt' :
    (∃ Mt, WkMoves γ 1%Qp Mt) -∗ WkMoves γ q Mt' -∗ False.
  Proof.
    iDestruct 1 as (Mt) "WM". iIntros "WM'".
    iDestruct (WkMoves_agree with "[$WM $WM']") as %?. subst Mt'.
    iDestruct (WkMoves_fractional with "[$WM $WM']") as "WM".
    iDestruct (@own_valid _ arcUR with "WM") as %[_ [_ [[[VAL _] _]_]]].
    iPureIntro. simpl in VAL.
    have Lt: (1%Qp < (1%Qp + q)%Qp)%Qc. apply Qp_lt_sum. by eexists.
    apply (irreflexive_eq (R:= Qclt) 1%Qp 1%Qp); [done|].
    eapply Qclt_le_trans; [apply Lt|done].
  Qed.

  Lemma WeakAuth_new_lock γ iS q:
    WeakAuth γ (iS, None) ==∗
    WeakAuth γ (iS, Some $ Cinr (Excl (), to_agree q)) ∗ WkLock γ q.
  Proof.
    rewrite -embed_sep -own_op. iIntros "own".
    iMod (@own_update _ arcUR with "own") as "$"; [|done].
    apply prod_update; [|by rewrite /= right_id]. apply prod_update; [done|]. simpl.
    apply auth_update_alloc. apply prod_local_update; simpl; [done|].
    rewrite -(right_id None op (Some _)).
    by apply op_local_update_discrete.
  Qed.

  Lemma WeakAuth_lock_agree γ iS st q:
    WeakAuth γ (iS, st) ∗ WkLock γ q -∗
    ⌜st ≡ Some (Cinr (Excl tt, to_agree q))⌝.
  Proof.
    rewrite -embed_sep -own_op. iIntros "own".
    iDestruct (@own_valid _ arcUR with "own")
      as %[[_ [[_ [?|INCL]%option_included]%prod_included [_ VAL]]%auth_valid_discrete_2] _];
      [done|]. iPureIntro.
    destruct INCL as (x & y & Eq1 & Eq2 & INCL). simpl in *. inversion Eq1.
    subst x st. destruct INCL as [Eq|INCL].
    - inversion Eq as [|? b Eq2 |]. subst. by rewrite -Eq2.
    - apply csum_included in INCL as [?|[(?&?&?&?)|(?&[u v]&Eq&?&[IN1 IN2]%prod_included)]];
        [by subst y|done|..].
      subst. inversion Eq. clear Eq. subst.
      move : VAL => [VAL1 /to_agree_uninj [? VAL2]]. destruct u as [[]|]; [|done].
      simpl in *. move : IN2. rewrite -VAL2. move => /to_agree_included <- //.
  Qed.

  Lemma WeakAuth_unlock γ iS st q :
    WeakAuth γ (iS, st) ∗ WkLock γ q ==∗ WeakAuth γ (iS, None).
  Proof.
    iIntros "own". iDestruct (WeakAuth_lock_agree with "own") as %Eq.
    rewrite -embed_sep -own_op.
    iMod (@own_update _ arcUR with "own") as "$"; [|done].
    apply prod_update; [|by rewrite /= right_id]. apply prod_update; [done|]. simpl.
    rewrite Eq. apply auth_update_dealloc. apply prod_local_update; [done|].
    rewrite /= -{1}(right_id None op (Some _)).
    apply (cancel_local_update_unit (Some _)), _.
  Qed.
End ArcGhost.

Section ArcInv.
  (* P1 is the thing that is shared by strong reference owners (in practice,
     this is the lifetime token), and P2 is the thing that is owned by the
     protocol when only weak references are left (in practice, P2 is the
     ownership of the underlying memory incl. deallocation). *)
  Context `{noprolG Σ, arcG Σ} (P1 : Qp → vProp Σ) (P2 : vProp Σ) (N : namespace).
  Local Notation vProp := (vProp Σ).

  Definition SeenActs γ l (Mt: gset time) : vProp :=
    (∃ t v, GPS_SWRawReader l t () v γ ∗ ⌜∀ t', t' ∈ Mt → t' ⊑ t⌝)%I.

  Definition WkResources lw ls t v γw γs γsw q Mt Ut :=
    (* writer permission and remaining reader permission *)
    (GPS_SWSharedReader lw t () v q γw ∗
    (* I have seen all my moves  --- γ *)
    WkMoves γsw q Mt ∗ SeenActs γw lw Mt ∗
    (* I have seen all upgrades by strong that I'm involved in --- γs *)
    WkUps γsw q Ut ∗ SeenActs γs ls Ut)%I.

  Definition weak_interp ls γs γsw : interpC Σ unitProtocol :=
    (λ pb lw γ t _ v, ∃ st, ⌜v = #(Z_of_arcweak_st st)⌝ ∗
       if pb
       (* Full interp *)
       then (* the weak state st, the move authority Mt, the upgrade authority Ut *)
            WeakAuth γsw st ∗
            match st return _ with
            | (None, None) => (* nothing *) True
            | (Some qs, None) => ⌜qs = 1%Qp⌝ ∗ (* some strongs, no weak *)
                (* weak resources are returned *)
                GPS_SWSharedWriter lw t () v γ ∗
                (∃ Mt Ut, WkResources lw ls t v γ γs γsw 1%Qp Mt Ut)
            | (None, Some (Cinl (q, n))) => (* no strong, n weaks *)
                (* remaining weak resources *)
                GPS_SWSharedWriter lw t () v γ ∗
                (∃ q' Mt Ut, ⌜(q + q')%Qp = 1%Qp⌝ ∗
                              WkResources lw ls t v γ γs γsw q' Mt Ut) ∗
                P2 ∗
                (* strong resources *)
                (∃ ts, GPS_SWRawWriter ls ts () #0 γs) ∗
                (∃ Mts, StrMoves γsw 1%Qp Mts ∗ SeenActs γs ls Mts) ∗
                (∃ Dts, StrDowns γsw 1%Qp Dts ∗ SeenActs γ lw Dts)
            | (Some qs, Some (Cinl (q, n))) => ⌜qs = 1%Qp⌝ ∗
                (* some strongs, n weaks *)
                GPS_SWSharedWriter lw t () v γ ∗
                (∃ q' Mt Ut, ⌜(q + q')%Qp = 1%Qp⌝ ∗
                              WkResources lw ls t v γ γs γsw q' Mt Ut)
            | (Some qs, Some (Cinr (_, agq))) => ⌜qs = 1%Qp⌝ ∗
                (* some strong arcs, no weak arcs, locked,
                   agown γsw (awk_n ((Some q, ε))) is the payload *)
                ∃ q, ⌜agq ≡ to_agree q⌝ ∗ agown γsw (awk_n ((Some q, ε)))
            | _ => False (* anything else is impossible *)
            end
       (* Read interp *)
       else (∃ t' : time, ⌜(t < t')%Qc⌝ ∗
            match st with
            | (Some _, None) | (None, Some (Cinl (_, 1%positive))) =>
                (* move from 1 *)
                WkMoveCert γsw t' ∨ StrDownCert γsw t'
            | _ => True
            end)
    )%I.

  Definition weak_noCAS γsw : loc → gname → Qp → unitProtocol → val → vProp :=
    (λ _ _ t _ v, ⌜v = #(-1)⌝ ∗ ∃ t' : time, ⌜(t < t')%Qc⌝ ∗ StrDownCert γsw t')%I.

  Definition StrResources lw ls t v γs γw γsw q Mt Dt :=
    (* writer permission and remaining reader permission *)
    (GPS_SWSharedReader ls t () v q γs ∗
    (* I have seen all my moves  --- γ *)
    StrMoves γsw q Mt ∗ SeenActs γs ls Mt ∗
    (* I have seen all downgrads by weak that I'm involved in --- γs *)
    StrDowns γsw q Dt ∗ SeenActs γw lw Dt ∗
    (* weak resources I need to keep to use weak *)
    agown γsw (awk_n ((Some q, ε))))%I.

  Definition strong_interp lw γw γsw: interpC Σ unitProtocol :=
    (λ pb ls γ t _ v, ∃ st, ⌜v = #(Z_of_arcstrong_st st)⌝ ∗
      if pb
       (* Full interp *)
       then (* the strong state st, the move authority Mt, the downgrade authority Dt *)
            StrongAuth γsw st ∗
            match st return _ with
            | None => (* nothing *) True
            | Some (q, n) => (* n strongs *)
                GPS_SWSharedWriter ls t () v γ ∗ ∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗
                P1 q' ∗
                (∃ Mt Dt, StrResources lw ls t v γ γw γsw q' Mt Dt)
            end
       (* Read interp *)
       else (∃ t' : time, ⌜(t < t')%Qc⌝ ∗
            match st with
            | None => StrMoveCert γsw t'
            | Some (_, 1%positive) =>
                (* move from 1 *)
                StrMoveCert γsw t' ∨ WkUpCert γsw t'
            | _ => True
            end)
    )%I.

  Definition strong_noCAS : loc → gname → Qp → unitProtocol → val → vProp :=
    (λ _ _ _ _ v, ⌜v = #0⌝)%I.

  Definition strong_arc q l γs γw γsw : vProp :=
    (∃ t v Mt Dt, StrongTok γsw q ∗ StrResources (l >> 1) l t v γs γw γsw q Mt Dt)%I.

  Definition weak_arc q l γs γw γsw : vProp :=
    (∃ t v Mt Ut, WeakTok γsw q ∗ WkResources (l >> 1) l t v γw γs γsw q Mt Ut)%I.

  Definition fake_arc l γs γw γsw :=
    ((∃ ts, GPS_SWRawWriter l ts () #0 γs) ∗
    (∃ Mts, StrMoves γsw 1%Qp Mts ∗ SeenActs γs l Mts) ∗
    (∃ Dts, StrDowns γsw 1%Qp Dts ∗ SeenActs γw (l >> 1) Dts) ∗
    agown γsw (awk_n ((Some 1%Qp, ε))))%I.

  Global Instance strong_arc_timeless: Timeless (strong_arc q l γs γw γsw) := _.
  Global Instance weak_arc_timeless: Timeless (weak_arc q l γs γw γsw) := _.
  Global Instance fake_arc_timeless: Timeless (fake_arc l γs γw γsw) := _.

  Definition strong_arc_acc l γs γw γsw P E : vProp :=
    (□ (P ={E,↑histN}=∗
      ∃ q, strong_arc q l γs γw γsw ∗ (strong_arc q l γs γw γsw ={↑histN,E}=∗ P)))%I.

  Definition weak_arc_acc l γs γw γsw P E : vProp :=
    (□ (P ={E,↑histN}=∗
      ∃ q, weak_arc q l γs γw γsw ∗ (weak_arc q l γs γw γsw ={↑histN,E}=∗ P)))%I.

  Definition arc_inv_main γs γw γsw (l : loc) : iProp Σ :=
    (((∃ Mt, StrongMoveAuth γsw Mt) ∗ (∃ Mt, WeakMoveAuth γsw Mt) ∗
      (∃ Dt, StrongDownAuth γsw Dt) ∗ (∃ Ut, WeakUpAuth γsw Ut)) ∅ ∗
     (∃ V, GPS_INV (strong_interp (l >> 1) γw γsw) l strong_noCAS γs V) ∗
     (∃ V, GPS_INV (weak_interp l γs γsw) (l >> 1) (weak_noCAS γsw) γw V))%I.

  Definition arc_inv γs γw γsw (l : loc) : iProp Σ :=
    (((∃ Mt, StrMoves γsw 1%Qp Mt) ∗ (∃ Mt, WkMoves γsw 1%Qp Mt)) ∅ ∨
      arc_inv_main γs γw γsw l)%I.

  Definition is_arc γs γw γsw l : vProp :=
    ⎡ inv N (arc_inv γs γw γsw l) ⎤%I.

  Global Instance is_arc_persistent : Persistent (is_arc γs γw γsw l) := _.

End ArcInv.

Typeclasses Opaque StrongTok WeakTok StrMoves StrDowns WkMoves WkUps.

Lemma Qp_plus_div (x y : Qp) n:
  (x/n + y/n)%Qp = ((x+y) / n)%Qp.
Proof. apply Qp_eq; simpl. by rewrite -Qcmult_plus_distr_l. Qed.

Section arc.
  (* P1 is the thing that is shared by strong reference owners (in practice,
     this is the lifetime token), and P2 is the thing that is owned by the
     protocol when only weak references are left (in practice, P2 is the
     ownership of the underlying memory incl. deallocation). *)
  Context `{noprolG Σ, arcG Σ}
          (P1 : Qp → vProp Σ)
          {HP1: (∀ q1 q2, P1 (q1 + q2)%Qp -∗ P1 q1 ∗ <obj> P1 q2)}
          {HP2: (∀ q1 q2, P1 q1 ∗ P1 q2 -∗ P1 (q1 + q2)%Qp)}
          (P2 : vProp Σ) (N : namespace).
  Local Notation vProp := (vProp Σ).

  Global Instance arc_inv_ne n :
    Proper (pointwise_relation _ (dist n) ==> dist n ==>
                                 eq ==> eq ==> eq ==> eq ==> dist n) arc_inv.
  Proof.
    move => ??????????????????. subst. apply bi.or_ne; [done|].
    apply bi.sep_ne; [done|].
    apply bi.sep_ne; apply bi.exist_ne => ?; apply GPS_INV_ne.
    - move => b ?????. apply bi.exist_ne => st.
      apply bi.sep_ne; [done|]. destruct b; [|done]. apply bi.sep_ne; [done|].
      destruct st as [[]|]; [|done]. solve_proper.
    - move => b ?????. apply bi.exist_ne => st.
      apply bi.sep_ne; [done|]. destruct b; [|done]. apply bi.sep_ne; [done|].
      destruct st as [[|] [[[]| |]|]]; simpl; try done. solve_proper.
  Qed.

  (* TODO: port to local assertion iff
  Global Instance arc_inv_proper :
    Proper (pointwise_relation _ (≡) ==> (≡) ==> eq ==> eq ==> (≡))
           arc_inv.
  Proof. solve_proper. Qed. *)

  Global Instance is_arc_contractive n :
    Proper (pointwise_relation _ (dist_later n) ==> dist_later n ==>
                                  eq ==> eq ==> eq ==> eq ==> eq ==> dist n)
           is_arc.
  Proof.
    move => ?????????????????????. subst. constructor => ?.
    rewrite /is_arc 2!monPred_at_embed. apply inv_contractive.
    destruct n; [done|by apply arc_inv_ne].
  Qed.

  (* TODO: port to local assertion iff
  Global Instance is_arc_proper :
    Proper (pointwise_relation _ (≡) ==> (≡) ==> eq ==> eq ==> eq ==> (≡)) is_arc.
  Proof. solve_proper. Qed. *)

  Lemma SeenActs_join γ l Mt Mt' :
    ((SeenActs γ l Mt ∗ SeenActs γ l Mt') ∗-∗ SeenActs γ l (Mt ∪ Mt'))%I.
  Proof.
    iSplit.
    - iIntros "[S1 S2]". iDestruct "S1" as (t1 v1) "[R1 MAX1]".
      iDestruct "S2" as (t2 v2) "[R2 MAX2]".
      iDestruct "MAX1" as %MAX1. iDestruct "MAX2" as %MAX2.
      case (decide (t1 ≤ t2)%Qc) => [Le|/Qcnot_le_lt /Qclt_le_weak Le].
      + iExists t2, v2. iFrame "R2". iPureIntro.
        move => ? /elem_of_union [/MAX1 -> //|/MAX2//].
      + iExists t1, v1. iFrame "R1". iPureIntro.
        move => ? /elem_of_union [/MAX1//|/MAX2 ->//].
    - iDestruct 1 as (t v) "[#R MAX]". iDestruct "MAX" as %MAX.
      iSplitL""; iExists t, v; iFrame "R"; iPureIntro; move => ? In;
        apply MAX, elem_of_union; [by left|by right].
  Qed.

  Lemma create_strong E l :
    l ↦ #1 -∗ (l >> 1) ↦ #1 -∗ P1 1%Qp ={E}=∗
      ∃ γs γw γsw q, is_arc P1 P2 N γs γw γsw l ∗ P1 q ∗
                     strong_arc q l γs γw γsw .
  Proof using HP1.
    iIntros "Hl1 Hl2 HP1".
    iDestruct (HP1 (1/2) (1/2) with "[HP1]") as "[HP1 HP1']";
      [by rewrite Qp_div_2|rewrite monPred_objectively_elim].
    set stS : strong_stUR := Some ((1/2)%Qp, xH).
    set stW : weak_stUR   := (Some 1%Qp, None).
    iAssert (|==> ∃ γ, StrongAuth γ stS ∗ StrongTok γ (1/2)%Qp ∗
                       WeakAuth γ stW ∗
                       StrongMoveAuth γ ∅ ∗ StrMoves γ 1%Qp ∅ ∗
                       StrongDownAuth γ ∅ ∗ StrDowns γ 1%Qp ∅ ∗
                       WeakMoveAuth γ ∅ ∗ WkMoves γ 1%Qp ∅ ∗
                       WeakUpAuth γ ∅ ∗ WkUps γ 1%Qp ∅ ∗
                       ⎡ own γ ((ε, ◯ ((Some 1%Qp, ε)), ε) : arcUR) ⎤)%I as ">Own".
    { do 11 setoid_rewrite <- embed_sep. do 11 setoid_rewrite <- own_op.
      iMod own_alloc as (γ) "?"; last by iExists γ.
      rewrite 6!(@pair_op (prodUR (authUR strong_stUR) (authUR weak_stUR))
                        (prodUR (prodUR move_selfUR move_otherUR)
                                (prodUR move_selfUR move_otherUR))).
      rewrite /=. split; [done|]. rewrite 2!pair_op 2!right_id_L.
      rewrite /= 3!left_id right_id. do 2 setoid_rewrite pair_op.
      rewrite /= 4!left_id_L right_id_L. rewrite 6!left_id.
      split; split; split; simpl; try done.
      by rewrite 2!right_id_L. by rewrite right_id_L left_id_L.
      by rewrite 2!right_id_L 3!left_id_L. by rewrite right_id_L. }
    iDestruct "Own" as (γsw)
      "(SA & St & WA & SMA & [SM1 SM2] & SDA & [SD1 SD2] & WMA & WM & WUA & WU & [S1 S2])".
    set Qs : time → time → gname → gname → vProp :=
      (λ ts tw γs γw,
        GPS_SWSharedReader l ts (() : unitProtocol) #1 (1/2)%Qp γs ∗
        GPS_SWRawReader l ts (() : unitProtocol) #1 γs ∗
        GPS_SWRawReader  (l >> 1) tw (() : unitProtocol) #1 γw)%I.
    iMod (GPS_SWRaw_Init_vs_strong_2 _ _
              (λ γw, strong_interp P1 (l >> 1) γw γsw)
              (λ γs, weak_interp P2 l γs γsw) true _ _ () () Qs
              with "Hl1 Hl2 [-HP1' S2 SM2 SD2 SMA WMA SDA WUA St]") as (γs γw ts tw) "INV".
    { iIntros (ts tw γs γw) "Ws Ww". simpl.
      iDestruct (GPS_SWRawWriter_shared with "Ws") as "[Ws [Rs1 Rs2]]".
      iDestruct (GPS_SWRawWriter_shared with "Ww") as "[Ww [Rw1 Rw2]]".
      iDestruct (GPS_SWSharedReader_RawReader with "Rs1") as "#R1".
      iDestruct (GPS_SWSharedReader_RawReader with "Rw2") as "#R2".
      iModIntro. iSplitL "SA SM1 SD1 Ws Rs1 HP1 S1"; last iSplitR "Rs2".
      - iNext. iExists stS. iSplitL ""; [done|]. iFrame "SA Ws".
        iExists (1/2)%Qp. rewrite Qp_div_2. iSplitL ""; [done|]. iFrame "HP1".
        iExists ∅,∅. iFrame "Rs1 SM1 SD1 S1".
        iSplitL ""; iExists _, _; [by iFrame "R1"|by iFrame "R2"].
      - iNext. iExists stW.  iSplitL ""; [done|]. iFrame "WA". iSplitL ""; [done|].
        iFrame "Ww". iExists ∅,∅. iFrame "Rw2 WM WU Rw1".
        iSplitL ""; iExists _, _; [by iFrame "R2"|by iFrame "R1"].
      - by iFrame "Rs2 R1 R2". }
    iExists γs, γw, γsw, (1/2)%Qp. iFrame "HP1'".
    iDestruct ("INV" $! strong_noCAS (weak_noCAS γsw)) as "(Invs & Invw & Rs & #R1 & #R2)".
    iMod (inv_alloc N E (arc_inv P1 P2 γs γw γsw l) with "[SMA WMA SDA WUA Invs Invw]") as "$".
    { iNext. iRight. iSplitR "Invs Invw"; last iSplitL "Invs".
      - iSplitL "SMA"; [by iExists _|]. iSplitL "WMA"; [by iExists _|].
        iSplitL "SDA"; by iExists _.
      - iDestruct (monPred_in_intro with "Invs") as (?) "[? ?]". by iExists _.
      - iDestruct (monPred_in_intro with "Invw") as (?) "[? ?]". by iExists _. }
    iModIntro. iExists _,_,∅,∅. iFrame "St Rs SM2 SD2 S2".
    iSplitL""; iExists _,_; [by iFrame "R1"|by iFrame "R2"].
  Qed.

  Lemma create_weak E l :
    l ↦ #0 -∗ (l >> 1) ↦ #1 -∗ P2 ={E}=∗ ∃ γs γw γsw q,
        is_arc P1 P2 N γs γw γsw l ∗ weak_arc q l γs γw γsw.
  Proof.
    iIntros "Hl1 Hl2 HP2".
    set stS : strong_stUR := None.
    set stW : weak_stUR   := (None, Some (Cinl ((1/2)%Qp, xH))).
    iAssert (|==> ∃ γ, StrongAuth γ stS ∗ WeakAuth γ stW ∗ WeakTok γ (1/2)%Qp ∗
                       StrongMoveAuth γ ∅ ∗ StrMoves γ 1%Qp ∅ ∗
                       StrongDownAuth γ ∅ ∗ StrDowns γ 1%Qp ∅ ∗
                       WeakMoveAuth γ ∅ ∗ WkMoves γ 1%Qp ∅ ∗
                       WeakUpAuth γ ∅ ∗ WkUps γ 1%Qp ∅)%I as ">Own".
    { do 10 setoid_rewrite <- embed_sep. do 10 setoid_rewrite <- own_op.
      iMod own_alloc as (γ) "?"; last by iExists γ.
      rewrite 5!(@pair_op (prodUR (authUR strong_stUR) (authUR weak_stUR))
                          (prodUR (prodUR move_selfUR move_otherUR)
                                  (prodUR move_selfUR move_otherUR))).
      rewrite /=. split; [done|]. rewrite 2!pair_op 2!right_id_L /= 3!left_id.
      do 2 setoid_rewrite pair_op. rewrite /= 4!left_id_L right_id_L 4!left_id.
      split; split; split; simpl; try done.
      by rewrite 3!right_id_L. by rewrite right_id_L left_id_L.
      by rewrite 3!right_id_L 4!left_id_L. by rewrite right_id_L left_id_L. }
    iDestruct "Own" as (γsw)
      "(SA & WA & Wt & SMA & SM & SDA & SD & WMA & [WM1 WM2] & WUA & [WU1 WU2])".
    set Qs : time → time → gname → gname → vProp :=
      (λ ts tw γs γw,
        GPS_SWSharedReader (l >> 1) tw (() : unitProtocol) #1 (1 / 2)%Qp γw ∗
        GPS_SWRawReader l ts (() : unitProtocol) #0 γs ∗
        GPS_SWRawReader  (l >> 1) tw (() : unitProtocol) #1 γw)%I.
    iMod (GPS_SWRaw_Init_vs_strong_2 _ _
              (λ γw, strong_interp P1 (l >> 1) γw γsw)
              (λ γs, weak_interp P2 l γs γsw) true _ _ () () Qs
              with "Hl1 Hl2 [- SMA WMA SDA WUA WM2 WU2 Wt]") as (γs γw ts tw) "INV".
    { iIntros (ts tw γs γw) "Ws Ww". simpl.
      iDestruct (GPS_SWRawWriter_shared with "Ww") as "[Ww [Rw1 Rw2]]".
      iDestruct (GPS_SWRawWriter_RawReader with "Ws") as "#R1".
      iDestruct (GPS_SWSharedReader_RawReader with "Rw2") as "#R2".
      iModIntro. iSplitL "SA"; last iSplitR "Rw2".
      - iNext. iExists stS. iSplitL ""; [done|]. by iFrame "SA".
      - iNext. iExists stW. iSplitL ""; [done|].
        iFrame "WA HP2 Ww". iSplitL "Rw1 WM1 WU1".
        + iExists (1/2)%Qp,∅,∅. rewrite Qp_div_2. iSplitL ""; [done|].
          iFrame "Rw1 WM1 WU1".
          iSplitL ""; iExists _, _; [by iFrame "R2"|by iFrame "R1"].
        + iSplitL "Ws"; [by iExists _|].
          iSplitL "SM". { iExists _. iFrame "SM". iExists _,_. by iFrame "R1". }
          iExists _. iFrame "SD". iExists _,_. by iFrame "R2".
      - by iFrame "Rw2 R1 R2". }
    iExists γs, γw, γsw, (1/2)%Qp.
    iDestruct ("INV" $! strong_noCAS (weak_noCAS γsw)) as "(Invs & Invw & Rw & #R1 & #R2)".
    iMod (inv_alloc N E (arc_inv P1 P2 γs γw γsw l) with "[SMA WMA SDA WUA Invs Invw]") as "$".
    { iNext. iRight. iSplitR "Invs Invw"; last iSplitL "Invs".
      - iSplitL "SMA"; [by iExists _|]. iSplitL "WMA"; [by iExists _|].
        iSplitL "SDA"; by iExists _.
      - iDestruct (monPred_in_intro with "Invs") as (?) "[? ?]". by iExists _.
      - iDestruct (monPred_in_intro with "Invw") as (?) "[? ?]". by iExists _. }
    iModIntro. iExists _,_,∅,∅. iFrame "Wt Rw WM2 WU2".
    iSplitL""; iExists _,_; [by iFrame "R2"|by iFrame "R1"].
  Qed.

  Instance strong_interp_read_persistent :
    Persistent (strong_interp P1 (l >> 1) γw γsw false l γs t s v).
  Proof. intros. apply bi.exist_persistent. intros [[? []]|]; simpl; by apply _. Qed.
  Instance weak_interp_read_persistent :
    Persistent (weak_interp P2 l γs γsw false (l >> 1) γw t s v).
  Proof.
    intros. apply bi.exist_persistent.
    intros [[?|] [[[?[]]|?|]|]]; simpl; apply _.
  Qed.

  Lemma strong_arc_inv_open_1 γs γw γsw l E E':
     ↑N ⊆ E → is_arc P1 P2 N γs γw γsw l ={E, E ∖ ↑N}=∗
      (∀ q Mt, StrMoves γsw q Mt ={E'}=∗
        ⎡ ▷ arc_inv_main P1 P2 γs γw γsw l ⎤ ∗ StrMoves γsw q Mt) ∗
      ⎡ ▷ arc_inv P1 P2 γs γw γsw l ={E ∖ ↑N,E}=∗ True ⎤.
  Proof.
    iIntros (?) "INV".
    iMod (inv_open _ N with "INV")
      as "[[[SM1 _]|$] $]"; [done|..].
    - iIntros "!>" (??) "SM". rewrite {1}/StrMoves. iDestruct "SM1" as ">SM1".
      iDestruct (StrMoves_full_exclusive with "[SM1] SM") as %?; [|done].
      rewrite /WkMoves -embed_exist. by setoid_rewrite monPred_at_embed.
    - by iIntros "!>" (? ?) "$".
  Qed.

  Lemma strong_arc_inv_open γs γw γsw l q Mt E :
     ↑N ⊆ E → is_arc P1 P2 N γs γw γsw l -∗ StrMoves γsw q Mt
     ={E, E ∖ ↑N}=∗ ⎡ ▷ arc_inv_main P1 P2 γs γw γsw l ⎤ ∗
      StrMoves γsw q Mt ∗ ⎡ ▷ arc_inv P1 P2 γs γw γsw l ={E ∖ ↑N,E}=∗ True ⎤.
  Proof.
    iIntros (?) "INV SM".
    iMod (strong_arc_inv_open_1 with "INV") as "[Hinv $]"; [done|].
    by iMod ("Hinv" with "SM") as "[$ $]".
  Qed.

  Lemma weak_arc_inv_open_1 γs γw γsw l E E':
     ↑N ⊆ E → is_arc P1 P2 N γs γw γsw l ={E, E ∖ ↑N}=∗
      (∀ q Mt, WkMoves γsw q Mt ={E'}=∗
        ⎡ ▷ arc_inv_main P1 P2 γs γw γsw l ⎤ ∗ WkMoves γsw q Mt) ∗
      ⎡ ▷ arc_inv P1 P2 γs γw γsw l ={E ∖ ↑N,E}=∗ True ⎤.
  Proof.
    iIntros (?) "INV".
    iMod (inv_open _ N with "INV")
      as "[[[_ WM1]|$] $]"; [done|..].
    - iIntros "!>" (??) "WM". rewrite {1}/WkMoves. iDestruct "WM1" as ">WM1".
      iDestruct (WkMoves_full_exclusive with "[WM1] WM") as %?; [|done].
      rewrite /WkMoves -embed_exist. by setoid_rewrite monPred_at_embed.
    - by iIntros "!>" (? ?) "$".
  Qed.

  Lemma weak_arc_inv_open γs γw γsw l q Mt E :
      ↑N ⊆ E → is_arc P1 P2 N γs γw γsw l -∗ WkMoves γsw q Mt
     ={E, E ∖ ↑N}=∗ ⎡ ▷ arc_inv_main P1 P2 γs γw γsw l ⎤ ∗
      WkMoves γsw q Mt ∗ ⎡ ▷ arc_inv P1 P2 γs γw γsw l ={E ∖ ↑N,E}=∗ True ⎤.
  Proof.
    iIntros (?) "INV SM".
    iMod (weak_arc_inv_open_1 with "INV") as "[Hinv $]"; [done|].
    by iMod ("Hinv" with "SM") as "[$ $]".
  Qed.

  Lemma strong_count_spec γs γw γsw l (P : vProp) tid :
    is_arc P1 P2 N γs γw γsw l -∗ strong_arc_acc l γs γw γsw P (⊤ ∖ ↑N) -∗
    {{{ P }}} strong_count [ #l] in tid {{{ (c : Z), RET #c; P ∗ ⌜0 < c⌝ }}}.
  Proof using HP1.
    iIntros "#INV #Hacc !# * HP HΦ". iLöb as "IH". wp_rec.
    iMod (strong_arc_inv_open_1 with "INV") as "[Hinv Hclose1]"; [done|].
    iMod ("Hacc" with "HP") as (q) "[Hown Hclose2]".
    iDestruct "Hown" as (t1 v1 Mt' Dt) "(St & SR & SM & SSeen & RestS)".
    iMod ("Hinv" with "SM") as "[((SMA & MDU) & IS & IW) SM]".
    iDestruct "IS" as (Vb) "IS". iDestruct "SMA" as (Mt) ">SMA".
    iDestruct (StrongMoveAuth_agree with "[$SMA $SM]") as %?. subst Mt'.
    iDestruct "SSeen" as (t2 v2) "[#R MAX]". iDestruct "MAX" as %MAX.
    iDestruct (GPS_SWSharedReader_RawReader_update_max with "SR R") as "SR".
    set R : time → unitProtocol → val → vProp :=
      (λ t' _ v', ∃ z : Z, ⌜v' = #z ∧ 0 < z⌝ ∗
                  StrongTok γsw q ∗ StrongMoveAuth γsw Mt)%I.
    iApply (GPS_SWSharedReader_read (strong_interp P1 (l >> 1) γw γsw) _
              strong_noCAS R with "[$SR IS St SMA]"); [done|by right|..].
    { iSplitL "IS". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IS"). }
      iIntros "!>" (t' [] v' [_ Ext']). rewrite /StrongTok. iIntros "!>". iSplit.
      - iIntros "#SI !>". iFrame "SI". iDestruct "SI" as (st) "[Eq1 Eq2]".
        iDestruct "Eq1" as %?. subst v'. iDestruct "Eq2" as (t'' Ext'') "Eq2".
        iExists (Z_of_arcstrong_st st).
        destruct st as [[]|]; simpl; [rewrite /StrongTok; by iFrame "St SMA"|].
        iDestruct (StrongMoveAuth_Cert_include with "[$SMA $Eq2]")
          as %SUB%elem_of_subseteq_singleton%MAX.
        exfalso. apply (irreflexive_eq (R:=Qclt) t2 t2); [done|].
        eapply Qclt_le_trans; [|apply SUB]. eapply Qcle_lt_trans; [|apply Ext''].
        etrans; [|apply Ext']. by case decide.
      - iDestruct 1 as (st) "(Eq1 & SA & SI)". iDestruct "Eq1" as %?. subst v'.
        destruct st as [[q' n]|]; simpl.
        + iModIntro. iSplitR "St SMA"; [iExists (Some (q',n))|iExists (Z.pos n)].
          * iSplitL""; [done|]. by iFrame.
          * rewrite /StrongTok; by iFrame "St SMA".
        + iDestruct (StrongTok_Auth_agree with "[$SA St]") as %(?&?&EQ&?).
          rewrite /StrongTok. iFrame "St". done. }
    iIntros "!>" (t' [] v'). iDestruct 1 as "(_ & SR & IS & Rs)".
    iDestruct "Rs" as (z [Eqz Lt0]) "[St SMA]". subst v'.
    iMod ("Hclose2" with "[St SR SM RestS]") as "HP".
    { iExists _,_,Mt,Dt. iFrame "St SR SM RestS". iExists _,_. iFrame (MAX) "R". }
    iModIntro.
    iMod ("Hclose1" with "[SMA MDU IW IS]") as "_".
    { iRight. iFrame "IW". iSplitL "SMA MDU".
      - iNext. iSplitL "SMA"; [by iExists _|done].
      - iDestruct (monPred_in_elim_vProp with "IS") as (V') "IS".
        iExists V'. rewrite monPred_at_later. by iFrame "IS". }
    iModIntro. iApply ("HΦ"). by iFrame "HP".
  Qed.

  (* FIXME : in the case the weak count is locked, we can possibly
     return -1. This problem already exists in Rust. *)
  Lemma weak_count_spec γs γw γsw l (P : vProp) tid :
    is_arc P1 P2 N γs γw γsw l -∗ weak_arc_acc l γs γw γsw P (⊤ ∖ ↑N) -∗
    {{{ P }}}
      weak_count [ #l] in tid
    {{{ (c : Z), RET #c; P ∗ ⌜-1 ≤ c⌝ }}}.
  Proof using HP1.
    iIntros "#INV #Hacc !# * HP HΦ". iLöb as "IH". wp_rec. wp_op.
    iMod (weak_arc_inv_open_1 with "INV") as "[Hinv Hclose1]"; [done|].
    iMod ("Hacc" with "HP") as (q) "[Hown Hclose2]".
    iDestruct "Hown" as (t1 v1 Mt Ut) "(Wt & WR & WM & RestS)".
    iMod ("Hinv" with "WM") as "[(MA & IS & IW) WM]".
    iDestruct "IW" as (Vb) "IW".
    set R : time → unitProtocol → val → vProp :=
      (λ _ _ v', ∃ z : Z, ⌜v' = #z ∧ -1 ≤ z⌝)%I.
    iApply (GPS_SWSharedReader_read (weak_interp P2 l γs γsw) _
              (weak_noCAS γsw) R with "[$WR IW]"); [done|by right|..].
    { iSplitL "IW". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IW"). }
      iIntros "!>" (t' [] v' [_ Ext']) "!>". iSplit.
      - iIntros "#WI !>". iFrame "WI". iDestruct "WI" as (st) "[Eq1 Eq2]".
        iDestruct "Eq1" as %?. subst v'. iExists (Z_of_arcweak_st st).
        iPureIntro. split; [done|]. by apply weak_stUR_value.
      - iDestruct 1 as (st) "[Eq1 WI]". iDestruct "Eq1" as %?. subst v'.
        iModIntro. iSplitR "". { iExists _. by iFrame "WI". }
        iExists _. iPureIntro. split; [done|]. by apply weak_stUR_value. }
    iIntros "!>" (t' [] v'). iDestruct 1 as "(_ & WR & IW & Rs)".
    iDestruct "Rs" as (z) "Eq". iDestruct "Eq" as %[? Le]. subst v'.
    iMod ("Hclose2" with "[Wt WR WM RestS]") as "HP".
    { iExists _,_,Mt,Ut. by iFrame "Wt WR WM RestS". }
    iModIntro. iMod ("Hclose1" with "[MA IW IS]") as "_".
    { iRight. iFrame "MA IS".
      iDestruct (monPred_in_elim_vProp with "IW") as (V') "IW".
      iExists V'. rewrite monPred_at_later. by iFrame "IW". }
    iModIntro. iApply ("HΦ"). by iFrame "HP".
  Qed.

  Lemma arc_strong_interp_comparable l γs γw γsw t s v (n: Z):
    strong_interp P1 (l >> 1) γw γsw true l γs t s v
    ∨ strong_interp P1 (l >> 1) γw γsw false l γs t s v
      -∗ ⌜∃ vl : lit, v = #vl ∧ lit_comparable n vl⌝.
  Proof.
    iIntros "[F|F]"; iDestruct "F" as (st ?) "_"; subst v;
    iExists _; iPureIntro; (split; [done|]); by constructor.
  Qed.

  Lemma arc_strong_interp_comparable_2 l γs γw γsw t s v (n: Z):
    strong_interp P1 (l >> 1) γw γsw true l γs t s v
    ∨ strong_interp P1 (l >> 1) γw γsw false l γs t s v
    ∨ strong_noCAS l γs t s v
      -∗ ⌜∃ vl : lit, v = #vl ∧ lit_comparable n vl⌝.
  Proof.
    iIntros "[F|[F|%]]";
    last (subst; iPureIntro; eexists; split; [done|by constructor]);
    iDestruct "F" as (st ?) "_"; subst;
    iExists _; iPureIntro; (split; [done|]); by constructor.
  Qed.

  Lemma clone_arc_spec γs γw γsw l (P : vProp) tid :
    is_arc P1 P2 N γs γw γsw l -∗ strong_arc_acc l γs γw γsw P (⊤ ∖ ↑N) -∗
    {{{ P }}} clone_arc [ #l] in tid
    {{{ q', RET #☠; P ∗ strong_arc q' l γs γw γsw ∗ P1 q' }}}.
  Proof using HP1.
    iIntros "#INV #Hacc !# * HP HΦ". iLöb as "IH". wp_rec.
    (* read the value *)
    wp_bind (!ʳˡˣ_)%E.
    iMod (strong_arc_inv_open_1 with "INV") as "[Hinv Hclose1]"; [done|].
    iMod ("Hacc" with "HP") as (q) "[Hown Hclose2]".
    iDestruct "Hown" as (t1 v1 Mt Dt) "(St & SR & SM & RestS)".
    iMod ("Hinv" with "SM") as "[(MA & IS & IW) SM]".
    iDestruct "IS" as (Vb) "IS".
    set R : time → unitProtocol → val → vProp := (λ t' _ v', ∃ z : Z, ⌜v' = #z⌝)%I.
    iApply (GPS_SWSharedReader_read (strong_interp P1 (l >> 1) γw γsw) _
              strong_noCAS R with "[$SR IS]"); [done|by left|..].
    { iSplitL "IS". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IS"). }
      iIntros "!>" (t' [] v' [_ Ext']) "!>". iSplit.
      - iIntros "#SI !>". iFrame "SI". iDestruct "SI" as (st) "[Eq1 _]".
        iDestruct "Eq1" as %?. subst v'. by iExists _.
      - iDestruct 1 as (st) "[Eq1 SI]". iDestruct "Eq1" as %?. subst v'.
        iModIntro. iSplitR ""; [iExists _; by iFrame "SI"|by iExists _]. }
    iIntros "!>" (t' [] v'). iDestruct 1 as "(_ & SR & IS & Rs)". rewrite acq_exist.
    iDestruct "Rs" as (z) "Rs". iDestruct (acq_pure_elim with "Rs") as %?. subst v'.
    iMod ("Hclose2" with "[St SR SM RestS]") as "HP".
    { iExists _,_,Mt,Dt. by iFrame "St SR SM RestS". }
    iModIntro. iMod ("Hclose1" with "[MA IW IS]") as "_".
    { iRight. iFrame "MA IW".
      iDestruct (monPred_in_elim_vProp with "IS") as (V') "IS".
      iExists V'. rewrite monPred_at_later. by iFrame "IS". }
    iModIntro. wp_let. wp_op. iClear "Rs". clear R t1 v1 Mt Dt t' Vb q.
    (* now we can CAS *)
    wp_bind (CAS _ _ _ _ _ _).
    (* not really, just preparing *)
    iMod (strong_arc_inv_open_1 with "INV") as "[Hinv Hclose1]"; [done|].
    iMod ("Hacc" with "HP") as (q) "[Hown Hclose2]".
    iDestruct "Hown" as (t1 v1 Mt' Dt) "(St & SR & SM & SSeen & RestS)".
    iMod ("Hinv" with "SM") as "[((SMA & MDU) & IS & IW) SM]".
    iDestruct "IS" as (Vb) "IS". iDestruct "SMA" as (Mt) ">SMA".
    iDestruct (StrongMoveAuth_agree with "[$SMA $SM]") as %?. subst Mt'.
    iDestruct "SSeen" as (t2 v2) "[#R MAX]". iDestruct "MAX" as %MAX.
    iDestruct (GPS_SWSharedReader_RawReader_update_max with "SR R") as "SR".
    set Q: time → unitProtocol → vProp :=
      (λ t'' s'',
        let Mt' := if decide (Z.to_pos z = 1%positive) then (Mt ∪ {[t'']}) else Mt in
        StrongTok γsw q ∗ StrongMoveAuth γsw Mt' ∗ StrMoves γsw q Mt' ∗
        ∃ q'', StrongTok γsw q'' ∗ (<obj> P1 q'') ∗
          GPS_SWSharedReader l t'' ((): unitProtocol) #(z+1) q'' γs ∗
          StrMoves γsw q'' Mt' ∗ ⌜∀ t' : time, t' ∈ Mt' → t' ⊑ t''⌝ ∗
          StrDowns γsw q'' ∅ ∗ agown γsw (awk_n ((Some q'', ε))))%I.
    set Q1: time → unitProtocol → vProp := (λ _ _, True)%I.
    set Q2: time → unitProtocol → vProp :=
      (λ tr sr, strong_interp P1 (l >> 1) γw γsw true l γs tr sr #z).
    set R: time → unitProtocol → lit → vProp :=
      (λ _ _ _, StrongTok γsw q ∗ StrongMoveAuth γsw Mt ∗ StrMoves γsw q Mt)%I.
    iMod (rel_True_intro True%I tid with "[//]") as "#rTrue".
    (* here comes the CAS *)
    iApply (GPS_SWSharedWriter_CAS_int_strong (strong_interp P1 (l >> 1) γw γsw) _
            strong_noCAS false Relaxed Relaxed Relaxed z #(z+1) _ _ _ q _
            True%I Q Q1 Q2 R _ Vb _ (↑histN) with "[$SR IS St SMA SM $rTrue]");
      [done|done|by left|done|by left|by left|..].
    { iSplitL "IS". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IS"). }
      iSplitL "". { iIntros "!>!>" (??? _). by iApply arc_strong_interp_comparable. }
      rewrite /= -(bi.True_sep' (∀ _ (_ : unitProtocol), _)%I).
      iApply (rel_sep_objectively with "[$rTrue St SMA SM]").
      rewrite /StrongTok /StrMoves. iIntros "!>" (t' [] [_ Ext']). iSplit; last first.
      { iIntros (??) "!> !>". iSplit; iIntros "$ !>"; iFrame "SMA";
        rewrite /StrongTok /StrMoves; by iFrame. }
      iSplitL "". { by iIntros "!> $". } iIntros "_".
      iDestruct 1 as (st) "[>Eq [>SA SI]]".
      iDestruct (StrongTok_Auth_agree with "[$SA St]") as %(q'&n&EQ&Eq');
        [by rewrite /StrongTok|]. subst st. iDestruct "Eq" as %Eq.
      inversion Eq. subst z. clear Eq. iDestruct "SI" as "[$ SI]".
      iDestruct "SI" as (q'') "(>Eq'' & HP & SI)". iDestruct "Eq''" as %Eq''.
      iAssert (▷ (P1 (q''/2) ∗ <obj> P1 (q''/2)))%I with "[HP]" as "[HP1 HP2]".
      { iNext. iApply HP1. by rewrite Qp_div_2. }
      iDestruct "SI" as (Mt' Dt') "(R & SM' & RestS)". rewrite /StrMoves.
      iDestruct "SM'" as ">SM'".
      iDestruct (StrongMoveAuth_agree with "[$SMA SM']") as %?;
        [by rewrite /StrMoves|]. subst Mt'.
      iModIntro. iExists (). iSplitL""; [done|]. iIntros (t'' Lt'') "W' _".
      set Mt' : gset time := if decide (n = 1%positive) then (Mt ∪ {[t'']}) else Mt.
      iAssert (|==> StrongMoveAuth γsw Mt' ∗ StrMoves γsw q Mt' ∗
                    StrMoves γsw q'' Mt' ∗
                    <obj> if decide (n = 1%positive)
                          then StrMoveCert γsw t'' else True)%I
              with "[SMA SM SM']" as ">(SMA & SM & [SM1 SM2] & Cert)".
      { case decide => Eq; last first.
        { rewrite /Mt' decide_False; [|done]. rewrite /StrMoves.
          iFrame; by iIntros "!> !>". }
        rewrite /Mt' (decide_True _ _ Eq). rewrite (decide_True _ _ Eq) in Eq'.
        iDestruct (StrMoves_fractional _ _ q with "[SM SM']") as "SM";
          [rewrite /StrMoves; by iFrame|]. subst q'. rewrite Eq''.
        iMod (StrMoves_update _ _ {[t'']} with "[$SMA $SM]") as "($ & SM & Cert)".
        iIntros. rewrite bi.sep_assoc -StrMoves_fractional Eq''. iFrame "SM".
        iIntros "!> !>". by iFrame "Cert". }
      iModIntro. iSplitL "Cert".
      { iIntros "!> _ !> !>". iExists (Some (q', n)). iSplit; [done|].
        iExists t''. iSplit; [done|]. destruct n; simpl; [done..|].
        iDestruct (monPred_objectively_elim with "Cert") as "$". }
      iIntros "!> !>".
      iDestruct (GPS_SWSharedWriter_Reader_update with "W' R") as "[W' [R1 R2]]".
      iDestruct "RestS" as "(#SeenM & SD & #SeenD & [OS1 OS2])".
      iAssert (SeenActs γs l Mt')%I with "[W' R1]" as "#SeenM'".
      { rewrite /Mt'. case decide => NEq; [|by iFrame "SeenM"].
        iExists _, _. iDestruct (GPS_SWSharedReader_RawReader with "R1") as "$".
        iDestruct "SeenM" as (t4 v4) "[R4 MAX]". iDestruct "MAX" as %MAX'.
        iDestruct (GPS_SWSharedWriter_latest_time_1 with "W' R4") as %Le4.
        iPureIntro. move => t5 /elem_of_union [/MAX'|/elem_of_singleton -> //].
        by etrans. }
      have MAX': ∀ t' : time, t' ∈ Mt' → t' ⊑ t''.
      { have MAX2: ∀ t' : time, t' ∈ Mt → t' ⊑ t''.
        { move => ? /MAX Le1. etrans; [apply Le1|].
          eapply Qclt_le_weak, Qcle_lt_trans; [|apply Lt''].
          etrans; [|apply Ext']. by case decide. }
        rewrite /Mt'. case decide => ?; [|done].
        move => ? /elem_of_union [/MAX2 //|/elem_of_singleton -> //]. }
      iMod (StrongAuth_new_tok _ q' q'' _ Eq'' with "SA") as "[SA St']".
      iAssert (StrDowns γsw (q'' / 2) Dt' ∗ StrDowns γsw (q'' / 2) ∅)%I
        with "[SD]" as "[SD1 SD2]".
      { rewrite -(right_id_L ∅ union Dt') -{1}(Qp_div_2 q'').
        by iApply (StrDowns_forget with "SD"). }
      iModIntro. iSplitR "SA W' R1 SM1 OS1 SD1 HP1".
      - rewrite /Q Pos2Z.id. iFrame "SMA SM". iSplitL "St"; [by rewrite /StrongTok|].
        iExists _. iFrame "St' R2 SM2". by iFrame (MAX') "HP2 SD2 OS2 ".
      - iExists (Some ((q' + q'' / 2)%Qp, (n + 1)%positive)). iSplitL ""; [done|].
        iFrame "SA W'". iExists (q''/2)%Qp.
        iSplitL "". { iPureIntro. by rewrite -Qp_plus_assoc Qp_div_2. }
        iFrame "HP1". iExists Mt', Dt'. iFrame "R1 SM1 SeenM' SD1 SeenD OS1". }
    (* finally done with the CAS *)
    iIntros "!>" (b t' [] v') "(IS &%& [([%[%%]]&R'&Q) | ([%[_ %]] &R'&Rs&_)])".
    - subst b v'.
      (* tedious removal of acq_mod *)
      rewrite 3!acq_sep_elim 3!acq_embed_elim acq_exist.
      iDestruct "Q" as "(St & SMA & SM & Q)". iDestruct "Q" as (q'') "Q".
      rewrite 6!acq_sep_elim 4!acq_embed_elim acq_pure_elim.
      iDestruct "Q" as "(St'' & HP1 & R'' & SM'' & MAX'' & oW'' & SD'')".
      iDestruct (GPS_SWSharedReaders_join_subjectively _ _ _ _ _ _ _ _ q''
                  with "R' [R'']") as "[R' R'']". { by iApply acq_subjective. }
      (* done with acq_mod *)
      iDestruct (GPS_SWSharedReader_RawReader with "R'") as "#RR".
      set Mt' := if decide (Z.to_pos z = 1%positive) then Mt ∪ {[t']} else Mt.
      iAssert (SeenActs γs l Mt')%I with "[MAX'']" as "#SeenM'".
      { iExists _, _. iFrame "RR MAX''". }
      iDestruct "RestS" as "(SD & #SeenD & oW)".
      iMod ("Hclose2" with "[SD oW St SM R']") as "HP".
      { iExists _,_,Mt',Dt. rewrite /StrongTok. iFrame "St R'". rewrite /StrMoves.
        iFrame "SM SeenM' SD SeenD oW". }
      iModIntro. iMod ("Hclose1" with "[SMA MDU IW IS]") as "_".
      { iRight. iFrame "IW". iSplitL "SMA MDU".
        iSplitR "MDU"; iNext; [by iExists _|done].
        iDestruct (monPred_in_elim_vProp with "IS") as (V') "IS".
        iExists V'. rewrite monPred_at_later. by iFrame "IS". }
      iModIntro. wp_case. iApply ("HΦ" with "[- $HP]").
      rewrite acq_objectively_elim monPred_objectively_elim. iFrame "HP1".
      iExists _,_,_, ∅. rewrite /StrongTok. iFrame "St'' R''".
      rewrite /StrMoves /StrDowns. iFrame "SM'' SeenM' oW'' SD''".
      iDestruct "SeenD" as (??) "[WR ?]". iExists _, _. by iFrame "WR".
    - subst b. rewrite 2!acq_sep_elim 3!acq_embed_elim.
      iDestruct "Rs" as "(St & SMA & SM)".
      iMod ("Hclose2" with "[R' St SM RestS]") as "HP".
      { iExists _,_,_,_. rewrite /StrongTok. iFrame "St R'". rewrite /StrMoves.
        iFrame "SM RestS". iExists _,_. iFrame (MAX) "R". }
      iModIntro. iMod ("Hclose1" with "[SMA MDU IW IS]") as "_".
      { iRight. iFrame "IW". iSplitL "SMA MDU".
        iSplitR "MDU"; iNext; [by iExists _|done].
        iDestruct (monPred_in_elim_vProp with "IS") as (V') "IS".
        iExists V'. rewrite monPred_at_later. by iFrame "IS". }
      iModIntro. wp_case. iApply ("IH" with "HP HΦ").
  Qed.

  Lemma arc_weak_interp_comparable l γs γw γsw t s v (n: Z):
    weak_interp P2 l γs γsw true (l >> 1) γw t s v
    ∨ weak_interp P2 l γs γsw false (l >> 1) γw t s v
      -∗ ⌜∃ vl : lit, v = #vl ∧ lit_comparable n vl⌝.
  Proof.
    iIntros "[F|F]"; iDestruct "F" as (st ?) "_"; subst v;
    iExists _; iPureIntro; (split; [done|]); by constructor.
  Qed.

  Lemma arc_weak_interp_comparable_2 l γs γw γsw t s v (n: Z):
    weak_interp P2 l γs γsw true (l >> 1) γw t s v
    ∨ weak_interp P2 l γs γsw false (l >> 1) γw t s v
    ∨ weak_noCAS γsw (l >> 1) γw t s v
      -∗ ⌜∃ vl : lit, v = #vl ∧ lit_comparable n vl⌝.
  Proof.
    iIntros "[F|[F|[% ?]]]";
    last (subst; iPureIntro; eexists; split; [done|by constructor]);
    iDestruct "F" as (st ?) "_"; subst;
    iExists _; iPureIntro; (split; [done|]); by constructor.
  Qed.

  Lemma downgrade_spec γs γw γsw l  (P : vProp) tid:
    is_arc P1 P2 N γs γw γsw l -∗ strong_arc_acc l γs γw γsw P (⊤ ∖ ↑N) -∗
    {{{ P }}} downgrade [ #l] in tid
    {{{ q', RET #☠; P ∗ weak_arc q' l γs γw γsw }}}.
  Proof.
    iIntros "#INV #Hacc !# * HP HΦ". iLöb as "IH". wp_rec. wp_op.
    (* read the value *)
    wp_bind (!ʳˡˣ_)%E.
    iMod (strong_arc_inv_open_1 with "INV") as "[Hinv Hclose1]"; [done|].
    iMod ("Hacc" with "HP") as (q) "[Hown Hclose2]".
    iDestruct "Hown" as (t1 v1 Mt Dt) "(St & SR & SM & SeenM & SD & #SeenD & oW)".
    iMod ("Hinv" with "SM") as "[(MA & IS & IW) SM]".
    iDestruct "IW" as (Vb) "IW". iDestruct "SeenD" as (tw vw) "[WR MAX]".
    set R : time → unitProtocol → val → vProp :=
      (λ t' _ v', ∃ z : Z, ⌜v' = #z ∧ -1 ≤ z⌝)%I.
    iApply (GPS_SWRawReader_read (weak_interp P2 l γs γsw) _
              (weak_noCAS γsw) R with "[$WR IW]"); [done|by left|..].
    { iSplitL "IW". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IW"). }
      iIntros "!>" (t' [] v' [_ Ext']) "!>". iSplit; last iSplit.
      - iIntros "#WI !>". iFrame "WI". iDestruct "WI" as (st) "[Eq1 _]".
        iDestruct "Eq1" as %?. subst v'.
        iPureIntro. eexists. split; [done|]. by apply weak_stUR_value.
      - iDestruct 1 as (st) "[Eq1 WI]". iDestruct "Eq1" as %?. subst v'.
        iModIntro. iSplitR ""; [iExists _; by iFrame "WI"|].
        iPureIntro. eexists. split; [done|]. by apply weak_stUR_value.
      - iIntros "[% F]". subst v'. iModIntro. iFrame "F". iSplitL""; [done|].
        iPureIntro. by eexists.  }
    iIntros "!>" (t' [] v'). iDestruct 1 as "(_ & _ & IW & Rs)".
    iDestruct (acq_exist with "Rs") as (z) "Rs".
    iDestruct (acq_pure_elim with "Rs") as %[? Le1]. subst v'.
    iMod ("Hclose2" with "[St SR SM SeenM SD oW]") as "HP".
    { iExists _,_,Mt,Dt. iFrame "St SR SM SeenM SD oW".
      iExists _,_. iFrame "WR MAX". }
    iModIntro. iMod ("Hclose1" with "[MA IW IS]") as "_".
    { iRight. iFrame "MA IS".
      iDestruct (monPred_in_elim_vProp with "IW") as (V') "IW".
      iExists V'. rewrite monPred_at_later. by iFrame "IW". }
    iClear "Rs". iClear "MAX WR". clear R t1 v1 tw vw t' Mt Dt Vb q.
    iModIntro. wp_let. wp_op.
    case (decide (z = -1)) => Eq; [subst z|rewrite (bool_decide_false _ Eq)];
    wp_if; first by iApply ("IH" with "HP HΦ").
    wp_op. wp_op. wp_bind (CAS _ _ _ _ _ _).
    (* preparing to CAS *)
    iMod (strong_arc_inv_open_1 with "INV") as "[Hinv Hclose1]"; [done|].
    iMod ("Hacc" with "HP") as (q) "[Hown Hclose2]".
    iDestruct "Hown" as (t1 v1 Mt Dt) "(St & SR & SM & #SeenM & SD & #SeenD & oW)".
    iMod ("Hinv" with "SM") as "[((SMA & WMA & SDA & WUA) & IS & IW) SM]".
    iDestruct "IW" as (Vb) "IW". iDestruct "SeenD" as (t2 v2) "[WR MAX]".
    iDestruct "MAX" as %MAX. iDestruct "SDA" as (DtA) ">SDA".
    set Q: time → unitProtocol → vProp :=
      (λ t'' s'',
        let Dt' := if decide (Z.to_pos z = 1%positive) then  {[t'']} else ∅ in
        StrongDownAuth γsw (DtA ∪ Dt') ∗ StrDowns γsw q (Dt ∪ Dt') ∗
        ⌜∀ t' : time, t' ∈ (Dt ∪ Dt') → t' ⊑ t''⌝ ∗
        agown γsw (awk_n ((Some q, ε))) ∗
        ∃ q'' Mt'', WeakTok γsw q'' ∗
          WkResources (l >> 1) l t'' #(z+1) γw γs γsw q'' Mt'' ∅)%I.
    set Q1: time → unitProtocol → vProp := (λ _ _, True)%I.
    set Q2: time → unitProtocol → vProp :=
      (λ tr sr, weak_interp P2 l γs γsw true (l >> 1) γw tr sr #z).
    set R: time → unitProtocol → lit → vProp :=
      (λ _ _ _, StrongDownAuth γsw DtA ∗ StrDowns γsw q Dt ∗
                agown γsw (awk_n ((Some q, ε))))%I.
    iMod (rel_True_intro True%I tid with "[//]") as "#rTrue".
    (* here comes the CAS *)
    iApply (GPS_SWSharedWriter_CAS_int (weak_interp P2 l γs γsw) _
            (weak_noCAS γsw) _ _ _ z #(z+1) _ _ _ _ True%I Q Q1 Q2 R _ Vb
            _ (↑histN) with "[$WR IW SDA SD oW rTrue]");
      [done|done|by left|done|by right|by left|..].
    { simpl. iFrame "rTrue". iSplitL "IW".
      { iIntros "mb !>". by iApply (monPred_in_elim with "mb IW"). } iSplitL "".
      { iIntros "!>!>" (??? _). by iApply arc_weak_interp_comparable_2. }
      rewrite /= -(bi.True_sep' (∀ _ (_ : unitProtocol), _)%I).
      iApply (rel_sep_objectively with "[$rTrue SDA SD oW]"). rewrite /StrDowns.
      iIntros "!>" (t' [] [_ Ext']). iSplit; last first.
      { iIntros (??) "!> !>". iSplit; last iSplit;
          iIntros "$ !>"; iFrame "SDA oW"; by rewrite /StrDowns. }
      iSplitL "". { iIntros "!> _ [Eq ?]". iDestruct "Eq" as %Eq1. by inversion Eq1. }
      iSplitL "". { by iIntros "!> $". } iIntros "_".
      iDestruct 1 as ([iS st]) "[>Eq [>WA WI]]".
      iDestruct "Eq" as %Eq'. inversion Eq'. subst z. clear Eq'.
      iDestruct (WeakAuth_strong with "[$WA $oW]") as %[qs ?]. subst iS.
      destruct st as [[[q' n]| | ]|]; [|done|done|].
      - iDestruct "WI" as "(>Eq & $ & WI)". iDestruct "Eq" as %?. subst qs.
        iDestruct "WI" as (q'' Mt' Ut')
          "(>Eq'' & R & [WM1 WM2] & #SeenM & WD & #SeenU)".
        iDestruct "Eq''" as %Eq''.
        iModIntro. iExists (). iSplitL""; [done|]. iIntros (t'' Lt'') "W'".
        iModIntro. iSplitL "".
        { iIntros "!> _ !> !>". iExists (Some 1%Qp, Some $ Cinl (q', n)).
          iSplit; [done|]. by iExists t''. } iIntros "!> !>".
        iMod (WeakAuth_new_tok _ _ q' q'' _ Eq'' with "WA") as "[WA St']".
        iAssert (WkUps γsw (q'' / 2) Ut' ∗ WkUps γsw (q'' / 2) ∅)%I
          with "[WD]" as "[WD1 WD2]".
        { rewrite -(right_id_L ∅ union Ut') -{1}(Qp_div_2 q'').
          by iApply (WkUps_forget with "WD"). }
        iDestruct (GPS_SWSharedWriter_Reader_update with "W' R") as "[W' [R1 R2]]".
        iModIntro. iSplitR "WA W' R1 WM1 WD1 SeenU".
        + rewrite /Q Pos2Z.id decide_False; last by lia. rewrite !right_id_L.
          rewrite /StrDowns. iFrame "SDA SD oW". iSplitL "".
          * iPureIntro. move => ? /MAX Ext. etrans; [apply Ext|].
            eapply Qclt_le_weak, Qcle_lt_trans; [|apply Lt'']. done.
          * iExists (q''/2)%Qp, Mt'. iFrame "St' R2 WM2 SeenM WD2".
            iDestruct "SeenU" as (t4 v4) "[Rs _]". iExists _, _. by iFrame "Rs".
        + iExists (Some 1%Qp, Some $ Cinl ((q' + q'' / 2)%Qp, (n + 1)%positive)).
          iSplitL ""; [done|]. iFrame  "WA W'". iSplit; [done|].
          iExists (q''/2)%Qp, Mt', Ut'.
          iSplitL "". { iPureIntro. by rewrite -Qp_plus_assoc Qp_div_2. }
          by iFrame "R1 WM1 SeenM WD1 SeenU".
      - iDestruct "WI" as "(>Eq & $ & WI)". iDestruct "Eq" as %?. subst qs.
        iDestruct "WI" as (Mt' Ut') "(R & [WM1 WM2] & #SeenM & WD & #SeenU)".
        iModIntro. iExists (). iSplitL""; [done|]. iIntros (t'' Lt'') "W'".
        iMod (StrDowns_update _ DtA Dt {[t'']} q with "[$SDA SD]")
          as "(SDA & SD & Cert)"; [by rewrite /StrDowns|].
        iModIntro. iSplitL "Cert".
        { iIntros "!> _ !> !>". iExists (Some 1%Qp, None).
          iSplit; [done|]. iExists t''. by iFrame (Lt'') "Cert". } iIntros "!> !>".
        iMod (WeakAuth_first_tok with "WA") as "[WA Wt']".
        iAssert (WkUps γsw (1 / 2) Ut' ∗ WkUps γsw (1 / 2) ∅)%I
          with "[WD]" as "[WD1 WD2]".
        { rewrite -(right_id_L ∅ union Ut') -{1}(Qp_div_2 1).
          by iApply (WkUps_forget with "WD"). }
        iDestruct (GPS_SWSharedWriter_Reader_update with "W' R") as "[W' [R1 R2]]".
        iModIntro. iSplitR "WA W' R1 WM1 WD1 SeenU".
        + rewrite /Q Pos2Z.id /=. iFrame "SDA SD oW". iSplitL "".
          * iPureIntro. move => ? /elem_of_union [/MAX Ext|/elem_of_singleton -> //].
            etrans; [apply Ext|]. eapply Qclt_le_weak, Qcle_lt_trans; [|apply Lt''].
            done.
          * iExists (1/2)%Qp, Mt'. iFrame "Wt' R2 WM2 SeenM WD2".
            iDestruct "SeenU" as (t4 v4) "[Rs _]". iExists _, _. by iFrame "Rs".
        + iExists (Some 1%Qp, Some $ Cinl ((1/2)%Qp, 1%positive)).
          iSplitL ""; [done|]. iFrame "WA W'". iSplitL""; [done|].
          iExists (1/2)%Qp, Mt', Ut'. iSplitL ""; [iPureIntro; by rewrite Qp_div_2|].
          iFrame "R1 WM1 SeenM WD1 SeenU". }
    iIntros "!>" (b t' [] v') "(IW &%& [([%[%%]]&R'&Q) | ([%[_ %]] &_&Rs&_)])".
    - subst b v'.
      iDestruct "Q" as "(SDA & SD & MAX & oW & WI)".
      iDestruct "WI" as (q'' Mt'') "[Wt' WRs]".
      set Dt' := if decide (Z.to_pos z = 1%positive) then {[t']} else ∅.
      iAssert (SeenActs γw (l >> 1) (Dt ∪ Dt'))%I with "[R' MAX]" as "#SeenD'".
      { iExists _, _. iFrame "R' MAX". } iClear "MAX".
      iMod ("Hclose2" with "[St SR SM SD oW]") as "HP".
      { iExists _,_,Mt,(Dt ∪ Dt'). iFrame "St SR SM SeenM SD SeenD' oW". }
      iModIntro. iMod ("Hclose1" with "[SMA WMA SDA WUA IW IS]") as "_".
      { iRight. iFrame "IS". iSplitL "SMA WMA SDA WUA". iNext. iSplitL "SMA"; [done|].
        iSplitL "WMA"; [done|]. iSplitL "SDA"; [by iExists _|done].
        iDestruct (monPred_in_elim_vProp with "IW") as (V') "IW".
        iExists V'. rewrite monPred_at_later. by iFrame "IW". }
      iModIntro. wp_case. iApply ("HΦ" with "[- $HP]").
      iExists _,_,_, ∅. iFrame "Wt' WRs".
    - subst b. rewrite 2!acq_sep_elim 3!acq_embed_elim.
      iDestruct "Rs" as "(SDA & SD & oW)".
      iMod ("Hclose2" with "[St SR SM SD oW]") as "HP".
      { iExists _,_,_,_. iFrame "St SR SM SeenM". rewrite /StrDowns.
        iFrame "SD oW". iExists _,_; by iFrame (MAX) "WR". }
      iModIntro. iMod ("Hclose1" with "[SMA WMA SDA WUA IW IS]") as "_".
      { iRight. iFrame "IS". iSplitL "SMA WMA SDA WUA". iNext. iSplitL "SMA"; [done|].
        iSplitL "WMA"; [done|]. iSplitL "SDA"; [by iExists _|done].
        iDestruct (monPred_in_elim_vProp with "IW") as (V') "IW".
        iExists V'. rewrite monPred_at_later. by iFrame "IW". }
      iModIntro. wp_case. iApply ("IH" with "HP HΦ").
  Qed.

  Lemma clone_weak_spec γs γw γsw l (P : vProp) tid :
    is_arc P1 P2 N γs γw γsw l -∗ weak_arc_acc l γs γw γsw P (⊤ ∖ ↑N) -∗
    {{{ P }}} clone_weak [ #l] in tid
    {{{ q', RET #☠; P ∗ weak_arc q' l γs γw γsw }}}.
  Proof.
    iIntros "#INV #Hacc !# * HP HΦ". iLöb as "IH". wp_rec. wp_op.
    (* read the value *)
    wp_bind (!ʳˡˣ_)%E.
    iMod (weak_arc_inv_open_1 with "INV") as "[Hinv Hclose1]"; [done|].
    iMod ("Hacc" with "HP") as (q) "[Hown Hclose2]".
    iDestruct "Hown" as (t1 v1 Mt Ut) "(Wt & WR & WM & RestW)".
    iMod ("Hinv" with "WM") as "[(MA & IS & IW) WM]".
    iDestruct "IW" as (Vb) "IW".
    set R : time → unitProtocol → val → vProp := (λ t' _ v', ∃ z : Z, ⌜v' = #z⌝)%I.
    iApply (GPS_SWSharedReader_read (weak_interp P2 l γs γsw) _
              (weak_noCAS γsw) R with "[$WR IW]"); [done|by left|..].
    { iSplitL "IW". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IW"). }
      iIntros "!>" (t' [] v' [_ Ext']) "!>". iSplit.
      - iIntros "#WI !>". iFrame "WI". iDestruct "WI" as (st) "[Eq1 _]".
        iDestruct "Eq1" as %?. subst v'. by iExists _.
      - iDestruct 1 as (st) "[Eq1 WI]". iDestruct "Eq1" as %?. subst v'.
        iModIntro. iSplitR ""; [iExists _; by iFrame "WI"|by iExists _]. }
    iIntros "!>" (t' [] v'). iDestruct 1 as "(_ & WR & IW & Rs)".
    iDestruct (acq_exist with "Rs") as (z) "Rs".
    iDestruct (acq_pure_elim with "Rs") as %?. subst v'.
    iMod ("Hclose2" with "[Wt WR WM RestW]") as "HP".
    { iExists _,_,Mt,Ut. by iFrame "Wt WR WM RestW". }
    iModIntro. iMod ("Hclose1" with "[MA IW IS]") as "_".
    { iRight. iFrame "MA IS".
      iDestruct (monPred_in_elim_vProp with "IW") as (V') "IW".
      iExists V'. rewrite monPred_at_later. by iFrame "IW". }
    iModIntro. wp_let. wp_op. iClear "Rs". clear R t1 v1 Mt Ut t' Vb q.
    (* now we can CAS *)
    wp_op. wp_bind (CAS _ _ _ _ _ _).
    iMod (weak_arc_inv_open_1 with "INV") as "[Hinv Hclose1]"; [done|].
    iMod ("Hacc" with "HP") as (q) "[Hown Hclose2]".
    iDestruct "Hown" as (t1 v1 Mt' Ut) "(Wt & WR & WM & WSeen & RestW)".
    iMod ("Hinv" with "WM") as "[((SMA & WMA & MDU) & IS & IW) WM]".
    iDestruct "IW" as (Vb) "IW". iDestruct "WMA" as (Mt) ">WMA".
    iDestruct (WeakMoveAuth_agree with "[$WMA $WM]") as %?. subst Mt'.
    iDestruct "WSeen" as (t2 v2) "[#R MAX]". iDestruct "MAX" as %MAX.
    iDestruct (GPS_SWSharedReader_RawReader_update_max with "WR R") as "WR".
    set Q: time → unitProtocol → vProp :=
      (λ t'' s'',
        let Mt' := if decide (Z.to_pos z = 1%positive) then (Mt ∪ {[t'']}) else Mt in
        WeakTok γsw q ∗ WeakMoveAuth γsw Mt' ∗ WkMoves γsw q Mt' ∗
        ∃ q'', WeakTok γsw q'' ∗
          GPS_SWSharedReader (l >> 1) t'' ((): unitProtocol) #(z+1) q'' γw ∗
          WkMoves γsw q'' Mt' ∗ ⌜∀ t' : time, t' ∈ Mt' → t' ⊑ t''⌝ ∗
          WkUps γsw q'' ∅)%I.
    set Q1: time → unitProtocol → vProp := (λ _ _, True)%I.
    set Q2: time → unitProtocol → vProp :=
      (λ tr sr, weak_interp P2 l γs γsw true (l >> 1) γw tr sr #z).
    set R: time → unitProtocol → lit → vProp :=
      (λ _ _ _, WeakTok γsw q ∗ WeakMoveAuth γsw Mt ∗ WkMoves γsw q Mt)%I.
    iMod (rel_True_intro True%I tid with "[//]") as "#rTrue".
    (* here comes the CAS *)
    iApply (GPS_SWSharedWriter_CAS_int_strong (weak_interp P2 l γs γsw) _
            (weak_noCAS γsw) false Relaxed Relaxed Relaxed z #(z+1) _ _ _ _ _
            True%I Q Q1 Q2 R _ Vb _ (↑histN) with "[$WR IW Wt WMA WM $rTrue]");
      [done|done|by left|done|by left|by left|..].
    { iSplitL "IW". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IW"). }
      iSplitL "". { iIntros "!>!>" (??? _). by iApply arc_weak_interp_comparable. }
      rewrite /= -(bi.True_sep' (∀ _ (_ : unitProtocol), _)%I).
      iApply (rel_sep_objectively with "[$rTrue Wt WMA WM]").
      rewrite /WeakTok /WkMoves. iIntros "!>" (t' [] [_ Ext']). iSplit; last first.
      { iIntros (??) "!> !>". iSplit; iIntros "$ !>"; iFrame "WMA";
        rewrite /WeakTok /WkMoves; by iFrame. }
      iSplitL "". { by iIntros "!> $". } iIntros "_".
      iDestruct 1 as (st) "[>Eq [>WA WI]]".
      iDestruct (WeakTok_Auth_agree with "[$WA Wt]") as %(q'&n&iS&EQ&Eq');
        [by rewrite /WeakTok|]. subst st. iDestruct "Eq" as %Eq.
      inversion Eq. subst z. clear Eq. destruct iS as [iS|].
      - iDestruct "WI" as "(>iSI & $ & WI)". iDestruct "iSI" as %iSI.
        iDestruct "WI" as (q'' Mt' Ut') "(>Eq'' & R & WM' & #SeenM & WD & SeenU)".
        iDestruct "Eq''" as %Eq''. rewrite /WkMoves. iDestruct "WM'" as ">WM'".
        iDestruct (WeakMoveAuth_agree with "[$WMA WM']") as %?;
          [by rewrite /WkMoves|]. subst Mt'.
        iAssert (WkMoves γsw (q''/2) Mt ∗ WkMoves γsw (q''/2) Mt)%I
          with "[WM']" as "[WM1 WM2]".
        { by rewrite -WkMoves_fractional Qp_div_2 /WkMoves. }
        iModIntro. iExists (). iSplitL""; [done|]. iIntros (t'' Lt'') "W' _".
        iModIntro. iSplitL "".
        { iIntros "!> _ !> !>". iExists (Some iS, Some $ Cinl (q', n)).
          iSplit; [done|]. by iExists t''. }
        iIntros "!> !>".
        iMod (WeakAuth_new_tok _ _ q' q'' _ Eq'' with "WA") as "[WA St']".
        iAssert (WkUps γsw (q'' / 2) Ut' ∗ WkUps γsw (q'' / 2) ∅)%I
          with "[WD]" as "[WD1 WD2]".
        { rewrite -(right_id_L ∅ union Ut') -{1}(Qp_div_2 q'').
          by iApply (WkUps_forget with "WD"). }
        iDestruct (GPS_SWSharedWriter_Reader_update with "W' R") as "[W' [R1 R2]]".
        iModIntro. iSplitR "WA W' R1 WM1 WD1 SeenU".
        + rewrite /Q Pos2Z.id decide_False; last by lia. rewrite /WeakTok /WkMoves.
          iFrame "Wt WMA WM". iExists _. iFrame "St' R2 WM2 WD2".
          iPureIntro. move => ? /MAX Ext. etrans; [apply Ext|].
          eapply Qclt_le_weak, Qcle_lt_trans; [|apply Lt''].
          etrans; [|apply Ext']. by case decide.
        + iExists (Some iS, Some $ Cinl ((q' + q'' / 2)%Qp, (n + 1)%positive)).
          iSplitL ""; [done|]. iFrame (iSI) "WA W'". iExists (q''/2)%Qp, Mt, Ut'.
          iSplitL "". { iPureIntro. by rewrite -Qp_plus_assoc Qp_div_2. }
          by iFrame "R1 WM1 SeenM WD1 SeenU".
      - iDestruct "WI" as "($ & WI & RestS)".
        iDestruct "WI" as (q'' Mt' Ut') "(>Eq'' & R & WM' & #SeenM & WD & #SeenU)".
        iDestruct "Eq''" as %Eq''. rewrite /WkMoves. iDestruct "WM'" as ">WM'".
        iDestruct (WeakMoveAuth_agree with "[$WMA WM']") as %?;
          [by rewrite /WkMoves|]. subst Mt'.
        iModIntro. iExists (). iSplitL""; [done|]. iIntros (t'' Lt'') "W' _".
        set Mt' : gset time := if decide (n = 1%positive) then (Mt ∪ {[t'']}) else Mt.
        iAssert (|==> WeakMoveAuth γsw Mt' ∗ WkMoves γsw q Mt' ∗
                      WkMoves γsw q'' Mt' ∗
                      <obj> if decide (n = 1%positive)
                            then WkMoveCert γsw t'' else True)%I
                with "[WMA WM WM']" as ">(WMA & WM & [WM1 WM2] & Cert)".
        { case decide => Eq; last first.
          { rewrite /Mt' decide_False; [|done]. rewrite /WkMoves.
            iFrame; by iIntros "!> !>". }
          rewrite /Mt' (decide_True _ _ Eq). rewrite (decide_True _ _ Eq) in Eq'.
          iDestruct (WkMoves_fractional _ _ q with "[WM WM']") as "WM";
            [rewrite /WkMoves; by iFrame|]. subst q'. rewrite Eq''.
          iMod (WkMoves_update _ _ {[t'']} with "[$WMA $WM]") as "($ & WM & Cert)".
          iIntros. rewrite bi.sep_assoc -WkMoves_fractional Eq''. iFrame "WM".
          iIntros "!> !>". by iFrame "Cert". }
        iModIntro. iSplitL "Cert".
        { iIntros "!> _ !> !>". iExists (None, Some $ Cinl (q', n)). iSplit; [done|].
          iExists t''. iSplit; [done|]. destruct n; simpl; [done..|].
          iDestruct (monPred_objectively_elim with "Cert") as "$". }
        iIntros "!> !>".
        iDestruct (GPS_SWSharedWriter_Reader_update with "W' R") as "[W' [R1 R2]]".
        iAssert (SeenActs γw (l >> 1) Mt')%I with "[W' R1]" as "#SeenM'".
        { rewrite /Mt'. case decide => NEq; [|by iFrame "SeenM"].
          iExists _, _. iDestruct (GPS_SWSharedReader_RawReader with "R1") as "$".
          iDestruct "SeenM" as (t4 v4) "[R4 MAX]". iDestruct "MAX" as %MAX'.
          iDestruct (GPS_SWSharedWriter_latest_time_1 with "W' R4") as %Le4.
          iPureIntro. move => t5 /elem_of_union [/MAX'|/elem_of_singleton -> //].
          by etrans. }
        have MAX': ∀ t' : time, t' ∈ Mt' → t' ⊑ t''.
        { have MAX2: ∀ t' : time, t' ∈ Mt → t' ⊑ t''.
          { move => ? /MAX Le1. etrans; [apply Le1|].
            eapply Qclt_le_weak, Qcle_lt_trans; [|apply Lt''].
            etrans; [|apply Ext']. by case decide. }
          rewrite /Mt'. case decide => ?; [|done].
          move => ? /elem_of_union [/MAX2 //|/elem_of_singleton -> //]. }
        iMod (WeakAuth_new_tok _ _ q' q'' _ Eq'' with "WA") as "[WA Wt']".
        iAssert (WkUps γsw (q'' / 2) Ut' ∗ WkUps γsw (q'' / 2) ∅)%I
          with "[WD]" as "[WD1 WD2]".
        { rewrite -(right_id_L ∅ union Ut') -{1}(Qp_div_2 q'').
          by iApply (WkUps_forget with "WD"). }
        iModIntro. iSplitR "WA W' R1 WM1 RestS WD1".
        + rewrite /Q Pos2Z.id. iFrame "WMA WM". iSplitL "Wt"; [by rewrite /WeakTok|].
          iExists _. iFrame "Wt' R2 WM2". iFrame (MAX') "WD2".
        + iExists (None, Some $ Cinl ((q' + q'' / 2)%Qp, (n + 1)%positive)).
          iSplitL ""; [done|]. iFrame "WA W' RestS".
          iExists (q''/2)%Qp, Mt', Ut'.
          iSplitL "". { iPureIntro. by rewrite -Qp_plus_assoc Qp_div_2. }
          iFrame "R1 WM1 SeenM' WD1 SeenU". }
    (* finally done with the CAS *)
    iIntros "!>" (b t' [] v') "(IW &%& [([%[%%]]&R'&Q) | ([%[_ %]] &R'&Rs&_)])".
    - subst b v'.
      (* tedious removal of acq_mod *)
      rewrite 3!acq_sep_elim 3!acq_embed_elim acq_exist.
      iDestruct "Q" as "(Wt & WMA & WM & Q)". iDestruct "Q" as (q'') "Q".
      rewrite 4!acq_sep_elim 3!acq_embed_elim acq_pure_elim.
      iDestruct "Q" as "(Wt'' & R'' & WM'' & MAX'' & WD'')".
      iDestruct (GPS_SWSharedReaders_join_subjectively _ _ _ _ _ _ _ _ q''
                  with "R' [R'']") as "[R' R'']". { by iApply acq_subjective. }
      (* done with acq_mod *)
      iDestruct (GPS_SWSharedReader_RawReader with "R'") as "#RR".
      set Mt' := if decide (Z.to_pos z = 1%positive) then Mt ∪ {[t']} else Mt.
      iAssert (SeenActs γw (l >> 1) Mt')%I with "[MAX'']" as "#SeenM'".
      { iExists _, _. iFrame "RR MAX''". }
      iDestruct "RestW" as "[WU #SeenU]".
      iMod ("Hclose2" with "[WU Wt WM R']") as "HP".
      { iExists _,_,Mt',Ut. rewrite /WeakTok. iFrame "Wt R'". rewrite /WkMoves.
        iFrame "WM SeenM' WU SeenU". }
      iModIntro. iMod ("Hclose1" with "[SMA WMA MDU IW IS]") as "_".
      { iRight. iFrame "IS". iSplitL "SMA WMA MDU". iNext. iSplitL "SMA"; [done|].
        iSplitL "WMA"; [by iExists _|done].
        iDestruct (monPred_in_elim_vProp with "IW") as (V') "IW".
        iExists V'. rewrite monPred_at_later. by iFrame "IW". }
      iModIntro. wp_case. iApply ("HΦ" with "[- $HP]").
      iExists _,_,_, ∅. rewrite /WeakTok. iFrame "Wt'' R''".
      rewrite /WkMoves /WkUps. iFrame "WM'' SeenM' WD''".
      iDestruct "SeenU" as (t3 v3) "[RU _]". iExists _, _. by iFrame "RU".
    - subst b. rewrite 2! acq_sep_elim 3!acq_embed_elim.
      iDestruct "Rs" as "(Wt & WMA & WM)".
      iMod ("Hclose2" with "[R' Wt WM RestW]") as "HP".
      { iExists _,_,_,_. rewrite /WeakTok. iFrame "Wt R'". rewrite /WkMoves.
        iFrame "WM RestW". iExists _,_. iFrame (MAX) "R". }
      iModIntro. iMod ("Hclose1" with "[SMA WMA MDU IW IS]") as "_".
      { iRight. iFrame "IS". iSplitL "SMA WMA MDU". iNext. iSplitL "SMA"; [done|].
        iSplitL "WMA"; [by iExists _|done].
        iDestruct (monPred_in_elim_vProp with "IW") as (V') "IW".
        iExists V'. rewrite monPred_at_later. by iFrame "IW". }
      iModIntro. wp_case. iApply ("IH" with "HP HΦ").
  Qed.

  Lemma upgrade_spec γs γw γsw l (P : vProp) tid :
    is_arc P1 P2 N γs γw γsw l -∗ weak_arc_acc l γs γw γsw P (⊤ ∖ ↑N) -∗
    {{{ P }}} upgrade [ #l] in tid
    {{{ (b : bool) q, RET #b;
        P ∗ if b then strong_arc q l γs γw γsw ∗ P1 q else True }}}.
  Proof using HP1.
    iIntros "#INV #Hacc !# * HP HΦ". iLöb as "IH". wp_rec.
    (* read the value *)
    wp_bind (!ʳˡˣ_)%E.
    iMod (weak_arc_inv_open_1 with "INV") as "[Hinv Hclose1]"; [done|].
    iMod ("Hacc" with "HP") as (q) "[Hown Hclose2]".
    iDestruct "Hown" as (t1 v1 Mt Ut) "(Wt & WR & WM & SeenM & WU & #SeenU)".
    iMod ("Hinv" with "WM") as "[(MA & IS & IW) WM]".
    iDestruct "IS" as (Vb) "IS". iDestruct "SeenU" as (t2 v2) "[SR MAX]".
    set R : time → unitProtocol → val → vProp := (λ t' _ v', ∃ z : Z, ⌜v' = #z⌝)%I.
    iApply (GPS_SWRawReader_read (strong_interp P1 (l >> 1) γw γsw) _
              strong_noCAS R with "[$SR IS]"); [done|by left|..].
    { iSplitL "IS". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IS"). }
      iIntros "!>" (t' [] v' [_ Ext']) "!>". iSplit; last iSplit.
      - iIntros "#SI !>". iFrame "SI". iDestruct "SI" as (st) "[Eq1 _]".
        iDestruct "Eq1" as %?. subst v'. by iExists _.
      - iDestruct 1 as (st) "[Eq1 SI]". iDestruct "Eq1" as %?. subst v'.
        iModIntro. iSplitR ""; [iExists _; by iFrame "SI"|by iExists _].
      - iIntros "% !>". subst v'. iSplit; [done|]. by iExists _. }
    iIntros "!>" (t' [] v'). iDestruct 1 as "(_ &_& IS & Rs)". rewrite acq_exist.
    iDestruct "Rs" as (z) "Rs". iDestruct (acq_pure_elim with "Rs") as %?. subst v'.
    iMod ("Hclose2" with "[Wt WR WM SeenM WU]") as "HP".
    { iExists _,_,_,_. iFrame "Wt WR WM SeenM WU". iExists _,_. by iFrame "SR MAX". }
    iModIntro. iMod ("Hclose1" with "[MA IW IS]") as "_".
    { iRight. iFrame "MA IW". iDestruct (monPred_in_elim_vProp with "IS") as (V') "IS".
      iExists V'. rewrite monPred_at_later. by iFrame "IS". }
    iClear "Rs SR MAX". clear R t1 v1 t2 v2 Mt Ut t' Vb q.
    iModIntro. wp_let. wp_op.
    case (decide (z = 0)) => NEq0; [subst z|rewrite (bool_decide_false _ NEq0)];
    wp_if; first by iApply ("HΦ" $! _ 1%Qp with "[$HP]").
    wp_op. wp_bind (CAS _ _ _ _ _ _).
    (* preparing to CAS *)
    iMod (weak_arc_inv_open_1 with "INV") as "[Hinv Hclose1]"; [done|].
    iMod ("Hacc" with "HP") as (q) "[Hown Hclose2]".
    iDestruct "Hown" as (t1 v1 Mt Ut) "(Wt & WR & WM & #SeenM & WU & #SeenU)".
    iMod ("Hinv" with "WM") as "[((SMA & WMA & SDA & WUA) & IS & IW) WM]".
    iDestruct "IS" as (Vb) "IS".
    iDestruct "SeenU" as (t2 v2) "[SR MAX]". iDestruct "WUA" as (UtA) ">WUA".
    set Q: time → unitProtocol → vProp :=
      (λ t'' s'',
        let Ut' := if decide (Z.to_pos z = 1%positive) then  {[t'']} else ∅ in
        WeakUpAuth γsw (UtA ∪ Ut') ∗ WkUps γsw q (Ut ∪ Ut') ∗
        ⌜∀ t' : time, t' ∈ (Ut ∪ Ut') → t' ⊑ t''⌝ ∗
        ∃ q'' Mt'', StrongTok γsw q'' ∗ (<obj> P1 q'') ∗
          GPS_SWSharedReader l t'' ((): unitProtocol) #(z+1) q'' γs ∗
          StrMoves γsw q'' Mt'' ∗ ⌜∀ t' : time, t' ∈ Mt'' → t' ⊑ t''⌝ ∗
          StrDowns γsw q'' ∅ ∗ agown γsw (awk_n ((Some q'', ε))))%I.
    set Q1: time → unitProtocol → vProp := (λ _ _, True)%I.
    set Q2: time → unitProtocol → vProp :=
      (λ tr sr, strong_interp P1 (l >> 1) γw γsw true l γs tr sr #z).
    set R: time → unitProtocol → lit → vProp :=
      (λ _ _ _, WeakUpAuth γsw UtA ∗ WkUps γsw q Ut)%I.
    iMod (rel_True_intro True%I tid with "[//]") as "#rTrue".
    (* here comes the CAS *)
    iApply (GPS_SWSharedWriter_CAS_int (strong_interp P1 (l >> 1) γw γsw) _
            strong_noCAS Relaxed Relaxed Relaxed z #(z+1) _ _ _ _
            True%I Q Q1 Q2 R _ Vb _ (↑histN) with "[$SR IS WUA WU $rTrue]");
      [done|done|by left|done|by left|by left|..].
    { iSplitL "IS". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IS"). }
      iSplitL "". { iIntros "!>!>" (??? _). by iApply arc_strong_interp_comparable_2. }
      rewrite /= -(bi.True_sep' (∀ _ (_ : unitProtocol), _)%I).
      iApply (rel_sep_objectively with "[$rTrue WUA WU]"). rewrite /WkUps.
      iIntros "!>" (t' [] [_ Ext']). iSplit; last first.
      { iIntros (??) "!> !>". iSplit; last iSplit; iIntros "$ !>";
                                iFrame "WUA"; by rewrite /WkUps. } iSplitL "".
      { iNext. iIntros "_ Eq". iDestruct "Eq" as %Eq. by inversion Eq. }
      iSplitL "". { by iIntros "!> $". } iIntros "_".
      iDestruct 1 as (st) "[>Eq [>SA SI]]". iDestruct "Eq" as %Eq.
      inversion Eq. subst z. clear Eq. destruct st as [[q' n]|]; [|done].
      iDestruct "SI" as "[$ SI]".
      iDestruct "SI" as (q'') "(>Eq'' & HP & SI)". iDestruct "Eq''" as %Eq''.
      iAssert (▷ (P1 (q''/2) ∗ <obj> P1 (q''/2)))%I with "[HP]" as "[HP1 HP2]".
      { iNext. iApply HP1. by rewrite Qp_div_2. }
      iModIntro. iExists (). iSplitL""; [done|]. iIntros (t'' Lt'') "W'".
      set Ut' : gset time := if decide (n = 1%positive) then {[t'']} else ∅.
      iMod (WkUps_update _ UtA Ut Ut' q with "[$WUA WU]")
          as "(WUA & WU & Cert)"; [by rewrite /WkUps|].
      iModIntro. iSplitL "Cert".
      { iIntros "!> _ !> !>". iExists (Some (q',n)). iSplit; [done|].
        iExists t''. iFrame (Lt''). destruct n; [done..|by iFrame "Cert"]. }
      iIntros "!> !>".
      iMod (StrongAuth_new_tok _ q' q'' n Eq'' with "SA") as "[SA St']".
      iDestruct "SI" as (Mt' Dt')
        "(SR & [SM1 SM2] & #SeenM & SD & #SeenD & [oW1 oW2])".
      iDestruct (GPS_SWSharedWriter_Reader_update with "W' SR") as "[W' [SR1 SR2]]".
      iAssert (StrDowns γsw (q'' / 2) Dt' ∗ StrDowns γsw (q'' / 2) ∅)%I
          with "[SD]" as "[SD1 SD2]".
      { rewrite -(right_id_L ∅ union Dt') -{1}(Qp_div_2 q'').
        by iApply (StrDowns_forget with "SD"). }
      iDestruct "SeenM" as (t4 v4) "[SR4 MAX4]".
      iDestruct (GPS_SWSharedWriter_latest_time_1 with "W' SR4") as %Ext4.
      iModIntro. iSplitR "SM1 oW1 HP1 SA W' SR1 SD1".
      - rewrite /Q /=. iFrame "WUA WU". iSplitL "".
        { iDestruct "MAX" as %MAX. iPureIntro.
          move => t5 /elem_of_union [/MAX ->|]. rewrite Ext'. by apply Qclt_le_weak.
          case decide => [_ /elem_of_singleton -> //|//]. }
        iExists (q''/2)%Qp, Mt'. iFrame "St' HP2 SR2 SM2 SD2 oW2".
        iDestruct "MAX4" as %MAX. iPureIntro. move => ? /MAX ->. by rewrite Ext4.
      - iExists (Some ((q' + q'' / 2)%Qp, (n + 1)%positive)).
        iSplitL ""; [done|]. iFrame "SA W'". iExists (q''/2)%Qp.
        iSplitL ""; [by rewrite -Qp_plus_assoc Qp_div_2|].
        iFrame "HP1". iExists Mt', Dt'. iFrame "SR1 SM1 SD1 SeenD oW1".
        iExists _,_. by iFrame "SR4 MAX4". }
    (* finally done with the CAS *)
    iIntros "!>" (b t' [] v') "(IS &%& [([%[%%]]&#R'&Q) | ([%[_ %]] &R'&Rs&_)])".
    - subst b v'.
      (* tedious removal of acq_mod *)
      rewrite 3!acq_sep_elim 2!acq_embed_elim acq_pure_elim.
      iDestruct "Q" as "(WUA & WU & MAX' & Q)".
      iDestruct (acq_exist with "Q") as (q'') "Q".
      iDestruct (acq_exist with "Q") as (Mt'') "Q".
      rewrite 6!acq_sep_elim 4!acq_embed_elim acq_pure_elim acq_objectively_elim.
      iDestruct "Q" as "(St'' & HP1 & R'' & SM'' & MAX'' & SD'' & oW'')".
      iDestruct "MAX'" as %MAX'. iDestruct "MAX''" as %MAX''.
      iDestruct (GPS_SWSharedReader_Reader_join_subjectively with "R' [R'']") as "R''".
      { by iApply acq_subjective. }
      (* done with acq_mod *)
      set Ut' := if decide (Z.to_pos z = 1%positive) then {[t']} else ∅.
      iAssert (SeenActs γs l (Ut ∪ Ut'))%I with "[]" as "#SeenU'".
      { iExists _, _. iFrame (MAX') "R'". }
      iMod ("Hclose2" with "[Wt WM WU WR]") as "HP".
      { iExists _,_,Mt,(Ut ∪ Ut'). iFrame "Wt WR WM SeenM". rewrite /WkUps.
        by iFrame "WU SeenU'". }
      iModIntro. iMod ("Hclose1" with "[SMA WMA SDA WUA IW IS]") as "_".
      { iRight. iFrame "IW". iSplitR "IS".
        - iNext. iSplitL "SMA"; [done|]. iSplitL "WMA"; [done|].
          iSplitL "SDA"; [done|by iExists _].
        - iDestruct (monPred_in_elim_vProp with "IS") as (V') "IS".
          iExists V'. rewrite monPred_at_later. by iFrame "IS". }
      iModIntro. wp_case. iApply ("HΦ" with "[- $HP]"). iSplitL ""; [done|].
      rewrite monPred_objectively_elim. iFrame "HP1".
      iExists _,_,_, ∅. rewrite /StrongTok. iFrame "St'' R''".
      rewrite /StrMoves /StrDowns. iFrame "SM'' oW'' SD''".
      iSplitL"". { iExists _,_. by iFrame (MAX'') "R'". }
      iDestruct "SeenM" as (??) "[WR ?]". iExists _,_. by iFrame "WR".
    - subst b. rewrite acq_sep_elim 2!acq_embed_elim.
      iDestruct "Rs" as "[WUA WU]".
      iMod ("Hclose2" with "[Wt WR WM SeenM WU]") as "HP".
      { iExists _,_,_,_. iFrame "Wt WR WM SeenM". rewrite /WkUps. iFrame "WU".
        iExists _, _. iFrame "SR MAX". }
      iModIntro. iMod ("Hclose1" with "[SMA WMA SDA WUA IW IS]") as "_".
      { iRight. iFrame "IW". iSplitR "IS".
        - iNext. iSplitL "SMA"; [done|]. iSplitL "WMA"; [done|].
          iSplitL "SDA"; [done|by iExists _].
        - iDestruct (monPred_in_elim_vProp with "IS") as (V') "IS".
          iExists V'. rewrite monPred_at_later. by iFrame "IS". }
      iModIntro. wp_case. iApply ("IH" with "HP HΦ").
  Qed.

  Lemma drop_weak_spec γs γw γsw l q tid :
    histN ## N → is_arc P1 P2 N γs γw γsw l -∗
    {{{ weak_arc q l γs γw γsw }}} drop_weak [ #l] in tid
    {{{ (b : bool), RET #b ; if b then P2 ∗ l ↦ #0 ∗ (l >> 1) ↦ #0 else True }}}.
  Proof.
    iIntros (?) "#INV !# * HP HΦ". iLöb as "IH". wp_rec. wp_op.
    (* read the value *)
    wp_bind (!ʳˡˣ_)%E.
    iDestruct "HP" as (t v Mt Ut) "(Wt & WR & WM & #SeenM & WU & #SeenU)".
    iMod (weak_arc_inv_open with "INV WM") as "((MA & IS & IW) & WM & Hclose1)"; [done|].
    iDestruct "IW" as (Vb) "IW".
    set R : time → unitProtocol → val → vProp := (λ t' _ v', ∃ z : Z, ⌜v' = #z⌝)%I.
    iApply (GPS_SWSharedReader_read (weak_interp P2 l γs γsw) _
              (weak_noCAS γsw) R with "[$WR IW]"); [solve_ndisj|by left|..].
    { iSplitL "IW". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IW"). }
      iIntros "!>" (t' [] v' [_ Ext']) "!>". iSplit.
      - iIntros "#WI !>". iFrame "WI". iDestruct "WI" as (st) "[% _]".
        subst v'. by iExists _.
      - iDestruct 1 as (st) "[Eq1 WI]". iDestruct "Eq1" as %?. subst v'.
        iModIntro. iSplitR "". { iExists _. by iFrame "WI". } by iExists _. }
    iIntros "!>" (t' [] v'). iDestruct 1 as ([_ Ext']) "(WR & IW & Rs)".
    iDestruct (acq_exist with "Rs") as (z) "Rs".
    iDestruct (acq_pure_elim with "Rs") as %?. subst v'.
    iMod ("Hclose1" with "[MA IW IS]") as "_".
    { iRight. iFrame "MA IS". iDestruct (monPred_in_elim_vProp with "IW") as (V') "IW".
      iExists V'. rewrite monPred_at_later. by iFrame "IW". } iClear "Rs".
    clear Vb R. iModIntro. wp_let. wp_op. wp_op.
    wp_bind (CAS _ _ _ _ _ _).
    (* preparing to CAS *)
    iMod (weak_arc_inv_open with "INV WM")
      as "(((SMA & WMA & MDU) & IS & IW) & WM & Hclose1)"; [done|].
    iDestruct "IW" as (Vb) "IW".
    set P : vProp := (WeakTok γsw q ∗ WkMoves γsw q Mt ∗ WkUps γsw q Ut)%I.
    set Q: time → unitProtocol → vProp :=
      (λ t'' _, (∃ Mt', WeakMoveAuth γsw Mt') ∗
          if decide (Z.to_pos z = 1%positive)
          then GPS_SWSharedWriter (l >> 1) t'' ((): unitProtocol) #0 γw ∗
               GPS_SWSharedReader (l >> 1) t'' ((): unitProtocol) #0 1%Qp γw ∗
               (∃ Mts, WkMoves γsw 1%Qp Mts ∗ SeenActs γw (l >> 1) Mts) ∗
               (∃ Uts, WkUps γsw 1 Uts ∗ SeenActs γs l Uts) ∗
               P2 ∗
               (∃ ts : time, GPS_SWRawWriter l ts ((): unitProtocol) #0 γs) ∗
               (∃ Mts, StrMoves γsw 1%Qp Mts ∗ SeenActs γs l Mts) ∗
               (∃ Dts, StrDowns γsw 1 Dts ∗ SeenActs γw (l >> 1) Dts)
          else True)%I.
    set Q1: time → unitProtocol → vProp :=  (λ _ _, True)%I.
    set Q2: time → unitProtocol → vProp :=
      (λ tr sr, weak_interp P2 l γs γsw true (l >> 1) γw tr sr #z).
    set R: time → unitProtocol → lit → vProp :=
      (λ _ _ _, (∃ Mt', WeakMoveAuth γsw Mt'))%I.
    (* here comes the CAS *)
    iApply (GPS_SWSharedWriter_CAS_int_strong (weak_interp P2 l γs γsw) _
            (weak_noCAS γsw) true _ _ _ z #(z-1) _ _ _ _ _ P Q Q1 Q2 R _ Vb
            _ (↑histN) with "[$WR IW Wt WM WU WMA]");
      [solve_ndisj|solve_ndisj|by left|done|by left|by right|..].
    { iSplitL "IW". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IW"). }
      iSplitL "".  { iIntros "!>!>" (??? _). by iApply arc_weak_interp_comparable. }
      iSplitR "Wt WM WU"; [|by iFrame]. simpl.
      iIntros (t1 [] [_ Ext1]). iSplit; last first.
      { iIntros (??) "!> !>". by iSplit; iIntros "$ !>"; rewrite /R embed_exist. }
      iSplitL "". { by iIntros "!> $". }
      iIntros "(Wt & WM & WU)". iDestruct 1 as (st) "[>Eq [>WA WI]]".
      iDestruct (WeakTok_Auth_agree with "[$WA $Wt]") as %(q'&n&iS&EQ&Eq').
      subst st. iDestruct "Eq" as %Eq. inversion Eq. subst z. clear Eq.
      destruct iS as [iS|].
      - iDestruct "WI" as "(>iSI & $ & WI)". iDestruct "iSI" as %?. subst iS.
        iDestruct "WI" as (q'' Mt' Ut') "(>Eq'' & R & WM' & #SeenM' & WU' & SeenU')".
        iDestruct "Eq''" as %Eq''.
        iModIntro. iExists (). iSplitL""; [done|]. iIntros (t'' Lt'') "W' R'".
        iModIntro. iSplitL "".
        { iIntros "!> _ !> !>". iExists (Some 1%Qp, Some $ Cinl (q', n)).
          iSplit; [done|]. by iExists t''. }
        iAssert (|==> if decide (n = 1%positive)
                      then WeakAuth γsw (Some 1%Qp, None)
                      else ∃ q'' : time, ⌜q' = (q + q'')%Qp⌝ ∗
                           WeakAuth γsw (Some 1%Qp, Some (Cinl (q'', Pos.pred n))))%I
          with "[Wt WA]" as ">WA".
        { case decide => NEq.
          - subst n. simpl in Eq'. subst q'.
            by iApply (WeakAuth_drop_last with "[$WA $Wt]").
          - rewrite (decide_False _ _ NEq) in Eq'. destruct Eq' as [q3 Eq3].
            iExists q3. iFrame (Eq3). rewrite Eq3 Qp_plus_comm.
            rewrite {1}(_: n = (1 + Pos.pred n)%positive);
              first by iApply (WeakAuth_drop with "[$WA $Wt]").
            by rewrite -Pplus_one_succ_l Pos.succ_pred. }
        iApply step_fupd_intro; [solve_ndisj|]. iIntros "!>". iSplitL "WMA".
        { rewrite /Q decide_False. rewrite embed_exist. by iFrame "WMA".
          rewrite Z2Pos.inj_add; by lia. }
        iDestruct (GPS_SWSharedReaders_join with "R' R") as "R".
        iDestruct (GPS_SWSharedWriter_Reader_update with "W' R") as "[W' R]".
        iDestruct (WkMoves_agree with "[$WM $WM']") as %?. subst Mt'.
        iCombine "WM" "WM'" as "WM". iDestruct (WkUps_join with "[$WU $WU']") as "WU".
        iCombine "SeenU" "SeenU'" as "SeenU'".
        iDestruct (SeenActs_join with "SeenU'") as "SeenU'".
        case (decide (n = 1%positive)) => nEq.
        + subst n. simpl in Eq'. subst q'. iExists (Some 1%Qp, None).
          iSplitL""; [done|]. iFrame "WA W'". iSplitL ""; [done|].
          iExists _, _. rewrite Eq''. by iFrame "R WM SeenM' WU SeenU'".
        + iDestruct "WA" as (q2 Eq2) "WA". subst q'.
          iExists (Some 1%Qp, Some $ Cinl (q2, Pos.pred n)). iSplitL"".
          { iPureIntro. f_equal. rewrite Z.add_simpl_r /=.
            by rewrite Z.add_1_r -Pos2Z.inj_succ Pos.succ_pred. }
          iFrame "WA W'". iSplitL ""; [done|]. iExists (q + q'')%Qp,_,_.
          iSplitL "". { iPureIntro. by rewrite Qp_plus_assoc (Qp_plus_comm q2). }
          iFrame "R WM SeenM' WU SeenU'".
      - iDestruct "WI" as "($ & WI & RestS)".
        iDestruct "WI" as (q'' Mt' Ut') "(>Eq'' & R & WM' & #SeenM' & WU' & SeenU')".
        iDestruct "Eq''" as %Eq''. rewrite {2}/WkMoves. iDestruct "WM'" as ">WM'".
        iDestruct (WkMoves_agree with "[$WM WM']") as %?; [by rewrite /WkMoves|].
        subst Mt'. iDestruct (WkMoves_fractional with "[$WM WM']") as "WM";
          [by rewrite /WkMoves|]. iDestruct "WMA" as (Mt') ">WMA".
        iDestruct (WeakMoveAuth_agree with "[$WMA $WM]") as %?. subst Mt'.
        iModIntro. iExists (). iSplitL""; [done|]. iIntros (t'' Lt'') "W' R'".
        set Mt' : gset time := if decide (n = 1%positive) then (Mt ∪ {[t'']}) else Mt.
        iAssert (|==> WeakMoveAuth γsw Mt' ∗ WkMoves γsw (q + q'') Mt' ∗
                      <obj> if decide (n = 1%positive)
                            then WkMoveCert γsw t'' else True)%I
                with "[WMA WM]" as ">(WMA & WM & Cert)".
        { case decide => Eq; last first.
          { rewrite /Mt' decide_False; [|done]. iFrame "WMA WM". by iIntros "!> !>". }
          rewrite /Mt' (decide_True _ _ Eq). rewrite (decide_True _ _ Eq) in Eq'.
          subst q. rewrite Eq''.
          iMod (WkMoves_update _ _ {[t'']} with "[$WMA $WM]") as "($ & $ & Cert)".
          rewrite /WkMoveCertS. iIntros "!> !>". by iFrame "Cert". }
        iModIntro. iSplitL "Cert".
        { iIntros "!> _ !> !>". iExists (None, Some $ Cinl (q',n)).
          iSplitL ""; [done|]. iExists t''. iFrame (Lt''). destruct n; [done..|].
          iDestruct (monPred_objectively_elim with "Cert") as "$". }
        iAssert (|==> if decide (n = 1%positive)
                      then WeakAuth γsw (None, None)
                      else ∃ q'' : time, ⌜q' = (q + q'')%Qp⌝ ∗
                           WeakAuth γsw (None, Some (Cinl (q'', Pos.pred n))))%I
          with "[Wt WA]" as ">WA".
        { case decide => NEq.
          - subst n. simpl in Eq'. subst q'.
            by iApply (WeakAuth_drop_last with "[$WA $Wt]").
          - rewrite (decide_False _ _ NEq) in Eq'. destruct Eq' as [q3 Eq3].
            iExists q3. iFrame (Eq3). rewrite Eq3 Qp_plus_comm.
            rewrite {1}(_: n = (1 + Pos.pred n)%positive);
              first by iApply (WeakAuth_drop with "[$WA $Wt]").
            by rewrite -Pplus_one_succ_l Pos.succ_pred. }
        iApply step_fupd_intro; [solve_ndisj|]. iIntros "!>".
        iDestruct (GPS_SWSharedReaders_join with "R' R") as "R'".
        iDestruct (GPS_SWSharedWriter_Reader_update with "W' R'") as "[W' R']".
        iDestruct (WkUps_join with "[$WU $WU']") as "WU".
        iCombine "SeenU" "SeenU'" as "SeenU'".
        iDestruct (SeenActs_join with "SeenU'") as "SeenU'".
        case (decide (n = 1%positive)) => nEq.
        + subst n. simpl in Eq'. subst q'. iSplitR "WA"; last first.
          { iExists (None,None). by iFrame "WA". }
          iSplitL "WMA";  [by iExists _|]. simpl.
          iDestruct "RestS" as "(P2 & SW & SM & SD)". rewrite Eq''.
          iDestruct (GPS_SWSharedReader_RawReader with "R'") as "#RR".
          iDestruct "SeenM" as (t5 v5) "[#R5 MAX]". iDestruct "MAX" as %MAX.
          iDestruct (GPS_SWSharedWriter_latest_time_1 with "W' R5") as %Le5.
          iFrame "W' R' P2 SW SM SD". iSplitL "WM"; [|iExists _; iFrame "WU SeenU'"].
          iExists _. iFrame "WM". rewrite /Mt' /=. iExists _, _. iFrame "RR".
          iPureIntro. move => ? /elem_of_union [/MAX ->//|/elem_of_singleton -> //].
        + iSplitL "WMA". { rewrite /Q Pos2Z.id decide_False; [|done].
                            iSplitR ""; [by iExists _|done]. }
          iDestruct "WA" as (q2 Eq2) "WA".
          iExists (None, Some $ Cinl (q2, Pos.pred n)). iSplitL "".
          { iPureIntro. f_equal. by rewrite Z.sub_1_r -Pos2Z.inj_pred. }
          iFrame "WA W' RestS". subst q'. iExists (q + q'')%Qp, _, _. iSplitL "".
          { by rewrite Qp_plus_assoc (Qp_plus_comm q2). }
          iFrame "R' WM WU SeenU'". rewrite /Mt' (decide_False _ _ nEq).
          by iFrame "SeenM'". }
    (* finally done with the CAS *)
    iIntros "!>" (b t2 [] v2) "(IW &%& [([%[%%]]&_&Q) | ([%[_ %]] &R'&Rs&P)])".
    - subst b v2.
      (* tedious removal of acq_mod *)
      rewrite acq_sep_elim. iDestruct "Q" as "[WMA Q]".
      iDestruct (acq_exist with "WMA") as (Mt') "WMA".
      iDestruct (acq_embed_elim with "WMA") as "WMA".
      iMod ("Hclose1" with "[SMA WMA MDU IW IS]") as "_".
      { iRight. iFrame "IS". iSplitL "SMA WMA MDU". iNext. iSplitL "SMA"; [done|].
        iSplitL "WMA"; [by iExists _|done].
        iDestruct (monPred_in_elim_vProp with "IW") as (V') "IW".
        iExists V'. rewrite monPred_at_later. by iFrame "IW". }
      iModIntro. wp_case. wp_op.
      case (decide (z = 1)) => Eq; [subst z|rewrite (bool_decide_false _ Eq)];
        wp_case; last by iApply ("HΦ").
      wp_bind FenceAcq. iApply (wp_acq_fence with "Q"); [done|].
      (* TODO: we are getting more than we need here, but at least we got everything *)
      iIntros "!> (WW & WR & WM & ? & P2 & SW & SM & ?)".
      iDestruct "WM" as (Mw) "[WM _]". iDestruct "SM" as (Ms) "[SM _]".
      iApply wp_fupd. iApply wp_hist_inv; [done|]. iIntros "#HINV". wp_let.
      iMod (inv_open _ N with "INV")
        as "[[[SM1 _]|(? & IS & IW)] Hclose1]"; [done|..].
      { rewrite {2}/StrMoves. iDestruct "SM1" as ">SM1".
        iDestruct (StrMoves_full_exclusive with "[SM1] SM") as %?; [|done].
        rewrite /StrMoves -embed_exist. by setoid_rewrite monPred_at_embed. }
      iMod ("Hclose1" with "[SM WM]") as "_".
      { iNext. iLeft. iSplitL "SM"; iExists _;
          by rewrite /WkMoves /StrMoves monPred_at_embed. }
      iDestruct "IS" as (Vs) "IS". iDestruct "IW" as (Vw) "IW".
      iAssert (monPred_in Vs →
                ▷ GPS_INV (strong_interp P1 (l >> 1) γw γsw) l strong_noCAS γs)%I
        with "[IS]" as "IS".
      {  iIntros "mb !>". by iApply (monPred_in_elim with "mb IS"). }
      iAssert (monPred_in Vw →
              ▷ GPS_INV (weak_interp P2 l γs γsw) (l >> 1) (weak_noCAS γsw) γw)%I
        with "[IW]" as "IW".
      {  iIntros "mb !>". by iApply (monPred_in_elim with "mb IW"). }
      iMod (GPS_SWSharedWriter_revert with "WW WR IW") as "[WW IW]".
      iMod (GPS_SWRawWriter_dealloc (weak_interp P2 l γs γsw) _ _ true
             with "HINV IW WW") as "[Hw _]"; [done|].
      iDestruct "SW" as (ts) "SW".
      iMod (GPS_SWRawWriter_dealloc (strong_interp P1 (l >> 1) γw γsw) _ _ true
             with "HINV IS SW") as "[Hs _]"; [done|].
      iModIntro. iApply ("HΦ" with "[P2 Hw Hs]"). simpl. by iFrame "∗".
    - subst b. iDestruct (acq_exist with "Rs") as (Mt') "WMA".
      iDestruct (acq_embed_elim with "WMA") as "WMA".
      iMod ("Hclose1" with "[SMA WMA MDU IW IS]") as "_".
      { iRight. iFrame "IS". iSplitL "SMA WMA MDU". iNext. iSplitL "SMA"; [done|].
        iSplitL "WMA"; [by iExists _|done].
        iDestruct (monPred_in_elim_vProp with "IW") as (V') "IW".
        iExists V'. rewrite monPred_at_later. by iFrame "IW". }
      iModIntro. wp_case. iApply ("IH" with "[-HΦ] HΦ").
      iExists _, _, _, _. iDestruct "P" as "($ & WM & WU)".
      by iFrame "R' WM SeenM WU SeenU".
  Qed.

  Lemma drop_fake_spec γs γw γsw l tid :
    histN ## N → is_arc P1 P2 N γs γw γsw l -∗
    {{{ fake_arc l γs γw γsw ∗ P2 }}} drop_weak [ #l] in tid
    {{{ (b : bool), RET #b ; if b then P2 ∗ l ↦ #0 ∗ (l >> 1) ↦ #0 else True }}}.
  Proof.
    iIntros (?) "#INV !# * [HP HP2] HΦ". iLöb as "IH". wp_rec. wp_op.
    (* read the value *)
    wp_bind (!ʳˡˣ_)%E.
    iDestruct "HP" as "(SW & SM & SD & oW)". iDestruct "SM" as (Mt) "[SM #SeenM]".
    iDestruct "SD" as (Dt) "[SD #SeenD]". iDestruct "SeenD" as (t1 v1) "[WR MAX]".
    iMod (strong_arc_inv_open with "INV SM") as "((MA & IS & IW) & SM & Hclose1)";
      [done|]. iDestruct "IW" as (Vb) "IW". iDestruct "MAX" as %MAX.
    set R : time → unitProtocol → val → vProp :=
      (λ t' _ v', ∃ z : Z, ⌜v' = #z ∧ -1 ≤ z⌝)%I.
    iApply (GPS_SWRawReader_read (weak_interp P2 l γs γsw) _
              (weak_noCAS γsw) R with "[$WR IW]"); [solve_ndisj|by left|..].
    { iSplitL "IW". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IW"). }
      iIntros "!>" (t' [] v' [_ Ext']) "!>". iSplit; last iSplit.
      - iIntros "#WI !>". iFrame "WI". iDestruct "WI" as (st) "[Eq1 _]".
        iDestruct "Eq1" as %?. subst v'.
        iPureIntro. eexists. split; [done|]. by apply weak_stUR_value.
      - iDestruct 1 as (st) "[Eq1 WI]". iDestruct "Eq1" as %?. subst v'.
        iModIntro. iSplitR ""; [iExists _; by iFrame "WI"|].
        iPureIntro. eexists. split; [done|]. by apply weak_stUR_value.
      - iIntros "[% F]". subst v'. iModIntro. iFrame "F". iSplitL""; [done|].
        iPureIntro. by eexists. }
    iIntros "!>" (t' [] v'). iDestruct 1 as (_) "(_ & IW & Rs)".
    iDestruct (acq_exist with "Rs") as (z) "Rs".
    iDestruct (acq_pure_elim with "Rs") as %[? Le1]. subst v'.
    iMod ("Hclose1" with "[MA IW IS]") as "_".
    { iRight. iFrame "MA IS". iDestruct (monPred_in_elim_vProp with "IW") as (V') "IW".
      iExists V'. rewrite monPred_at_later. by iFrame "IW". } iClear "Rs".
    clear Vb R. iModIntro. wp_let. wp_op. wp_op.
    wp_bind (CAS _ _ _ _ _ _).
    (* preparing to CAS *)
    iMod (strong_arc_inv_open with "INV SM")
      as "(((SMA & WMA & SDA & WUA) & IS & IW) & SM & Hclose1)"; [done|].
    iDestruct "IW" as (Vb) "IW". iDestruct "SDA" as (Dt') ">SDA".
    iDestruct (StrongDownAuth_agree with "[$SDA $SD]") as %?. subst Dt'.
    set P : vProp :=
      (P2 ∗ (∃ ts, GPS_SWRawWriter l ts ((): unitProtocol) #0 γs) ∗
       StrMoves γsw 1 Mt ∗
       StrDowns γsw 1 Dt ∗
       agown γsw (awk_n ((Some 1%Qp, ε))))%I.
    set Q: time → unitProtocol → vProp :=
      (λ t'' _, (∃ Mt', WeakMoveAuth γsw Mt') ∗ StrongDownAuth γsw Dt ∗
          if decide (Z.to_pos z = 1%positive)
          then GPS_SWSharedWriter (l >> 1) t'' ((): unitProtocol) #0 γw ∗
               GPS_SWSharedReader (l >> 1) t'' ((): unitProtocol) #0 1%Qp γw ∗
               (∃ Mts, WkMoves γsw 1%Qp Mts ∗ SeenActs γw (l >> 1) Mts) ∗
               (∃ Uts, WkUps γsw 1 Uts ∗ SeenActs γs l Uts) ∗
               P2 ∗
               (∃ ts : time, GPS_SWRawWriter l ts ((): unitProtocol) #0 γs) ∗
               (∃ Mts, StrMoves γsw 1%Qp Mts ∗ SeenActs γs l Mts) ∗
               StrDowns γsw 1 Dt
          else True)%I.
    set Q1: time → unitProtocol → vProp :=  (λ _ _, True)%I.
    set Q2: time → unitProtocol → vProp :=
      (λ tr sr, weak_interp P2 l γs γsw true (l >> 1) γw tr sr #z).
    set R: time → unitProtocol → lit → vProp :=
      (λ _ _ _, (∃ Mt', WeakMoveAuth γsw Mt') ∗ StrongDownAuth γsw Dt)%I.
    (* here comes the CAS *)
    iApply (GPS_SWSharedWriter_CAS_int (weak_interp P2 l γs γsw) _
            (weak_noCAS γsw) _ _ _ z #(z-1) _ _ _ _ P Q Q1 Q2 R _ Vb
            _ (↑histN) with "[$WR IW WMA SDA HP2 SW SM SD oW]");
      [solve_ndisj|solve_ndisj|by left|done|by left|by right|..].
    { iSplitL "IW". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IW"). }
      iSplitL "".  { iIntros "!>!>" (??? _). by iApply arc_weak_interp_comparable_2. }
      iSplitR "HP2 SW SM SD oW"; [|by iFrame]. simpl.
      iIntros (t2 [] [_ Ext2]). iSplit; last first.
      { iIntros (??) "!> !>". iSplit; last iSplit;
          iIntros "$ !>"; rewrite /R embed_exist; iFrame "WMA SDA". } iSplit.
      { iIntros "!> _". iDestruct 1 as "[Eq NC]". iDestruct "NC" as (t3 Lt3) "Cert".
        iDestruct (StrongDownAuth_Cert_include with "[$SDA $Cert]")
          as %Le3%elem_of_subseteq_singleton%MAX. exfalso.
        apply (irreflexive_eq (R:=Qclt) t1 t1); [done|].
        eapply Qcle_lt_trans; [exact Ext2|]. eapply Qclt_le_trans; [exact Lt3|done]. }
      iSplitL "". { by iIntros "!> $". } iIntros "(HP2 & SW & SM & SD & oW)".
      iDestruct 1 as (st) "[>Eq [>WA WI]]". iDestruct "Eq" as %Eq'.
      inversion Eq'. subst z. clear Eq'. destruct st as [iS st].
      iDestruct (WeakAuth_strong with "[$WA $oW]") as %[qs ?]. subst iS.
      destruct st as [[[q' n]|[]| ]|];
        [|iDestruct "WI" as "[? WI]"; iDestruct "WI" as (?) "[? >WI]";
          by iDestruct (StrWkTok_exclusive with "[$oW $WI]") as %?
         |by iDestruct (WeakAuth_valid with "WA") as %?|].
      - (* n weak arcs left, put strong into weak *)
        iDestruct "WI" as "(>Eqs & $ & WI)". iDestruct "Eqs" as %?. subst qs.
        iDestruct "WI" as (q'' Mt' Ut') "[>Eq'' WR']". iDestruct "Eq''" as %Eq''.
        iModIntro. iExists (). iSplitL""; [done|]. iIntros (t'' Lt'') "W'".
        iModIntro. iSplitL "".
        { iIntros "!> _ !> !>". iExists (Some 1%Qp, Some $ Cinl (q', n)).
          iSplit; [done|]. by iExists t''. }
        iMod (WeakAuth_drop_strong with "[$WA $oW]") as "WA".
        iApply step_fupd_intro; [solve_ndisj|]. iIntros "!>". iSplitL "WMA SDA".
        { rewrite /Q /=. iSplitL "WMA"; [by rewrite -embed_exist|]. iFrame "SDA".
          rewrite decide_False; [done|by lia]. }
        rewrite (_: Z_of_arcweak_st (Some 1%Qp, Some (Cinl (q', n))) - 1 =
            Z.pos n); last first.
        { rewrite Z.sub_1_r -Pos2Z.inj_pred; [|lia].
          by rewrite /= -Pplus_one_succ_r Pos.pred_succ. }
        iExists (None, Some (Cinl (q',n))). iSplitL ""; [done|].
        iDestruct "WR'" as "[R'' WR']".
        iDestruct (GPS_SWSharedWriter_Reader_update with "W' R''") as "[W' R'']".
        iFrame "WA W' HP2 SW".
        iSplitL "R'' WR'". { iExists q'',_,_. iFrame (Eq'') "R'' WR'". }
        iSplitL "SM". { iExists _. iFrame "SM SeenM". }
        iExists _. iFrame "SD". iExists _,_. iFrame (MAX) "WR".
      - (* no weak arcs left, drop everything *)
        simpl. iDestruct "WI" as "(>Eqs & $ & WI)". iDestruct "Eqs" as %?. subst qs.
        iModIntro. iExists (). iSplitL""; [done|]. iIntros (t'' Lt'') "W'".
        iDestruct "WI" as (Mt' Ut') "(R' & WM & #SeenM' & WU & SeenU)".
        iDestruct "WMA" as (Mt2) ">WMA". rewrite /WkMoves. iDestruct "WM" as ">WM".
        iDestruct (WeakMoveAuth_agree with "[$WMA WM]") as %?; [by rewrite /WkMoves|].
        subst Mt2.
        iMod (WkMoves_update _ _ {[t'']} with "[$WMA WM]") as "(WMA & WM & Cert)";
          [by rewrite /WkMoves|]. iModIntro. iSplitL "Cert".
        { iIntros "!> _ !> !>". iExists (Some 1%Qp, None).
          iSplit; [done|]. iExists t''. by iFrame (Lt'') "Cert". }
        iMod (WeakAuth_drop_strong with "[$WA $oW]") as "WA".
        iApply step_fupd_intro; [solve_ndisj|iNext]. iSplitR "WA"; last first.
        { iExists (None,None). by iFrame "WA". }
        iSplitL "WMA"; [by iExists _|]. simpl.
        iDestruct "SeenM'" as (t4 v4) "[R4 MAX]". iDestruct "MAX" as %MAX4.
        iDestruct (GPS_SWSharedWriter_latest_time_1 with "W' R4") as %Le.
        iDestruct (GPS_SWSharedWriter_Reader_update with "W' R'") as "[W' R']".
        iDestruct (GPS_SWSharedReader_RawReader with "R'") as "#R5".
        iFrame "SDA W' R' HP2 SW". iSplitL "WM".
        { iExists _. iFrame "WM". iExists _, _. iFrame "R5".
          iPureIntro. move => ? /elem_of_union [/MAX4 ->//|/elem_of_singleton ->//]. }
        iSplitL "WU SeenU". { iExists _. by iFrame "WU SeenU". }
        iFrame "SD". iExists _. by iFrame "SM SeenM". }
    (* finally done with the CAS *)
    iIntros "!>" (b t2 [] v2) "(IW &%& [([%[%%]]&_&Q) | ([%[_ %]] &R'&Rs&P)])".
    - subst b v2.
      (* tedious removal of acq_mod *)
      rewrite 2!acq_sep_elim acq_embed_elim. iDestruct "Q" as "(WMA & SDA & Q)".
      iDestruct (acq_exist with "WMA") as (Mt') "WMA".
      iDestruct (acq_embed_elim with "WMA") as "WMA".
      iMod ("Hclose1" with "[SMA WMA SDA WUA IW IS]") as "_".
      { iRight. iFrame "IS". iSplitL "SMA WMA SDA WUA". iNext. iSplitL "SMA"; [done|].
        iSplitL "WMA"; [by iExists _|]. iSplitL "SDA"; [by iExists _|done].
        iDestruct (monPred_in_elim_vProp with "IW") as (V') "IW".
        iExists V'. rewrite monPred_at_later. by iFrame "IW". }
      iModIntro. wp_case. wp_op.
      case (decide (z = 1)) => Eq; [subst z|rewrite (bool_decide_false _ Eq)];
        wp_case; last by iApply ("HΦ").
      wp_bind FenceAcq. iApply (wp_acq_fence with "Q"); [done|].
      (* TODO: we are getting more than we need here, but at least we got everything *)
      iIntros "!> (WW & WR' & WM & ? & P2 & SW & SM & SD)".
      iDestruct "WM" as (Mw) "[WM _]". iDestruct "SM" as (Ms) "[SM _]".
      iApply wp_fupd. iApply wp_hist_inv; [done|]. iIntros "#HINV". wp_let.
      iMod (strong_arc_inv_open with "INV SM")
        as "((? & IS & IW) & SM & Hclose1)"; [done|..].
      iMod ("Hclose1" with "[SM WM]") as "_".
      { iNext. iLeft. iSplitL "SM"; iExists _;
          by rewrite /WkMoves /StrMoves monPred_at_embed. }
      iDestruct "IS" as (Vs) "IS". iDestruct "IW" as (Vw) "IW".
      iAssert (monPred_in Vs →
              ▷ GPS_INV (strong_interp P1 (l >> 1) γw γsw) l strong_noCAS γs)%I
        with "[IS]" as "IS".
      {  iIntros "mb !>". by iApply (monPred_in_elim with "mb IS"). }
      iAssert (monPred_in Vw →
              ▷ GPS_INV (weak_interp P2 l γs γsw) (l >> 1) (weak_noCAS γsw) γw)%I
        with "[IW]" as "IW".
      {  iIntros "mb !>". by iApply (monPred_in_elim with "mb IW"). }
      iMod (GPS_SWSharedWriter_revert with "WW WR' IW") as "[WW IW]".
      iMod (GPS_SWRawWriter_dealloc (weak_interp P2 l γs γsw) _ _ true
             with "HINV IW WW") as "[Hw _]"; [done|].
      iDestruct "SW" as (ts) "SW".
      iMod (GPS_SWRawWriter_dealloc (strong_interp P1 (l >> 1) γw γsw) _ _ true
             with "HINV IS SW") as "[Hs _]"; [done|].
      iModIntro. iApply ("HΦ" with "[P2 Hw Hs]"). simpl. by iFrame "∗".
    - subst b. rewrite acq_sep_elim acq_embed_elim. iDestruct "Rs" as "[WMA SDA]".
      iDestruct (acq_exist with "WMA") as (Mt') "WMA".
      iDestruct (acq_embed_elim with "WMA") as "WMA".
      iMod ("Hclose1" with "[SMA WMA SDA WUA IW IS]") as "_".
      { iRight. iFrame "IS". iSplitL "SMA WMA SDA WUA". iNext. iSplitL "SMA"; [done|].
        iSplitL "WMA"; [by iExists _|]. iSplitL "SDA"; [by iExists _|done].
        iDestruct (monPred_in_elim_vProp with "IW") as (V') "IW".
        iExists V'. rewrite monPred_at_later. by iFrame "IW". }
      iModIntro. wp_case. iDestruct "P" as "(HP2 & SW & SM & SD & oW)".
      iApply ("IH" with "[$SW SD $oW R' SM] HP2 HΦ").
      iSplitL "SM". { iExists _. by iFrame "SM SeenM". }
      iExists _. iFrame "SD". iExists _,_. iFrame (MAX) "WR".
  Qed.

  Lemma drop_arc_spec γs γw γsw l q tid :
    histN ## N → is_arc P1 P2 N γs γw γsw l -∗
    {{{ strong_arc q l γs γw γsw ∗ P1 q }}} drop_arc [ #l] in tid
    {{{ (b : bool), RET #b ;
        if b then P1 1 ∗ fake_arc l γs γw γsw else True }}}.
  Proof using HP2.
    iIntros (?) "#INV !# * [HP HP1] HΦ". iLöb as "IH". wp_rec.
    (* read the value *)
    wp_bind (!ʳˡˣ_)%E.
    iDestruct "HP" as (t v Mt Dt) "(St & SR & SM & #SeenM & SD & #SeenD & oW)".
    iMod (strong_arc_inv_open with "INV SM") as "((MA & IS & IW) & SM & Hclose1)";
      [done|]. iDestruct "IS" as (Vb) "IS".
    set R : time → unitProtocol → val → vProp := (λ t' _ v', ∃ z : Z, ⌜v' = #z⌝)%I.
    iApply (GPS_SWSharedReader_read (strong_interp P1 (l >> 1) γw γsw) _
              strong_noCAS R with "[$SR IS]"); [solve_ndisj|by left|..].
    { iSplitL "IS". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IS"). }
      iIntros "!>" (t' [] v' [_ Ext']) "!>". iSplit.
      - iIntros "#SI !>". iFrame "SI". iDestruct "SI" as (st) "[% _]".
        subst v'. by iExists _.
      - iDestruct 1 as (st) "[Eq1 SI]". iDestruct "Eq1" as %?. subst v'.
        iModIntro. iSplitR "". { iExists _. by iFrame "SI". } by iExists _. }
    iIntros "!>" (t' [] v'). iDestruct 1 as ([_ Ext']) "(SR & IS & Rs)".
    iDestruct (acq_exist with "Rs") as (z) "Rs".
    iDestruct (acq_pure_elim with "Rs") as %?. subst v'.
    iMod ("Hclose1" with "[MA IW IS]") as "_".
    { iRight. iFrame "MA IW". iDestruct (monPred_in_elim_vProp with "IS") as (V') "IS".
      iExists V'. rewrite monPred_at_later. by iFrame "IS". } iClear "Rs".
    clear Vb R. iModIntro. wp_let. wp_op.
    wp_bind (CAS _ _ _ _ _ _).
    (* preparing to CAS *)
    iMod (strong_arc_inv_open with "INV SM")
      as "(((SMA & WMA & MDU) & IS & IW) & SM & Hclose1)"; [done|].
    iDestruct "IS" as (Vb) "IS".
    set P : vProp := (P1 q ∗ StrongTok γsw q ∗
                      StrMoves γsw q Mt ∗ StrDowns γsw q Dt ∗
                      agown γsw (awk_n ((Some q, ε))))%I.
    set Q: time → unitProtocol → vProp :=
      (λ t'' _, (∃ Mt', StrongMoveAuth γsw Mt') ∗
          if decide (Z.to_pos z = 1%positive)
          then GPS_SWSharedWriter l t'' ((): unitProtocol) #0 γs ∗
              (∃ Mt' Dt', StrResources (l>>1) l t'' #0 γs γw γsw 1%Qp Mt' Dt') ∗
               P1 1%Qp
          else True)%I.
    set Q1: time → unitProtocol → vProp :=  (λ _ _, True)%I.
    set Q2: time → unitProtocol → vProp :=
      (λ tr sr, strong_interp P1 (l >> 1) γw γsw true l γs tr sr #z).
    set R: time → unitProtocol → lit → vProp :=
      (λ _ _ _, (∃ Mt', StrongMoveAuth γsw Mt'))%I.
    (* here comes the CAS *)
    iApply (GPS_SWSharedWriter_CAS_int_strong (strong_interp P1 (l >> 1) γw γsw) _
            strong_noCAS true _ _ _ z #(z-1) _ _ _ _ _ P Q Q1 Q2 R _ Vb
            _ (↑histN) with "[$SR IS St SM SD SMA HP1 oW]");
      [solve_ndisj|solve_ndisj|by left|done|by left|by right|..].
    { iSplitL "IS". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IS"). }
      iSplitL "". { iIntros "!>!>" (??? _). by iApply arc_strong_interp_comparable. }
      iSplitR "HP1 St SM SD oW"; [|by iFrame]. simpl.
      iIntros (t1 [] [_ Ext1]). iSplit; last first.
      { iIntros (??) "!> !>". by iSplit; iIntros "$ !>"; rewrite /R embed_exist. }
      iSplitL "". { by iIntros "!> $". }
      iIntros "(HP1 & St & SM & SD & oW)". iDestruct 1 as (st) "[>Eq [>SA SI]]".
      iDestruct "Eq" as %Eq. inversion Eq. subst z. clear Eq.
      iDestruct (StrongTok_Auth_agree with "[$SA $St]") as %(q'&n&?&Eq'). subst st.
      iDestruct "SI" as "[$ SI]". iDestruct "SI" as (q'') "(>Eq & HP2 & SI)".
      iDestruct "SI" as (Mt2 Dt2) "(SR' & SM' & #SeenM' & SD' & SeenD' & oW')".
      iDestruct "Eq" as %Eq''. rewrite {2}/StrMoves. iDestruct "SM'" as ">SM'".
      iDestruct (StrMoves_agree with "[$SM SM']") as %?; [by rewrite /StrMoves|].
      subst Mt2. iDestruct (StrMoves_fractional with "[$SM SM']") as "SM";
          [by rewrite /StrMoves|]. iDestruct "SMA" as (Mt') ">SMA".
      iDestruct (StrongMoveAuth_agree with "[$SMA $SM]") as %?. subst Mt'.
      iModIntro. iExists (). iSplitL""; [done|]. iIntros (t'' Lt'') "W' R'".
      set Mt' : gset time := if decide (n = 1%positive) then (Mt ∪ {[t'']}) else Mt.
      iAssert (|==> StrongMoveAuth γsw Mt' ∗ StrMoves γsw (q + q'') Mt' ∗
                    <obj> if decide (n = 1%positive)
                          then StrMoveCert γsw t'' else True)%I
              with "[SMA SM]" as ">(SMA & SM & Cert)".
      { case decide => Eq; last first.
        { rewrite /Mt' decide_False; [|done]. iFrame "SMA SM". by iIntros "!> !>". }
        rewrite /Mt' (decide_True _ _ Eq). rewrite (decide_True _ _ Eq) in Eq'.
        subst q. rewrite Eq''.
        iMod (StrMoves_update _ _ {[t'']} with "[$SMA $SM]") as "($ & $ & Cert)".
        iIntros "!> !>". by iFrame "Cert". }
      iModIntro. iSplitL "Cert".
      { iIntros "!> _ !> !>". iExists (Some (q',n)). iSplitL ""; [done|].
        iExists t''. iFrame (Lt''). destruct n; [done..|]. simpl.
        iDestruct (monPred_objectively_elim with "Cert") as "$". }
      iAssert (|==> if decide (n = 1%positive)
                    then StrongAuth γsw None
                    else ∃ q'' : time, ⌜q' = (q + q'')%Qp⌝ ∗
                         StrongAuth γsw (Some (q'', Pos.pred n)))%I
        with "[St SA]" as ">SA".
      { case decide => NEq.
        - subst n. simpl in Eq'. subst q'.
          by iApply (StrongAuth_drop_last with "[$SA $St]").
        - rewrite (decide_False _ _ NEq) in Eq'. destruct Eq' as [q3 Eq3].
          iExists q3. iFrame (Eq3). rewrite Eq3 Qp_plus_comm.
          rewrite {1}(_: n = (1 + Pos.pred n)%positive);
            first by iApply (StrongAuth_drop with "[$SA $St]").
          by rewrite -Pplus_one_succ_l Pos.succ_pred. }
      iApply step_fupd_intro; [solve_ndisj|]. iIntros "!>".
      iDestruct (GPS_SWSharedReaders_join with "R' SR'") as "R'".
      iDestruct (StrDowns_join with "[$SD $SD']") as "SD".
      iCombine "oW" "oW'" as "oW". iCombine "HP1" "HP2" as "HP". rewrite HP2.
      iCombine "SeenD" "SeenD'" as "SeenD'".
      iDestruct (SeenActs_join with "SeenD'") as "SeenD'".
      case (decide (n = 1%positive)) => nEq.
      - subst n. simpl in Eq'. subst q'. iSplitR "SA"; last first.
        { iExists None. by iFrame "SA". }
        iSplitL "SMA";  [by iExists _|]. simpl. rewrite frac_op' Eq''.
        iDestruct "SeenM" as (t5 v5) "[#R5 MAX]". iDestruct "MAX" as %MAX.
        iDestruct (GPS_SWSharedWriter_latest_time_1 with "W' R5") as %Le5.
        iDestruct (GPS_SWSharedReader_RawReader with "R'") as "#RR".
        iFrame "W' HP". iExists _,_. iFrame "R' SM SD SeenD' oW".
        iExists _, _. iFrame "RR".
        iPureIntro. move => ? /elem_of_union [/MAX ->//|/elem_of_singleton -> //].
      - iSplitL "SMA". { rewrite /Q Pos2Z.id decide_False; [|done].
                         iSplitR ""; [by iExists _|done]. }
        iDestruct "SA" as (q2 Eq2) "SA".
        iExists (Some (q2, Pos.pred n)). iSplitL "".
        { iPureIntro. f_equal. by rewrite Z.sub_1_r -Pos2Z.inj_pred. }
        iFrame "SA W'". subst q'. iExists (q + q'')%Qp. iSplitL "".
        { by rewrite Qp_plus_assoc (Qp_plus_comm q2). } iFrame "HP".
        iExists _,_. iFrame "R' SM SD SeenD' oW".
        rewrite /Mt' (decide_False _ _ nEq). iFrame "SeenM'". }
    iIntros "!>" (b t2 [] v2) "(IS &%& [([%[%%]]&_&Q) | ([%[_ %]] &R'&Rs&P)])".
    - subst b v2.
      (* tedious removal of acq_mod *)
      rewrite acq_sep_elim. iDestruct "Q" as "[SMA Q]".
      iDestruct (acq_exist with "SMA") as (Mt') "SMA".
      iDestruct (acq_embed_elim with "SMA") as "SMA".
      iMod ("Hclose1" with "[SMA WMA MDU IW IS]") as "_".
      { iRight. iFrame "IW". iSplitL "SMA WMA MDU". iNext.
        iSplitL "SMA"; [by iExists _|]. iSplitL "WMA"; done.
        iDestruct (monPred_in_elim_vProp with "IS") as (V') "IS".
        iExists V'. rewrite monPred_at_later. by iFrame "IS". }
      iModIntro. wp_case. wp_op.
      case (decide (z = 1)) => Eq; [subst z|rewrite (bool_decide_false _ Eq)];
        wp_case; last by iApply ("HΦ").
      wp_bind FenceAcq. iApply (wp_acq_fence with "Q"); [done|].
      iIntros "!> (SW & SI & HP)".
      iDestruct "SI" as (Mt2 Dt2) "(SR & SM & SeenM' & SD & SeenD' & oW)".
      iApply wp_fupd. wp_let.
      iMod (inv_open _ N with "INV")
        as "[[[SM1 _]|(MA & IS & IW)] Hclose1]"; [done|..].
      { rewrite {2}/StrMoves. iDestruct "SM1" as ">SM1".
        iDestruct (StrMoves_full_exclusive with "[SM1] SM") as %?; [|done].
        rewrite /StrMoves -embed_exist. by setoid_rewrite monPred_at_embed. }
      iDestruct "IS" as (Vs) "IS".
      iMod (GPS_SWSharedWriter_revert (strong_interp P1 (l >> 1) γw γsw) _ _
             _ _ _ _ _ _ _ Vs with "SW SR [IS]") as "[SW IS]".
      { iIntros "mb !>". by iApply (monPred_in_elim with "mb IS"). }
      iMod ("Hclose1" with "[MA IW IS]") as "_".
      { iRight. iFrame "MA IW". iDestruct (monPred_in_elim_vProp with "IS") as (V') "IS".
        iExists V'. rewrite monPred_at_later. by iFrame "IS". }
      iModIntro. iApply "HΦ". iFrame "HP". iSplitL "SW"; [by iExists _|].
      iSplitL "SM SeenM'"; [iExists _; by iFrame|].
      iSplitL "SD SeenD'"; [iExists _; by iFrame|]. by iFrame "oW".
    - subst b. iDestruct (acq_exist with "Rs") as (Mt') "SMA".
      iDestruct (acq_embed_elim with "SMA") as "SMA".
      iMod ("Hclose1" with "[SMA WMA MDU IW IS]") as "_".
      { iRight. iFrame "IW". iSplitL "SMA WMA MDU". iNext.
        iSplitL "SMA"; [by iExists _|]. iSplitL "WMA"; done.
        iDestruct (monPred_in_elim_vProp with "IS") as (V') "IS".
        iExists V'. rewrite monPred_at_later. by iFrame "IS". }
      iModIntro. wp_case. iDestruct "P" as "(HP1 & St & SM & SD & oW)".
      iApply ("IH" with "[$St SM SD $oW R'] HP1 HΦ").
      iExists _,_,_,_. iFrame "R' SM SeenM SD SeenD".
  Qed.

  Lemma try_unwrap_spec γs γw γsw l q tid :
    histN ## N → is_arc P1 P2 N γs γw γsw l -∗
    {{{ strong_arc q l γs γw γsw ∗ P1 q }}} try_unwrap [ #l] in tid
    {{{ (b : bool), RET #b ;
        if b then P1 1 ∗ fake_arc l γs γw γsw
        else strong_arc q l γs γw γsw ∗ P1 q }}}.
  Proof using HP2.
    iIntros (?) "#INV !# * [HP HP1] HΦ". wp_lam. wp_bind (CAS _ _ _ _ _ _).
    iDestruct "HP" as (t v Mt Dt) "(St & SR & SM & #SeenM & SD & #SeenD & oW)".
    (* preparing to CAS *)
    iMod (strong_arc_inv_open with "INV SM")
      as "(((SMA & WMA & MDU) & IS & IW) & SM & Hclose1)"; [done|].
    iDestruct "IS" as (Vb) "IS".
    set P : vProp := (P1 q ∗ StrongTok γsw q ∗
                      StrMoves γsw q Mt ∗ StrDowns γsw q Dt ∗
                      agown γsw (awk_n ((Some q, ε))))%I.
    set Q: time → unitProtocol → vProp :=
      (λ t'' _, (∃ Mt', StrongMoveAuth γsw Mt') ∗
          GPS_SWSharedWriter l t'' ((): unitProtocol) #0 γs ∗
          (∃ Mt' Dt', StrResources (l>>1) l t'' #0 γs γw γsw 1%Qp Mt' Dt') ∗
          P1 1%Qp)%I.
    set Q1: time → unitProtocol → vProp :=  (λ _ _, True)%I.
    set Q2: time → unitProtocol → vProp :=
      (λ tr sr, strong_interp P1 (l >> 1) γw γsw true l γs tr sr #1).
    set R: time → unitProtocol → lit → vProp :=
      (λ _ _ _, (∃ Mt', StrongMoveAuth γsw Mt'))%I.
    (* here comes the CAS *)
    iApply (GPS_SWSharedWriter_CAS_int_strong (strong_interp P1 (l >> 1) γw γsw) _
            strong_noCAS true _ _ _ 1 #0 _ _ _ _ _ P Q Q1 Q2 R _ Vb
            _ (↑histN) with "[$SR IS St SM SD SMA HP1 oW]");
      [solve_ndisj|solve_ndisj|by left|done|by left|by right|..].
    { iSplitL "IS". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IS"). }
      iSplitL "". { iIntros "!>!>" (??? _). by iApply arc_strong_interp_comparable. }
      iSplitR "HP1 St SM SD oW"; [|by iFrame]. simpl.
      iIntros (t1 [] [_ Ext1]). iSplit; last first.
      { iIntros (??) "!> !>". by iSplit; iIntros "$ !>"; rewrite /R embed_exist. }
      iSplitL "". { by iIntros "!> $". }
      iIntros "(HP1 & St & SM & SD & oW)". iDestruct 1 as (st) "[>Eq [>SA SI]]".
      iDestruct "Eq" as %Eq. inversion Eq as [Eq1].
      destruct st as [[q' [n| |]]|]; [done|done| |done]. clear Eq Eq1.
      iDestruct (StrongTok_Auth_agree with "[$SA $St]") as %(q2&n&Eq2&Eq').
      inversion Eq2. subst q2 n. simpl in Eq'. subst q'. clear Eq2.
      iDestruct "SI" as "[$ SI]". iDestruct "SI" as (q'') "(>Eq & HP2 & SI)".
      iDestruct "SI" as (Mt2 Dt2) "(SR' & SM' & #SeenM' & SD' & SeenD' & oW')".
      iDestruct "Eq" as %Eq''. rewrite {2}/StrMoves. iDestruct "SM'" as ">SM'".
      iDestruct (StrMoves_agree with "[$SM SM']") as %?; [by rewrite /StrMoves|].
      subst Mt2. iDestruct (StrMoves_fractional with "[$SM SM']") as "SM";
          [by rewrite /StrMoves|]. iDestruct "SMA" as (Mt') ">SMA".
      iDestruct (StrongMoveAuth_agree with "[$SMA $SM]") as %?. subst Mt'.
      iModIntro. iExists (). iSplitL""; [done|]. iIntros (t'' Lt'') "W' R'".
      set Mt' : gset time := (Mt ∪ {[t'']}).
      iAssert (|==> StrongMoveAuth γsw Mt' ∗ StrMoves γsw (q + q'') Mt' ∗
                    <obj> StrMoveCert γsw t'')%I
              with "[SMA SM]" as ">(SMA & SM & Cert)".
      { rewrite Eq''. iMod (StrMoves_update _ _ {[t'']} with "[$SMA $SM]")
          as "($ & $ & Cert)". iIntros "!> !>". by iFrame "Cert". }
      iModIntro. iSplitL "Cert".
      { iIntros "!> _ !> !>". iExists (Some (q,1%positive)). iSplitL ""; [done|].
        iExists t''. iFrame (Lt'').
        iDestruct (monPred_objectively_elim with "Cert") as "$". }
      iMod (StrongAuth_drop_last with "[$SA $St]") as "SA".
      iApply step_fupd_intro; [solve_ndisj|]. iIntros "!>".
      iDestruct (GPS_SWSharedReaders_join with "R' SR'") as "R'".
      iDestruct (StrDowns_join with "[$SD $SD']") as "SD".
      iCombine "oW" "oW'" as "oW". iCombine "HP1" "HP2" as "HP". rewrite HP2.
      iCombine "SeenD" "SeenD'" as "SeenD'".
      iDestruct (SeenActs_join with "SeenD'") as "SeenD'".
      iSplitR "SA"; last first. { iExists None. by iFrame "SA". }
      iSplitL "SMA";  [by iExists _|]. rewrite frac_op' Eq''.
      iDestruct "SeenM" as (t5 v5) "[#R5 MAX]". iDestruct "MAX" as %MAX.
      iDestruct (GPS_SWSharedWriter_latest_time_1 with "W' R5") as %Le5.
      iDestruct (GPS_SWSharedReader_RawReader with "R'") as "#RR".
      iFrame "W' HP". iExists _,_. iFrame "R' SM SD SeenD' oW".
      iExists _, _. iFrame "RR".
      iPureIntro. move => ? /elem_of_union [/MAX ->//|/elem_of_singleton -> //]. }
    iIntros "!>" (b t2 [] v2) "(IS &%& [([%[%%]]&_&Q) | ([%[_ %]] &R'&Rs&P)])".
    - subst b v2.
      (* tedious removal of acq_mod *)
      rewrite acq_sep_elim. iDestruct "Q" as "[SMA Q]".
      iDestruct (acq_exist with "SMA") as (Mt') "SMA".
      iDestruct (acq_embed_elim with "SMA") as "SMA".
      iMod ("Hclose1" with "[SMA WMA MDU IW IS]") as "_".
      { iRight. iFrame "IW". iSplitL "SMA WMA MDU". iNext.
        iSplitL "SMA"; [by iExists _|]. iSplitL "WMA"; done.
        iDestruct (monPred_in_elim_vProp with "IS") as (V') "IS".
        iExists V'. rewrite monPred_at_later. by iFrame "IS". }
      iModIntro. wp_case. wp_bind FenceAcq. iApply (wp_acq_fence with "Q"); [done|].
      iIntros "!> (SW & SI & HP)".
      iDestruct "SI" as (Mt2 Dt2) "(SR & SM & SeenM' & SD & SeenD' & oW)".
      iApply wp_fupd. wp_let.
      iMod (inv_open _ N with "INV")
        as "[[[SM1 _]|(MA & IS & IW)] Hclose1]"; [done|..].
      { rewrite {2}/StrMoves. iDestruct "SM1" as ">SM1".
        iDestruct (StrMoves_full_exclusive with "[SM1] SM") as %?; [|done].
        rewrite /StrMoves -embed_exist. by setoid_rewrite monPred_at_embed. }
      iDestruct "IS" as (Vs) "IS".
      iMod (GPS_SWSharedWriter_revert (strong_interp P1 (l >> 1) γw γsw) _ _
             _ _ _ _ _ _ _ Vs with "SW SR [IS]") as "[SW IS]".
      { iIntros "mb !>". by iApply (monPred_in_elim with "mb IS"). }
      iMod ("Hclose1" with "[MA IW IS]") as "_".
      { iRight. iFrame "MA IW". iDestruct (monPred_in_elim_vProp with "IS") as (V') "IS".
        iExists V'. rewrite monPred_at_later. by iFrame "IS". }
      iModIntro. iApply "HΦ". iFrame "HP". iSplitL "SW"; [by iExists _|].
      iSplitL "SM SeenM'"; [iExists _; by iFrame|].
      iSplitL "SD SeenD'"; [iExists _; by iFrame|]. by iFrame "oW".
    - subst b. iDestruct (acq_exist with "Rs") as (Mt') "SMA".
      iDestruct (acq_embed_elim with "SMA") as "SMA".
      iMod ("Hclose1" with "[SMA WMA MDU IW IS]") as "_".
      { iRight. iFrame "IW". iSplitL "SMA WMA MDU". iNext.
        iSplitL "SMA"; [by iExists _|]. iSplitL "WMA"; done.
        iDestruct (monPred_in_elim_vProp with "IS") as (V') "IS".
        iExists V'. rewrite monPred_at_later. by iFrame "IS". }
      iModIntro. wp_case. iDestruct "P" as "(HP1 & St & SM & SD & oW)".
      iApply "HΦ". iFrame "HP1".
      iExists _,_,_,_. iFrame "St R' SM SeenM SD SeenD oW".
  Qed.

  Lemma is_unique_spec γs γw γsw l q tid :
    histN ## N → is_arc P1 P2 N γs γw γsw l -∗
    {{{ strong_arc q l γs γw γsw ∗ P1 q }}}
      is_unique [ #l] in tid
    {{{ (b : bool), RET #b ;
        if b then l ↦ #1 ∗ (l >> 1) ↦ #1 ∗ P1 1
        else strong_arc q l γs γw γsw ∗ P1 q }}}.
  Proof using HP2.
     iIntros (?) "#INV !# * [Hown HP1] HΦ". wp_rec. wp_bind (CAS _ _ _ _ _ _). wp_op.
     iDestruct "Hown" as (t v Mt Dt) "(St & SR & SM & #SeenM & SD & #SeenD & oW)".
     (* preparing to CAS *)
     iMod (strong_arc_inv_open with "INV SM")
      as "(((SMA & WMA & SDA & WUA) & IS & IW) & SM & Hclose1)"; [done|].
    iDestruct "IW" as (Vb) "IW". iDestruct "SeenD" as (t1 v1) "[WR MAX]".
    iDestruct "MAX" as %MAX. iDestruct "SDA" as (DtA) ">SDA".
    set Q: time → unitProtocol → vProp :=
      (λ t'' s'',
        StrongDownAuth γsw (DtA ∪ {[t'']}) ∗ StrDowns γsw q (Dt ∪ {[t'']}) ∗
        ⌜∀ t' : time, t' ∈ (Dt ∪ {[t'']}) → t' ⊑ t''⌝ ∗
        agown γsw (awk_n ((Some (q/2)%Qp, ε))) ∗
        WkLock γsw (q / 2)%Qp ∗
        GPS_SWSharedWriter (l >> 1) t'' (() : unitProtocol) #(-1) γw ∗
        (∃ Mt Ut, WkResources (l >> 1) l t'' #(-1) γw γs γsw 1%Qp Mt Ut))%I.
    set Q1: time → unitProtocol → vProp := (λ _ _, True)%I.
    set Q2: time → unitProtocol → vProp :=
      (λ tr sr, weak_interp P2 l γs γsw true (l >> 1) γw tr sr #1).
    set R: time → unitProtocol → lit → vProp :=
      (λ _ _ _, StrongDownAuth γsw DtA ∗ StrDowns γsw q Dt ∗
                agown γsw (awk_n ((Some q, ε))))%I.
    iMod (rel_True_intro True%I tid with "[//]") as "#rTrue".
    (* here comes the CAS *)
    iApply (GPS_SWSharedWriter_CAS_int (weak_interp P2 l γs γsw) _
            (weak_noCAS γsw) _ _ _ 1 #(-1) _ _ _ _ True%I Q Q1 Q2 R _ Vb
            _ (↑histN) with "[$WR IW SDA SD oW rTrue]");
      [solve_ndisj|solve_ndisj|by left|done|by right|by left|..].
    { simpl. iFrame "rTrue".
      iSplitL "IW". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IW"). }
      iSplitL "". { iIntros "!>!>" (??? _). by iApply arc_weak_interp_comparable_2. }
      rewrite /= -(bi.True_sep' (∀ _ (_ : unitProtocol), _)%I).
      iApply (rel_sep_objectively with "[$rTrue SDA SD oW]"). rewrite /StrDowns.
      iIntros "!>" (t' [] [_ Ext']). iSplit; last first.
      { iIntros (??) "!> !>". iSplit; last iSplit;
          iIntros "$ !>"; iFrame "SDA oW"; by rewrite /StrDowns. }
      iSplitL "". { iIntros "!> _ [Eq _]". iDestruct "Eq" as %Eq. by inversion Eq. }
      iSplitL "". { by iIntros "!> $". } iIntros "_".
      iDestruct 1 as ([iS st]) "[>Eq [>WA WI]]". iDestruct "Eq" as %Eq'.
      iDestruct (WeakAuth_strong with "[$WA $oW]") as %[qs ?]. subst iS.
      destruct st as [[[q' n]| | ]|];
        [exfalso; inversion Eq'; lia|by exfalso|by exfalso|]. clear Eq'.
      iDestruct "WI" as "(>Eq & $ & WI)". iDestruct "Eq" as %?. subst qs.
      iDestruct "WI" as (Mt' Ut') "(R & WM & #SeenM & WD & #SeenU)".
      iModIntro. iExists (). iSplitL""; [done|]. iIntros (t'' Lt'') "W'".
      iMod (StrDowns_update _ DtA Dt {[t'']} q with "[$SDA SD]")
        as "(SDA & SD & Cert)"; [by rewrite /StrDowns|].
      iModIntro. iSplitL "Cert".
      { iIntros "!> _ !> !>". iExists (Some 1%Qp, None).
        iSplit; [done|]. iExists t''. by iFrame (Lt'') "Cert". }
      iMod (WeakAuth_new_lock _ _ (q/2)%Qp with "WA") as "[WA WL]".
      iApply step_fupd_intro; [solve_ndisj|]. iNext.
      iDestruct "oW" as "[oW oW']". iSplitR "WA oW'"; last first.
      { iExists _. iFrame "WA". do 2 (iSplitL ""; [done|]). iExists _. by iFrame "oW'". }
      iFrame "SDA SD". iSplitL "".
      { iPureIntro. move => ? /elem_of_union [/MAX ->|/elem_of_singleton -> //].
        eapply Qclt_le_weak, Qcle_lt_trans; [|apply Lt'']. done. }
      iDestruct (GPS_SWSharedWriter_Reader_update with "W' R") as "[W' R]".
      iFrame "oW WL W'". iExists _,_. by iFrame "R WM SeenM WD SeenU". }
    iIntros "!>" (b t' [] v') "(IW &_& [([%[%%]]&_&Q) | ([%[_ %]] &R'&Rs&_)])";
      last first.
    { (* CAS fail first *)
      subst b. rewrite 2!acq_sep_elim /StrDowns 3!acq_embed_elim.
      iDestruct "Rs" as "(SDA & SD & oW)". clear Q Q1 Q2 R.
      iMod ("Hclose1" with "[SMA WMA SDA WUA IW IS]") as "_".
      { iRight. iFrame "IS". iSplitL "SMA WMA SDA WUA". iNext. iSplitL "SMA"; [done|].
        iSplitL "WMA"; [done|]. iSplitL "SDA"; [by iExists _|done].
        iDestruct (monPred_in_elim_vProp with "IW") as (V') "IW".
        iExists V'. rewrite monPred_at_later. by iFrame "IW". }
      iModIntro. wp_case. iApply "HΦ". iFrame "HP1". iExists _,_,_,_.
      iFrame "St SR SM SeenM". rewrite /StrDowns. iFrame "SD oW".
      iExists _,_. iFrame (MAX) "WR". }
    (* CAS success, we have all weak pointers! *)
    subst b v'. iDestruct "Q" as "(SDA & SD & MAX & oW & WL & WW & WS)".
    iDestruct "MAX" as %MAX1.
    iMod ("Hclose1" with "[SMA WMA SDA WUA IW IS]") as "_".
    { iRight. iFrame "IS". iSplitL "SMA WMA SDA WUA". iNext. iSplitL "SMA"; [done|].
      iSplitL "WMA"; [done|]. iSplitL "SDA"; [by iExists _|done].
      iDestruct (monPred_in_elim_vProp with "IW") as (V') "IW".
      iExists V'. rewrite monPred_at_later. by iFrame "IW". }
    clear Q Q1 Q2 R Vb. iModIntro. wp_case. wp_bind (!ᵃᶜ _)%E.
    (* preparing to read *)
    iDestruct "SeenM" as (t4 v4) "[#SR4 MAX]". iDestruct "MAX" as %MAX2.
    iDestruct (GPS_SWSharedReader_RawReader_update_max with "SR SR4") as "SR".
    iDestruct "WS" as (Mtw Ut) "(WR2 & WM & #SeenWM & WU & #SeenU)".
    iMod (strong_arc_inv_open with "INV SM")
      as "(((SMA & WMA & SDA & WUA) & IS & IW) & SM & Hclose1)"; [done|].
    iDestruct "IS" as (Vb) "IS". iDestruct "SMA" as (Mt2) ">SMA".
    iDestruct (StrongMoveAuth_agree with "[$SMA $SM]") as %?. subst Mt2.
    iDestruct "WUA" as (Ut') ">WUA".
    iDestruct (WeakUpAuth_agree with "[$WUA $WU]") as %?. subst Ut'.
    (* StrongMoveAuth_Cert_include WeakUpAuth_Cert_include *)
    set R : time → unitProtocol → val → vProp :=
      (λ t' _ v', ∃ z : Z, ⌜v' = #z⌝ ∗
                  StrongTok γsw q ∗ StrongMoveAuth γsw Mt ∗ WeakUpAuth γsw Ut)%I.
    iApply (GPS_SWSharedReader_read (strong_interp P1 (l >> 1) γw γsw) _
              strong_noCAS R with "[$SR IS St SMA WUA]"); [solve_ndisj|by right|..].
    { iSplitL "IS". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IS"). }
      iIntros "!>" (t5 [] v5 [_ Ext']). rewrite /StrongTok. iIntros "!>". iSplit.
      - iIntros "#SI !>". iFrame "SI".
        (* it's impossible to read 1 with only F_read *)
        admit.
      - (* if we read one here, we should be able to scrap the whole protocol *)
        admit. }
    iIntros "!>" (t5 [] v5) "([_ Le] & SR5 & IS & Rs)". iDestruct "Le" as %Le.
    iDestruct "Rs" as (z) "(% & St & SMA & WUA)". subst v5.
    iMod ("Hclose1" with "[SMA WMA SDA WUA IW IS]") as "_".
    { (* if read 1, we have all strong pointers!
         close the invariant to the left i.e. take everything,
         else to the right *)
      admit. }
    iModIntro. wp_let. wp_op.
    case (decide (z = 1)) => Eq; [subst z|rewrite (bool_decide_false _ Eq)].
    - simpl. wp_let. wp_op. wp_bind (_ <-ʳᵉˡ _)%E.
      (* succesfully recover everything, use non-atomic to rewrite release *)
      admit.
    - wp_let. wp_op. wp_bind (_ <-ʳᵉˡ _)%E. clear Vb R DtA Eq.
      (* bad luck, there are some other strong pointers
        resetting weak counter *)
      iMod (strong_arc_inv_open with "INV SM")
      as "(((SMA & WMA & SDA & WUA) & IS & IW) & SM & Hclose1)"; [done|].
      iDestruct "IW" as (Vb) "IW".
      iAssert (monPred_in Vb →
              ▷ GPS_INV (weak_interp P2 l γs γsw) (l >> 1) (weak_noCAS γsw) γw)%I
        with "[IW]" as "IW".
      { iIntros "mb !>". by iApply (monPred_in_elim with "mb IW"). }
      iMod (GPS_SWSharedWriter_revert with "WW WR2 IW") as "[WW IW]".
      iDestruct "SDA" as (DtA) ">SDA".
      set Q : time → vProp :=
        (λ t'', StrongDownAuth γsw (DtA ∪ {[t'']}) ∗
                StrDowns γsw q ((Dt ∪ {[t']}) ∪ {[t'']}) ∗
                agown γsw (awk_n ((Some q, ε))))%I.
      iApply (GPS_SWRawWriter_rel_write (weak_interp P2 l γs γsw) _
              (weak_noCAS γsw) Q True%I
              (weak_interp P2 l γs γsw true (l>>1) γw t' tt #(-1)) _ tt tt
              _ #1 with "[$WW $IW WL WM WU SDA SD oW]"); [done|solve_ndisj|..].
      { iSplitR ""; [|by iIntros "!> !> $"].
        iIntros (t'' Ext'') "!> W'". iDestruct 1 as ([iS st]) "(Eq & WA & WI)".
        iDestruct "Eq" as %Eq. inversion Eq as [Eq']. clear Eq.
        iDestruct (WeakAuth_strong with "[$WA $oW]") as %[qs ?]. subst iS.
        destruct st as [[[]|[? q'']| ]|]; [exfalso; by lia| |done|by exfalso].
        iMod (StrDowns_update _ _ _ {[t'']} with "[$SDA $SD]") as "(SDA & SD & Cert)".
        iModIntro. iSplitL "Cert".
        { iIntros "!> _ !>". iSplitL""; [done|]. iExists _. iFrame (Ext'') "Cert". }
        iDestruct "WI" as "[% WI]". subst qs. iDestruct "WI" as (q') "[Eq oW']".
        iDestruct (WeakAuth_lock_agree with "[$WA $WL]") as %Eq2.
        iMod (WeakAuth_unlock with "[$WA $WL]") as "WA".
        iDestruct "Eq" as %Eq''. rewrite -> Eq'' in Eq2. clear Eq''.
        apply Some_equiv_inj, Cinr_inj, pair_equiv_inj in Eq2 as
          [? Eq%to_agree_inj%Qp_leibnizequiv]. subst q'.
        iCombine "oW" "oW'" as "oW". iModIntro. iSplitR "SDA SD oW"; [|by iFrame].
        iExists (Some 1%Qp, None). iSplitL""; [done|]. iFrame "WA".
        iSplitL""; [done|]. iDestruct (GPS_SWRawWriter_shared with "W'") as "[$ R']".
        iExists _,_. iFrame "R' WM SeenWM WU SeenU".
  Abort.

  Lemma try_unwrap_full_spec γs γw γsw l q tid :
    histN ## N → is_arc P1 P2 N γs γw γsw l -∗
    {{{ strong_arc q l γs γw γsw ∗ P1 q }}}
      try_unwrap_full [ #l] in tid
    {{{ (x : fin 3), RET #x ;
        match x : nat with
        (* No other reference : we get everything. *)
        | 0%nat => l ↦ #1 ∗ (l >> 1) ↦ #1 ∗ P1 1
        (* No other strong, but there are weaks : we get P1,
           plus the option to get a weak if we pay P2. *)
        | 1%nat => P1 1 ∗ fake_arc l γs γw γsw
        (* There are other strong : we get back what we gave at the first place. *)
        | _ (* 2 *) => strong_arc q l γs γw γsw ∗ P1 q
        end }}}.
  Proof using HP2.
    iIntros (?) "#INV !# * [HP HP1] HΦ". wp_lam. wp_bind (CAS _ _ _ _ _ _).
    (* preparing to CAS *)
    iDestruct "HP" as (t v Mt Dt) "(St & SR & SM & #SeenM & SD & #SeenD & oW)".
    iMod (strong_arc_inv_open with "INV SM")
      as "(((SMA & MDU) & IS & IW) & SM & Hclose1)"; [done|].
    iDestruct "IS" as (Vb) "IS". iDestruct "SMA" as (Mt') ">SMA".
    iDestruct (StrongMoveAuth_agree with "[$SMA $SM]") as %?. subst Mt'.
    iDestruct "SeenM" as (t2 v2) "[#R MAX]". iDestruct "MAX" as %MAX.
    iDestruct (GPS_SWSharedReader_RawReader_update_max with "SR R") as "SR".
    set Q: time → unitProtocol → vProp :=
      (λ t'' s'',
        StrongMoveAuth γsw (Mt ∪ {[t'']}) ∗
        StrMoves γsw 1%Qp (Mt ∪ {[t'']}) ∗
        ⌜∀ t' : time, t' ∈ (Mt ∪ {[t'']}) → t' ⊑ t''⌝ ∗
        GPS_SWSharedWriter l t'' ((): unitProtocol) #0 γs ∗
        ∃ q'' : time, ⌜(q + q'')%Qp =1%Qp⌝ ∗ P1 q'' ∗
          GPS_SWSharedReader l t'' ((): unitProtocol) #0 q'' γs ∗
          (∃ Dt', StrDowns γsw q'' Dt' ∗ SeenActs γw (l >> 1) Dt') ∗
          agown γsw (awk_n ((Some q'', ε))))%I.
    set Q1: time → unitProtocol → vProp := (λ _ _, True)%I.
    set Q2: time → unitProtocol → vProp :=
      (λ tr sr, strong_interp P1 (l >> 1) γw γsw true l γs tr sr #1).
    set R: time → unitProtocol → lit → vProp :=
      (λ _ _ _, StrongTok γsw q ∗ StrongMoveAuth γsw Mt ∗ StrMoves γsw q Mt)%I.
    iMod (rel_True_intro True%I tid with "[//]") as "#rTrue".
    (* here comes the CAS *)
    iApply (GPS_SWSharedWriter_CAS_int_strong (strong_interp P1 (l >> 1) γw γsw) _
            strong_noCAS false _ _ _ 1 #0 _ _ _ q _
            True%I Q Q1 Q2 R _ Vb _ (↑histN) with "[$SR IS St SMA SM rTrue]");
      [solve_ndisj|solve_ndisj|by left|done|by right|by left|..].
    { iSplitL "IS". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IS"). }
      iSplitL "". { iIntros "!>!>" (??? _). by iApply arc_strong_interp_comparable. }
      iFrame "rTrue". rewrite /= -(bi.True_sep' (∀ _ (_ : unitProtocol), _)%I).
      iApply (rel_sep_objectively with "[$rTrue St SMA SM]").
      rewrite /StrongTok /StrMoves. iIntros "!>" (t' [] [_ Ext']). iSplit; last first.
      { iIntros (??) "!> !>". iSplit; iIntros "$ !>"; iFrame "SMA";
        rewrite /StrongTok /StrMoves; by iFrame. }
      iSplitL "". { by iIntros "!> $". } iIntros "_".
      iDestruct 1 as (st) "[>Eq [>SA SI]]".
      iDestruct (StrongTok_Auth_agree with "[$SA St]") as %(q'&n&EQ&Eq');
        [by rewrite /StrongTok|]. subst st. iDestruct "Eq" as %Eq.
      inversion Eq. subst n. simpl in Eq'. subst q'. clear Eq.
      iDestruct "SI" as "[$ SI]". iDestruct "SI" as (q'') "(>Eq'' & HP & SI)".
      iDestruct "Eq''" as %Eq''.
      iDestruct "SI" as (Mt' Dt') "(R & SM' & SeenM' & SD' & SeenD' & oW')".
      rewrite /StrMoves. iDestruct "SM'" as ">SM'".
      iDestruct (StrongMoveAuth_agree with "[$SMA SM']") as %?;
        [by rewrite /StrMoves|]. subst Mt'.
      iDestruct (StrMoves_fractional _ _ q q'' with "[SM SM']") as "SM";
        [rewrite /StrMoves; by iFrame "SM SM'"|]. rewrite Eq''.
      iModIntro. iExists (). iSplitL""; [done|]. iIntros (t'' Lt'') "W' _".
      iMod (StrMoves_update _ _ {[t'']} with "[$SMA $SM]") as "(SMA & SM & Cert)".
      iMod (StrongAuth_drop_last with "[$SA St]") as "SA"; [by rewrite /StrongTok|].
      iModIntro. iSplitL "Cert".
      { iIntros "!> _ !> !>". iExists (Some (q'', 1%positive)). iSplit; [done|].
        iExists t''. by iFrame (Lt'') "Cert". }
      iApply step_fupd_intro; [solve_ndisj|]. iIntros "!>".
      iSplitR "SA"; last first. { iExists None. by iFrame "SA". }
      iFrame "SMA SM". iSplitL "".
      { iPureIntro. move => ? /elem_of_union [/MAX ->|/elem_of_singleton ->//].
        eapply Qclt_le_weak, Qcle_lt_trans; [|apply Lt''].
        etrans; [|apply Ext']. by case decide. }
      iDestruct (GPS_SWSharedWriter_Reader_update with "W' R") as "[$ R]".
      iExists q''. iFrame (Eq'') "HP R oW'". iExists _. by iFrame "SD' SeenD'". }

    (* finally done with the CAS *)
    iIntros "!>" (b t' [] v') "(IS &_& [([%[%_]]&R'&Q) | ([%_] &R'&Rs&_)])";
      last first.
    { (* CAS failure case first *)
      subst b. rewrite 2!acq_sep_elim 3!acq_embed_elim.
      iDestruct "Rs" as "(St & SMA & SM)".
      iMod ("Hclose1" with "[SMA MDU IW IS]") as "_".
      { iRight. iFrame "IW". iSplitL "SMA MDU".
        iSplitR "MDU"; iNext; [by iExists _|done].
        iDestruct (monPred_in_elim_vProp with "IS") as (V') "IS".
        iExists V'. rewrite monPred_at_later. by iFrame "IS". }
      iModIntro. wp_case. iApply ("HΦ" $! 2%fin). simpl. iFrame "HP1".
      iExists _,_,_,_. rewrite /StrongTok. iFrame "St R'". rewrite /StrMoves.
      iFrame "SD SM SeenD oW". iExists _,_. iFrame (MAX) "R". }
    (* CAS success case *)
    subst b v'. iDestruct "Q" as "(SMA & SM & MAX & SW & Q)". clear Q Q1 Q2 R.
    iDestruct "Q" as (q'') "(Eq & HP2 & SR & SD' & oW')". iDestruct "Eq" as %Eq.
    iDestruct (GPS_SWSharedReaders_join with "R' SR") as "R'". rewrite Eq.
    iMod (GPS_SWSharedWriter_revert with "SW R' IS") as "[SW IS]".
    iMod ("Hclose1" with "[SMA MDU IW IS]") as "_".
    { iRight. iFrame "IW". iSplitL "SMA MDU".
      iSplitR "MDU"; iNext; [by iExists _|done].
      iDestruct (monPred_in_elim_vProp with "IS") as (V') "IS".
      iExists V'. rewrite monPred_at_later. by iFrame "IS". }

    iCombine "HP1" "HP2" as "HP1". iCombine "oW" "oW'" as "oW".
    iDestruct "SD'" as (Dt') "[SD' SeenD']".
    iDestruct (StrDowns_join with "[$SD $SD']") as "SD".
    iCombine "SeenD" "SeenD'" as "SeenD'". iClear "SeenD".
    iDestruct (SeenActs_join with "SeenD'") as "SeenD". rewrite HP2 frac_op' Eq.
    iAssert (SeenActs γs l (Mt ∪ {[t']}))%I with "[SW MAX]" as "#SeenM".
    { iExists _, _. iDestruct (GPS_SWRawWriter_RawReader with "SW") as "$".
      by iFrame "MAX". } iClear "rTrue R MAX". clear Vb Eq MAX q'' t2 v2 t v.

    iModIntro. wp_case. wp_op. wp_bind (!ʳˡˣ_)%E.
    (* preparing to read *)
    iDestruct "SeenD" as (t v) "[#WR MAX]". iDestruct "MAX" as %MAX.
    iMod (strong_arc_inv_open with "INV SM")
      as "((MDU & IS & IW) & SM & Hclose1)"; [done|].
    iDestruct "IW" as (Vb) "IW".
    set R : time → unitProtocol → val → vProp :=
      (λ t' _ v', ∃ z : Z, ⌜v' = #z ∧ -1 ≤ z⌝)%I.
    iApply (GPS_SWRawReader_read (weak_interp P2 l γs γsw) _
              (weak_noCAS γsw) R with "[$WR IW oW]"); [solve_ndisj|by left|..].
    { iSplitL "IW". { iIntros "mb !>". by iApply (monPred_in_elim with "mb IW"). }
      iIntros "!>" (t5 [] v5 [_ Ext']).

      admit. }
  Abort.
End arc.

Typeclasses Opaque StrMoveCertS StrDownCertS WkMoveCertS WkUpCertS.
Typeclasses Opaque is_arc strong_arc weak_arc.
