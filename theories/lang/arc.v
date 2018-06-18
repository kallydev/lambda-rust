From Coq.QArith Require Import Qcanon.
From iris.base_logic.lib Require Import invariants.
From iris.proofmode Require Import tactics.
From iris.bi Require Import fractional.
From iris.algebra Require Import excl csum frac auth.
From lrust.lang Require Import notation new_delete.
From gpfsl.gps Require Import middleware.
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

Definition is_unique : val :=
  λ: ["l"],
    (* Try to acquire the lock for the last ref by CASing weak count from 1 to -1. *)
    (* acquire CAS *)
    if: CAS ("l" +ₗ #1) #1 #(-1) Relaxed AcqRel Relaxed then
      let: "strong" := !ʳˡˣ"l" in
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

(** Protocol state for strong arc *)
Inductive arc_strong_prt := ArcStrong0 | ArcStrong1 | ArcStrongG1.
Instance arc_strong_prt_inhabited : Inhabited arc_strong_prt := populate ArcStrong0.
Instance arc_strong_prt_dec_eq : EqDecision arc_strong_prt.
Proof. solve_decision. Defined.
Instance arc_strong_prt_countable : Countable arc_strong_prt :=
  inj_countable'
    (λ v, match v with
          | ArcStrong0 => 0 | ArcStrong1 => 1 | ArcStrongG1 => 2
          end)
    (λ x, match x with
          | 0 => ArcStrong0 | 1 => ArcStrong1 | _ => ArcStrongG1
          end) _.
Proof. by destruct 0. Qed.

Program Definition arcStrongProtocol : protocolT :=
  Build_protocolT arc_strong_prt _ _ _ (λ _ _, True) _.
Next Obligation. done. Qed.

(** Protocol state for weak arc *)
Inductive arc_weak_prt := ArcWeakM1 | ArcWeak0 | ArcWeak1 | ArcWeakG1.
Instance arc_weak_prt_inhabited : Inhabited arc_weak_prt := populate ArcWeakM1.
Instance arc_weak_prt_dec_eq : EqDecision arc_weak_prt.
Proof. solve_decision. Defined.
Instance arc_weak_prt_countable : Countable arc_weak_prt :=
  inj_countable'
    (λ v, match v with
          | ArcWeakM1 => 0 | ArcWeak0 => 1 | ArcWeak1 => 2 | ArcWeakG1 => 3
          end)
    (λ x, match x with
          | 0 => ArcWeakM1 | 1 => ArcWeak0 | 2 => ArcWeak1 | _ => ArcWeakG1
          end) _.
Proof. by destruct 0. Qed.

Program Definition arcWeakProtocol : protocolT :=
  Build_protocolT arc_weak_prt _ _ _ (λ _ _, True) _.
Next Obligation. done. Qed.

(** The CMRAs we need. *)

(* Weak states:
  - (None, None) : no strong or weak arc, corresponds to ArcWeak0, v = 0.
  - (None, Some Cinl (q,n)) : no strong arc, n weak arcs that use q permission,
    corresponds to ArcWeak1/ArcWeakG1, v = n.
  - (None, Some Cinr ()) : no strong arc, 1 weak arc that has been taken out.
    corresponds to ArcWeakM1, v = -1.
  - (Some 1, None) : some strong arcs, no weak arcs, corresponds to ArcWeak0,
    v = 1.
  - (Some 1, Some Cinl (q,n)) : some strong arcs, n weak arcs that use q, 
    corresponds to ArcWeak1/ArcWeakG1, v = S n.
  - (Some 1, Some Cinr ()) : 1 strong arc, 1 weak arc that has been taken out.
    corresponds to ArcWeakM1, v = -1.
*)
Definition weak_stR :=
  prodUR (optionUR fracR) (optionUR (csumR (prodR fracR positiveR) (exclR unitC))).

Definition strong_stR :=
  optionUR (prodR fracR positiveR).

Class arcG Σ := {
  ArcWeakG :> inG Σ (authR weak_stR);
  StrongWeakG :> inG Σ (authR strong_stR);
  ArcWeak_gpsG :> gpsG Σ arcWeakProtocol;
  ArcStrong_gpsG :> gpsG Σ arcStrongProtocol;
}.
Definition arcΣ : gFunctors :=
  #[GFunctor (authR weak_stR); GFunctor (authR strong_stR);
   gpsΣ arcWeakProtocol; gpsΣ arcStrongProtocol].
Instance subG_arcΣ {Σ} : subG arcΣ Σ → arcG Σ.
Proof. solve_inG. Qed.

Definition Z_of_arcweak_st (st : weak_stR) : Z :=
  match st with
  | (None, None) => 0
  | (Some _, None) => 1
  | (None, Some (Cinl (_, n))) => Zpos n
  | (Some _, Some (Cinl (_, n))) => Zpos n +1
  | (_, Some _) => -1
  end.

Definition arcweak_of_st (st : weak_stR) : arc_weak_prt :=
  match st with
  | (_, None) => ArcWeak0
  | (_, Some (Cinl (_, 1%positive))) => ArcWeak1
  | (_, Some (Cinl _)) => ArcWeakG1
  | _ => ArcWeakM1
  end.

Definition Z_of_arcstrong_st (st : strong_stR) : Z :=
  match st with
  | None => 0
  | Some (_, n) =>  Zpos n
  end.

Definition arcstrong_of_st (st : strong_stR) : arc_strong_prt :=
  match st with
  | None => ArcStrong0
  | Some (_, 1%positive) => ArcStrong1
  | Some _ => ArcStrongG1
  end.

Section ArcInv.
  Context `{noprolG Σ, arcG Σ}.
  Local Notation vProp := (vProp Σ).

  (* arcweak_of_st tracks the number of real weak arcs *)
  Definition weak_interp ls γs γsw : interpC Σ arcWeakProtocol :=
    (λ pb l γ t s v, ∃ st, ⌜v = #(Z_of_arcweak_st st) ∧ s = arcweak_of_st st⌝ ∗
       if pb
       (* Full interp *)
       (* the upgrade authoritative certificate issuer here *)
       (* track the cancellable invariant token of weak here *)
       (* the clone 1 to 2 agreement here *)
       then ⎡ own γsw (● st) ⎤ ∗
            match st return _ with
            | (None, None) => (* nothing *) True
            | (Some qs, None) => ⌜qs = 1%Qp⌝ ∗ (* some strongs, no weak *)
                GPS_SWSharedWriter l t s v γ ∗
                GPS_SWSharedReader l t s v (1/2)%Qp γ
            | (None, Some (Cinl (q, n))) => (* no strong, n weaks *)
                (* P2 here *)
                (∃ ts, GPS_SWRawWriter ls ts ArcStrong0 #0 γs) ∗
                (∃ t' s' v', GPS_SWSharedReader l t' s' v' (1/2)%Qp γ) ∗
                GPS_SWSharedWriter l t s v γ ∗ ∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗
                GPS_SWSharedReader l t s v (q'/2)%Qp γ
            | (Some qs, Some (Cinl (q, n))) => ⌜qs = 1%Qp⌝ ∗ (* some strongs, n weaks *)
                GPS_SWSharedWriter l t s v γ ∗ ∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗
                GPS_SWSharedReader l t s v (q'/2)%Qp γ
            | (Some qs, Some _) => ⌜qs = 1%Qp⌝ (* locked, no clue *)
            | _ => True
            end
       (* Read interp *)
       else ∃ t' s', ⌜s ⊑ s' ∧ (t < t')%Qc⌝ ∗
            match s, s' with (* certificates *)
            | ArcWeak1, ArcWeak0 => True (* track the release here. Do we need to? *)
            | ArcWeak1, ArcWeakG1 => True (* track the clone/downgrade here *)
            | ArcWeak1, ArcWeakM1 => True (* track the lock here *)
            | _,_ => True
            end
    )%I.

  Let weak_noCAS : loc → gname → Qp → arcWeakProtocol → val → vProp :=
    (λ _ _ _ _ v, ⌜v = #(-1)⌝)%I.

  Definition strong_interp γss γsw: interpC Σ arcStrongProtocol :=
    (λ pb l γ t s v,
      ∃ st, ⌜v = #(Z_of_arcstrong_st st) ∧ s = arcstrong_of_st st⌝ ∗
      if pb
       (* Full interp *)
       (* the downgrade authoritative certificate issuer here *)
       (* track the cancellable invariant token of weak here *)
       (* the clone 1 to 2 agreement here *)
       then ⎡ own γss (● st) ⎤ ∗
            match st return _ with
            | None => (* nothing *) True
            | Some (q, n) => (* n strongs *)
                GPS_SWSharedWriter l t s v γ ∗ ∃ q', ⌜(q + q')%Qp = 1%Qp⌝ ∗
                GPS_SWSharedReader l t s v q' γ ∗
                ⎡ own γsw (◯ (Some q', ε) : authR weak_stR) ⎤
            end
       (* Read interp *)
       else ∃ t' s', ⌜s ⊑ s' ∧ (t < t')%Qc⌝ ∗
            match s, s' with (* certificates *)
            | ArcStrong1, ArcStrong0 => True (* track the release here. Do we need to? *)
            | ArcStrong1, ArcStrongG1 => True (* track the clone/upgrade here *)
            | _,_ => True
            end
    )%I.

