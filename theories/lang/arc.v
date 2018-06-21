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

(* Lattice of sets with subseteq *)
Program Canonical Structure gset_Lat (A: Type) `{Countable A} := 
  Make_Lat (gset A) _ subseteq union intersection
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
  authUR (prodUR (optionUR fracR) (authUR (latUR (gset_Lat time)))).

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
  - (None, Some Cinr ()) : no strong arc, 1 weak arc that has been taken out,
    v = -1.
  - (Some 1, None) : some strong arcs, no weak arcs, v = 1.
  - (Some 1, Some Cinl (q,n)) : some strong arcs, n weak arcs that use q, v = S n.
  - (Some 1, Some Cinr ()) : 1 strong arc, 1 weak arc that has been taken out,
    v = -1.
*)
Definition weak_stUR :=
  prodUR (optionUR fracR) (optionUR (csumR (prodR fracR positiveR) (exclR unitC))).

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

Notation agown γ st := (⎡ own γ (st : arcUR) ⎤ : vProp _)%I.
Notation astr_a st  := ((● (st : strong_stUR), ε), ε).
Notation astr_n st  := ((◯ (st : strong_stUR), ε), ε).
Notation awk_a st   := ((ε, ● (st : weak_stUR)), ε).
Notation awk_n st   := ((ε, ◯ (st : weak_stUR)), ε).

Section ArcGhost.
  Context `{inG Σ arcUR}.
  Local Notation vProp := (vProp Σ).
  Implicit Types (Mt Ut Dt: gset time).

  Definition StrongAuth γ (st : strong_stUR) Mt Dt :=
    agown γ ((● st, ε),
            (( ● (Some 1%Qp, ● to_latT Mt ⋅ ◯ to_latT Mt) : move_selfUR,
              (● Some (1%Qp, to_latT Dt), ● to_latT Dt) : move_otherUR), ε)).
  Definition StrMoves γ (q: frac) Mt :=
    agown γ (ε, ((◯ (Some q, ● to_latT Mt ⋅ ◯ to_latT Mt) : move_selfUR, ε), ε)).
  Definition StrDowns γ (q: frac) Dt :=
    agown γ (ε, ((ε, (◯ Some (q, to_latT Dt), ε) : move_otherUR), ε)).
  Definition StrMoveCertS γ Mt : vProp :=
    agown γ (ε, ((◯ (None, ◯ to_latT Mt) : move_selfUR, ε), ε)).
  Definition StrDownCertS γ Mt : vProp :=
    agown γ (ε, ((ε, (ε, ◯ to_latT Mt) : move_otherUR), ε)).
  Definition StrMoveCert γ t := StrMoveCertS γ {[t : time]}.
  Definition StrDownCert γ t := StrDownCertS γ {[t : time]}.

  Definition WeakAuth γ (st : weak_stUR) Mt Ut :=
    agown γ ((ε, ● st),
            (ε, ( ● (Some 1%Qp, ● to_latT Mt ⋅ ◯ to_latT Mt) : move_selfUR,
                 (● Some (1%Qp, to_latT Ut), ● to_latT Ut) : move_otherUR))).
  Definition WkMoves γ (q: frac) Mt : vProp :=
    agown γ (ε, (ε, (◯ (Some q, ● to_latT Mt ⋅ ◯ to_latT Mt) : move_selfUR, ε))).
  Definition WkUps γ (q: frac) Ut :=
    agown γ (ε, (ε, (ε, (◯ Some (q, to_latT Ut), ε) : move_otherUR))).
  Definition WkMoveCertS γ Mt : vProp :=
    agown γ (ε, (ε, (◯ (None, ◯ to_latT Mt) : move_selfUR, ε))).
  Definition WkUpCertS γ Mt :=
    agown γ (ε, (ε, (ε, (ε, ◯ to_latT Mt) : move_otherUR))).
  Definition WkMoveCert γ t := WkMoveCertS γ {[t : time]}.
  Definition WkUpCert γ t := WkUpCertS γ {[t : time]}.

  (* move_self *)
  Local Notation moveSAuth Mt   := (● (Some 1%Qp, ● to_latT Mt ⋅ ◯ to_latT Mt) : move_selfUR).
  Local Notation moveSMain q Mt := (◯ (Some q, ● to_latT Mt ⋅ ◯ to_latT Mt) : move_selfUR).
  Local Notation certS Mt       := (◯ (None, ◯ to_latT Mt) : move_selfUR).

  Lemma arc_ghost_move_self_main_valid Mt1 Mt2 q:
    ✓ (moveSAuth Mt1 ⋅ moveSMain q Mt2) → Mt2 = Mt1.
  Proof.
    move => /auth_valid_discrete_2 /= [/prod_included /= [_ /auth_included /=
            [/Excl_included /to_latT_inj /leibniz_equiv_iff // _]] ?].
  Qed.

  Lemma arc_ghost_move_self_cert_valid q Mt1 Mt2:
    ✓ (moveSMain q Mt1 ⋅ certS Mt2) → Mt2 ⊆ Mt1.
  Proof.
    rewrite -auth_frag_op pair_op right_id.
    move => /auth_valid_discrete /= [? /=].
    rewrite -cmra_assoc -auth_frag_op.
    move => /auth_valid_discrete_2 [/latT_included].
    rewrite lat_op_join'. move => Le _.
    etrans; last apply Le. by apply lat_join_sqsubseteq_r.
  Qed.

  Lemma StrMoves_Auth_agree γ st Mt Dt q Mt':
    StrongAuth γ st Mt Dt ∗ StrMoves γ q Mt' -∗ ⌜Mt = Mt'⌝.
  Proof.
    rewrite /StrongAuth /StrMoves -embed_sep -own_op.
    iIntros "own". iDestruct (own_valid with "own") as %VALID. iPureIntro.
    move : VALID => [/=_ [/= ]]. rewrite pair_op.
    move => [/= /arc_ghost_move_self_main_valid //].
  Qed.

  Lemma StrMoves_Cert_include γ q Mt Mt':
    StrMoves γ q Mt ∗ StrMoveCertS γ Mt' -∗ ⌜Mt' ⊆ Mt⌝.
  Proof.
    rewrite /StrMoves /StrMoveCertS -embed_sep -own_op.
    iIntros "own". iDestruct (own_valid with "own") as %VALID. iPureIntro.
    move :VALID => [/= _ [/= ]]. rewrite pair_op.
    move => [/= /arc_ghost_move_self_cert_valid //].
  Qed.

  Lemma WkMoves_Auth_agree γ st Mt Ut q Mt':
    WeakAuth γ st Mt Ut ∗ WkMoves γ q Mt' -∗ ⌜Mt = Mt'⌝.
  Proof.
    rewrite /WeakAuth /WkMoves -embed_sep -own_op.
    iIntros "own". iDestruct (own_valid with "own") as %VALID. iPureIntro.
    move : VALID => [/=_ [/= _ ]]. rewrite pair_op.
    move => [/= /arc_ghost_move_self_main_valid //].
  Qed.

  Lemma WkMoves_Cert_include γ q Mt Mt':
    WkMoves γ q Mt ∗ WkMoveCertS γ Mt' -∗ ⌜Mt' ⊆ Mt⌝.
  Proof.
    rewrite /WkMoves /WkMoveCertS -embed_sep -own_op.
    iIntros "own". iDestruct (own_valid with "own") as %VALID. iPureIntro.
    move :VALID => [/= _ [/= _ ]]. rewrite pair_op.
    move => [/= /arc_ghost_move_self_cert_valid //].
  Qed.

  Lemma StrMoves_update γ st Mt Dt Mt' (Ext: Mt ⊆ Mt'):
    StrongAuth γ st Mt Dt ∗ StrMoves γ 1%Qp Mt ==∗
      StrongAuth γ st Mt' Dt ∗ StrMoves γ 1%Qp Mt' ∗ StrMoveCertS γ Mt'.
  Proof.
    rewrite /StrongAuth /StrMoves /StrMoveCertS.
    rewrite -3!embed_sep -3!own_op. iIntros "own".
    iMod (own_update with "own") as "$"; [|done].
    apply prod_update; [done|]. simpl.
    apply prod_update; [|rewrite /= !right_id_L //].
    setoid_rewrite pair_op. rewrite /=.
    apply prod_update; [|rewrite /= 3!right_id_L //].
    rewrite /= -auth_frag_op pair_op right_id.
    rewrite -cmra_assoc -auth_frag_op lat_op_join' lat_join_idem_L.
    apply auth_update, prod_local_update_2.
    apply auth_local_update; [|by apply latT_included|done].
    by apply latT_local_unit_update.
  Qed.

  Lemma WkMoves_update γ st Mt Ut Mt' (Ext: Mt ⊆ Mt'):
    WeakAuth γ st Mt Ut ∗ WkMoves γ 1%Qp Mt ==∗
      WeakAuth γ st Mt' Ut ∗ WkMoves γ 1%Qp Mt' ∗ WkMoveCertS γ Mt'.
  Proof.
    rewrite /WeakAuth /WkMoves /WkMoveCertS.
    rewrite -3!embed_sep -3!own_op. iIntros "own".
    iMod (own_update with "own") as "$"; [|done].
    apply prod_update; [done|]. simpl.
    apply prod_update; [rewrite /= !right_id_L //|].
    setoid_rewrite pair_op. rewrite /=.
    apply prod_update; [|rewrite /= 3!right_id_L //].
    rewrite /= -auth_frag_op pair_op right_id.
    rewrite -cmra_assoc -auth_frag_op lat_op_join' lat_join_idem_L.
    apply auth_update, prod_local_update_2.
    apply auth_local_update; [|by apply latT_included|done].
    by apply latT_local_unit_update.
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

  Lemma StrDowns_Auth_agree γ st Mt Dt Dt':
    StrongAuth γ st Mt Dt ∗ StrDowns γ 1%Qp Dt' -∗ ⌜Dt = Dt'⌝.
  Proof.
    rewrite /StrongAuth /StrDowns -embed_sep -own_op.
    iIntros "own". iDestruct (own_valid with "own") as %VALID. iPureIntro.
    move : VALID => [/=_ [/= ]]. rewrite pair_op.
    move => [/= _ /arc_ghost_move_other_main_valid //].
  Qed.

  Lemma StrAuth_DownCert_include γ st Mt Dt Dt':
    StrongAuth γ st Mt Dt ∗ StrDownCertS γ Dt' -∗ ⌜Dt' ⊆ Dt⌝.
  Proof.
    rewrite /StrongAuth /StrDownCertS -embed_sep -own_op.
    iIntros "own". iDestruct (own_valid with "own") as %VALID. iPureIntro.
    move :VALID => [/= _ [/= ]]. rewrite pair_op.
    move => [/= _ /arc_ghost_move_other_cert_valid //].
  Qed.

  Lemma WkUps_Auth_agree γ st Mt Ut Ut':
    WeakAuth γ st Mt Ut ∗ WkUps γ 1%Qp Ut' -∗ ⌜Ut = Ut'⌝.
  Proof.
    rewrite /WeakAuth /WkUps -embed_sep -own_op.
    iIntros "own". iDestruct (own_valid with "own") as %VALID. iPureIntro.
    move : VALID => [/=_ [/= _ ]]. rewrite pair_op.
    move => [/= _ /arc_ghost_move_other_main_valid //].
  Qed.

  Lemma WkAuth_UpCert_include γ st Mt Ut Ut':
    WeakAuth γ st Mt Ut ∗ WkUpCertS γ Ut' -∗ ⌜Ut' ⊆ Ut⌝.
  Proof.
    rewrite /WeakAuth /WkUpCertS -embed_sep -own_op.
    iIntros "own". iDestruct (own_valid with "own") as %VALID. iPureIntro.
    move :VALID => [/= _ [/= _ ]]. rewrite pair_op.
    move => [/= _ /arc_ghost_move_other_cert_valid //].
  Qed.

  Lemma StrDowns_update γ st Mt Dt1 Dt2 Dt' q :
    StrongAuth γ st Mt Dt1 ∗ StrDowns γ q Dt2 ==∗
      StrongAuth γ st Mt (Dt1 ⊔ Dt') ∗ StrDowns γ q (Dt2 ⊔ Dt') ∗ StrDownCertS γ Dt'.
  Proof.
    rewrite /StrongAuth /StrDowns /StrDownCertS.
    rewrite -3!embed_sep -3!own_op. iIntros "own".
    iMod (own_update with "own") as "$"; [|done].
    apply prod_update; [done|]. simpl.
    apply prod_update; [|rewrite /= !right_id_L //].
    setoid_rewrite pair_op. rewrite /=.
    apply prod_update; [rewrite /= 3!right_id_L //|].
    rewrite /= 2!pair_op /= 2!right_id_L left_id_L. rewrite -2!lat_op_join'.
    apply prod_update; simpl.
    - apply auth_update, option_local_update, prod_local_update_2.
      rewrite (cmra_comm_L (to_latT Dt1)) (cmra_comm_L (to_latT Dt2)).
      by apply op_local_update_discrete.
    - apply auth_update_alloc.
      rewrite cmra_comm_L -{2}(right_id_L ε op (to_latT Dt')).
      by apply op_local_update_discrete.
  Qed.

  Lemma WkUps_update γ st Mt Ut1 Ut2 Ut' q :
    WeakAuth γ st Mt Ut1 ∗ WkUps γ q Ut2 ==∗
      WeakAuth γ st Mt (Ut1 ⊔ Ut') ∗ WkUps γ q (Ut2 ⊔ Ut') ∗ WkUpCertS γ Ut'.
  Proof.
    rewrite /WeakAuth /WkUps /WkUpCertS.
    rewrite -3!embed_sep -3!own_op. iIntros "own".
    iMod (own_update with "own") as "$"; [|done].
    apply prod_update; [done|]. simpl.
    apply prod_update; [rewrite /= !right_id_L //|].
    setoid_rewrite pair_op. rewrite /=.
    apply prod_update; [rewrite /= 3!right_id_L //|].
    rewrite /= 2!pair_op /= 2!right_id_L left_id_L. rewrite -2!lat_op_join'.
    apply prod_update; simpl.
    - apply auth_update, option_local_update, prod_local_update_2.
      rewrite (cmra_comm_L (to_latT Ut1)) (cmra_comm_L (to_latT Ut2)).
      by apply op_local_update_discrete.
    - apply auth_update_alloc.
      rewrite cmra_comm_L -{2}(right_id_L ε op (to_latT Ut')).
      by apply op_local_update_discrete.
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

  Definition WkResources lw ls t v γ γs γsw q Mt Ut :=
    (* writer permission and remaining reader permission *)
    (GPS_SWSharedReader lw t () v (q/2)%Qp γ ∗
    (* I have seen all my moves  --- γ *)
    WkMoves γsw q Mt ∗ SeenActs γ lw Mt ∗
    (* I have seen all upgrades by strong that I'm involved in --- γs *)
    WkUps γsw q Ut ∗ SeenActs γs ls Ut)%I.

  Definition weak_interp ls γs γsw : interpC Σ unitProtocol :=
    (λ pb lw γ t _ v, ∃ st, ⌜v = #(Z_of_arcweak_st st)⌝ ∗
       if pb
       (* Full interp *)
       then ∃ Mt Ut,
            (* the weak state st, the move authority Mt, the upgrade authority Ut *)
            WeakAuth γsw st Mt Ut ∗
            match st return _ with
            | (None, None) => (* nothing *) True
            | (Some qs, None) => ⌜qs = 1%Qp⌝ ∗ (* some strongs, no weak *)
                (* weak resources are returned *)
                WkResources lw ls t v γ γs γsw 1%Qp Mt Ut
            | (None, Some (Cinl (q, n))) => (* no strong, n weaks *)
                P2 ∗
                (* strong resources *)
                (∃ ts, GPS_SWRawWriter ls ts () #0 γs) ∗
                (∃ t' v', GPS_SWSharedReader lw t' () v' (1/2)%Qp γ) ∗
                (* remaining weak resources *)
                GPS_SWSharedWriter lw t () v γ ∗
                (∃ q' Ut', ⌜(q + q')%Qp = 1%Qp⌝ ∗
                            WkResources lw ls t v γ γs γsw q' Mt Ut')
            | (Some qs, Some (Cinl (q, n))) => ⌜qs = 1%Qp⌝ ∗ (* some strongs, n weaks *)
                GPS_SWSharedWriter lw t () v γ ∗
                (∃ q' Ut', ⌜(q + q')%Qp = 1%Qp⌝ ∗
                            WkResources lw ls t v γ γs γsw q' Mt Ut')
            | (Some qs, Some _) => ⌜qs = 1%Qp⌝ (* locked, no clue *)
            | (None, Some _) => True (* locked, no clue *)
            end
       (* Read interp *)
       else (∃ t' : time, ⌜(t < t')%Qc⌝ ∗
            match st with
            | (Some _, None) | (None, Some (Cinl (_, 1%positive))) =>
                (* move from 1 *)
                WkMoveCert γ t' ∨ StrDownCert γ t'
            | _ => True
            end)
    )%I.

  Let weak_noCAS : loc → gname → Qp → unitProtocol → val → vProp :=
    (λ _ _ _ _ v, ⌜v = #(-1)⌝)%I.

  Definition StrResources lw ls t v γ γw γsw q Mt Dt :=
    (* writer permission and remaining reader permission *)
    (GPS_SWSharedReader ls t () v q γ ∗
    (* I have seen all my moves  --- γ *)
    StrMoves γsw q Mt ∗ SeenActs γ ls Mt ∗
    (* I have seen all downgrads by weak that I'm involved in --- γs *)
    StrDowns γsw q Dt ∗ SeenActs γw lw Dt ∗
    (* weak resources I need to keep to use weak *)
    agown γsw (awk_n ((Some q, ε))) ∗
    (∃ t' v', GPS_SWSharedReader lw t' () v' (q/2)%Qp γw))%I.

  Definition strong_interp lw γw γsw: interpC Σ unitProtocol :=
    (λ pb ls γ t _ v, ∃ st, ⌜v = #(Z_of_arcstrong_st st)⌝ ∗
      if pb
       (* Full interp *)
       then ∃ Mt Dt,
            (* the strong state st, the move authority Mt, the downgrade authority Dt *)
            StrongAuth γsw st Mt Dt ∗
            match st return _ with
            | None => (* nothing *) True
            | Some (q, n) => (* n strongs *)
                GPS_SWSharedWriter ls t () v γ ∗ ∃ q' Dt', ⌜(q + q')%Qp = 1%Qp⌝ ∗
                P1 q' ∗
                StrResources lw ls t v γ γw γsw q' Mt Dt'
            end
       (* Read interp *)
       else (∃ t' : time, ⌜(t < t')%Qc⌝ ∗
            match st with
            | Some (_, 1%positive) =>
                (* move from 1 *)
                StrMoveCert γ t' ∨ WkUpCert γ t'
            | _ => True
            end)
    )%I.

  Let strong_noCAS : loc → gname → Qp → unitProtocol → val → vProp :=
    (λ _ _ _ _ v, ⌜v = #0⌝)%I.

  Definition strong_arc q ls lw γs γw γsw : vProp :=
    (∃ t v Mt Dt, StrResources lw ls t v γs γw γsw q Mt Dt)%I.

  Definition weak_arc q ls lw γs γw γsw : vProp :=
    (∃ t v Mt Ut, WkResources lw ls t v γw γs γsw q Mt Ut)%I.

  Global Instance strong_arc_timeless: Timeless (strong_arc q ls lw γs γw γsw) := _.
  Global Instance weak_tok_timeless: Timeless (weak_arc q ls lw γs γw γsw) := _.

  Definition strong_arc_acc ls lw γs γw γsw P E : vProp :=
    (□ (P ={E,∅}=∗ ∃ q, strong_arc q ls lw γs γw γsw ∗
                       (strong_arc q ls lw γs γw γsw ={∅,E}=∗ P)))%I.

  Definition weak_arc_acc ls lw γs γw γsw P E : vProp :=
    (□ (P ={E,∅}=∗ ∃ q, weak_arc q ls lw γs γw γsw ∗
                       (weak_arc q ls lw γs γw γsw ={∅,E}=∗ P)))%I.

  Definition arc_inv γs γw γsw (l : loc) : iProp Σ :=
    ((∃ V, GPS_INV (strong_interp (l >> 1) γw γsw) l strong_noCAS γs V) ∗
     (∃ V, GPS_INV (weak_interp l γs γsw) (l >> 1) weak_noCAS γw V))%I.

  Definition is_arc γs γw γsw l : vProp :=
    ⎡ inv N (arc_inv γs γw γsw l) ⎤%I.

  Global Instance is_arc_persistent : Persistent (is_arc γs γw γsw l) := _.

End ArcInv.

Section arc.
  (* P1 is the thing that is shared by strong reference owners (in practice,
     this is the lifetime token), and P2 is the thing that is owned by the
     protocol when only weak references are left (in practice, P2 is the
     ownership of the underlying memory incl. deallocation). *)
  Context `{noprolG Σ, arcG Σ}
          (P1 : Qp → vProp Σ) {HP1:Fractional P1} (P2 : vProp Σ) (N : namespace).
  Local Notation vProp := (vProp Σ).

  Instance P1_AsFractional q : AsFractional (P1 q) P1 q.
  Proof using HP1. done. Qed.

  Global Instance arc_inv_ne n :
    Proper (pointwise_relation _ (dist n) ==> dist n ==>
                                 eq ==> eq ==> eq ==> eq ==> dist n) arc_inv.
  Proof.
    move => ??????????????????. subst.
    apply bi.sep_ne; apply bi.exist_ne => ?; apply GPS_INV_ne.
    - move => b ?????. apply bi.exist_ne => st.
      apply bi.sep_ne; [done|]. destruct b; [|done].
      do 2 apply bi.exist_ne => ?. apply bi.sep_ne; [done|].
      destruct st as [[]|]; [|done]. solve_proper.
    - move => b ?????. apply bi.exist_ne => st.
      apply bi.sep_ne; [done|]. destruct b; [|done].
      do 2 apply bi.exist_ne => ?. apply bi.sep_ne; [done|].
      destruct st as [[|] [[[]| |]|]]; simpl; try done.
      solve_proper.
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

  Lemma create_strong E l :
    l ↦ #1 -∗ (l >> 1) ↦ #1 -∗ P1 1%Qp ={E}=∗
      ∃ γs γw γsw q, is_arc P1 P2 N γs γw γsw l ∗ P1 q ∗
                     strong_arc q l (l >> 1) γs γw γsw .
  Proof using HP1.
    iIntros "Hl1 Hl2 [HP1 HP1']".
    set stS : strong_stUR := Some ((1/2)%Qp, xH).
    set stW : weak_stUR   := (Some 1%Qp, None).
    iAssert (|==> ∃ γ, StrongAuth γ stS ∅ ∅ ∗ WeakAuth γ stW ∅ ∅ ∗
                       StrMoves γ 1%Qp ∅ ∗ StrDowns γ 1%Qp ∅ ∗
                       WkMoves γ 1%Qp ∅ ∗ WkUps γ 1%Qp ∅ ∗
                       ⎡ own γ ((ε, ◯ ((Some 1%Qp, ε)), ε) : arcUR) ⎤)%I as ">Own".
    { rewrite /StrongAuth /WeakAuth /StrMoves /StrDowns /WkMoves /WkUps.
      do 6 setoid_rewrite <- embed_sep. do 6 setoid_rewrite <- own_op.
      iMod own_alloc as (γ) "?"; last by iExists γ.
      do 2 setoid_rewrite pair_op. rewrite pair_op /= 15!left_id_L 2!right_id_L.
      do 2 setoid_rewrite pair_op. rewrite /= pair_op 2!left_id_L /= right_id_L.
      rewrite pair_op right_id_L. split; [split|split; split]; simpl.
      - apply auth_valid_discrete. split; [apply option_included; by left|done].
      - done.
      - by apply auth_valid_discrete_2.
      - done.
      - by apply auth_valid_discrete_2.
      - done. }
    iDestruct "Own" as (γsw) "(SA & WA & SM & SD & WM & WU & S)".
    set Qs : Qp → gname → vProp := (λ t γ, True)%I.
    (*
    strong_interp
    iMod (own_alloc ((● (Some $ Cinl ((1/2)%Qp, xH, None), O) ⋅
                      ◯ (Some $ Cinl ((1/2)%Qp, xH, None), O))))
      as (γ) "[H● H◯]"; first done.
    iExists _, _. iFrame. iApply inv_alloc. iExists _. iFrame. iExists _. iFrame.
    rewrite Qp_div_2. auto. *)
  Abort.

  Lemma create_weak E l :
    l ↦ #0 -∗ (l >> 1) ↦ #1 -∗ P2 ={E}=∗
      ∃ γs γw γsw q, is_arc P1 P2 N γs γw γsw l ∗
                     weak_arc q l (l >> 1) γs γw γsw.
  Proof.
  Abort.

End arc.

Typeclasses Opaque is_arc strong_arc weak_arc.
