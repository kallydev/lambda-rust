From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth csum frac agree.
From iris.bi Require Import fractional.
From lrust.lifetime Require Import at_borrow.
From lrust.typing Require Import typing.
From gpfsl.gps Require Import middleware protocols.
Set Default Proof Using "Type".

Definition rwlock_stR :=
  optionUR (csumR (exclR unitC) (prodR (prodR (agreeR lftC) fracR) positiveR)).
Class rwlockG Σ := RwLockG {
  rwlock_stateG :> inG Σ (authR rwlock_stR);
  rwlock_gpsG :> gpsG Σ unitProtocol;
  rwlock_gpsExAgG :> gpsExAgG Σ;
}.
Definition rwlockΣ : gFunctors :=
#[GFunctor (authR rwlock_stR);gpsΣ unitProtocol; GFunctor (agreeR (leibnizC Qp))].
Instance subG_rwlockΣ {Σ} : subG rwlockΣ Σ → rwlockG Σ.
Proof. solve_inG. Qed.

Definition Z_of_rwlock_st (st : rwlock_stR) : Z :=
  match st with
  | None => 0
  | Some (Cinr (_, _, n)) => Zpos n
  | Some _ => -1
  end.

Definition reading_st (q : frac) (ν : lft) : rwlock_stR :=
  Some (Cinr (to_agree ν, q, xH)).
Definition writing_st : rwlock_stR :=
  Some (Cinl (Excl ())).

Lemma rwlock_st_positive (st : rwlock_stR) :
  0 < Z_of_rwlock_st st
  → ∃ v (q: frac) (n: positive), st = Some (Cinr (v, q, n)).
Proof.
  destruct st as [[|[[v q] n] |]| ]; simpl; [omega| |omega..].
  move => ?. by do 3 eexists.
Qed.

Definition rwlockN := lrustN .@ "rwlock".

Section rwlock_inv.
  Context `{typeG Σ, rwlockG Σ}.
  Local Notation vProp := (vProp Σ).

  Definition rwlock_interp (γs: gname) tid (α : lft) ty
    : interpC Σ unitProtocol :=
    (λ pb l _ _ vs, ∃ st, ⌜vs = #(Z_of_rwlock_st st)⌝ ∗
       if pb
       then (match st return _ with
            | None => (* Not locked. *)
                ⎡ own γs (● st) ⎤ ∗ &{α}((l +ₗ 1) ↦∗: ty.(ty_own) tid)
            | Some (Cinr (agν, q, n)) => (* Locked for read. *)
                ⎡ own γs (● st) ⎤ ∗
                ∃ (ν : lft) q', agν ≡ to_agree ν ∗
                        □ (1.[ν] ={↑lftN ∪ ↑histN,↑histN}▷=∗ [†ν]) ∗
                        ([†ν] ={↑lftN ∪ ↑histN}=∗ &{α}((l +ₗ 1) ↦∗: ty.(ty_own) tid)) ∗
                        ty.(ty_shr) (α ⊓ ν) tid (l +ₗ 1) ∗
                        ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν]
            | _ => (* Locked for write. *) True
            end)
       else True)%I.

  Definition rwlock_proto_inv l (γ γs: gname) tid α ty : vProp :=
    (GPS_PPInv (rwlock_interp γs tid α ty) l γ)%I.
  Definition rwlock_proto_lc l (γ: gname) : vProp :=
    (∃ v, GPS_PPRaw l () v γ)%I.

  Lemma rwlock_proto_create l q tid α ty E (SUB: lftE ⊆ E):
    ⎡ lft_ctx ⎤ -∗
    (q / 2).[α] -∗
    &{α} ((l +ₗ 1) ↦∗{1}: ty_own ty tid)%I -∗
    ▷ (∃ n : Z, l ↦{1} #n ∗ ⌜-1 ≤ n⌝) ={E}=∗
    (q / 2).[α] ∗ (∃ γ γs, rwlock_proto_lc l γ ∗ ▷ rwlock_proto_inv l γ γs tid α ty).
  Proof.
    iIntros "#LFT Htok Hvl H".
    iDestruct "H" as ([|n|[]]) "[>Hn >%]"; try lia.
    - iFrame. iMod (own_alloc (● None)) as (γs) "Hst". done.
      iMod (GPS_PPRaw_Init_vs (rwlock_interp γs tid α ty) _ true _ ()
              with "Hn [Hvl Hst]") as (γ) "[lc inv]".
      { iIntros (?). rewrite /rwlock_interp /=.
        iSplitR ""; iExists None; [|done]. iSplit; [done|]. iFrame. }
      iExists γ, γs. iFrame. by iExists _.
    - iMod (lft_create with "LFT") as (ν) "[[Htok1 Htok2] #Hhν]". done.
      iMod (own_alloc (● Some (Cinr (to_agree ν, (1/2)%Qp, n)))) as (γs) "Hst".
      { by apply auth_auth_valid. }
      iMod (rebor _ _ (α ⊓ ν) with "LFT [] Hvl") as "[Hvl Hh]". done.
      { iApply lft_intersect_incl_l. }
      iDestruct (lft_intersect_acc with "Htok Htok1") as (q') "[Htok Hclose]".
      iMod (ty_share with "LFT Hvl Htok") as "[Hshr Htok]". done.
      iDestruct ("Hclose" with "Htok") as "[$ Htok]".
      iMod (GPS_PPRaw_Init_vs (rwlock_interp γs tid α ty) _ true _ ()
              with "Hn [-]") as (γ) "[lc inv]".
      { iIntros (?). rewrite /rwlock_interp /=.
        iSplitR ""; iExists (Some (Cinr (to_agree ν, (1/2)%Qp, n))); [|done].
        iSplit; [done|]. iFrame "Hst".
        iExists _, _. iIntros "{$Hshr}".
        iSplitR; first by auto. iFrame "Htok2 Hhν".
        rewrite Qp_div_2.  iSplitL; last by auto.
        iIntros "!> Hν". iDestruct (lft_tok_dead with "Htok Hν") as "[]". }
      iExists γ, γs. iFrame. by iExists _.
    - iMod (own_alloc (● writing_st)) as (γs) "Hst". { by apply auth_auth_valid. }
      iFrame "Htok".
      iMod (GPS_PPRaw_Init_vs (rwlock_interp γs tid α ty) _ true _ ()
              with "Hn []") as (γ) "[lc inv]".
      { iIntros (?). rewrite /rwlock_interp /=.
        iSplitR ""; iExists writing_st; done. }
      iExists γ, γs. iFrame. by iExists _.
  Qed.

  Lemma rwlock_proto_destroy b l γ γs tid α ty :
    ⎡ hist_inv ⎤ -∗ ▷?b rwlock_proto_inv l γ γs tid α ty
    ={↑histN}=∗ ∃ (z : Z), l ↦ #z ∗ ⌜-1 ≤ z⌝.
  Proof.
    iIntros "#hInv inv".
    iMod (GPS_PPInv_dealloc with "hInv inv") as (s v) "(Hl & F & _)"; [done|].
    iDestruct "F" as (st) "[>% _]". subst v. iExists _. iFrame "Hl".
    iPureIntro. destruct st as [[|[[??] n] |]| ]; simpl; try omega. lia.
  Qed.

  Global Instance rwlock_proto_inv_type_ne n l γ γs tid α :
    Proper (type_dist2 n ==> dist n) (rwlock_proto_inv l γ γs tid α).
  Proof.
    move => ???. apply GPS_PPInv_ne.
    solve_proper_core
      ltac:(fun _ => exact: type_dist2_S || f_type_equiv || f_contractive || f_equiv).
  Qed.

  Global Instance rwlock_proto_inv_ne l γ γs tid α :
    NonExpansive (rwlock_proto_inv l γ γs tid α).
  Proof.
    intros n ???. eapply rwlock_proto_inv_type_ne, type_dist_dist2. done.
  Qed.
  (*
  Lemma rwlock_proto_inv_proper E L ty1 ty2 q :
    eqtype E L ty1 ty2 →
    llctx_interp L q -∗ ∀ l γ γs tid α, □ (elctx_interp E -∗
    rwlock_proto_inv l γ γs tid α ty1 -∗ rwlock_proto_inv l γ γs tid α ty2).
  Proof.
    (* TODO : this proof is essentially [solve_proper], but within the logic.
              It would easily gain from some automation. *)
    rewrite eqtype_unfold. iIntros (Hty) "HL".
    iDestruct (Hty with "HL") as "#Hty". iIntros "* !# #HE H".
    iDestruct ("Hty" with "HE") as "(% & #Hown & #Hshr)".
    iAssert (□ (&{α}((l +ₗ 1) ↦∗: ty_own ty1 tid) -∗
                &{α}((l +ₗ 1) ↦∗: ty_own ty2 tid)))%I as "#Hb".
    { iIntros "!# H". iApply bor_iff; last done.
      iIntros "!>!#"; iSplit; iDestruct 1 as (vl) "[Hf H]"; iExists vl;
      iFrame; by iApply "Hown". }
    iDestruct "H" as (st) "H"; iExists st;
      iDestruct "H" as "($&$&H)"; destruct st as [[|[[agν ?]?]|]|]; try done;
      last by iApply "Hb".
    iDestruct "H" as (ν q') "(Hag & #Hend & Hh & ? & ? & ?)". iExists ν, q'.
    iFrame. iSplitR. done. iSplitL "Hh"; last by iApply "Hshr".
    iIntros "Hν". iApply "Hb". iApply ("Hh" with "Hν").
  Qed. *)
End rwlock_inv.

Section rwlock.
  Context `{typeG Σ, rwlockG Σ}.

  (* Original Rust type (we ignore poisoning):
     pub struct RwLock<T: ?Sized> {
         inner: Box<sys::RWLock>,
         poison: poison::Flag,
         data: UnsafeCell<T>,
     }
  *)

  Program Definition rwlock (ty : type) :=
    {| ty_size := S ty.(ty_size);
       ty_own tid vl :=
         (⎡ hist_inv ⎤ ∗ match vl return _ with
                         | #(LitInt z) :: vl' => ⌜-1 ≤ z⌝ ∗ ty.(ty_own) tid vl'
                         | _ => False
                         end)%I;
       ty_shr κ tid l :=
        (∃ α, κ ⊑ α
          ∗ ∃ γ γs, rwlock_proto_lc l γ
                    ∗ &at{α,rwlockN}(rwlock_proto_inv l γ γs tid α ty))%I |}.
  Next Obligation.
    iIntros (??[|[[]|]]); try iIntros "[? []]". rewrite ty_size_eq.
    iIntros "[_ [_ %]] !% /=". congruence.
  Qed.
  Next Obligation.
    iIntros (ty E κ l tid q ?) "#LFT Hb Htok".
    iMod (bor_acc_cons with "LFT Hb Htok") as "[H Hclose]". done.
    iDestruct "H" as ([|[[| |n]|]vl]) "[H↦ [#hInv H]]"; try iDestruct "H" as ">[]".
    iDestruct "H" as "[>% Hown]".
    iMod ("Hclose" $! ((∃ n:Z, l ↦ #n ∗ ⌜-1 ≤ n⌝) ∗
            (l +ₗ 1) ↦∗: ty.(ty_own) tid) with "[] [-]")%I as "[H [Htok Htok']]".
    { iIntros "!> [Hn Hvl] !>". iDestruct "Hn" as (n') "[Hn >%]".
      iDestruct "Hvl" as (vl') "[H↦ Hvl]".
      iExists (#n'::vl'). rewrite heap_mapsto_vec_cons. iFrame "∗% hInv". }
    { iNext. rewrite heap_mapsto_vec_cons. iDestruct "H↦" as "[Hn Hvl]".
      iSplitL "Hn"; [eauto|iExists _; iFrame]. }
    iMod (bor_sep with "LFT H") as "[Hn Hvl]". done.
    iMod (bor_acc_cons with "LFT Hn Htok") as "[H Hclose]". done.
    iAssert ((q / 2).[κ] ∗ ∃ γ γs, rwlock_proto_lc l γ
                      ∗ ▷ rwlock_proto_inv l γ γs tid κ ty)%I with "[> -Hclose]"
      as "[$ HQ]"; last first.
    { iDestruct "HQ" as (γ γs) "[lc HQ]".
       iMod ("Hclose" with "[] HQ") as "[Hb $]".
      - iIntros "!> H".
        iMod (rwlock_proto_destroy true with "hInv H") as (n') "[Hl ?]".
        iExists _. by iFrame.
      - iExists κ. iSplitR. by iApply lft_incl_refl.
        iExists γ, γs. iFrame "lc". iApply bor_share; try done.
        solve_ndisj. }
    by iApply (rwlock_proto_create with "LFT Htok' Hvl H").
  Qed.
  Next Obligation.
    iIntros (?????) "#Hκ H". iDestruct "H" as (α) "[#??]".
    iExists _. iFrame. iApply lft_incl_trans; auto.
  Qed.

  Global Instance rwlock_wf ty `{!TyWf ty} : TyWf (rwlock ty) :=
    { ty_lfts := ty.(ty_lfts); ty_wf_E := ty.(ty_wf_E) }.

  Global Instance rwlock_type_ne : TypeNonExpansive rwlock.
  Proof.
    constructor;
      solve_proper_core ltac:(fun _ => exact: type_dist2_S || (eapply rwlock_proto_inv_type_ne; try reflexivity) ||
                                              f_type_equiv || f_contractive || f_equiv).
  Qed.

  Global Instance rwlock_ne : NonExpansive rwlock.
  Proof.
    constructor; solve_proper_core ltac:(fun _ => (eapply ty_size_ne; try reflexivity) || f_equiv).
  Qed.

  (* 
  Global Instance rwlock_mono E L : Proper (eqtype E L ==> subtype E L) rwlock.
  Proof.
    (* TODO : this proof is essentially [solve_proper], but within the logic.
              It would easily gain from some automation. *)
    iIntros (ty1 ty2 EQ qL) "HL". generalize EQ. rewrite eqtype_unfold=>EQ'.
    iDestruct (EQ' with "HL") as "#EQ'".
    iDestruct (rwlock_inv_proper with "HL") as "#Hty1ty2"; first done.
    iDestruct (rwlock_inv_proper with "HL") as "#Hty2ty1"; first by symmetry.
    iIntros "!# #HE". iDestruct ("EQ'" with "HE") as "(% & #Hown & #Hshr)".
    iSplit; [|iSplit; iIntros "!# * H"].
    - iPureIntro. simpl. congruence.
    - destruct vl as [|[[]|]]; try done. iDestruct "H" as "[$ H]". by iApply "Hown".
    - iDestruct "H" as (a γ) "[Ha H]". iExists a, γ. iFrame.
      iApply at_bor_iff; last done. iSplit; iIntros "!>!# H".
      by iApply "Hty1ty2". by iApply "Hty2ty1".
  Qed.
  Lemma rwlock_mono' E L ty1 ty2 :
    eqtype E L ty1 ty2 → subtype E L (rwlock ty1) (rwlock ty2).
  Proof. eapply rwlock_mono. Qed.
  Global Instance rwlock_proper E L : Proper (eqtype E L ==> eqtype E L) rwlock.
  Proof. by split; apply rwlock_mono. Qed.
  Lemma rwlock_proper' E L ty1 ty2 :
    eqtype E L ty1 ty2 → eqtype E L (rwlock ty1) (rwlock ty2).
  Proof. eapply rwlock_proper. Qed. *)

  (* Apparently, we don't need to require ty to be sync,
     contrarily to Rust's implementation. *)
  Global Instance rwlock_send :
    Send ty → Send (rwlock ty).
  Proof. move=>????[|[[]|]]//=??. iIntros "[$[$?]]". by iApply send_change_tid. Qed.

  Global Instance rwlock_sync :
    Send ty → Sync ty → Sync (rwlock ty).
  Proof.
    move=>???????/=. apply bi.exist_mono=>?. apply bi.sep_mono_r.
    do 2 apply bi.exist_mono=>?. apply bi.sep_mono_r.
    iApply at_bor_iff. iIntros "!> !#". iApply bi.equiv_iff.
    apply uPred.exist_proper=>?; do 7 f_equiv; first do 7 f_equiv.
    - do 5 f_equiv. apply uPred.equiv_spec; split; iApply send_change_tid.
    - apply uPred.equiv_spec; split; iApply sync_change_tid.
    - apply uPred.equiv_spec; split; iApply send_change_tid.
  Qed.
End rwlock.

Hint Resolve rwlock_mono' rwlock_proper' : lrust_typing.
