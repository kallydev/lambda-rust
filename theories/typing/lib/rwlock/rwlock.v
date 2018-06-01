From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth csum frac agree.
From iris.bi Require Import fractional.
From lrust.lifetime Require Import at_borrow.
From lrust.typing Require Import typing.
From gpfsl.gps Require Import middleware protocols.
Set Default Proof Using "Type".

Definition rwlock_st := option (() + lft * frac * positive).

Definition rwlock_stR :=
  optionUR (csumR (exclR unitC) (prodR (prodR (agreeR lftC) fracR) positiveR)).
Definition rwlock_stAgreeR :=
  optionR (prodR fracR (agreeR (leibnizC rwlock_st))).
Definition rwlockR :=
  prodR (authR rwlock_stR) rwlock_stAgreeR.
Class rwlockG Σ := RwLockG {
  rwlock_stateG :> inG Σ rwlockR ;
  rwlock_gpsG :> gpsG Σ unitProtocol;
  rwlock_gpsExAgG :> gpsExAgG Σ;
}.

Definition rwlockΣ : gFunctors :=
  #[GFunctor rwlockR; gpsΣ unitProtocol; GFunctor (agreeR (leibnizC Qp))].
Instance subG_rwlockΣ {Σ} : subG rwlockΣ Σ → rwlockG Σ.
Proof. solve_inG. Qed.

Definition rwlock_to_st (st : rwlock_st) : rwlock_stR :=
  match st with
  | None => None
  | Some (inr (ν, q, n)) => Some (Cinr (to_agree ν, q, n))
  | Some (inl _) => Some (Cinl (Excl ()))
  end.

Definition Z_of_rwlock_st (st : rwlock_st) : Z :=
  match st with
  | None => 0
  | Some (inr (_, _, n)) => Zpos n
  | Some _ => -1
  end.

Definition rwlockN := lrustN .@ "rwlock".

Section rwlock_inv.
  Context `{typeG Σ, rwlockG Σ}.
  Local Notation vProp := (vProp Σ).

  Definition reading_st (q : frac) (ν : lft) γs : vProp :=
    ⎡ own γs (◯ (rwlock_to_st $ Some $ inr (ν, q, xH)), None) ⎤%I.
  Definition writing_st γs: vProp :=
    ⎡ own γs (◯ (rwlock_to_st $ Some $ inl ()), None) ⎤%I.
  Definition main_st st γs: vProp :=
    ⎡ own γs ((● (rwlock_to_st st), Some ((1/2)%Qp, to_agree st)) : rwlockR) ⎤%I.
  Definition sub_st (st: rwlock_st) γs : vProp :=
    ⎡ own γs ((ε, Some ((1/2)%Qp, to_agree st)) : rwlockR) ⎤%I.

  Definition rwlock_interp
    (γs: gname) (α : lft) (tyOwn: list val → vProp) (tyShr: lft → loc → vProp)
    : interpC Σ unitProtocol :=
    (λ pb l _ _ vs, ∃ st, ⌜vs = #(Z_of_rwlock_st st)⌝ ∗
       if pb
       then match st return _ with
            | None => (* Not locked. *)
                  sub_st st γs ∗
                  &{α}((l +ₗ 1) ↦∗: tyOwn)
            | Some (inr (ν, q, n)) => (* Locked for read. *)
                  sub_st st γs ∗
                ∃ q', □ (1.[ν] ={↑lftN ∪ ↑histN,↑histN}▷=∗ [†ν]) ∗
                    ([†ν] ={↑lftN ∪ ↑histN}=∗ &{α}((l +ₗ 1) ↦∗: tyOwn)) ∗
                    tyShr (α ⊓ ν) (l +ₗ 1) ∗
                  ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν]
            | _ => (* Locked for write. *) True
            end
       else True)%I.

  Definition rwlock_proto_inv l γ γs α tyOwn tyShr : vProp :=
    ((∃ st, main_st st γs) ∗ GPS_PPInv (rwlock_interp γs α tyOwn tyShr) l γ)%I.
  Definition rwlock_proto_lc l γ
    (tyOwn: list val → vProp) (tyShr: lft → loc → vProp) tid ty : vProp :=
    ((▷ □ ∀ vl, tyOwn vl ↔ ty.(ty_own) tid vl) ∗
     (▷ □ ∀ α l', tyShr α l' ↔ ty.(ty_shr) α tid l') ∗
       (∃ v, GPS_PPRaw l () v γ))%I.

  Global Instance rwlock_proto_lc_persistent:
    Persistent (rwlock_proto_lc l γ tyO tyS tid ty) := _.

  Global Instance rwlock_proto_lc_type_ne n l γ tyO tyS tid :
    Proper (type_dist2 n ==> dist n) (rwlock_proto_lc l γ tyO tyS tid).
  Proof.
    move => ???.
    apply bi.sep_ne; [|apply bi.sep_ne]; [..|done];
      apply bi.later_contractive; (destruct n; [done|]);
      apply bi.intuitionistically_ne; apply bi.forall_ne => ?.
    - apply bi.iff_ne; [done|]. by apply ty_own_type_dist.
    - apply bi.forall_ne => ?.
      apply bi.iff_ne; [done|apply ty_shr_type_dist]; [by apply type_dist2_S|done..].
  Qed.

  Global Instance rwlock_proto_lc_ne l γ tyO tyS tid :
    NonExpansive (rwlock_proto_lc l γ tyO tyS tid).
  Proof.
    intros n ???. eapply rwlock_proto_lc_type_ne, type_dist_dist2. done.
  Qed.

  Lemma rwlock_proto_lc_proper E L ty1 ty2 q :
    eqtype E L ty1 ty2 →
    llctx_interp L q -∗ ∀ l γ tyO tyS tid, □ (elctx_interp E -∗
    rwlock_proto_lc l γ tyO tyS tid ty1 -∗ rwlock_proto_lc l γ tyO tyS tid ty2).
  Proof.
    (* TODO : this proof is essentially [solve_proper], but within the logic.
              It would easily gain from some automation. *)
    rewrite eqtype_unfold. iIntros (Hty) "HL".
    iDestruct (Hty with "HL") as "#Hty". iIntros "* !# #HE H".
    iDestruct ("Hty" with "HE") as "(% & #Hown & #Hshr)".
    iDestruct "H" as "(#EqO & #EqS & $)". iSplit; iIntros "!> !#".
    - iIntros (vl). iSplit; iIntros "H1".
      + iApply "Hown". by iApply "EqO".
      + iApply "EqO". by iApply "Hown".
    - iIntros (??). iSplit; iIntros "?".
      + iApply "Hshr". by iApply "EqS".
      + iApply "EqS". by iApply "Hshr".
  Qed.

  Local Notation st_full st
    := ((● rwlock_to_st st ⋅ ◯ rwlock_to_st st, Some (1%Qp, to_agree st))).
  Local Notation st_local st
    := (◯ (rwlock_to_st st), None).

  Lemma rwlock_own_st st γs :
    ⎡ own γs (st_full st : rwlockR) ⎤
    ⊣⊢ main_st st γs ∗ sub_st st γs ∗ ⎡ own γs (st_local st) ⎤%I.
  Proof.
    by rewrite /main_st /sub_st -2!embed_sep
              -2!own_op pair_op /= left_id right_id -Some_op pair_op /=
              frac_op' Qp_div_2 agree_idemp.
  Qed.

  Lemma rwlock_main_sub_agree st1 st2 γs :
    main_st st1 γs -∗ sub_st st2 γs -∗ ⌜st1 = st2⌝.
  Proof.
    iIntros "m s". iCombine "m" "s" as "ms".
    rewrite pair_op -Some_op pair_op /=.
    by iDestruct (own_valid with "ms") as %[_ [_ ?%(agree_op_invL' (A:= leibnizC _))]].
  Qed.

  Lemma rwlock_proto_create l q tid α ty E (SUB: lftE ⊆ E):
    ⎡ lft_ctx ⎤ -∗
    (q / 2).[α] -∗
    &{α} ((l +ₗ 1) ↦∗{1}: ty_own ty tid)%I -∗
    ▷ (∃ n : Z, l ↦{1} #n ∗ ⌜-1 ≤ n⌝) ={E}=∗
    (q / 2).[α] ∗ (∃ γ γs tyO tyS, rwlock_proto_lc l γ tyO tyS tid ty
                                 ∗ ▷ rwlock_proto_inv l γ γs α tyO tyS).
  Proof.
    iIntros "#LFT Htok Hvl H".
    set tyOwn := (ty.(ty_own) tid).
    set tyShr := (λ α l', ty.(ty_shr) α tid l').
    iAssert (□ (∀ vl, tyOwn vl ↔ ty_own ty tid vl))%I as "#EqO".
    { iIntros "!#" (?); iSplit; by iIntros "?". }
    iAssert (□ (∀ α' l', tyShr α' l' ↔ ty_shr ty α' tid l'))%I as "#EqS".
    { iIntros "!#" (??); iSplit; by iIntros "?". }
    iDestruct "H" as ([|n|[]]) "[>Hn >%]"; try lia.
    - iFrame "Htok".
      iMod (own_alloc (st_full None : rwlockR)) as (γs) "Hst". done.
      iDestruct (rwlock_own_st with "Hst") as "(mst & sst & lst)".
      iMod (GPS_PPRaw_Init_vs (rwlock_interp γs α tyOwn tyShr) _ true _ ()
                        with "Hn [Hvl sst]") as (γ) "[R inv]".
      { iIntros (?). rewrite /rwlock_interp /=.
        iSplitR ""; iExists None; [|done]. by iFrame "Hvl sst". }
      iExists γ, γs, tyOwn, tyShr. iModIntro. iFrame "inv".
      iSplitL "R"; [|by iExists _].
      iSplitL ""; [done|]. iSplitL ""; [done|]. by iExists _.
    - iMod (lft_create with "LFT") as (ν) "[[Htok1 Htok2] #Hhν]". done.
      iMod (own_alloc (st_full (Some $ inr (ν, (1/2)%Qp, n)) : rwlockR))
        as (γs) "Hst". done.
      iDestruct (rwlock_own_st with "Hst") as "(mst & sst & lst)".
      iMod (rebor _ _ (α ⊓ ν) with "LFT [] Hvl") as "[Hvl Hh]". done.
      { iApply lft_intersect_incl_l. }
      iDestruct (lft_intersect_acc with "Htok Htok1") as (q') "[Htok Hclose]".
      iMod (ty_share with "LFT Hvl Htok") as "[Hshr Htok]". done.
      iDestruct ("Hclose" with "Htok") as "[$ Htok]".
      iMod (GPS_PPRaw_Init_vs (rwlock_interp γs α tyOwn tyShr) _ true _ ()
                        with "Hn [-mst]") as (γ) "[R inv]".
      { iIntros (?). rewrite /rwlock_interp /=.
        iSplitR ""; iExists (Some $ inr (ν, (1/2)%Qp, n)); [|done].
        iSplitL ""; [done|]. iFrame "sst".
        iExists _. iFrame "Hshr Htok2 Hhν". iSplitR ""; [|by rewrite Qp_div_2].
        iIntros "!> Hν". iDestruct (lft_tok_dead with "Htok Hν") as "[]". }
      iExists γ, γs, tyOwn, tyShr. iModIntro. iFrame "inv".
      iSplitL "R"; [|by iExists _].
      iSplitL ""; [done|]. iSplitL ""; [done|]. by iExists _.
    - iMod (own_alloc (st_full (Some $ inl ()) : rwlockR)) as (γs) "Hst". done.
      iFrame "Htok".
      iDestruct (rwlock_own_st with "Hst") as "(mst & sst & lst)".
      iMod (GPS_PPRaw_Init_vs (rwlock_interp γs α tyOwn tyShr) _ true _ ()
                        with "Hn [Hvl]") as (γ) "[R inv]".
      { iIntros (?). rewrite /rwlock_interp /=.
        iSplitR ""; iExists (Some $ inl ()); done. }
      iExists γ, γs, tyOwn, tyShr. iFrame "inv".
      iSplitL "R"; [|by iExists _].
      iSplitL ""; [done|]. iSplitL ""; [done|]. by iExists _.
  Qed.

  Lemma rwlock_proto_destroy b l γ γs α tyOwn tyShr :
    ⎡ hist_inv ⎤ -∗ ▷?b rwlock_proto_inv l γ γs α tyOwn tyShr
    ={↑histN}=∗ ∃ (z : Z), l ↦ #z ∗ ⌜-1 ≤ z⌝.
  Proof.
    iIntros "#hInv [mst inv]".
    iMod (GPS_PPInv_dealloc with "hInv inv") as (s v) "(Hl & F & _)"; [done|].
    iDestruct "F" as (st) "[>% _]". subst v. iExists _. iFrame "Hl".
    iPureIntro. destruct st as [[|[[??]?]]| ]; simpl; try omega. lia.
  Qed.

  Lemma rwlock_interp_comparable γs α tyO tyS l γ s v (n: Z):
    rwlock_interp γs α tyO tyS false l γ s v
    -∗ ⌜∃ vl : lit, v = #vl ∧ lit_comparable n vl⌝.
  Proof.
    iDestruct 1 as (st) "[% _]". subst v.
    destruct st as [[|[[??]?]]|]; simpl;
      iExists _; iPureIntro ;(split; [done|by constructor]).
  Qed.

  Lemma rwlock_interp_duplicable γs α tyO tyS l γ s v:
    rwlock_interp γs α tyO tyS false l γ s v
    -∗ rwlock_interp γs α tyO tyS false l γ s v ∗
       rwlock_interp γs α tyO tyS false l γ s v.
  Proof. by iIntros "#$". Qed.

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
          ∗ ∃ γ γs tyOwn tyShr, rwlock_proto_lc l γ tyOwn tyShr tid ty
                    ∗ &at{α,rwlockN}(rwlock_proto_inv l γ γs α tyOwn tyShr))%I |}.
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
    iAssert ((q / 2).[κ] ∗
                ∃ γ γs tyO tyS, rwlock_proto_lc l γ tyO tyS tid ty
                      ∗ ▷ rwlock_proto_inv l γ γs κ tyO tyS)%I with "[> -Hclose]"
      as "[$ HQ]"; last first.
    { iDestruct "HQ" as (γ γs tyO tyS) "[lc HQ]".
      iMod ("Hclose" with "[] HQ") as "[Hb $]".
      - iIntros "!> H".
        iMod (rwlock_proto_destroy true with "hInv H") as (n') "[Hl ?]".
        iExists _. by iFrame.
      - iExists κ. iSplitR. by iApply lft_incl_refl.
        iExists _,_,_,_. iFrame "lc". iApply bor_share; try done. solve_ndisj. }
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
      solve_proper_core ltac:(fun _ => exact: type_dist2_S 
                            || (eapply rwlock_proto_lc_type_ne; try reflexivity)
                            || f_type_equiv || f_equiv).
  Qed.

  Global Instance rwlock_ne : NonExpansive rwlock.
  Proof.
    constructor;
      solve_proper_core ltac:(fun _ => (eapply ty_size_ne; try reflexivity)
                            || f_equiv).
  Qed.

  Global Instance rwlock_mono E L : Proper (eqtype E L ==> subtype E L) rwlock.
  Proof.
    (* TODO : this proof is essentially [solve_proper], but within the logic.
              It would easily gain from some automation. *)
    iIntros (ty1 ty2 EQ qL) "HL". generalize EQ. rewrite eqtype_unfold=>EQ'.
    iDestruct (EQ' with "HL") as "#EQ'".
    iDestruct (rwlock_proto_lc_proper with "HL") as "#Hty1ty2"; first done.
    iIntros "!# #HE". iDestruct ("EQ'" with "HE") as "(% & #Hown & #Hshr)".
    iSplit; [|iSplit; iIntros "!# * H"].
    - iPureIntro. simpl. congruence.
    - destruct vl as [|[[]|]]; try done. iDestruct "H" as "[$ [$ H]]".
      by iApply "Hown".
    - iDestruct "H" as (α) "[Ha H]". iExists α. iFrame "Ha".
      iDestruct "H" as (????) "[lc H]". iExists _,_,_,_. iFrame "H".
      by iApply ("Hty1ty2" with "HE lc").
  Qed.
  Lemma rwlock_mono' E L ty1 ty2 :
    eqtype E L ty1 ty2 → subtype E L (rwlock ty1) (rwlock ty2).
  Proof. eapply rwlock_mono. Qed.
  Global Instance rwlock_proper E L : Proper (eqtype E L ==> eqtype E L) rwlock.
  Proof. by split; apply rwlock_mono. Qed.
  Lemma rwlock_proper' E L ty1 ty2 :
    eqtype E L ty1 ty2 → eqtype E L (rwlock ty1) (rwlock ty2).
  Proof. eapply rwlock_proper. Qed.

  (* Apparently, we don't need to require ty to be sync,
     contrarily to Rust's implementation. *)
  Global Instance rwlock_send :
    Send ty → Send (rwlock ty).
  Proof. move=>????[|[[]|]]//=??. iIntros "[$[$?]]". by iApply send_change_tid. Qed.

  Global Instance rwlock_sync :
    Send ty → Sync ty → Sync (rwlock ty).
  Proof.
    move=>???????/=. apply bi.exist_mono=>?. apply bi.sep_mono_r.
    do 4 apply bi.exist_mono=>?.
    apply bi.sep_mono_l, bi.sep_mono; last apply bi.sep_mono_l;
      apply bi.later_mono; iIntros "#H !#".
    - iIntros (vl). iSpecialize ("H" $! vl). iSplit; iIntros "?".
      + iApply send_change_tid. by iApply "H".
      + iApply "H". by iApply send_change_tid.
    - iIntros (α l'). iSpecialize ("H" $! α l'). iSplit; iIntros "?".
      + iApply sync_change_tid. by iApply "H".
      + iApply "H". by iApply sync_change_tid.
  Qed.
End rwlock.

Hint Resolve rwlock_mono' rwlock_proper' : lrust_typing.
