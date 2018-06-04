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
  optionUR (prodR (exclR unitC) (agreeR (leibnizC rwlock_st))).
Definition rwlockR :=
  prodR (authR rwlock_stR) (authR rwlock_stAgreeR).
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

Notation rwown γs st := (⎡ own γs (st : rwlockR) ⎤ : vProp _)%I.
Notation st_agree st := (Some (Excl (), to_agree st)).
Notation st_full st  := (● rwlock_to_st st ⋅ ◯ rwlock_to_st st,
                         ● st_agree st ⋅ ◯ st_agree st).
Notation st_global st:= (● rwlock_to_st st,
                         ● st_agree st ⋅ ◯ st_agree st).
Notation st_local st := (◯ (rwlock_to_st st), ε).

Section rwlock_inv.
  Context `{typeG Σ, rwlockG Σ}.
  Local Notation vProp := (vProp Σ).

  (* Cmra operations *)
  Definition reading_st (q : frac) (ν : lft) : rwlockR
    := st_local (Some $ inr (ν, q, xH)).
  Definition writing_st             : rwlockR := st_local (Some $ inl ()).
  Definition main_st (st: rwlock_st): rwlockR := (● rwlock_to_st st, ● st_agree st).
  Definition sub_st (st: rwlock_st) : rwlockR := (ε, ◯ st_agree st).

  Lemma rwown_main_sub_agree st1 st2 γs :
    rwown γs (main_st st1) -∗ rwown γs (sub_st st2) -∗ ⌜st1 = st2⌝.
  Proof.
    iIntros "m s". iCombine "m" "s" as "ms".
    rewrite pair_op right_id.
    iDestruct (own_valid with "ms")
      as %[_ [INCL VAL]%(auth_valid_discrete_2 (A:= rwlock_stAgreeR))].
    iPureIntro.
    destruct (@Some_included_exclusive _ _
                (pair_exclusive_l _ _ (excl_exclusive _)) _ INCL VAL)
      as [_ Eq2%(to_agree_inj (A:= leibnizC _))]. done.
  Qed.

  Lemma rwown_st_global_main_sub st γs :
    rwown γs (st_global st) ⊣⊢ rwown γs (main_st st) ∗ rwown γs (sub_st st).
  Proof.
    by rewrite /main_st /sub_st -embed_sep -own_op pair_op right_id.
  Qed.

  Lemma rwown_full_global_local st γs :
    rwown γs (st_full st) ⊣⊢ rwown γs (st_local st) ∗ rwown γs (st_global st).
  Proof.
    by rewrite -embed_sep -own_op pair_op left_id.
  Qed.

  Lemma rwown_full_split st γs :
    rwown γs (st_full st)
    ⊣⊢ rwown γs (st_local st) ∗ rwown γs (main_st st) ∗ rwown γs (sub_st st).
  Proof. by rewrite rwown_full_global_local rwown_st_global_main_sub. Qed.

  Lemma rwown_agree_update (st st': rwlock_st) :
    ● (st_agree st : rwlock_stAgreeR) ⋅ ◯ st_agree st
    ~~> ● st_agree st' ⋅ ◯ st_agree st'.
  Proof.
    apply (auth_update (A:=rwlock_stAgreeR)).
    apply (option_local_update (A:= prodR _ (agreeR (leibnizC _)))).
    eapply (exclusive_local_update (A:= prodR _ (agreeR (leibnizC _)))). done.
    Unshelve. by apply (pair_exclusive_l(B:=agreeR (leibnizC _))), excl_exclusive.
  Qed.

  Lemma rwown_update_write_read ν γs :
    let st' : rwlock_st := Some (inr (ν, (1/2)%Qp, 1%positive)) in
    rwown γs (main_st None) -∗ rwown γs (sub_st None)
    ==∗ rwown γs (main_st st') ∗ rwown γs (sub_st st') ∗ rwown γs (reading_st (1/2)%Qp ν).
  Proof.
    iIntros (st') "m s".
    rewrite bi.sep_assoc -rwown_st_global_main_sub -embed_sep -own_op pair_op right_id.
    iDestruct (rwown_st_global_main_sub with "[$m $s]") as "ms".
    iMod (own_update (A:=rwlockR) with "ms") as "$"; [|done].
    apply prod_update; simpl; [|by apply rwown_agree_update].
    apply auth_update_alloc.
    rewrite -(right_id None op (Some _)). by apply op_local_update_discrete.
  Qed.

  Lemma rwown_update_read ν (n: positive) (q q': frac) γs
    (Hqq' : (q + q')%Qp = 1%Qp) :
    let st : rwlock_st := (Some (inr (ν, q, n))) in
    let st': rwlock_st := Some (inr (ν, (q + (q'/2)%Qp)%Qp, (n + 1)%positive)) in
    rwown γs (main_st st) -∗ rwown γs (sub_st st)
    ==∗ rwown γs (main_st st') ∗ rwown γs (sub_st st') ∗ rwown γs (reading_st (q'/2)%Qp ν).
  Proof.
    iIntros (st') "m s".
    rewrite bi.sep_assoc -rwown_st_global_main_sub -embed_sep -own_op pair_op right_id.
    iDestruct (rwown_st_global_main_sub with "[$m $s]") as "ms".
    iMod (own_update (A:=rwlockR) with "ms") as "$"; [|done].
    apply prod_update; simpl; [|by apply rwown_agree_update].
    apply auth_update_alloc.
    rewrite Pos.add_comm Qp_plus_comm -pos_op_plus
            -{2}(agree_idemp (to_agree _)) -frac_op'
            -2!pair_op -Cinr_op Some_op.
    rewrite -{2}(right_id None op (Some (Cinr (_, (q' /2)%Qp, _)))).
    apply op_local_update_discrete =>-[Hagv _]. split; [split|done].
    - by rewrite /= agree_idemp.
    - apply frac_valid'. rewrite -Hqq' comm -{2}(Qp_div_2 q').
      apply Qcplus_le_mono_l. rewrite -{1}(Qcanon.Qcplus_0_l (q'/2)%Qp).
      apply Qcplus_le_mono_r, Qp_ge_0.
  Qed.

  Lemma rwown_update_write γs :
    let st' : rwlock_st := Some (inl ()) in
    rwown γs (main_st None) -∗ rwown γs (sub_st None)
    ==∗ rwown γs (main_st st') ∗ rwown γs (sub_st st') ∗ rwown γs writing_st.
  Proof.
    iIntros (st') "m s".
    rewrite bi.sep_assoc -rwown_st_global_main_sub -embed_sep -own_op pair_op right_id.
    iDestruct (rwown_st_global_main_sub with "[$m $s]") as "ms".
    iMod (own_update (A:=rwlockR) with "ms") as "$"; [|done].
    apply prod_update; simpl; [|by apply rwown_agree_update].
    apply auth_update_alloc.
    rewrite -(right_id None op (Some _)). by apply op_local_update_discrete.
  Qed.

  Lemma rwown_update_write_dealloc γs :
    let st : rwlock_st := Some (inl ()) in
    rwown γs (main_st st) -∗ rwown γs (sub_st st) -∗ rwown γs writing_st
    ==∗ rwown γs (main_st None) ∗ rwown γs (sub_st None).
  Proof.
    iIntros (st) "m s w".
    rewrite -rwown_st_global_main_sub.
    iDestruct (rwown_st_global_main_sub with "[$m $s]") as "ms".
    iCombine "ms" "w" as "msw".
    iMod (own_update (A:=rwlockR) with "msw") as "$"; [|done].
    apply prod_update; simpl; [|by apply rwown_agree_update].
    apply auth_update_dealloc.
    rewrite -(right_id None op (Some _)). by apply cancel_local_update_unit, _.
  Qed.

  Lemma rown_main_reading_st st q ν γs:
    rwown γs (main_st st) -∗  rwown γs (reading_st q ν) -∗ 
    ⌜∃ q' n, st = Some (inr (ν,q',n))⌝.
  Proof.
    iIntros "m r". iCombine "m" "r" as "mr".
    iDestruct (own_valid with "mr") as %[[INCL VAL]%auth_valid_discrete_2 ?].
    iPureIntro. destruct st as [[[]|[[]]]|].
    - move : INCL =>
        /Some_included [Eq|/csum_included [//|[[?[?[??//]]]|[?[?[?[??//]]]]]]].
      inversion Eq.
    - move : INCL =>
        /Some_included [Eq|/csum_included [//|[[?[?[??//]]]|[a[b[Eqa[Eqb INCL]]]]]]].
      + inversion Eq as [| ?? Eq1 |]. inversion Eq1 as [Eq2].
        inversion Eq2 as [Eq3 ]. simpl in Eq3. apply to_agree_inj in Eq3.
        inversion Eq3. by do 2 eexists.
      + inversion Eqa. inversion Eqb. subst a b.
        apply prod_included in INCL as [[INCL%to_agree_included _]%prod_included _].
        inversion INCL. by do 2 eexists.
    - by apply option_included in INCL as [?|[?[?[?[??]]]]].
  Qed.

  (* GPS protocol definitions *)
  Definition rwlock_interp
    (γs: gname) (α : lft) (tyO: vProp) (tyS: lft → vProp)
    : interpC Σ unitProtocol :=
    (λ pb l _ _ vs, ∃ st, ⌜vs = #(Z_of_rwlock_st st)⌝ ∗
       if pb
       then match st return _ with
            | None => (* Not locked. *)
                  rwown γs (sub_st st) ∗ &{α}tyO
            | Some (inr (ν, q, n)) => (* Locked for read. *)
                  rwown γs (sub_st st) ∗
                  ∃ q', □ (1.[ν] ={↑lftN ∪ ↑histN,↑histN}▷=∗ [†ν]) ∗
                    ([†ν] ={↑lftN ∪ ↑histN}=∗ &{α}tyO) ∗
                    (□ tyS (α ⊓ ν)) ∗ ⌜(q + q')%Qp = 1%Qp⌝ ∗ q'.[ν]
            | _ => (* Locked for write. *) True
            end
       else □ (∀ κ q E, ⌜lftE ⊆ E⌝ -∗ &{κ}tyO -∗ q.[κ] ={E}=∗ (□ tyS κ) ∗ q.[κ]))%I.

  Definition rwlock_proto_inv l γ γs α tyO tyS : vProp :=
    ((∃ st, rwown γs (main_st st)) ∗ GPS_PPInv (rwlock_interp γs α tyO tyS) l γ)%I.
  Definition rwlock_proto_lc l γ (tyO: vProp) (tyS: lft → vProp) tid ty: vProp :=
    ((▷ □ (tyO ↔ (l +ₗ 1) ↦∗: ty.(ty_own) tid)) ∗
     (▷ □ (∀ α, tyS α ↔ ty.(ty_shr) α tid (l +ₗ 1))) ∗
      (∃ v, GPS_PPRaw l () v γ))%I.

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

  Global Instance rwlock_proto_lc_persistent:
    Persistent (rwlock_proto_lc l γ tyO tyS tid ty) := _.

  Global Instance rwlock_proto_lc_type_ne n l γ tyO tyS tid :
    Proper (type_dist2 n ==> dist n) (rwlock_proto_lc l γ tyO tyS tid).
  Proof.
    move => ???.
    apply bi.sep_ne; [|apply bi.sep_ne]; [..|done];
      apply bi.later_contractive; (destruct n; [done|]);
      apply bi.intuitionistically_ne.
    - apply bi.iff_ne; [done|]. apply bi.exist_ne => ?.
      apply bi.sep_ne; [done|by apply ty_own_type_dist].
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
    - iSplit; iIntros "H1".
      + iDestruct ("EqO" with "H1") as (?) "[? ?]".
        iExists _. iFrame. by iApply "Hown".
      + iDestruct "H1" as (?) "[? ?]". iApply "EqO".
        iExists _. iFrame. by iApply "Hown".
    - iIntros (?). iSplit; iIntros "?".
      + iApply "Hshr". by iApply "EqS".
      + iApply "EqS". by iApply "Hshr".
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
    set tyO : vProp := ((l +ₗ 1) ↦∗{1}: ty.(ty_own) tid)%I.
    set tyS : lft → vProp := (λ α', ty.(ty_shr) α' tid (l +ₗ 1))%I.
    iAssert (□ (tyO ↔ (l +ₗ 1) ↦∗{1}: ty.(ty_own) tid))%I as "#EqO".
    { iIntros "!#". by iApply (bi.iff_refl True%I). }
    iAssert (□ (∀ α', tyS α' ↔ ty.(ty_shr) α' tid (l +ₗ 1)))%I as "#EqS".
    { iIntros "!#" (?). by iApply (bi.iff_refl True%I). }
    iAssert (□ (∀ κ q' E', ⌜lftE ⊆ E'⌝ -∗ &{κ} tyO -∗
                           (q').[κ] ={E'}=∗ (□ tyS κ) ∗ (q').[κ]))%I as "#Share".
    { iIntros "!#" (????) "tyO tok". by iMod (ty_share with "LFT tyO tok") as "[#? $]". }
    iDestruct "H" as ([|n|[]]) "[>Hn >%]"; try lia.
    - iFrame "Htok".
      iMod (own_alloc (st_full None : rwlockR)) as (γs) "Hst". done.
      iDestruct (rwown_full_split with "Hst") as "(lst & mst & sst)".
      iMod (GPS_PPRaw_Init_vs (rwlock_interp γs α tyO tyS) _ true _ ()
                        with "Hn [Hvl sst]") as (γ) "[R inv]".
      { iIntros (?). iSplitR ""; iExists None; by [iFrame "Hvl sst"|iFrame "Share"]. }
      iExists γ, γs, tyO, tyS.
      iModIntro. iFrame "inv EqO EqS". iSplitL "R"; by iExists _.
    - iMod (lft_create with "LFT") as (ν) "[[Htok1 Htok2] #Hhν]". done.
      iMod (own_alloc (st_full (Some $ inr (ν, (1/2)%Qp, n)) : rwlockR))
        as (γs) "Hst". done.
      iDestruct (rwown_full_split with "Hst") as "(lst & mst & sst)".
      iMod (rebor _ _ (α ⊓ ν) with "LFT [] Hvl") as "[Hvl Hh]". done.
      { iApply lft_intersect_incl_l. }
      iDestruct (lft_intersect_acc with "Htok Htok1") as (q') "[Htok Hclose]".
      iMod (ty_share with "LFT Hvl Htok") as "[#Hshr Htok]". done.
      iDestruct ("Hclose" with "Htok") as "[$ Htok]".
      iMod (GPS_PPRaw_Init_vs (rwlock_interp γs α tyO tyS) _ true _ ()
                        with "Hn [-mst]") as (γ) "[R inv]".
      { iIntros (?).
        iSplitR ""; iExists (Some $ inr (ν, (1/2)%Qp, n)); [|by iFrame "Share"].
        iSplitL ""; [done|]. iFrame "sst".
        iExists _. iFrame "Hshr Htok2 Hhν". iSplitR ""; [|by rewrite Qp_div_2].
        iIntros "!> Hν". iDestruct (lft_tok_dead with "Htok Hν") as "[]". }
      iExists γ, γs, tyO, tyS.
      iModIntro. iFrame "inv EqO EqS". iSplitL "R"; by iExists _.
    - iMod (own_alloc (st_full (Some $ inl ()) : rwlockR)) as (γs) "Hst". done.
      iFrame "Htok".
      iDestruct (rwown_full_split with "Hst") as "(lst & mst & sst)".
      iMod (GPS_PPRaw_Init_vs (rwlock_interp γs α tyO tyS) _ true _ ()
                        with "Hn [Hvl]") as (γ) "[R inv]".
      { iIntros (?). iSplitR ""; iExists (Some $ inl ()); by [|iFrame "Share"]. }
      iExists γ, γs, tyO, tyS.
      iModIntro. iFrame "inv EqO EqS". iSplitL "R"; by iExists _.
  Qed.

  Lemma rwlock_proto_destroy b l γ γs α tyO tyS :
    ⎡ hist_inv ⎤ -∗ ▷?b rwlock_proto_inv l γ γs α tyO tyS
    ={↑histN}=∗ ∃ (z : Z), l ↦ #z ∗ ⌜-1 ≤ z⌝.
  Proof.
    iIntros "#hInv [mst inv]".
    iMod (GPS_PPInv_dealloc with "hInv inv") as (s v) "(Hl & F & _)"; [done|].
    iDestruct "F" as (st) "[>% _]". subst v. iExists _. iFrame "Hl".
    iPureIntro. destruct st as [[|[[??]?]]| ]; simpl; try omega. lia.
  Qed.

  (* Lemmas to deal with views *)
  (* TODO: move elsewhere *)
  Lemma monPred_in_sep (P Q : vProp) V :
    (monPred_in V → P ∗ Q) ⊣⊢ (monPred_in V → P) ∗ (monPred_in V → Q).
  Proof.
    iStartProof (iProp _). iIntros (V'). iSplit.
    - iIntros "In".
      iDestruct ("In" $! (V' ⊔ V) with "[%] [%]") as "[P Q]"; [solve_lat..|].
      iSplitL "P"; iIntros (V'' Ext1 Ext2); by iFrame.
    - iIntros "[P Q]".
      iDestruct ("P" $! (V' ⊔ V) with "[%] [%]") as "P"; [solve_lat..|].
      iDestruct ("Q" $! (V' ⊔ V) with "[%] [%]") as "Q"; [solve_lat..|].
      iIntros (V'' Ext1 Ext2); by iFrame.
  Qed.

  Lemma monPred_in_exist `{A: Type} (Ψ : A → vProp) V :
    (monPred_in V → ∃ x, Ψ x) ⊣⊢ ∃ x, (monPred_in V → Ψ x).
  Proof.
    iStartProof (iProp _). iIntros (V'). iSplit; iIntros "In".
    - iDestruct ("In" $! (V' ⊔ V) with "[%] [%]") as (x) "Ψ"; [solve_lat..|].
      iExists x. iIntros (V'' Ext1 Ext2); by iFrame.
    - iDestruct ("In") as (x) "In".
      iDestruct ("In" $! (V' ⊔ V) with "[%] [%]") as "Ψ"; [solve_lat..|].
      iIntros (V'' ??). iExists x. by iFrame.
  Qed.

  Lemma monPred_in_embed (P : iProp Σ) V :
    (monPred_in V → ⎡ P ⎤ : vProp) ⊣⊢ ⎡ P ⎤.
  Proof.
    iStartProof (iProp _). iIntros (V'). iSplit; iIntros "In".
    - iDestruct ("In" $! (V' ⊔ V) with "[%] [%]") as "$"; solve_lat.
    - iIntros (V'' ??). by iFrame.
  Qed.

  Lemma rwlock_proto_inv_split l γ γs β tid ty Vb:
    (monPred_in Vb
        → ▷ ((∃ st, rwown γs (main_st st)) ∗ GPS_PPInv (rwlock_interp γs tid β ty) l γ))
    ⊣⊢ ((∃ st, ▷ rwown γs (main_st st))
        ∗ (monPred_in Vb → ▷ GPS_PPInv (rwlock_interp γs tid β ty) l γ)).
  Proof.
    rewrite /rwlock_proto_inv bi.later_sep bi.later_exist monPred_in_sep.
    iSplit; iIntros "[mst $]".
    - rewrite monPred_in_exist. iDestruct "mst" as (st) "mst".
      iExists st. by rewrite -embed_later monPred_in_embed.
    - iDestruct "mst" as (st) "mst". rewrite monPred_in_exist.
      iExists st. by rewrite -embed_later monPred_in_embed.
  Qed.

  Lemma rwlock_interp_read_acq l s v γ γs α tyO tyS tid:
    (▽{tid} rwlock_interp γs α tyO tyS false l γ s v : vProp) -∗
      ∃ st, ⌜v = #(Z_of_rwlock_st st)⌝.
  Proof.
    iIntros "Int". iDestruct (acq_exist with "Int") as (?) "Int".
    iDestruct (acq_sep_elim with "Int") as "[Int _]".
    iDestruct (acq_pure_elim with "Int") as "?". iExists _. iFrame.
  Qed.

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
          ∗ ∃ γ γs tyO tyS, rwlock_proto_lc l γ tyO tyS tid ty
                    ∗ &at{α,rwlockN}(rwlock_proto_inv l γ γs α tyO tyS))%I |}.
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
    - iSplit; iIntros "H1".
      + iDestruct ("H" with "H1") as (?) "[??]".
        iExists _. iFrame. by iApply send_change_tid.
      + iApply "H". iDestruct "H1" as (?) "[??]".
        iExists _. iFrame. by iApply send_change_tid.
    - iIntros (α). iSpecialize ("H" $! α). iSplit; iIntros "H1".
      + iApply sync_change_tid. by iApply "H".
      + iApply "H". by iApply sync_change_tid.
  Qed.

End rwlock.

Hint Resolve rwlock_mono' rwlock_proper' : lrust_typing.
