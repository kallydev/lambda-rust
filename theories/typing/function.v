From iris.proofmode Require Import tactics.
From iris.algebra Require Import vector list.
From lrust.typing Require Export type.
From lrust.typing Require Import own programs cont.
Set Default Proof Using "Type".

Section fn.
  Context `{typeG Σ} {A : Type} {n : nat}.

  Record fn_params := FP { fp_E : lft → elctx; fp_tys : vec type n; fp_ty : type }.

  Definition FP_wf E (tys : vec type n) `{!TyWfLst tys} ty `{!TyWf ty} :=
    FP (λ ϝ, E ϝ ++ tys.(tyl_wf_E) ++ tys.(tyl_outlives_E) ϝ ++
                    ty.(ty_wf_E) ++ ty.(ty_outlives_E) ϝ)
       tys ty.

  (* The other alternative for defining the fn type would be to state
     that the value applied to its parameters is a typed body whose type
     is the return type.
     That would be slightly simpler, but, unfortunately, we are no longer
     able to prove that this is contractive. *)
  Program Definition fn (fp : A → fn_params) : type :=
    {| st_own tid vl := tc_opaque (∃ fb kb xb e H,
         ⌜vl = [@RecV fb (kb::xb) e H]⌝ ∗ ⌜length xb = n⌝ ∗
         ▷ ∀ (x : A) (ϝ : lft) (ϝl : list lft) (qϝl : Qp) (k : val) (xl : vec val (length xb)),
            (*∃ (*(ϝl : list lft)*) (qκs : Qp),*)
            □ typed_body ((fp x).(fp_E) (ϝ ⊓ lft_intersect_list ϝl)(*ϝ*)) [(ϝ ⊓ lft_intersect_list ϝl,(qϝl%Qp,lft_intersect_list ϝl(* ⊓ lft_intersect_list ϝl*))) ⊑ₗ (*ϝl*)[]]
                         [k◁cont([(ϝ ⊓ lft_intersect_list ϝl,(qϝl%Qp,lft_intersect_list ϝl(*static*)) (*⊓ lft_intersect_list ϝl*)) ⊑ₗ (*ϝl*)[]], λ v : vec _ 1, [v!!!0 ◁ box (fp x).(fp_ty)])]
                         (zip_with (TCtx_hasty ∘ of_val) xl
                                   (box <$> (vec_to_list (fp x).(fp_tys))))
                         (subst_v (fb::kb::xb) (RecV fb (kb::xb) e:::k:::xl) e))%I |}.
  Next Obligation.
    iIntros (fp tid vl) "H". iDestruct "H" as (fb kb xb e ?) "[% _]". by subst.
  Qed.
  Next Obligation.
    unfold tc_opaque. apply _.
  Qed.

  (* FIXME : This definition is less restrictive than the one used in
     Rust. In Rust, the type of parameters are taken into account for
     well-formedness, and all the liftime constrains relating a
     generalized liftime are ignored. For simplicity, we ignore all of
     them, but this is not very faithful. *)
  Global Instance fn_wf fp : TyWf (fn fp) :=
    { ty_lfts := []; ty_wf_E := [] }.

  Global Instance fn_send fp : Send (fn fp).
  Proof. iIntros (tid1 tid2 vl). done. Qed.

  Definition fn_params_rel (ty_rel : relation type) : relation fn_params :=
    λ fp1 fp2,
      Forall2 ty_rel fp2.(fp_tys) fp1.(fp_tys) ∧ ty_rel fp1.(fp_ty) fp2.(fp_ty) ∧
      pointwise_relation lft eq fp1.(fp_E) fp2.(fp_E).

  Global Instance fp_tys_proper R :
    Proper (flip (fn_params_rel R) ==> (Forall2 R : relation (vec _ _))) fp_tys.
  Proof. intros ?? HR. apply HR. Qed.
  Global Instance fp_tys_proper_flip R :
    Proper (fn_params_rel R ==> flip (Forall2 R : relation (vec _ _))) fp_tys.
  Proof. intros ?? HR. apply HR. Qed.

  Global Instance fp_ty_proper R :
    Proper (fn_params_rel R ==> R) fp_ty.
  Proof. intros ?? HR. apply HR. Qed.

  Global Instance fp_E_proper R :
    Proper (fn_params_rel R ==> eq ==> eq) fp_E.
  Proof. intros ?? HR ??->. apply HR. Qed.

  Global Instance FP_proper R :
    Proper (pointwise_relation lft eq ==>
            flip (Forall2 R : relation (vec _ _)) ==> R ==>
            fn_params_rel R) FP.
  Proof. by split; [|split]. Qed.

  Global Instance fn_type_contractive n' :
    Proper (pointwise_relation A (fn_params_rel (type_dist2_later n')) ==>
            type_dist2 n') fn.
  Proof.
    intros fp1 fp2 Hfp. apply ty_of_st_type_ne. destruct n'; first done.
    constructor; unfold ty_own; simpl.
    (* TODO: 'f_equiv' is slow here because reflexivity is slow. *)
    (* The clean way to do this would be to have a metric on type contexts. Oh well. *)
    intros tid vl. unfold typed_body.
    do 12 f_equiv. (* Don't *)
    (* Seriously *)
    (* Buffer *)
    (* Buffer *)
    (* Buffer *)
    (* Buffer *)
    (* Buffer *)
    f_contractive.
    do 20 ((eapply fp_E_proper; try reflexivity) || exact: Hfp || f_equiv).
    (*do 5 f_equiv. (*do 5 f_equiv. ((eapply fp_E_proper; try reflexivity) || exact: Hfp || f_equiv). *)*)
    - (* rewrite !tctx_interp_singleton /tctx_elt_interp /=.
      do 5 f_equiv. apply type_dist2_dist. apply Hfp. *)
      rewrite !cctx_interp_singleton /=. do 5 f_equiv.
      rewrite !tctx_interp_singleton /tctx_elt_interp /=.
      do 5 f_equiv. apply type_dist2_dist. apply Hfp.
    - rewrite /tctx_interp !big_sepL_zip_with /=. do 4 f_equiv.
      cut (∀ n tid p i, Proper (dist n ==> dist n)
        (λ (l : list type),
            match l !! i with
            | Some ty => tctx_elt_interp tid (p ◁ ty) | None => emp
            end)%I).
      { intros Hprop. apply Hprop, list_fmap_ne; last first.
        - symmetry. eapply Forall2_impl; first apply Hfp. intros.
          apply dist_later_dist, type_dist2_dist_later. done.
        - apply _. }
      clear. intros n tid p i x y. rewrite list_dist_lookup=>/(_ i).
      case _ : (x !! i)=>[tyx|]; case  _ : (y !! i)=>[tyy|];
        inversion_clear 1; [solve_proper|done].
  Qed.

  Global Instance fn_ne n' :
    Proper (pointwise_relation A (fn_params_rel (dist n')) ==> dist n') fn.
  Proof.
    intros ?? Hfp. apply dist_later_dist, type_dist2_dist_later.
    apply fn_type_contractive=>u. split; last split.
    - eapply Forall2_impl; first apply Hfp. intros. simpl.
      apply type_dist_dist2. done.
    - apply type_dist_dist2. apply Hfp.
    - apply Hfp.
  Qed.
End fn.

Arguments fn_params {_ _} _.

(* We use recursive notation for binders as well, to allow patterns
   like '(a, b) to be used. In practice, only one binder is ever used,
   but using recursive binders is the only way to make Coq accept
   patterns. *)
(* FIXME : because of a bug in Coq, such patterns only work for
   printing. Once on 8.6pl1, this should work.  *)
Notation "'fn(∀' x .. x' ',' E ';' T1 ',' .. ',' TN ')' '→' R" :=
  (fn (λ x, (.. (λ x',
      FP_wf E%EL (Vector.cons T1%T .. (Vector.cons TN%T Vector.nil) ..) R%T)..)))
  (at level 99, R at level 200, x binder, x' binder,
   format "'fn(∀'  x .. x' ','  E ';'  T1 ','  .. ','  TN ')'  '→'  R") : lrust_type_scope.
Notation "'fn(∀' x .. x' ',' E ')' '→' R" :=
  (fn (λ x, (.. (λ x', FP_wf E%EL Vector.nil R%T)..)))
  (at level 99, R at level 200, x binder, x' binder,
   format "'fn(∀'  x .. x' ','  E ')'  '→'  R") : lrust_type_scope.
Notation "'fn(' E ';' T1 ',' .. ',' TN ')' '→' R" :=
  (fn (λ _:(), FP_wf E%EL (Vector.cons T1%T .. (Vector.cons TN%T Vector.nil) ..) R%T))
  (at level 99, R at level 200,
   format "'fn(' E ';'  T1 ','  .. ','  TN ')'  '→'  R") : lrust_type_scope.
Notation "'fn(' E ')' '→' R" :=
  (fn (λ _:(), FP_wf E%EL Vector.nil R%T))
  (at level 99, R at level 200,
   format "'fn(' E ')'  '→'  R") : lrust_type_scope.

Instance elctx_empty : Empty (lft → elctx) := λ ϝ, [].

Section typing.
  Context `{typeG Σ}.

  Lemma fn_subtype {A n} E0 L0 (fp fp' : A → fn_params n) :
    (∀ x ϝ, let EE := E0 ++ (fp' x).(fp_E) ϝ in
            elctx_sat EE L0 ((fp x).(fp_E) ϝ) ∧
            Forall2 (subtype EE L0) (fp' x).(fp_tys) (fp x).(fp_tys) ∧
            subtype EE L0 (fp x).(fp_ty) (fp' x).(fp_ty)) →
    subtype E0 L0 (fn fp) (fn fp').
  Proof.
    intros Hcons. apply subtype_simple_type=>//= qL. iIntros "HL0".
    (* We massage things so that we can throw away HL0 before going under the box. *)
    iAssert (∀ x ϝ, let EE := E0 ++ (fp' x).(fp_E) ϝ in □ (elctx_interp EE -∗
                 elctx_interp ((fp x).(fp_E) ϝ) ∗
                 ([∗ list] tys ∈ (zip (fp' x).(fp_tys) (fp x).(fp_tys)), type_incl (tys.1) (tys.2)) ∗
                 type_incl (fp x).(fp_ty) (fp' x).(fp_ty)))%I as "#Hcons".
    { iIntros (x ϝ). destruct (Hcons x ϝ) as (HE &Htys &Hty). clear Hcons.
      iDestruct (HE with "HL0") as "#HE".
      iDestruct (subtype_Forall2_llctx with "HL0") as "#Htys"; first done.
      iDestruct (Hty with "HL0") as "#Hty".
      iClear "∗". iIntros "!# #HEE".
      iSplit; last iSplit.
      - by iApply "HE".
      - by iApply "Htys".
      - by iApply "Hty". }
    iClear "∗". clear Hcons. iIntros "!# #HE0 * Hf".
    iDestruct "Hf" as (fb kb xb e ?) "[% [% Hf]]". subst.
    iExists fb, kb, xb, e, _. iSplit. done. iSplit. done. iNext.
    rewrite /typed_body. iIntros (x ϝ ϝl qϝl k xl).
    iDestruct ("Hf" $! x ϝ ϝl qϝl k xl) as (*(qκs)*) "#Hf".
    (*iExists (*ϝl, *)qκs.*)
    iIntros "!# * #LFT #HE' Htl HL HC HT".
    iDestruct ("Hcons" with "[$]") as "#(HE & Htys & Hty)".
    (*iSpecialize ("Hf" $! x ϝ ).*)
    (*iSpecialize ("Hf" with "LFT HE Htl HL [HC] [HT]").
    iApply ("Hf" with "[]").*)
    iApply ("Hf" with "LFT HE Htl HL [HC] [HT]").
    - unfold cctx_interp. iIntros (elt) "Helt".
      iDestruct "Helt" as %->%elem_of_list_singleton. iIntros (ret) "Htl HL HT".
      unfold cctx_elt_interp.
      iApply ("HC" $! (_ ◁cont(_, _)) with "[%] Htl HL [> -]").
      { by apply elem_of_list_singleton. }
      rewrite /tctx_interp !big_sepL_singleton /=.
      iDestruct "HT" as (v) "[HP Hown]". iExists v. iFrame "HP".
      iDestruct (box_type_incl with "[$Hty]") as "(_ & #Hincl & _)".
      by iApply "Hincl".
    - iClear "Hf". rewrite /tctx_interp
         -{2}(fst_zip (fp x).(fp_tys) (fp' x).(fp_tys)) ?vec_to_list_length //
         -{2}(snd_zip (fp x).(fp_tys) (fp' x).(fp_tys)) ?vec_to_list_length //
         !zip_with_fmap_r !(zip_with_zip (λ _ _, (_ ∘ _) _ _)) !big_sepL_fmap.
      iApply (big_sepL_impl with "HT"). iIntros "!#".
      iIntros (i [p [ty1' ty2']]) "#Hzip H /=".
      iDestruct "H" as (v) "[? Hown]". iExists v. iFrame.
      rewrite !lookup_zip_with.
      iDestruct "Hzip" as %(? & ? & ([? ?] & (? & Hty'1 &
        (? & Hty'2 & [=->->])%bind_Some)%bind_Some & [=->->->])%bind_Some)%bind_Some.
      iDestruct (big_sepL_lookup with "Htys") as "#Hty'".
      { rewrite lookup_zip_with /=. erewrite Hty'2. simpl. by erewrite Hty'1. }
      iDestruct (box_type_incl with "[$Hty']") as "(_ & #Hincl & _)".
      by iApply "Hincl".
  Qed.

  (* This proper and the next can probably not be inferred, but oh well. *)
  Global Instance fn_subtype' {A n} E0 L0 :
    Proper (pointwise_relation A (fn_params_rel (n:=n) (subtype E0 L0)) ==>
            subtype E0 L0) fn.
  Proof.
    intros fp1 fp2 Hfp. apply fn_subtype=>x ϝ. destruct (Hfp x) as (Htys & Hty & HE).
    split; last split.
    - rewrite (HE ϝ). solve_typing.
    - eapply Forall2_impl; first eapply Htys. intros ??.
      eapply subtype_weaken; last done. by apply submseteq_inserts_r.
    - eapply subtype_weaken, Hty; last done. by apply submseteq_inserts_r.
  Qed.

  (*(* Definition lft_incl_syntactic' κ κ' := ∃ κ'', κ'' ⊓ κ' = κ. *)

  (* a^(-1) ≤ b^(-1) → a^(-2) ≤ b^(-2).

     a ≥ b → ∀ c ∃ d . a * d = b * (c * d).

     a ≥ b → ∃ q r ≥ 1, a = gcd(a, b) * q and b = gcd(a, b) * r.

     
     where
       a = q * gcd(a, b) and
       b = r * gcd(a, b).

     
     
    

     a ≥ b → a * a ≥ a * b → ∀ d ∃ c . a * c = (b * d) * c.

     a² ≥ b² → ∃ c . a² = b² * c.

     a * b = ∃ d. b * b * d

     a^(-2) ≤ a → 
 → gcd(a, b) = c → ∀ f, 
  (*a ≤ b → ∀ c, ∃ d, a * d = b * (c * d) *)

  17 ≥ 16
 
  c = 2
  17 * 16 = 16 * (17 * 2 * 16)

  17 * 2 = 16 * (17 * 2 * 2)

  17(17)x = 16(y)
  17x = 16y

  x = 16 → 

  

  17x = 16(x * y)

  ax = bxy
  (a-b)x 
  
  x = 16 * y


  17 * 

  a * b = b * a

  a ≤ b

  a * b ≤ 

  (c * d) * b = b * a
  ()
    ∃ d, a * (a * b) = b * a.
*)

  (* Definition lft_incl_syntactic' κ κ' := ∀ κ'0, ∃ κ0, κ ⊓ κ0 = κ' ⊓ (κ'0 ⊓ κ0). *)

  (*Definition lft_incl_syntactic' κ κ' := ∃ κ'', κ ⊓ (κ ⊓ κ') = κ' ⊓ κ.*)
   
  (*
     ∀ c ∃ d . a + c = b + d.
     ∀ c, ∃ d . a + a = b + b + c + c

     a ≤ 2b and b ≤ 2a
     a / 2 ≤ b
     b / 2 ≤ a
     
     
     b ≤ 2a ≤ 4b
     a ≤ 2b
     b ≤ 2a
     ab ≤ 4a
     
   *)
  (* Definition lft_incl_syntactic' κ κ' := ∃ κ'', (κ' ⊓ κ') ⊓ (κ'' ⊓ κ'') = κ ⊓ κ. *)
  Definition lft_incl_syntactic' κ κ' := ∃ κ'' n, Nat.iter n (lft_intersect κ) κ = κ' ⊓ κ''.

  (* Definition lft_incl_syntactic' κ κ' := ∀ κ0, ∃ κ'', κ0 ⊓ (κ' ⊓ κ'') = κ0 ⊓ κ. *)

  (* Definition lft_incl_syntactic' κ κ' := ∀ κ0, ∃ κ'0, κ ⊓ (κ' ⊓ κ'0) = (κ0 ⊓ κ) ⊓ κ'. *)
    (*Definition lft_incl_syntactic' κ κ' := ∀ κ0, ∃ κ'0, κ0 ⊓ (κ' ⊓ κ'0) = (κ0 ⊓ κ) ⊓ κ'0.*)

  (* Lemma lft_incl_syntactic'_always κ κ' : (∃ κ'', κ'' ⊓ κ' = κ) → lft_incl_syntactic' κ κ'.
  Proof.
    intros [κ'' Hκκ'].
    intros ?.
    exists (κ' ⊓ κ'').
    rewrite -Hκκ'.
    exists (κ ⊓ κ'').
    by rewrite (comm _ κ' κ'') -assoc.
    (* exists κ.
    by rewrite (comm _ κ' κ) -assoc. *)

    
    apply _.
    last done.
    exists static.
  ⊓ κ'' ∧ κ0 = ∧ (κ' ⊓ κ') = κ ⊓ κ.  *)

Global Instance lft_incl_syntactic'_semantic
  (*(lft_intersect_inj_1 : ∀ κ, Inj eq eq (lft_intersect κ))
  (lft_intersect_inj_2 : ∀ κ, Inj eq eq (λ κ', lft_intersect κ' κ))*)

  : subrelation (λ κ κ', lft_incl_syntactic' κ κ')%I (λ κ κ', κ ⊑ κ')%I.
Proof.
  iIntros (??[z [n Hxy]]).
  remember x as x' in Hxy.
  rewrite {2}Heqx' in Hxy.
  iAssert (x' ⊑ x ∗ x ⊑ x')%I as "#Hincl"; first by rewrite Heqx' -lft_incl_refl.
  clear Heqx'.
  iInduction n as [] "IH" forall (x Hxy) "Hincl".
  - simpl in Hxy; rewrite Hxy; by iApply lft_intersect_incl_l.
  - rewrite Nat_iter_S_r in Hxy.
    iApply (lft_incl_trans _ (x' ⊓ x)).
    iApply lft_incl_glb; [iDestruct "Hincl" as "[Ha Hb]"; naive_solver| iApply lft_incl_refl].
    iApply "IH"; first done.
    iIntros "!>".
    iSplit.
    + iApply lft_incl_glb; [iApply lft_incl_refl|iDestruct "Hincl" as "[Ha Hb]"; naive_solver].
    + iApply lft_intersect_incl_l.
  (*revert x' Hxy.
  revert x x' y z Hincl Hxy.
  induction n.
  - simpl.
    intros.
    rewrite Hxy.
    by apply lft_intersect_incl_l.
  - intros.
    rewrite Nat_iter_S_r in Hxy.
    pose proof (IHn (x' ⊓ x) x' y z).
    iPoseProof Hincl as "Hincl".
    iApply (lft_incl_trans _ (x' ⊓ x)).
    iApply 
    iPoseProof (lft_incl_glb x' x x' with "Hincl") as "Hincl'".
    pose proof (lft_incl_glb x' x x' Hincl).
    apply lft_intersect_incl_l in Hincl.
    rewrite (lft_incl_trans _ _ _ (lft_incl_refl x) Hincl) in H0.
    pose proof (lft
    pose proof (lft_intersect_incl_l x' x).
    pose proof (IHn (x' ⊓ x) x' y z). H0 Hxy).
    (* rewrite inj (Inj := lft_intersect_inj_1 x) _ _ _) in H0. *)
    apply 
    eapply 
    eapply lft_intersect_incl_r.
    by apply lft_intersect_incl_r.
    rewrite Nat_iter_S_r in Hxy.
    pose proof (IHn (x' ⊓ x) y z).
    eapply IHn.
    eauto.
    eauto.
    done.
    
    simpl in Hxy.
    rewrite (comm _ x) in Hxy.
    rewrite -Hxy in IHn.
  
  
  
  iApply lft_incl_glb.
  intros ?? [z Hxy%(inj (Inj := lft_intersect_inj_1 x) _ _ _)].
  rewrite -Hxy.
  by apply lft_intersect_incl_l.*)
Qed.

Lemma lft_intersect_incl_syntactic'_l κ κ' : (lft_incl_syntactic' (κ ⊓ κ') κ)%I.
Proof.
  by exists κ', O.
  (* by exists κ'. *)
  (* by rewrite (comm _ _ κ). *)
Qed.

Lemma lft_intersect_incl_syntactic'_r κ κ' : (lft_incl_syntactic' (κ ⊓ κ') κ')%I.
Proof.
  exists κ, O.
  by rewrite (comm _ _ κ).
Qed.
  
Lemma lft_incl_syntactic'_refl κ : (*(forall κ, Inj eq eq (lft_intersect κ)) → *)(lft_incl_syntactic' κ κ)%I.
Proof.
  (*intros Hinj.
  pose proof (lft_intersect_incl_syntactic_l κ κ).
  pose proof (lft_intersect_incl_syntactic_r κ (κ ⊓ κ)).
  pose proof (lft_intersect_incl_syntactic_l κ (κ ⊓ κ)).
  rewrite /lft_incl_syntactic.
  rewrite /lft_incl_syntactic in H0, H1, H2.
  setoid_rewrite comm in H0.
  pose proof (Hinj _ _ _ H0). *)
  exists static, O.
  by rewrite right_id.
Qed.

Lemma Nat_iter_assoc (A : Type) (E : Equiv A) n (f : A -> A -> A) x y :
  Equivalence equiv ->
  Assoc equiv f ->
  Proper ((≡) ==> (≡) ==> (≡)) f ->
  Nat.iter n (f x) (f x y) ≡ f (Nat.iter n (f x) x) y.
Proof.
  intros.
  rewrite -Nat_iter_S_r.
  induction n; first done.
  simpl in IHn.
  by rewrite /= IHn assoc.
Qed.

(* Global Instance Nat_iter_proper (A : Type) n (f : A -> A) :
  Proper (eq ==> eq) (λ x, f (@Nat.iter n A f x)).
Proof.
  intros ???.
  simpl.
  Proper ((pointwise_relation A eq f) ==> eq) (Nat.iter n).
  Moniod A ->
  Comm (Nat.iter n f)
  Monoid (Nat.iter n f).
  Proper (eq ==> eq) (Nat.iter n f).
  Proof.
Global Instance lft_bor_alive_ne κ n : Proper (dist n ==> dist n) (lft_bor_alive κ). *)

Lemma Nat_iter_mul n1 {A : Type} n2 f (x y : A) :
             Nat.iter (n1 * n2) (f x) y = Nat.iter n1 (Nat.iter n2 (f x)) y.
Proof.
  intros.
  induction n1; first done.
  by rewrite /= Nat_iter_add IHn1.
Qed.

(* Lemma Nat_iter_inj {A : Type} f g : (∀ x, f x = g x) → ∀ n (a : A),
      Nat.iter n f a = Nat.iter n g a.
Proof.
  intros H0 n a.
  induction n; first done.
  rewrite /= H0.
  f_equal.
  apply IHn.
Qed. *)

Global Instance Nat_iter_proper {A : Type} n a : Proper (pointwise_relation A eq ==> eq) (λ f, Nat.iter n f a).
Proof.
  clear -A.
  intros ??.
  intros.
  induction n; first done.
  by rewrite /= -IHn -H.
Qed.

Lemma Nat_iter_inj n {A : Type} (f : A -> A -> A) x1 a1 x2 a2 :
  Assoc eq f ->
  Comm eq f ->
  f (Nat.iter n (f x1) a1) (Nat.iter n (f x2) a2) =
  Nat.iter n (f (f x1 x2)) (f a1 a2).
Proof.
  clear.
  intros.
  induction n; first done.
  by rewrite /= -IHn -!assoc (assoc _ x2 _ _) (comm _ x2 (Nat.iter _ _ a1)) -assoc.
Qed.

Lemma Nat_iter_swap n {A : Type} {E : Equiv A} (f : A -> A -> A) (x : A) :
  Equivalence equiv ->
  Assoc equiv f ->
  Proper ((≡) ==> (≡) ==> (≡)) f ->
  ∀ a, Nat.iter (S n) (f x) a ≡ f (Nat.iter n (f x) x) a.
Proof.
  clear.
  intros.
  rewrite -Nat_iter_assoc.
  by rewrite -Nat_iter_S_r.
Qed.

Lemma lft_incl_syntactic'_trans
  (*(lft_intersect_inj_1 : ∀ κ, Inj eq eq (lft_intersect κ))
  (lft_intersect_inj_2 : ∀ κ, Inj eq eq (λ κ', lft_intersect κ' κ))*)

      κ κ' κ'' : (lft_incl_syntactic' κ κ')%I → (lft_incl_syntactic' κ' κ'')%I → (lft_incl_syntactic' κ κ'')%I.
Proof.
    (*intros ?? [z Hxy%(inj (Inj := lft_intersect_inj_1 x) _ _ _)].*)
  intros [κ'0 [n' H0]]
         [κ''0 [n'' H1]].
  (* exists (κ'0 ⊓ κ''0), (n'' * n')%nat. *)
  (* assert (forall κ', Nat.iter (S n') (lft_intersect κ) κ' = lft_intersect (Nat.iter n' (lft_intersect κ) κ) κ').
  { clear.
    intros.
    rewrite -Nat_iter_assoc.
    by rewrite -Nat_iter_S_r. } *)
  (* k'^(S n'') = κ'' * κ''0
     k^(S n') = κ' * κ'0
     (k^(S n'))^(S n'') = (κ' * κ'0)^(S n'') = (k')^(S n'') * (κ'0)^(S n'')
       = (κ'' * κ''0) * (κ'0)^(S n'')
(n' + 1)(n'' + 1) - 1 =
  n'(n'' + 1) + n''
   *)
  (* exists (Nat.iter (S n'') (lft_intersect κ'0) (κ'' ⊓ κ''0)), ((S n'') * n' + n'')%nat. *)
  exists (Nat.iter (S n'') (lft_intersect κ'0) κ''0), ((S n'') * n' + n'')%nat.
  (* rewrite Nat_iter_add.
  rewrite H2.*)
  rewrite (Nat_iter_S_r (n'') (lft_intersect κ'0)).
  rewrite Nat_iter_assoc.
  rewrite (comm _ _ κ''0).
  rewrite assoc. (*(comm _ κ'' κ'0).*)
  rewrite -H1.
  rewrite Nat_iter_inj.
  rewrite -H0.
  (* rewrite -H2.
  rewrite -Nat_iter_add. *)
  replace (S n'' * n' + n'')%nat with (n'' * S n' + n')%nat;
    last by rewrite (Nat.mul_comm n'' (S n')) /= (Nat.mul_comm n' n''); omega.
  rewrite Nat_iter_add.
  rewrite Nat_iter_mul.
  (* assert (forall κ', Nat.iter (S n') (lft_intersect κ) κ' = lft_intersect (Nat.iter n' (lft_intersect κ) κ) κ').
  { clear.
    intros.
    rewrite -Nat_iter_assoc.
      by rewrite -Nat_iter_S_r. } *)
   by rewrite (Nat_iter_proper _ _ _ ((lft_intersect (Nat.iter n' (lft_intersect κ) κ))) (Nat_iter_swap n' lft_intersect κ _ _ _)).
 Qed.
(*  pose proof (H5 _ H4).

  

      
  f_equal.
  induction n'.
  - simpl.
    unfold Nat.iter.
  replace κ with (κ ⊓ static) at 3; last by rewrite right_id.
  
  simpl.

  rewrite -Nat_iter_assoc.
  rewrite Nat_iter_S.
  assert (lft_intersect (Nat.iter n' (lft_intersect κ) κ) =
          Nat.iter n' (lft_intersect κ) ).
  rewrite -H2.
  rewrite -H2.
  rewrite (assoc _ κ' κ'0).
  cbn.
  
  rewrite -Nat_iter_assoc.
  rewrite -Nat_iter_add.
  rewrite Nat_iter_S_r.
  rewrite H1.
  rewrite -H0.
  
  induction n''.
  - simpl in H1.
    simpl.
    rewrite H0.
    rewrite H1.
    rewrite -assoc.
    rewrite assoc.
    rewrite (comm _ κ κ'').
    rewrite (comm _ κ''0 κ'0).
    rewrite -assoc.
    rewrite (assoc _ κ κ'0).
    rewrite (comm _ κ κ'0).
    rewrite -!assoc.
    rewrite (comm _ κ κ''0).
    rewrite assoc.
    rewrite assoc.
    rewrite assoc.
    rewrite assoc.
    rewrite assoc.
    rewrite -assoc.
    rewrite (comm _ κ'' κ''0).
    rewrite -assoc.
    rewrite -(comm _ κ'0 κ''0).
    rewrite -assoc
    simpl in *.
    by rewrite /= H0 H1 -assoc (comm _ κ'0 κ''0).
  - rewrite Nat_iter_S_r.
    (* rewrite Nat_iter_assoc. *)
    rewrite -H2.
    rewrite -Nat_iter_add.
    replace (n'' * S n' + S n')%nat with (S (n'' * S n' + n'))%nat by omega.
    rewrite -H2 -Nat_iter_add in IHn''.
    
    rewrite Nat_iter_S.
    rewrite Nat_iter_S.
    rewrite assoc.
    rewrite (comm _ κ'' κ'0).
    rewrite -assoc.
    simpl in H1.
    simpl in H1.
    rewrite -Nat_iter_S.
    rewrite Nat_iter_S_r.
    rewrite H0.
    rewrite Nat_iter_assoc.
    rewrite assoc.
    rewrite (comm _ κ'' κ'0).
    rewrite -assoc.
    rewrite -Nat_iter_S.
    rewrite Nat_iter_assoc.
    rewrite H0.

    rewrite H0.
    
    
    rewrite -H2.
    rewrite H0.
    
    
    simpl.
    

  revert (*κ'1*) κ'' H1.
  induction n''.
  - rewrite H0.
  rewrite H2.
  clear H3.
  rewrite H0.




  (* exists (Nat.iter (S n'') (lft_intersect κ'0) κ''0), ((S n'') * n' + n'')%nat. *)
  rewrite Nat_iter_add.
  rewrite H2.
  (* rewrite H0. *)
  clear H3.
  (* revert n' H0. *)
  (* remember κ' as κ'1 in H1.
  rewrite {1}Heqκ'1 in H1.
  clear Heqκ'1. *)
  revert (*κ'1*) κ'' H1.
  induction n''.
  - intros.
    simpl in H1.
    simpl.
    by rewrite /= H0 H1 -assoc (comm _ κ'0 κ''0).
  - intros.
    rewrite Nat_iter_S_r.
    (* rewrite Nat_iter_assoc. *)
    simpl.
    rewrite assoc.
    rewrite (comm _ κ'' κ'0).
    rewrite -assoc.
    rewrite -Nat_iter_S.
    rewrite Nat_iter_assoc.
    rewrite H0.
    (* rewrite -IHn''. *)
    (* rewrite -IHn''. (S n')). *)
    (* rewrite (comm _ κ'0 (Nat.iter _ _ _)). *)
    simpl.
    rewrite -H2.
    rewrite -Nat_iter_add.
    (*rewrite -IHn''. (S n')).*)
    (* rewrite -Nat_iter_add.
    rewrite -H2.
    (* f_equal. *) *)
    replace κ with (κ ⊓ static) at 3; last by rewrite right_id.
    rewrite -(Nat_iter_S_r n'' (lft_intersect κ) static).
    rewrite (comm _ (lft_intersect κ' _) _).
    rewrite Nat_iter_S.
    rewrite -assoc.
    rewrite Nat_iter_assoc.

    rewrite (assoc _ κ'0 κ'').
    rewrite -(IHn'' _ (S n')).
    rewrite -H2.
    rewrite -Nat_iter_add.
    replace κ with (κ ⊓ static) at 5; last by rewrite right_id.
    rewrite -(Nat_iter_S_r _ (lft_intersect κ) static).
    rewrite Nat_iter_S.
    simpl in H1.

    rewrite (assoc _ κ'0 κ'').
    rewrite -IHn''.
    rewrite -H2.
    rewrite -Nat_iter_add.
    replace κ with (κ ⊓ static) at 5; last by rewrite right_id.
    rewrite -(Nat_iter_S_r _ (lft_intersect κ) static).
    rewrite Nat_iter_S.
    rewrite (comm _ κ'0).
    rewrite -assoc.
    rewrite (comm _ κ).
    rewrite -assoc.
    rewrite (comm _ _ κ).
    rewrite (assoc _ _ κ κ'0).
    rewrite (Nat_iter_assoc _ _ _ lft_intersect κ).
    simpl.
    rewrite Nat_iter_add.
    rewrite Nat_iter_assoc.

    rewrite (comm _ κ'0).
    rewrite Nat_iter_S.
    rewrite -assoc.
    simpl.
    rewrite -Nat_iter_assoc.
    f_equal.
    f_equal.
    admit.
    simpl in H1.
    
    Set Printing All.

    f_equal.
    rewrite -(Nat_iter_add n' (n'' * n') (lft_intersect κ)).

    rewrite (Nat_iter_assoc n'' (lft_intersect κ) static).
    Set Printing All.
    f_equal (λ x, _ ⊓ x).
    rewrite (comm _ (_ κ' _) (_ κ _)).
    rewrite -assoc.
    rewrite Nat_iter_assoc.

    
    rewrite -assoc.

    rewrite (Nat_iter_assoc _ _ (n'' * n') lft_intersect κ).
    f_equal.
    rewrite -(Nat_iter_assoc _ _ (S n'') (λ κ, Nat.iter n'' (lft_intersect κ)) κ κ'0).
    pose (
(Nat.iter n''
   (lft_intersect (Nat.iter (S n'') ((λ κ : lft, Nat.iter n'' (lft_intersect κ)) κ) κ)) κ'0)).
    simpl in l.
    simpl.
    rewrite -(Nat_iter_assoc _ _ (S n'') (λ κ, Nat.iter n'' (lft_intersect κ)) κ κ'0).

    rewrite H0.
    rewrite -IHn''.
    rewrite (comm _ κ'0 (Nat.iter _ _ _)).
    rewrite -(Nat_iter_assoc _ _ (S n'') (λ κ, Nat.iter n' (lft_intersect κ)) κ).

    rewrite -(Nat_iter_assoc _ _ n'' lft_intersect κ).
    rewrite H0.
    rewrite -H0.

    rewrite Nat_iter_assoc.
    rewrite H0.
rewrite H0.
    rewrite Nat_iter_assoc
    rewrite -Nat_iter_assoc.
    
    rewrite -(Nat_iter_assoc _ _ n'' lft_intersect κ).
    rewrite -{2}Nat_iter_assoc.
    rewrite H3.
    

    rewrite (comm _ κ'0 (Nat.iter _ _ _)).
    rewrite -(Nat_iter_assoc _ _ n'' lft_intersect κ'0).
    rewrite -{2}(Nat_iter_assoc _ _ n'').
    (lft_intersect κ'0) ).
    rewrite Nat_iter_S_r.
    rewrite -Nat_iter_assoc.

    rewrite -H0.
    
    rewrite -H1.
    rewrite H0.
    rewrite -assoc.
    f_equal.
    
    simpl in *.
    rewrite (comm _ κ'' _).
    rewrite H1.
    
    rewrite -(Nat_iter_assoc _ _ n' (lft_intersect) κ''0 κ'').
    rewrite -H0.
  rewrite H2.
  rewrite H3.
  replace κ with (κ ⊓ static) at 1; last by rewrite right_id.

  rewrite H2.
  rewrite H0.
  rewrite -(Nat_iter_assoc _ _ n'').
  rewrite -H3.
  replace κ with (κ ⊓ static) at 1; last by rewrite right_id.
  rewrite -Nat_iter_S_r.
  rewrite -H1.
  rewrite H2.
  rewrite -H1.

  
  rewrite Nat_iter_add H2.
  clear H2.
  rewrite H3.
  f_equal.
  rewrite (comm _ κ'0 κ''0) assoc -H1.


  induction n''.
  apply H2.
    done.
    - 
      

  
  
  exists (κ'0 ⊓ κ''0), (n'' + n')%nat.
  rewrite Nat_iter_add.
  replace κ with (κ ⊓ static) at 3; last by rewrite right_id.
  rewrite -(Nat_iter_S_r n' (lft_intersect κ) static) Nat_iter_S.
  rewrite -(Nat_iter_S_r n'' (lft_intersect κ) (Nat.iter n' (lft_intersect κ) static)) Nat_iter_S.
  

  
  rewrite right_id. apply right_id. by rewrite right_id.
  rewrite H0.
  rewrite (comm _ κ'0 κ''0) assoc.
  rewrite -H1.
  rewrite Nat_iter_S_r.
  rewrite -(Nat_iter_S n'' (lft_intersect κ')).
  rewrite Nat_iter_S_r.
  rewrite -Nat_iter_S_r.
  f_equal.
  exists (κ'0 ⊓ κ''0), (n'' + n')%nat.
  rewrite Nat_iter_add.
  rewrite H0.
  clear n' H0.
  induction n''.
  - simpl in *.
    by rewrite H1 -assoc (comm _ κ''0 κ'0).
  - rewrite (comm _ κ'0 _) assoc.
    rewrite -H1.
    rewrite Nat_iter_S_r.
    rewrite Nat_iter_S_r.
    simpl.
    f_equal.
    
    rewrite -assoc.
    !assoc. rewrite (comm _ κ''0 κ'0).
    congruence.
    done.
  rewrite -(Nat_iter_S_r n'' (lft_intersect κ) (κ'0)).
    
  
  


  exists (n + n'').
  apply (Nat_iter_add.
  
  intros [κ'0 H0%(inj (Inj := lft_intersect_inj_1 κ) _ _ _)]
         [κ''0 H1%(inj (Inj := lft_intersect_inj_1 κ') _ _ _)].
  exists (κ'0 ⊓ κ''0).
  f_equal.
  by rewrite -H0 -H1 -!assoc (comm _ κ''0 κ'0).
  (*congruence.
  rewrite assoc.
  rewrite 
  congruence.
  cnog
  rewrite (comm _ κ'' _) !assoc -assoc -(comm _ κ'' _).
  congruence.
  rewrite 
  rewrite -assoc.
  rewrite assoc.
  rewrite assoc.
  
  rewrite assoc.
  rewrite -assoc.

  rewrite !assoc.
 rewrite -assoc.
  rewrite assoc.
  rewrite (assoc κ'' .
  congruence.*)
Qed.*)

Lemma Nat_iter_comm (A : Type) (E : Equiv A) n (f : A -> A -> A) x y z :
  Equivalence equiv ->
  Assoc equiv f ->
  Comm equiv f ->
  Proper ((≡) ==> (≡) ==> (≡)) f ->
  f (Nat.iter n (f x) y) z ≡ f (Nat.iter n (f x) z) y.
Proof.
  intros.
  induction n; first done.
  rewrite /=.
  by rewrite /= -assoc IHn.
Qed.

Lemma Nat_iter_assoc_2 (A : Type) (E : Equiv A) n (f : A -> A -> A) x y z :
  Equivalence equiv ->
  Assoc equiv f ->
  Proper ((≡) ==> (≡) ==> (≡)) f ->
  (*Nat.iter n (f x) (f x y) ≡ f (Nat.iter n (f x) x) y.*)
  Nat.iter n (f (f x y)) (f x z) ≡ f (Nat.iter n (f (f x y)) x) z
(*Nat.iter n (f (f x y)) (f x y) ≡ f (Nat.iter n (f (f x y)) x) y.*).

Proof.
  intros.
  induction n; first done.
  by rewrite /= IHn -!assoc.
Qed.


Lemma lft_syntactic'_intersect_mono
(*       (lft_intersect_inj_1 : ∀ κ, Inj eq eq (lft_intersect κ))
  (lft_intersect_inj_2 : ∀ κ, Inj eq eq (λ κ', lft_intersect κ' κ))*)
 κ1 κ1' κ2 κ2' :

  (lft_incl_syntactic' κ1 κ1')%I → (lft_incl_syntactic' κ2 κ2')%I → (lft_incl_syntactic' (κ1 ⊓ κ2)  (κ1' ⊓ κ2'))%I.
Proof.
  intros [κ'0 [n' H0]]
         [κ''0 [n'' H1]].
  (* (k1 + k2)^(S n' * S n'') =
     (k1^(S n'))^(S n'') * (k2^(S n''))^(S n') =
     (k1^(S n') * k2^(S n'')) * (k1^(S n'))^n'' * (k2^(S n''))^n' =
     (k1' * κ'0) * (κ2' * κ''0) * (k1' * κ'0)^n'' * (κ2' * κ''0)^n' =
     (k1' * κ2') * (κ'0 * κ''0) * (k1' * κ'0)^n'' * (κ2' * κ''0)^n' =
     (k1' * κ2') * (κ'0 * κ''0) * (k1^(S n'))^n'' * (k2^(S n''))^n' =
     (k1' * κ2') * (κ'0 * κ''0) * (k1^(n''))^(S n') * (k2^(n'))^(S n'')
*)
  exists (Nat.iter (n'') (lft_intersect (κ1' ⊓ κ'0)) κ'0 ⊓
          Nat.iter (n') (lft_intersect (κ2' ⊓ κ''0)) κ''0),
         ((S n'') * n' + n'')%nat.
  rewrite Nat_iter_add -!Nat_iter_inj.

  rewrite assoc -(assoc _ κ1' κ2') (comm _ κ2' _) -!assoc assoc.
  rewrite  (comm _ κ1' _) (Nat_iter_comm _ _ n'') -Nat_iter_assoc_2.
  rewrite (comm _ κ2' _) (Nat_iter_comm _ _ n') -Nat_iter_assoc_2.

  rewrite -H0 -H1.
  rewrite -(Nat_iter_proper _ _ _ _ (Nat_iter_swap n' lft_intersect κ1 _ _ _)).
  rewrite -(Nat_iter_proper _ _ _ _ (Nat_iter_swap n'' lft_intersect κ2 _ _ _)).
  rewrite -!Nat_iter_mul -!Nat_iter_add.
  do 2 f_equal; rewrite (Nat.mul_comm _ (S _)) /=;
                            try omega; rewrite {1}Nat.mul_comm; try omega.
Qed.

Lemma lft_incl_syntactic'_glb
  (* Global Declare Instance lft_intersect_inj_1 κ : Inj eq eq (lft_intersect κ).
  Global Declare Instance lft_intersect_inj_2 κ : Inj eq eq (λ κ', lft_intersect κ' κ). *)
  (*(lft_intersect_inj_1 : ∀ κ, Inj eq eq (lft_intersect κ))
  (lft_intersect_inj_2 : ∀ κ, Inj eq eq (λ κ', lft_intersect κ' κ))*)
      κ κ' κ'' :
  (lft_incl_syntactic' κ κ')%I → (lft_incl_syntactic' κ κ'')%I → (lft_incl_syntactic' κ (κ' ⊓ κ''))%I.
Proof.
  intros [κ'0 [n' H0]]
         [κ''0 [n'' H1]].
  exists (Nat.iter (n'') (lft_intersect (κ' ⊓ κ'0)) κ'0 ⊓
          Nat.iter (n') (lft_intersect (κ'' ⊓ κ''0)) κ''0),
         ((S n'' * n' + S n'') + (S n'' * n' + n''))%nat.
  rewrite Nat_iter_add.

  rewrite assoc -(assoc _ κ' κ'') (comm _ κ'' _) -assoc -assoc assoc.
  rewrite (comm _ κ' _) (Nat_iter_comm _ _ n'') -Nat_iter_assoc_2.
  rewrite (comm _ κ'' _) (Nat_iter_comm _ _ n') -Nat_iter_assoc_2.

  rewrite -H0 -H1.
  rewrite -(Nat_iter_proper _ _ _ _ (Nat_iter_swap n' lft_intersect κ _ _ _)).
  rewrite -(Nat_iter_proper _ _ _ _ (Nat_iter_swap n'' lft_intersect κ _ _ _)).
  rewrite -!Nat_iter_mul -!Nat_iter_add.
  rewrite -Nat_iter_assoc (comm _ κ _) -Nat_iter_assoc -Nat_iter_add -Nat_iter_S_r -assoc.
  f_equal.
  rewrite /= !(Nat.mul_comm _ (S _)) /= Nat.mul_comm.
  omega.
  (*(* Want: κ' ⊓ κ'' + something = κ0 + κ
   Then: ∀ κ0' κ0'', ∃ κ'0 κ''0, (κ0' + κ0'') + (κ'0 + κ''0) + (κ' + κ'') = (κ0' + κ0'') + (k + k).
   Then: ∀ κ0' κ0'', ∃ κ'0 κ''0, (κ0' + κ0'') + (κ'0 + κ''0) + (κ' + κ'') = (κ0' + κ0'') + (k + k).

   Then: ∃ κ'0 κ''0, (κ0 + κ0) + (κ'0 + κ''0) + (κ' + κ'') = (κ0 + κ0) + (k + k).
         ∀ κ0, ∃ κ'0 κ''0, (κ0 + κ'0 + κ') = k0 + κ ∧ (κ0 + κ''0 + κ'') = κ0 + κ

   Then: ∃ κ'0 κ''0, (κ0 + κ0) + (κ'0 + κ''0) + (κ' + κ'') = (κ0 + κ0) + (k + k).

    
   *)
  specialize (H0 κ') as [κ'0 H0].
  specialize (H1 κ'0) as [κ''0 H1].
  rewrite !left_id in H0.
  rewrite -{1}H0 in H1.

  

  specialize (H0 κ0) as [κ'0 H0].
  specialize (H1 κ0) as [κ''0 H1].
  exists (κ0 ⊓ (κ' ⊓ κ'')).
         [κ'0 H0]
         [κ''0 H1].
  pose proof (inj (Inj := lft_intersect_inj_1 κ) _ _ _ H0).
  pose proof (inj (Inj := lft_intersect_inj_1 κ) _ _ _ H1).
  exists (κ'0).
  set_solver.
  intuition congruence.
  rewrite H2 in H0.

  intros [κ'0 H0%(inj (Inj := lft_intersect_inj_1 κ) _ _ _)]
         [κ''0 H1%(inj (Inj := lft_intersect_inj_1 κ) _ _ _)] .
  exists static.

  intros [κ'0 H0] [κ''0 H1].

  enough (lft_incl_syntactic' (κ ⊓ κ) ((κ'0 ⊓ κ''0) ⊓ (κ' ⊓ κ''))).
   
  assert (
  exists static.
  apply (inj (Inj := lft_intersect_inj_1 κ) _ κ κ'').

  enough (lft_in
   enough (lft_incl_syntactic' (κ ⊓ κ) ((κ'0 ⊓ κ''0) ⊓ (κ' ⊓ κ''))).
   rewrite !assoc in H2.
   
 
  enough (lft_incl_syntactic' (κ ⊓ κ) (κ ⊓ (κ' ⊓ κ''))).
  exists (static).
  rewrite (inj (Inj := lft_intersect_inj_1 κ) _ κ κ'').
 

  intros H0 H1.
  enough (lft_incl_syntactic' (κ ⊓ κ) (κ ⊓ (κ' ⊓ κ''))).
  pose proof (@inj).
  pose (λ κ, inj _ (lft_intersect_inj_2 κ)).
  rewrite (inj (Inj := lft_intersect_inj_2 κ) _ κ κ'').
  (*Existing Instance (*Inj eq eq (lft_intersect κ))*)lft_intersect_inj_1 : Inj eq eq (lft_intersect κ).*)
  { apply inj.
  (*apply (lft_incl_syntactic'_trans _ (κ'0 ⊓ κ''0) _).*)
  intros [κ'0 H0] [κ''0 H1].
  apply (lft_incl_syntactic'_trans _ (κ'0 ⊓ κ''0) _).
  
  exists (κ'0 ⊓ κ''0).
  rewrite -assoc.
  rewrite (comm _ κ''0 _) -!assoc assoc (comm _ κ'' κ''0).
  congruence. *)
Qed.


(* Lemma lft_incl_syntactic'_glb κ κ' κ'' : (lft_incl_syntactic' κ κ')%I → (lft_incl_syntactic' κ κ'')%I → (lft_incl_syntactic' κ (κ' ⊓ κ''))%I.
Proof.
  intros [κ'0 H0] [κ''0 H1].
  apply (lft_incl_syntactic'_trans _ (κ'0 ⊓ κ''0) _).
  

  rewrite lft_syntactic'_intersect_mono.
  intros [κ'0 H0] [κ''0 H1].
  enough (lft_incl_syntactic' (κ' ⊓ κ''0)).
  apply 
  apply (lft_syntactic'_intersect_mono κ κ'').
  apply lft_incl_syntactic_congruence.
  intros [κ'0 H0] [κ''0 H1].
  exists (κ'0 ⊓ κ''0).
  rewrite -assoc.
  rewrite (comm _ κ''0 _) -!assoc assoc (comm _ κ'' κ''0).
  congruence.
Qed. *)

Lemma lft_incl_syntactic'_acc
  (E : coPset) (κ κ' : lft) (q : Qp) :
  ↑lftN ⊆ E → lft_incl_syntactic' κ κ' → (q).[κ] ={E}=∗ ∃ q' : Qp, (q').[κ'] ∗ ((q').[κ'] ={E}=∗ (q).[κ]).
Proof.
  (* (lft_intersect_inj_1 : ∀ κ, Inj eq eq (lft_intersect κ))
  (lft_intersect_inj_2 : ∀ κ, Inj eq eq (λ κ', lft_intersect κ' κ))

      κ κ' q :
  (lft_incl_syntactic' κ κ')%I → q.[κ] -∗ ∃ q', q'.[κ'] ∗ (q'.[κ'] -∗ q.[κ]).
Proof. *)
  iIntros (? H1).
  apply lft_incl_syntactic'_semantic in H1.
  by iApply lft_incl_acc; [done | iApply H1].
  (*iApply H1.
  iPureIntro.
  done.
  rewrite lft_incl_syntactic'_semantic.
  iIntros ([κ'0 [n' ?]]) "Hq".
  iPoseProof (lft_tok_sep (q)%Qp κ' κ with "[Hq]") as "[Hq' Hq'']".
  { replace κ with (κ ⊓ static) in H0 at 2; last by rewrite right_id.
    rewrite -(Nat_iter_S_r n' (lft_intersect κ) static) Nat_iter_S in H0.
    assert (κ' ⊓ κ'0 ⊓ κ = κ' ⊓ κ'0 ⊓ κ) by done.
    rewrite -{1}H0 in H1.
    

  rewrite lft_tok_sep.
  iRewrite lft_tok_sep in "Hq".
    as "[Hq Hq']".
  iPoseProof (lft_incl_syntactic'_semantic _ _ H0) as "Hincl".
  iIntros.
  iPoseProof (lft_incl_acc with "Hincl") as "H".
  iExists (q') .
  iApply lft_incl_acc.
  
  iExists (q).
  iIntros ([κ'0 [n' ?]]) "Hq".
  (* pose proof (lft_intersect_acc). *)
  (*rewrite -H0.
  rewrite -{1}(lft_tok_sep q κ κ').
  iDestruct "Hq" as "[Hq' Hq'']".
  iExists q.
  iFrame.
  rewrite H0.
  iIntros.
  iFrame "Hq".
  iFrame.
  iPoseProof (lft_intersect_acc κ κ' q q with "Hq") as "Hq'".
  rewrite H0.
  iExists q.*)
  
  (*setoid_rewrite (lft_tok_sep  q κ κ').*)
  iExists q.
  
  rewrite /= in H0.
  iSplitL. first by iFrame "Hq".
  iSplitL; iFrame "Hq".
  iFrame "Hq".
  iS

  iPoseProof (lft_tok_sep (q)%Qp κ' κ with "[Hq]") as "[Hq' Hq'']".
  { replace κ with (κ ⊓ static) in H0 at 2; last by rewrite right_id.
    rewrite -(Nat_iter_S_r n' (lft_intersect κ) static) Nat_iter_S in H0.
    rewrite -{1}H0.
      by rewrite -{1}H0 comm. }
  iExists q.
  iFrame "Hq'".
  by iIntros.*)
Qed.

Lemma lft_incl_syntactic'_dead (E : coPset) (κ κ' : lft) : ↑lftN ⊆ E → (lft_incl_syntactic' κ κ')%I → [†κ'] ={E}=∗ [†κ].
  iIntros (H0 H1).
  iApply lft_incl_dead; first done.
  by iApply lft_incl_syntactic'_semantic.
Qed.

(* Lemma lft_syntactic_eternalize E q κ :
  q.[κ] ={E}=∗ ⌜static ⊑₀ κ⌝.
Proof.
  iIntros "Hκ".
  iDestruct (lft_tok_dead with "Hκ") as "Hfoo".
  iPoseProof (lft_dead_or static κ) as "Hp".
  iPoseProof (lft_dead_static) as "Hs".
  rewrite /lft_incl_syntactic.
  iDestruct "Hp" as "[X Y]".
  rewrite lft_intersect_left_id.
  iAssert ([†static] ∨ [†κ] -∗ False)%I with "[Hfoo]" as "Hy".
  { iIntros "Hstatic".
    iDestruct "Hstatic" as "[X'|Y']".
    by iApply "Hs".
    by iApply "Hfoo".
    iApply "Y".
     
    iApply 
    { 
  iApply "Hs".
  iExFalso.
  iApply "Hfoo".
  
  iApply 
  iApply "Y".
  iDestruct "X" as "[A _]".
  
  rewrite /lft_incl
  
  first done.

  iDestruct "Hκ" as (q'') "Hκ".
  iIntros "Hκ". iMod (inv_alloc lftN _ (∃ q, q.[κ])%I with "[Hκ]") as "#Hnv".
  { iExists _. done. }
  (*iApply lft_incl_intro. *)
  rewrite /lft_incl_syntactic.
  (* iIntros (q') "$".  *)
  iInv lftN as ">Hκ" "_". done. iDestruct "Hκ" as (q'') "Hκ".
    iDestruct (lft_tok_dead with "Hκ H†") as "[]".
  iInv 
  iIntros "!>".
  
  iSplitL.
  iIntros "!> !#". iSplitL.
  - iIntros (q') "$". iInv lftN as ">Hκ" "Hclose". iDestruct "Hκ" as (q'') "[Hκ1 Hκ2]".
    iMod ("Hclose" with "[Hκ2]") as "_". { iExists _. done. }
    iModIntro. iExists _. iFrame. iIntros "_". done.
  - iIntros "H†". iInv lftN as ">Hκ" "_". iDestruct "Hκ" as (q'') "Hκ".
    iDestruct (lft_tok_dead with "Hκ H†") as "[]".
Qed. *)


(*Lemma lft_incl_syntactic_intro κ κ' :
  □ ((∀ q, q.[κ] ={↑lftN}=∗ ∃ q', q'.[κ'] ∗ (q'.[κ'] ={↑lftN}=∗ q.[κ])) ∗
      ([†κ'] ={↑lftN}=∗ [†κ])) -∗ ⌜κ ⊑₀ κ'⌝.
Proof.
  iIntros "[#H1 H2]".
  iSpecialize ("H" with "[]").
  reflexivity.
Qed. *)

Lemma rebor_syntactic' E κ κ' P :
  ↑lftN ⊆ E →
  lft_ctx -∗ ⌜lft_incl_syntactic' κ' κ⌝ -∗ &{κ}P ={E}=∗ &{κ'}P ∗ ([†κ'] ={E}=∗ &{κ}P).
Proof.
  iIntros (?) "#LFT % Hbor". rewrite [(&{κ}P)%I]bor_unfold_idx.
  iDestruct "Hbor" as (i) "[#Hbor Hidx]".
  iMod (bor_create _ κ' with "LFT Hidx") as "[Hidx Hinh]"; first done.
  iMod (idx_bor_unnest with "LFT Hbor Hidx") as "Hbor'"; first done.
  iDestruct (bor_shorten with "[] Hbor'") as "$".
  { iApply lft_incl_glb. by iApply lft_incl_syntactic'_semantic. iApply lft_incl_refl. }
  iIntros "!> H†". iMod ("Hinh" with "H†") as ">Hidx". auto with iFrame.
Qed.

Lemma lft_incl_syntactic'_static κ : (lft_incl_syntactic' κ static)%I.
Proof.
  exists κ, O.
  cbn.
  by rewrite lft_intersect_left_id.
Qed.

Lemma lft_intersect_list_elem_of_incl_syntactic' κs κ :
  κ ∈ κs → (lft_incl_syntactic' (lft_intersect_list κs) κ)%I.
Proof.
  induction 1 as [|???? IH].
  - apply lft_intersect_incl_syntactic'_l.
  - eapply lft_incl_syntactic'_trans; last apply IH. (* FIXME: Why does "done" not do this? Looks like "assumption" to me. *)
    apply lft_intersect_incl_syntactic'_r.
Qed.

(* Global Instance big_opL_from_pure (PROP : bi) (b : bool) (op : PROP -> PROP -> PROP) A (l : list A) (op' : Prop -> Prop -> Prop) (P : A → PROP) (φ : A → Prop) `(Monoid _ op) (φ' : Prop) `(Assoc Prop iff op') : FromPure b monoid_unit φ' → (∀ a, FromPure b (P a) (φ a)) → (∀ (φ1 φ2 : Prop) (P1 P2 : PROP), FromPure b P1 φ1 → FromPure b P2 φ2 → FromPure b (op P1 P2) (op' φ1 φ2)) -> FromPure b (big_opL op (λ _ x, P x) l) (foldr (λ x, op' (φ x)) φ' l).
Proof.
  intros.
  (* assert (P = op P monoid_unit). *)
  induction l; first done.
  by rewrite /=; apply _.
Qed.

Global Instance big_opL_into_pure (PROP : bi) (op : PROP -> PROP -> PROP) A (l : list A) (op' : Prop -> Prop -> Prop) (P : A → PROP) (φ : A → Prop) `(Monoid _ op) (φ' : Prop) `(Assoc Prop iff op') : IntoPure monoid_unit φ' → (∀ a, IntoPure (P a) (φ a)) → (∀ (φ1 φ2 : Prop) (P1 P2 : PROP), IntoPure P1 φ1 → IntoPure P2 φ2 → IntoPure (op P1 P2) (op' φ1 φ2)) -> IntoPure (big_opL op (λ _ x, P x) l) (foldr (λ x, op' (φ x)) φ' l).
Proof.
  intros.
  (* assert (P = op P monoid_unit). *)
  induction l; first done.
  by rewrite /=; apply _.
Qed. *)

(*Global Instance wand_pure (PROP : bi) (P1 P2 : PROP) (Φ1 Φ2 : Prop) : IntoPure P1 Φ1 → IntoPure P2 Φ2 → IntoPure (bi_wand P1 P2) (Φ1 → Φ2).
Proof.
  intros.
  clear Σ H.
  rewrite /IntoPure.
  rewrite /IntoPure in H0.
  rewrite /IntoPure in H1.
  rewrite bi.entails_eq_True.
  iIntros "H".
  rewrite (bi.entails_eq_True P1 P2).
  
  iIntros "H".

  iApply bi.pure_wand_forall; last first.
  

  reflexivity.
  iIntros "%".
  rewrite bi.pure_wand_forall.
  replace (⌜Φ1 → Φ2⌝%I) with (∀ _ : Φ1, P2)%I.
  iIntros.
  rewrite -H0.
  iPureIntro.
  rewrite -bi.pure_wand_forall.
  assert (@bi_pure PROP Φ1).
  replace P1 with (@bi_pure PROP Φ1)%I.
  replace P2 with (@bi_pure PROP Φ2)%I.
  by iIntros "%".
  Set Printing All.
  rewrite H0.
  iPureIntro.
  rewrite H0.
  rewrite H.
  apply _.
  done.
  apply _.
  iDestruct "H" as "%".
  rewrite bi.pure_wand_forall.
  iDestruct "H" as "%".
  iIntros ""
  app
  assert (Absorbing P2).
  { rewrite /Absorbing.
    iIntros "H". }
    
  rewrite bi.pure_wand_forall.
  
  iIntros.
  
  apply _.
  rewrite /=.
  iIntros "H".
  rewrite /IntoPure.
  rewrite /=.
  apply _. *)

  (* Lemma lctx_lft_incl_intersect κ κ' κ'' (E : elctx) (L : llctx):
    lctx_lft_incl E L κ κ' → lctx_lft_incl E L κ κ'' →
    lctx_lft_incl E L κ (κ' ⊓ κ'').
  Proof.
    iIntros (Hκ' Hκ'' ?) "HL".
    iDestruct (Hκ' with "HL") as "#Hκ'".
    iDestruct (Hκ'' with "HL") as "#Hκ''".
    iIntros "!# #HE".
    iDestruct ("Hκ'" with "HE") as "%".
    iDestruct ("Hκ''" with "HE") as "%".
    iPureIntro.
    apply lft_incl_syntactic_glb. by apply H0. by  apply H1.
    (* rewrite <-  (lft_incl_syntactic_glb κ κ' κ'').
    iPureIntro. 
    iPureIntro. apply lft_incl_syntactic_glb. by apply "Hκ'". by iApply "Hκ''". *)
  Qed. *)

(*Lemma lctx_lft_incl_intersect (E : elctx) (L : llctx)

      κ κ' κ'' :
  (∀ qL : Qp, llctx_interp L qL -∗ □ (([∗ list] x ∈ E, x.1 ⊑ x.2) -∗ κ ⊑ κ')) →
  (∀ qL : Qp, llctx_interp L qL -∗ □ (([∗ list] x ∈ E, x.1 ⊑ x.2) -∗ κ ⊑ κ'')) →
  (∀ qL : Qp, llctx_interp L qL -∗ □ (([∗ list] x ∈ E, x.1 ⊑ x.2) -∗ κ ⊑ κ' ⊓ κ'')).
    (*lctx_lft_incl E L κ κ' → lctx_lft_incl E L κ κ'' →
    lctx_lft_incl E L κ (κ' ⊓ κ'').*)
Proof.
    iIntros (Hκ' Hκ'' ?) "HL".
    iDestruct (Hκ' with "HL") as "#Hκ'".
    iDestruct (Hκ'' with "HL") as "#Hκ''".
    iIntros "!# #HE". iApply lft_incl_glb. by iApply "Hκ'". by iApply "Hκ''".
    iDestruct ("Hκ'" with "HE") as "%".
    iDestruct ("Hκ''" with "HE") as "%".
    iPureIntro.
    apply lft_incl_syntactic_glb. by apply H0. by  apply H1.
    (* rewrite <-  (lft_incl_syntactic_glb κ κ' κ'').
    iPureIntro. 
    iPureIntro. apply lft_incl_syntactic_glb. by apply "Hκ'". by iApply "Hκ''". *)

    iIntros (Hκ' Hκ'' ?) "HL".
    iDestruct (Hκ' with "HL") as "#Hκ'".
    iDestruct (Hκ'' with "HL") as "#Hκ''".
    rewrite /elctx_interp.
    rewrite /elctx_elt_interp.

    iDestruct (Hκ' with "HL") as "%".
    iDestruct (Hκ'' with "HL") as "%".
    rewrite /llctx_interp.
    rewrite /llctx_elt_interp.
    iIntros "!# %".
    iPureIntro.
    eapply lft_incl_syntactic_trans; last first.
    eapply lft_intersect_incl_syntactic_l.
    iApply lft_incl_trans; first iApply lft_intersect_incl_l.
-    by iApply lft_intersect_list_elem_of_incl.


    iDestruct (Hκ' with "HL") as "#Hκ'".
    iDestruct (Hκ'' with "HL") as "#Hκ''".

    iIntros "!# #HE".
    iDestruct ("Hκ'" with "HE") as "%".
    iDestruct ("Hκ''" with "HE") as "%".
    rewrite /elctx_interp /elctx_elt_interp.
    iDestruct ("HE" ) as "%".
    iDestruct ("Hκ'" ) as "%".
    iPureIntro.
    rewrite /= in H2.

    iApply H2.

    assert (@IntoPure (uPredI (iResUR Σ)) ([∗ list] x ∈ E, ⌜x.1 ⊑₀ x.2⌝)%I (foldr (λ x, and ((x.1 ⊑₀ x.2))) True E)) by apply _.
    { apply _.
      eapply big_opL_pure; eauto.
      apply _.
      apply _.
      apply _.
      apply _.
      by apply big_opL_pure.
    rewrite big_opL_pure.
    iDestruct ("HE" ) as "%".

    rewrite /elctx_interp/ elctx_elt_interp.
    rewrite {3}/big_opL.
    rewrite /=.
            
    iDestruct ("HE" ) as "%".
    
    iPureIntro.

    eapply lft_incl_syntactic_trans; last first.
    
    eapply lft_intersect_incl_syntactic_r.
    eapply H0.
    rewrite /lft_incl_syntactic.
-      by iApply lft_intersect_incl_r. by iApply "Hκ'".

    iIntros "!# #HE".
    iDestruct ("Hκ'" with "HE") as "%".
    iDestruct ("Hκ''" with "HE") as "%".
    iPureIntro.
    apply lft_incl_syntactic_glb. by apply H0. by  apply H1.
    (* rewrite <-  (lft_incl_syntactic_glb κ κ' κ'').
    iPureIntro. 
    iPureIntro. apply lft_incl_syntactic_glb. by apply "Hκ'". by iApply "Hκ''". *)
  Qed.*)


(*Global Instance lft_incl_syntactic'_anti_symm : AntiSymm (λ x y, ∃ ny nx, Nat.iter ny (lft_intersect x) x = Nat.iter nx (lft_intersect y) y) (λ x y, lft_incl_syntactic' x y)%I.
Proof.
  intros ?? [y' [ny H0]] [x' [nx H1]].
  induction ny.
  - simpl in *.
    rewrite H0 in H1.
    {x^2, y} * {y^3} = {x, y^2}^2.
    {x, y^2} * {x^3} = {x^2, y}^2.
      {y^3} * {x^3} = {x, y^2} * {x^2, y}.

    {x^3, y} * {y^2} = {x, y}^3.
    {x, y} * {x^2} = {x^3, y}^1.
      {y^2} * {x^2} = {x, y}^2 * {x^3, y}^0.
      

    x = y * y'.
    y^nx * y = x * x'.
    x^nx * x = y^nx * y'^nx * y * y'.
    x^nx * x = x * x' * y'^nx * y'.
    x^nx = x' * y' * y'^nx.

    x' * y' = y^nx.
    x^(nx) = y^nx * y'^(nx)
    = (y * y')^(nx).

    y^nx * y'^nx = x' * y' * y'^nx.
    y^nx = x' * y'.

    
   
    

    
    
    
  (* x^(S n_y) = y * y'
     y^(S n_x) = x * x'
     x^(S n_y) * y^(S n_x) = x * x' * y * y'
     x^(n_y) * y^(n_x) = x' * y'
     x^(S n_y) * y^(n_x) = x * x' * y' = y^(S n_x) * y'

     (x * x')^(S n_y) = y * y' * x'^(S n_y) = (y^(S n_x))^(S n_y)
     y' * x'^(S n_y) = y^((n_x + 1) * (n_y + 1) - 1)

     (n_y > 0)
     y' * x'^(n_y) * x' * x = y^((n_x + 1) * (n_y) - 1) * y^(n_x + 1) * x
                            = y^((n_x + 1) * (n_y) - 1) * x * x' * x
     y' * x'^(n_y) = y^((n_x + 1) * n_y - 1) * x

     (n_y = 0)
     y' * x' = y^((n_x + 1) - 1) = y^(n_x)
     y * y' * x' = y^(n_x + 1)
                 = x * x'
     y * y' = x

     y * y' * x'^(S n_y) = y^((S n_x)*(S n_y))
     x * x' * y'^(S n_x) = x^((S n_y)*(S n_x))

     y' * x'^(S n_y) = y^((S n_x)*(S n_y) - 1)
     x' * y'^(S n_x) = x^((S n_y)*(S n_x) - 1)

     y' * x' * x'^(n_y) = y^((S n_x)*(S n_y) - 1)
     x' * y' * y'^(n_x) = x^((S n_y)*(S n_x) - 1)
     
     x^(n_y) * y^(n_x) * x'^(n_y) = y^((S n_x)*(S n_y) - 1)
     x^(n_y) * y^(n_x) * y'^(n_x) = x^((S n_y)*(S n_x) - 1)

     x^(n_y) * y^(n_x) * x'^(n_y) = y^(n_y*(S n_x) + (S n_x) - 1) = y^(n_y *(S n_x) + n_x)
                                  = y^(n_y*(S n_x)) * y^(n_x)

     x^(n_y) * x'^(n_y) = y^(n_y * (S n_x))
     y^(n_x) * y'^(n_x) = x^(n_x * (S n_y))

     (x * x')^(n_y) = y^(n_y * (S n_x))
     
     (n_y = 0)
     static = y^(0 * (S n_x))
     

     y^(n_x) * y'^(n_x) = x^(n_x) = x^n_x
     x^(S O) = y * y'

     y^(S n_x) = x * x'
               = (y * y') * x'
     y^(n_x) = x' * y'

     y * y' = x^(S O)
     y * x' * y' = x^(S O) * x' = y^(S n_x)

     y^(S n_x) = x * x'
     y^(n_x) = x' * y'
     x = y * y'

     x' * y' * y = x * x'

     (y * y')^(n_x) = x' * y' * (y')^(n_x)
     x^(n_x) = x' * y' * (y')^(n_x)

     x^(n_x) = x' * y'^(n_x)
     

     y * y' = x * x' * y'^(n_x)
            = 

     x^(n_y+1) = y * y'
     y^(n_x+1) = x * x'

     x^(n_y+1) * x * x' = y * y' * y^(n_x+1)

     x^(n_y+1) * x' = y * y' * x'
                    = (x * x')^(n_y) * x * x'
                    = (x * x')^(n_y) * y^(n_x+1)

     Suppose n_y = 0
                    = (x * x')^0 * y^(n_x + 1)
     x * x' = y * y' * x'
            = x * x'

     x^(n_y+1) = y * y'
     y^(n_x+1) = x * x'
     x = y * y'

     if y = x * x', then
     x = x * x' * y', so
     x' * y' = static, so x' = static and y' = static

     if y^(1 + 1) = x * x', then
     x * x' = y^2
     y * y' * x' = y^2
     y' * x' = y
     x * y^2 = x * x' * y * y'
             = y * y' * x' * y * y'
     x = x' * y'^2
     x * x' = x'^2 * y'^2

     
     
     x^2 = x'^2 * y'^2 * y'^2
         = y^2 * y'^2
     
     y^2 = x * x'
     

     x = y * y'
     x = x' * y' * y'
     y * y' = x' * y' * y'

     y^2 = y * y' * x', so
     y = y' * x'.

     x * x' = y' * x' * y
     Then x * y = x' * x * y' = y * y * y' => x = y' * y
     y * y' = y' * y

     x^(n_y+1) * y^(n_x + 1) = y * y' * y^(n_x+1)
     x^(n_y+1)

     

     [n_x = 0]

     x * x' = y * y' * x'
     x = 

     y * y' * y^(n_x) = x * x'

= () (y^(S O))^(S n_x) = x * x'
               = (x)^(S n_x)

     x^(n_y) * y^(n_x) * x'^(n_y) = y^(n_y*(S n_x) + (S n_x) - 1) = y^(n_y *(S n_x) + n_x)
                                  = y^(n_y*(S n_x)) * y^(n_x)

     x * y * x'^(n_y + 2) * y'^(n_x + 2) = (x * y)^((S n_y)*(S n_x))
     x'^(n_y + 2) * y'^(n_x + 2) = (x * y)^((S n_y)*(S n_x) - 1)
     x' * y' = x^(n_y) * y^(n_x)

     x' * y' * (x^(n_y) * y^(n_x))^2 * x^n_y * y^(n_x) = (x * y)^((S n_y)*(S n_x) - 1)

     Suppose wlog n_y = n_x + n_b.  Then

     x * x' * x^(n_x + n_b) = y^(S n_x + n_b)

     y * y' * y^(n_x) = x^(S n_x)

     x^(S n_y) = x
     
      
     Then either n_y = 0, or x = static.

     (x^(S n_y))^(S n_x) = (y * y')^(S n_x) = x * x' * y'^(S n_x)
     x^((n_y + 1) * (n_x + 1) - 1) = x' * y'^(S n_x)
     y^((n_x + 1) * (n_y + 1) - 1) = y' * x'^(S n_y)

     y^((n_x + 1) * (n_y + 1) - 1) = y' * x' * x'^(n_y) = x^(n_y) * y^(n_x) * x'^(n_y)
     x^((n_y + 1) * (n_x + 1) - 1) = x' * y' * y'^(n_x) = x^(n_y) * y^(n_x) * y'^(n_x)

     y * y = x * x
     y * (x * y) * y = x * (x * y) * x
     
     y * y * y * y = x * x * x * x
     y * y * y * y = x * y * y * x
     

     y^((n_x) * (n_y) + n_x + n_y + 1 - 1) = x^(n_y) * y^(n_x) * x'^(n_y)
     x^((n_y) * (n_x) + n_y + n_x + 1 - 1) = x^(n_y) * y^(n_x) * y'^(n_x)

     y^((n_x) * (n_y) + n_y) = x^(n_y) * x'^(n_y)
     x^((n_y) * (n_x) + n_x) = y^(n_x) * y'^(n_x)

     x^((n_y) * (n_x) + n_x) * y^((n_x) * (n_y) + n_y) = x^(n_y) * x'^(n_y) * y^(n_x) * y'^(n_x)

     Suppose n_y = 0.  Then
     x^(0 * n_x + n_x) * y^(n_x * 0 + 0) = x^0 * x'^0 * y^(n_x) * y'^(n_x)
     x^(n_x) * y^0 = static * static * y^(n_x) * y'^(n_x)
     x^(n_x) = y^(n_x) * y'^(n_x)


     x^(S n_y) = y * y'
     x = y * y'

     y^(S n_x) = x * x' = y * y' * x'
     y^(n_x) = y' * x'

     Suppose n_x = 0

     static = y' * x' => x' and y' = static

     Suppose n_x = 1

     y = y' * x'

     Suppose n_x = n_y.

     x = y * y' = x' * y' * y'

     x = x' * y' * y'
     

     y^(n_x) * y'= y' * x


     y^(S n_x) = x * x'
     y^n_x * y = x * x'
     y^(n_x) * y' = x * x' * y'
     

     x^((n_y) * (n_x) + n_x) * y^((n_x) * (n_y) + n_y) = x^(n_y) * x'^(n_y) * y^(n_x) * y'^(n_y)


     x^n * y^n = x' * y'
     x^(n + 1) = y * y'
     (x^(n+1))^(n+1) = x * x' * y'^(n + 1)

     x^(n*n+2n) = x' * y' * y'^n
     y^(n*n+2n) = y' * x' ^ x'^n

     Suppose n_x = n_y.
     x^(S n) * y^(S n) = x * x' * y * y'

     x^(n_y) * y^(S n_x) = x' * y * y' = x' * x^(S n_y)
     y^(S n_x) = x' * x

     x^(S n_y) * y^(S n_x) = x' * y * y' = x' * x^(S n_y)

    
     x^(S n_y) * y^(S n_x) = x' * y * y' = x' * x^(S n_y)
 

     x^n * x * x' = y^n * y * y'
  *)
  intros x y [y' [ny Hy]] [x' [nx Hx]].
  assert (Nat.iter (S nx) (Nat.iter (S ny) (lft_intersect x)) static = Nat.iter (S nx) (lft_intersect (y ⊓ y')) static)
    by (by rewrite (Nat_iter_proper _ _ _ _ (Nat_iter_swap ny lft_intersect x _ _ _)) Hy).
  assert (Nat.iter (S ny) (Nat.iter (S nx) (lft_intersect y)) static = Nat.iter (S ny) (lft_intersect (x ⊓ x')) static)
    by (by rewrite (Nat_iter_proper _ _ _ _ (Nat_iter_swap nx lft_intersect y _ _ _)) Hx).
  rewrite -Nat_iter_mul in H0.
  rewrite -Nat_iter_mul Nat.mul_comm in H1.
 rewriet 

  
  reflexivity.
    rewrite Hy.
    by do 2 f_equal.
    f_equal.
    
  enough (x ⊓ x' ⊓ y' = y ⊓ y' ⊓ x').
  admit.
  rewrite -Hy -Hx.
  rewrite Hx.
  rewrite Hy.

  , H2.
       
       rewrite -H1 lft_intersect_comm H2.
Qed. *)*)

Global Instance big_opL_from_pure (PROP : bi) (b : bool) (op : PROP -> PROP -> PROP) A (l : list A) (op' : Prop -> Prop -> Prop) (P : A → PROP) (φ : A → Prop) `(Monoid _ op) (φ' : Prop) `(Assoc Prop iff op') : FromPure b monoid_unit φ' → (∀ a, FromPure b (P a) (φ a)) → (∀ (φ1 φ2 : Prop) (P1 P2 : PROP), FromPure b P1 φ1 → FromPure b P2 φ2 → FromPure b (op P1 P2) (op' φ1 φ2)) -> FromPure b (big_opL op (λ _ x, P x) l) (foldr (λ x, op' (φ x)) φ' l).
Proof.
  intros.
  (* assert (P = op P monoid_unit). *)
  induction l; first done.
  by rewrite /=; apply _.
Qed.

Global Instance big_opL_into_pure (PROP : bi) (op : PROP -> PROP -> PROP) A (l : list A) (op' : Prop -> Prop -> Prop) (P : A → PROP) (φ : A → Prop) `(Monoid _ op) (φ' : Prop) `(Assoc Prop iff op') : IntoPure monoid_unit φ' → (∀ a, IntoPure (P a) (φ a)) → (∀ (φ1 φ2 : Prop) (P1 P2 : PROP), IntoPure P1 φ1 → IntoPure P2 φ2 → IntoPure (op P1 P2) (op' φ1 φ2)) -> IntoPure (big_opL op (λ _ x, P x) l) (foldr (λ x, op' (φ x)) φ' l).
Proof.
  intros.
  (* assert (P = op P monoid_unit). *)
  induction l; first done.
  by rewrite /=; apply _.
Qed. 

  Global Instance fn_eqtype' {A n} E0 L0 :
    Proper (pointwise_relation A (fn_params_rel (n:=n) (eqtype E0 L0)) ==>
            eqtype E0 L0) fn.
  Proof.
    intros fp1 fp2 Hfp. split; eapply fn_subtype=>x ϝ; destruct (Hfp x) as (Htys & Hty & HE); (split; last split).
    - rewrite (HE ϝ). solve_typing.
    - eapply Forall2_impl; first eapply Htys. intros t1 t2 Ht.
      eapply subtype_weaken; last apply Ht; last done. by apply submseteq_inserts_r.
    - eapply subtype_weaken; last apply Hty; last done. by apply submseteq_inserts_r.
    - rewrite (HE ϝ). solve_typing.
    - symmetry in Htys. eapply Forall2_impl; first eapply Htys. intros t1 t2 Ht.
      eapply subtype_weaken; last apply Ht; last done. by apply submseteq_inserts_r.
    - eapply subtype_weaken; last apply Hty; last done. by apply submseteq_inserts_r.
  Qed.

  Lemma fn_subtype_specialize {A B n} (σ : A → B) E0 L0 fp :
    subtype E0 L0 (fn (n:=n) fp) (fn (fp ∘ σ)).
  Proof.
    apply subtype_simple_type=>//= qL.
    iIntros "_ !# _ * Hf". iDestruct "Hf" as (fb kb xb e ?) "[% [% #Hf]]". subst.
    iExists fb, kb, xb, e, _. iSplit. done. iSplit. done.
    rewrite /typed_body. iNext. iIntros "*". iApply "Hf".
  Qed.

  (* In principle, proving this hard-coded to an empty L would be sufficient --
     but then we would have to require elctx_sat as an Iris assumption. *)
  Lemma type_call_iris' E L (κs : list lft) {A} x (ps : list path) qκs qL tid
        p (k : expr) (fp : A → fn_params (length ps)) :
    (∀ ϝ, elctx_sat (((λ κ, ϝ ⊑ₑ κ) <$> κs) ++ E) L ((fp x).(fp_E) ϝ)) →
    AsVal k →
    lft_ctx -∗ elctx_interp E -∗ na_own tid ⊤ -∗ llctx_interp L qL -∗
    qκs.[lft_intersect_list κs] -∗
    tctx_elt_interp tid (p ◁ fn fp) -∗
    ([∗ list] y ∈ zip_with TCtx_hasty ps (box <$> vec_to_list (fp x).(fp_tys)),
                   tctx_elt_interp tid y) -∗
    (∀ ret, na_own tid top -∗ llctx_interp L qL -∗ qκs.[lft_intersect_list κs] -∗
             (box (fp x).(fp_ty)).(ty_own) tid [ret] -∗
             WP k [of_val ret] {{ _, cont_postcondition }}) -∗
    WP (call: p ps → k) {{ _, cont_postcondition }}.
  Proof.
    iIntros (HE [k' <-]) "#LFT #HE Htl HL Hκs Hf Hargs Hk".
    wp_apply (wp_hasty with "Hf"). iIntros (v) "% Hf".
    iApply (wp_app_vec _ _ (_::_) ((λ v, ⌜v = (λ: ["_r"], (#☠ ;; #☠) ;; k' ["_r"])%V⌝):::
               vmap (λ ty (v : val), tctx_elt_interp tid (v ◁ box ty)) (fp x).(fp_tys))%I
            with "[Hargs]").
    - rewrite /=. iSplitR "Hargs".
      { simpl. iApply wp_value. by unlock. }
      remember (fp_tys (fp x)) as tys. clear dependent k' p HE fp x.
      iInduction ps as [|p ps] "IH" forall (tys); first by simpl.
      simpl in tys. inv_vec tys=>ty tys. simpl.
      iDestruct "Hargs" as "[HT Hargs]". iSplitL "HT".
      + iApply (wp_hasty with "HT"). iIntros (?). rewrite tctx_hasty_val. iIntros "? $".
      + iApply "IH". done.
    - simpl. change (@length expr ps) with (length ps).
      iIntros (vl'). inv_vec vl'=>kv vl; csimpl.
      iIntros "[-> Hvl]". iDestruct "Hf" as (fb kb xb e ?) "[EQ [EQl Hf]]".
      iDestruct "EQ" as %[=->]. iDestruct "EQl" as %EQl.
      revert vl fp HE. rewrite /= -EQl=>vl fp HE. wp_rec.
      iMod (lft_create with "LFT") as (ϝ) "[Htk #Hinh]"; first done.
      iDestruct (HE (ϝ ⊓ lft_intersect_list κs) with "HL") as "#HE'".
      (* iMod (bor_create _ ϝ with "LFT Hκs") as "[Hκs HκsI]"; first done. *)
      (*iDestruct (frac_bor_lft_incl with "LFT [>Hκs]") as "#Hκs".
      { iApply (bor_fracture with "LFT"); first done. by rewrite Qp_mult_1_r. }*)
      (* iDestruct (frac_bor_lft_incl with "LFT [>Hκs]") as "#Hκs".
      { iApply (bor_fracture with "LFT"); first done. by rewrite Qp_mult_1_r. }*)
      (*iApply ("Hf" with "LFT [] Htl [Hκs Htk] [Hk HκsI HL]").*)
      (* iDestruct "Hκs" as "[Hκs1 Hκs2]". *)
      (*iMod (bor_create _ (ϝ ⊓ lft_intersect_list κs) with "LFT Hκs") as "[Hκs HκsI]"; first done.
      rewrite -lft_dead_or.*)
      (* iDestruct "HκsI" as "[HκsI HκsI']". *)
      iDestruct ("Hf" $! x ϝ κs (qκs(* / 2*))%Qp _ vl) as (*((*ϝl *)qκs')*) "#Hf".
      iApply ("Hf" with "LFT [] Htl [Hκs Htk] [Hk HL]").
      + 
        iApply "HE'".
        (* iApply HE.
        rewrite /= in HE.
        iApply HE. *)
        iFrame "HE". (*iIntros "{$# Hf Hinh HE' LFT HE}".*)
        iIntros "{$# Hf Hinh HE' LFT HE %}".
        iInduction κs as [|κ κs] "IH" forall (ϝ) => //=. iSplitL.
        { rewrite /elctx_elt_interp.
          rewrite /=.
          (*iSpecialize ("IH" $! ϝ).
          iApply ("IH" with "[]").*)
          iPureIntro.
          rewrite assoc (comm _ ϝ) -assoc.
          by apply lft_intersect_incl_syntactic_l.
          (* iApply lft_incl_syntactic_semantic.
          rewrite -{2}(lft_incl_syntactic_semantic.
          rewrite lft_incl_trans.
          rewrite lft_incl_syntactic_trans. first done. *)
          (*iApply lft_incl_trans; first done. iApply lft_intersect_incl_l.*) }
        
        (*iAlways. iApply lft_incl_trans; first done.
        iApply lft_intersect_incl_r. *)
        change (list_fmap lft (lft * lft)%type _ κs) with
            ((λ κ0 : lft, ϝ ⊓ (κ ⊓ lft_intersect_list κs) ⊑ₑ κ0) <$> κs).
        rewrite assoc.
        iApply "IH".
        (* rewrite /=.
        rewrite -/list_fmap.
        rewrite /=.
        iApply "IH".
        iSpecialize ("IH" $! ϝ).
        rewrite /=.
        
        iDestruct "IH" as "%".
        iPureIntro.
        rewrite /= in H1.
        apply H1.
        rewrite /=.
        iApply "IH". *)
      + iSplitL; last done.
        (*iExists (lft_intersect_list κs).*)
        rewrite /llctx_elt_interp.
        (* rewrite (left_id static). *)
        iExists ϝ.
        rewrite /=.
        rewrite left_id.
        (* iFrame. *)
        rewrite Qp_mult_1_l.
        iFrame "Hinh".
        iSplit; first done(*admit*).
        iFrame "#∗".
        (* done.
        rewrite /=.
        iExists ϝ.
        (*iExists (lft_intersect_list κs).*)
        iSplit; first by rewrite /= comm(*left_id*).
        iFrame "#∗". *)
        (*iFrame "#∗".
        (*iPoseProof (bor_acc with "LFT Hκs") as "Hbor"; first done.
        (bor_later_tok with "LFT [HE]") as "Hbor".
        iModIntro.
>   :
.
        rewrite bor_unfold_idx.
        iDestruct "Hκs" as (i) "[Hκs Hown]".
        iPoseProof (idx_bor_unnest with "LFT Hκs") as "Hbor"; first done.
        iPoseProof (bor_unnest with "LFT Hκs") as "Hbor"; first done.
        rewrite (bor_unnest _ ϝ).*)
        admit.*)
        (* admit. *)
      + iIntros (y) "IN". iDestruct "IN" as %->%elem_of_list_singleton. 
        iIntros (args) "Htl [Hϝ _] [Hret _]". inv_vec args=>r.
        iDestruct "Hϝ" as  (κ') "(EQ & Htk & Hκs & _)". iDestruct "EQ" as %EQ.
        rewrite /= left_id in EQ.
        (* rewrite /= (comm _ ϝ _)(*left_id*) in EQ. *)
        (*apply (inj (Inj := lft_intersect_inj_2 _) _) in EQ.
        subst κ'. *)rewrite /= Qp_mult_1_l. wp_rec. wp_bind Endlft.
        iSpecialize ("Hinh" with "Htk"). (*iClear "Hκs".*)
        iApply (wp_mask_mono _ (↑lftN)); first done.
        iApply (wp_step_fupd with "Hinh"); [solve_ndisj..|]. wp_seq.
        iIntros "#Htok !>". wp_seq.
        (*iMod ("HκsI" with "[$Htok]") as ">Hκs".*)
        iApply ("Hk" with "Htl HL Hκs"). rewrite tctx_hasty_val. done.
      + rewrite /tctx_interp vec_to_list_map !zip_with_fmap_r
                (zip_with_zip (λ v ty, (v, _))) zip_with_zip !big_sepL_fmap.
        iApply (big_sepL_mono' with "Hvl"); last done. by iIntros (i [v ty']).
  Qed.

  Lemma type_call_iris E (κs : list lft) {A} x (ps : list path) qκs tid
        f (k : expr) (fp : A → fn_params (length ps)) :
    (∀ ϝ, elctx_sat (((λ κ, ϝ ⊑ₑ κ) <$> κs) ++ E) [] ((fp x).(fp_E) ϝ)) →
    AsVal k →
    lft_ctx -∗ elctx_interp E -∗ na_own tid ⊤ -∗
    qκs.[lft_intersect_list κs] -∗
    (fn fp).(ty_own) tid [f] -∗
    ([∗ list] y ∈ zip_with TCtx_hasty ps (box <$> vec_to_list (fp x).(fp_tys)),
                   tctx_elt_interp tid y) -∗
    (∀ ret, na_own tid top -∗ qκs.[lft_intersect_list κs] -∗
             (box (fp x).(fp_ty)).(ty_own) tid [ret] -∗
             WP k [of_val ret] {{ _, cont_postcondition }}) -∗
    WP (call: f ps → k) {{ _, cont_postcondition }}.
  Proof.
    iIntros (HE Hk') "#LFT #HE Htl Hκs Hf Hargs Hk". rewrite -tctx_hasty_val.
    iApply (type_call_iris' with "LFT HE Htl [] Hκs Hf Hargs [Hk]"); [done..| |].
    - instantiate (1 := 1%Qp). by rewrite /llctx_interp.
    - iIntros "* Htl _". iApply "Hk". done.
  Qed.

  Lemma type_call' E L (κs : list lft) T p (ps : list path)
                   {A} (fp : A → fn_params (length ps)) (k : val) x :
    Forall (lctx_lft_alive E L) κs →
    (∀ ϝ, elctx_sat (((λ κ, ϝ ⊑ₑ κ) <$> κs) ++ E) L ((fp x).(fp_E) ϝ)) →
    typed_body E L [k ◁cont(L, λ v : vec _ 1, (v!!!0 ◁ box (fp x).(fp_ty)) :: T)]
               ((p ◁ fn fp) ::
                zip_with TCtx_hasty ps (box <$> vec_to_list (fp x).(fp_tys)) ++
                T)
               (call: p ps → k).
  Proof.
    iIntros (Hκs HE tid) "#LFT #HE Htl HL HC (Hf & Hargs & HT)".
    iMod (lctx_lft_alive_tok_list _ _ κs with "HE HL") as (q) "(Hκs & HL & Hclose)"; [done..|].
    iApply (type_call_iris' with "LFT HE Htl HL Hκs Hf Hargs"); [done|].
    iIntros (r) "Htl HL Hκs Hret". iMod ("Hclose" with "Hκs HL") as "HL".
    iSpecialize ("HC" with "[]"); first by (iPureIntro; apply elem_of_list_singleton).
    iApply ("HC" $! [#r] with "Htl HL").
    rewrite tctx_interp_cons tctx_hasty_val. iFrame.
  Qed.

  (* Specialized type_call':  Adapted for use by solve_typing; fixed "list of
     alive lifetimes" to be the local ones. *)
  Lemma type_call {A} x E L C T T' T'' p (ps : list path)
                        (fp : A → fn_params (length ps)) k :
    p ◁ fn fp ∈ T →
    Forall (lctx_lft_alive E L) (L.*1.*1) →
    (∀ ϝ, elctx_sat (((λ κ, ϝ ⊑ₑ κ) <$> (L.*1.*1)) ++ E) L ((fp x).(fp_E) ϝ)) →
    tctx_extract_ctx E L (zip_with TCtx_hasty ps
                                   (box <$> vec_to_list (fp x).(fp_tys))) T T' →
    k ◁cont(L, T'') ∈ C →
    (∀ ret : val, tctx_incl E L ((ret ◁ box (fp x).(fp_ty))::T') (T'' [# ret])) →
    typed_body E L C T (call: p ps → k).
  Proof.
    intros Hfn HL HE HTT' HC HT'T''.
    rewrite -typed_body_mono /flip; last done; first by eapply type_call'.
    - etrans. eapply (incl_cctx_incl _ [_]); first by intros ? ->%elem_of_list_singleton.
      apply cctx_incl_cons_match; first done. intros args. by inv_vec args.
    - etrans; last by apply (tctx_incl_frame_l [_]).
      apply copy_elem_of_tctx_incl; last done. apply _.
  Qed.

  Lemma type_letcall {A} x E L C T T' p (ps : list path)
                        (fp : A → fn_params (length ps)) b e :
    Closed (b :b: []) e → Closed [] p → Forall (Closed []) ps →
    p ◁ fn fp ∈ T →
    Forall (lctx_lft_alive E L) (L.*1.*1) →
    (∀ ϝ, elctx_sat (((λ κ, ϝ ⊑ₑ κ) <$> (L.*1.*1)) ++ E) L ((fp x).(fp_E) ϝ)) →
    tctx_extract_ctx E L (zip_with TCtx_hasty ps
                                   (box <$> vec_to_list (fp x).(fp_tys))) T T' →
    (∀ ret : val, typed_body E L C ((ret ◁ box (fp x).(fp_ty))::T') (subst' b ret e)) -∗
    typed_body E L C T (letcall: b := p ps in e).
  Proof.
    iIntros (?? Hpsc ????) "He".
    iApply (type_cont_norec [_] _ (λ r, (r!!!0 ◁ box (fp x).(fp_ty)) :: T')).
    - (* TODO : make [solve_closed] work here. *)
      eapply is_closed_weaken; first done. set_solver+.
    - (* TODO : make [solve_closed] work here. *)
      rewrite /Closed /= !andb_True. split.
      + by eapply is_closed_weaken, list_subseteq_nil.
      + eapply Is_true_eq_left, forallb_forall, List.Forall_forall, Forall_impl=>//.
        intros. eapply Is_true_eq_true, is_closed_weaken=>//. set_solver+.
    - iIntros (k).
      (* TODO : make [simpl_subst] work here. *)
      change (subst' "_k" k (p ((λ: ["_r"], (#☠ ;; #☠) ;; "_k" ["_r"])%E :: ps))) with
             ((subst "_k" k p) ((λ: ["_r"], (#☠ ;; #☠) ;; k ["_r"])%E :: map (subst "_k" k) ps)).
      rewrite is_closed_nil_subst //.
      assert (map (subst "_k" k) ps = ps) as ->.
      { clear -Hpsc. induction Hpsc=>//=. rewrite is_closed_nil_subst //. congruence. }
      iApply type_call; try done. constructor. done.
    - simpl. iIntros (k ret). inv_vec ret=>ret. rewrite /subst_v /=.
      rewrite ->(is_closed_subst []); last set_solver+; last first.
      { apply subst'_is_closed; last done. apply is_closed_of_val. }
      (iApply typed_body_mono; last by iApply "He"); [|done..].
      apply incl_cctx_incl. set_solver+.
  Qed.

  Lemma type_rec {A} E L fb (argsb : list binder) ef e n
        (fp : A → fn_params n) T `{!CopyC T, !SendC T, Closed _ e} :
    IntoVal ef (funrec: fb argsb := e) →
    n = length argsb →
    □ (∀ x ϝ ϝl qϝl (f : val) k (args : vec val (length argsb)),
          typed_body ((fp x).(fp_E) (ϝ ⊓ lft_intersect_list ϝl))
                     [(ϝ ⊓ lft_intersect_list ϝl,(qϝl%Qp,lft_intersect_list ϝl)) ⊑ₗ (*ϝl*)[]]
                     [k ◁cont([(ϝ ⊓ lft_intersect_list ϝl,(qϝl%Qp,lft_intersect_list ϝl)) ⊑ₗ (*ϝl*)[]], λ v : vec _ 1, [v!!!0 ◁ box (fp x).(fp_ty)])]
                     ((f ◁ fn fp) ::
                        zip_with (TCtx_hasty ∘ of_val) args
                                 (box <$> vec_to_list (fp x).(fp_tys)) ++ T)
                     (subst_v (fb :: BNamed "return" :: argsb) (f ::: k ::: args) e)) -∗
    typed_instruction_ty E L T ef (fn fp).
  Proof.
    iIntros (<- ->) "#Hbody /=". iIntros (tid) "#LFT _ $ $ #HT". iApply wp_value.
    rewrite tctx_interp_singleton. iLöb as "IH". iExists _. iSplit.
    { simpl. rewrite decide_left. done. }
    iExists fb, _, argsb, e, _. iSplit. done. iSplit. done. iNext.
    iIntros (x ϝ ϝl qϝl k args) "!#". iIntros (tid') "_ HE Htl HL HC HT'".
    iApply ("Hbody" with "LFT HE Htl HL HC").
    rewrite tctx_interp_cons tctx_interp_app. iFrame "HT' IH".
    by iApply sendc_change_tid.
  Qed.

  (* Lemma type_rec' {A} E L fb (argsb : list binder) ef e n
        (fp : A → fn_params n) T `{!CopyC T, !SendC T, Closed _ e} :
    IntoVal ef (funrec: fb argsb := e) →
    n = length argsb →
    □ (∀ x ϝ (f : val) k (args : vec val (length argsb)),
          typed_body ((fp x).(fp_E) ϝ)
                     [ϝ ⊑ₗ []]
                     [k ◁cont([ϝ ⊑ₗ []], λ v : vec _ 1, [v!!!0 ◁ box (fp x).(fp_ty)])]
                     ((f ◁ fn fp) ::
                        zip_with (TCtx_hasty ∘ of_val) args
                                 (box <$> vec_to_list (fp x).(fp_tys)) ++ T)
                     (subst_v (fb :: BNamed "return" :: argsb) (f ::: k ::: args) e)) -∗
    typed_instruction_ty E L T ef (fn fp).
  Proof.
    iIntros (<- ->) "#Hbody /=". iIntros (tid) "#LFT _ $ $ #HT". iApply wp_value.
    rewrite tctx_interp_singleton. iLöb as "IH". iExists _. iSplit.
    { simpl. rewrite decide_left. done. }
    iExists fb, _, argsb, e, _. iSplit. done. iSplit. done. iNext.
    iIntros (x ϝ ϝl k args) "!#". iIntros (tid') "_ #HE Htl HL HC HT'".
    (* iAssert (llctx_interp [ϝ(* ⊓ lft_intersect_list ϝl*) ⊑ₗ (*ϝl*)[]] 1)%I with "[HL]" as "HL'".
    { rewrite /llctx_interp /llctx_elt_interp /=.
      iDestruct "HL" as "[HL _]".
      iDestruct "HL" as (κ0) "[% HL]".
      (* rewrite (comm _ ϝ) in H1.
      apply (inj _) in H1.
      subst κ0.
      iSplitL; last done.
      iExists ϝ. *)
      by iSplit; first rewrite left_id. } *)
    iAssert (elctx_interp (fp_E (fp x) ϝ)) as "HE'".
    { rewrite /elctx_interp /elctx_elt_interp /=.
      rewrite /=.
      admit.
    (* rewrite big_sepL_sepL.
      rewrite /=.
      iInduction φ as [|κ κs] "IH" forall (ϝ) => //=. iSplitL.

      rewrite /=.
      rewrite elctx_interp_permut.
      rewrite /elctx_interp /elctx_elt_interp /=.
      
      lft_intersect_list_elem_of_incl_syntactic
      pose proof (lft_intersect_list_elem_of_incl_syntactic).

                          [ϝ(* ⊓ lft_intersect_list ϝl*) ⊑ₗ (*ϝl*)[]] 1)%I with "[HL]" as "HL'".
    { rewrite /llctx_interp /llctx_elt_interp /=.
      iDestruct "HL" as "[HL _]".
      iDestruct "HL" as (κ0) "[% HL]".
      rewrite (comm _ ϝ) in H1.
      apply (inj _) in H1.
      subst κ0.
      iSplitL; last done.
      iExists ϝ.
      by iSplit; first rewrite left_id. } *) }
    iApply ("Hbody" with "LFT HE' Htl HL HC").
    rewrite tctx_interp_cons tctx_interp_app. iFrame "HT' IH".
    by iApply sendc_change_tid.
  Admitted.*)

  Lemma type_fn {A} E L (argsb : list binder) ef e n
        (fp : A → fn_params n) T `{!CopyC T, !SendC T, Closed _ e} :
    IntoVal ef (funrec: <> argsb := e) →
    n = length argsb →
    □ (∀ x ϝ ϝl qϝl k (args : vec val (length argsb)),
        typed_body ((fp x).(fp_E) (ϝ ⊓ lft_intersect_list ϝl))
                   [(ϝ ⊓ lft_intersect_list ϝl,(qϝl, lft_intersect_list ϝl)) ⊑ₗ (*ϝl*)[]]
                   [k ◁cont([(ϝ ⊓ lft_intersect_list ϝl, (qϝl, lft_intersect_list ϝl)) ⊑ₗ (*ϝl*)[]], λ v : vec _ 1, [v!!!0 ◁ box (fp x).(fp_ty)])]
                   (zip_with (TCtx_hasty ∘ of_val) args
                             (box <$> vec_to_list (fp x).(fp_tys)) ++ T)
                   (subst_v (BNamed "return" :: argsb) (k ::: args) e)) -∗
    typed_instruction_ty E L T ef (fn fp).
  Proof.
    iIntros (??) "#He". iApply type_rec; try done. iIntros "!# *".
    iApply typed_body_mono; last iApply "He"; try done.
    eapply contains_tctx_incl. by constructor.
  Qed.
End typing.

Hint Resolve fn_subtype : lrust_typing.
