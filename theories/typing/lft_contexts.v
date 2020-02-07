From iris.proofmode Require Import tactics.
From iris.bi Require Import fractional.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export base.
From lrust.lifetime Require Import frac_borrow.
Set Default Proof Using "Type".

Definition elctx_elt : Type := lft * lft.
Notation elctx := (list elctx_elt).

Delimit Scope lrust_elctx_scope with EL.
(* We need to define [elctx] and [llctx] as notations to make eauto
   work. But then, Coq is not able to bind them to their
   notations, so we have to use [Arguments] everywhere. *)
Bind Scope lrust_elctx_scope with elctx_elt.

Notation "κ1 ⊑ₑ κ2" := (@pair lft lft κ1 κ2) (at level 70).

Notation "κ1 ⊑₀ κ2" := (@lft_incl_syntactic κ1 κ2) (at level 70).

Definition llctx_elt : Type := lft * (Qp * lft) * list lft.
Notation llctx := (list llctx_elt).

Notation " κ ⊑ₗ κl " := (@pair (lft * (Qp * lft)) (list lft) (*(κ, (q0,κ0))*)κ κl) (at level 70).

Section lft_contexts.
  Context `{invG Σ, lftG Σ}.
  Implicit Type (κ : lft).

  (* External lifetime contexts. *)
  Definition elctx_elt_interp (x : elctx_elt) : iProp Σ :=
    ⌜(x.1 ⊑₀ x.2)⌝%I.

  Definition elctx_interp (E : elctx) : iProp Σ :=
    ([∗ list] x ∈ E, elctx_elt_interp x)%I.
  Global Instance elctx_interp_permut :
    Proper ((≡ₚ) ==> (⊣⊢)) elctx_interp.
  Proof. intros ???. by apply big_opL_permutation. Qed.
  Global Instance elctx_interp_persistent E :
    Persistent (elctx_interp E).
  Proof. apply _. Qed.

  (* Local lifetime contexts. *)
  Definition llctx_elt_interp (x : llctx_elt) (q : Qp) : iProp Σ :=
    let κ' := lft_intersect_list (x.2) in
    (∃ κ0, ⌜(x.1).1 = κ' ⊓ κ0 ⊓ ((x.1).2).2⌝ ∗ q.[κ0] ∗ (q * ((x.1).2).1).[((x.1).2).2] ∗ □ (1.[κ0] ={↑lftN,∅}▷=∗ [†κ0]))%I.
  Global Instance llctx_elt_interp_fractional x :
    Fractional (llctx_elt_interp x).
  Proof.
    destruct x as [κ κs]. iIntros (q q'). iSplit; iIntros "H".
    - iDestruct "H" as (κ0) "(% & [Hq Hq'] & Hq0 & #?)".
      rewrite /=. 
      rewrite Qp_mult_plus_distr_l.
      iDestruct "Hq0" as "[Hq0 Hq0']".
      iSplitL "Hq Hq0"; iExists _; by iFrame "∗%".
    - iDestruct "H" as "[Hq Hq']".
      iDestruct "Hq" as (κ0) "(% & Hq & Hq0 & #?)".
      iDestruct "Hq'" as (κ0') "(% & Hq' & Hq0' & #?)". simpl in *.
      rewrite (inj (lft_intersect (κ.2.2 ⊓ foldr lft_intersect static κs)) κ0' κ0).
      iExists κ0. rewrite /= Qp_mult_plus_distr_l; by iFrame "∗%".
      rewrite -!assoc !(comm _ κ.2.2); congruence.
      (* pose ((lft_intersect (foldr lft_intersect static κs)) κ0').
      pose ((lft_intersect (foldr lft_intersect static κs)) κ0).
      pose proof (lft_intersect_list_elem_of_incl κs κ0').
      pose (Inj eq eq (lft_intersect (lft_intersect_list κs))).
      unfold Inj in P.
      pose (lft_intersect_list κs ⊓ κ0' = lft_intersect_list κs ⊓ κ0 → κ0' = κ0).
      unfold llctx_elt_interp.
      simpl.
      simpl in P.
      (* Admitted. *)
      (* assert ((@inj _ _ eq eq (lft_intersect (foldr lft_intersect static κs)) κ0' κ0)).
      assert (inj (with "Hq")).
      unfold llctx_elt_interp.
      simpl.
      pose proof (lft_intersect_acc).
      SearchAbout lft_tok.
      pose proof (lft_tok_sep).
      iPoseProof (lft_intersect_acc κ0 κ0' q q' with "Hq Hq'") as "Hqz".
      iExists (κ0 ⊓ κ0')%I.
      
      
      iExists κ0.
      simpl.
      

      iFrame.
      iSplitR; first done.
      iAssert (κ0 ⊑ κ0')%I as "Hqz".
      {  }
        with "Hq'" as "Hqz".
      iSplitL; first iFrame.
      iFrame "%".
      (*rewrite (inj (lft_intersect (foldr lft_intersect static κs)) κ0' κ0); last congruence.*)*)*)
      (* iExists κ0. by iFrame "∗%". *)
  Qed.

  Definition llctx_interp (L : llctx) (q : Qp) : iProp Σ :=
    ([∗ list] x ∈ L, llctx_elt_interp x q)%I.
  Global Arguments llctx_interp _ _%Qp.
  Global Instance llctx_interp_fractional L :
    Fractional (llctx_interp L).
  Proof. intros ??. rewrite -big_sepL_sepL. by setoid_rewrite <-fractional. Qed.
  Global Instance llctx_interp_as_fractional L q :
    AsFractional (llctx_interp L q) (llctx_interp L) q.
  Proof. split. done. apply _. Qed.
  Global Instance llctx_interp_permut :
    Proper ((≡ₚ) ==> eq ==> (⊣⊢)) llctx_interp.
  Proof. intros ????? ->. by apply big_opL_permutation. Qed.

  (* Lemma lctx_equalize_lft qL κ1 κ2 `{!frac_borG Σ} :
    lft_ctx -∗ llctx_elt_interp (κ1 ⊑ₗ [κ2]%list) qL ={⊤}=∗
      elctx_elt_interp (κ1 ⊑ₑ κ2) ∗ elctx_elt_interp (κ2 ⊑ₑ κ1).
  Proof.
    iIntros "#LFT". iDestruct 1 as (κ) "(% & Hκ & _)"; simplify_eq/=.
    iMod (lft_eternalize with "Hκ") as "#Hincl".
    rewrite /elctx_elt_interp.
    simpl.
    (*rewrite lft_incl_syntactic_static.*)
    iModIntro. iSplit.
    - iPureIntro.
      eapply lft_incl_syntactic_trans; apply lft_intersect_incl_syntactic_l.
      (*eapply lft_incl_syntactic_trans; eapply lft_intersect_incl_l.*)
    - rewrite /lft_incl_syntactic /=.
      rewrite {1}lft_intersect_assoc.
      rewrite lft_incl_syntactic_static.
      rewrite idemp.
      rewrite -(lft_intersect_right_id κ2).
      
      f_equal.
      
      rewrite lft_incl_syntactic_assoc.
    iModIntro.
    
    iRewrite -"Hincl".
    iAssert ().
    iRewrite "Hincl".
    setoid_rewrite -> (lft_incl_syntactic_semantic _ κ2).
    iModIntro. iSplit.
    
    - iPureIntro.
      eapply lft_incl_syntactic_trans; apply lft_intersect_incl_syntactic_l.
      (*eapply lft_incl_syntactic_trans; eapply lft_intersect_incl_l.*)
    - rewrite /elctx_elt_interp /=.
      rewrite lft_intersect_right_id.
      apply 
      rewrite /lft
      /lft_incl_syntactic.
      iPureIntro.
      apply (lft_incl_syntactic_glb); first apply (lft_incl_syntactic_glb).
      + apply lft_incl_syntactic_refl.
      + apply lft_incl_syntactic_static.
      + rewrite !/lft_incl_syntactic.
        simpl.
        eapply (lft_incl_syntactic_trans). rewrite  eauto.
        last apply lft_incl_syntactic_refl. apply lft_incl_syntactic_static.
  Qed. *)

  Context (E : elctx) (L : llctx).

  (* Lifetime inclusion *)

  (* Definition lctx_lft_incl κ κ' : Prop :=
    ∀ qL, llctx_interp L qL -∗ □ (elctx_interp E -∗ κ ⊑ κ'). *)

  Definition lctx_lft_incl κ κ' : Prop :=
    ∀ qL, llctx_interp L qL -∗ □ (elctx_interp E -∗ ⌜κ ⊑₀ κ'⌝)%I.

  Definition lctx_lft_eq κ κ' : Prop :=
    lctx_lft_incl κ κ' ∧ lctx_lft_incl κ' κ.

  Lemma lctx_lft_incl_incl κ κ' : lctx_lft_incl κ κ' → lctx_lft_incl κ κ'.
  Proof. done. Qed.

  Lemma lctx_lft_incl_relf κ : lctx_lft_incl κ κ.
  Proof. iIntros (qL) "_ !# _".
         iPureIntro. apply lft_incl_syntactic_refl. Qed.

  Global Instance lctx_lft_incl_preorder : PreOrder lctx_lft_incl.
  Proof.
    split; first by intros ?; apply lctx_lft_incl_relf.
    iIntros (??? H1 H2 ?) "HL".
    iDestruct (H1 with "HL") as "#H1".
    iDestruct (H2 with "HL") as "#H2".
    iClear "∗". iIntros "!# #HE".
    iDestruct ("H1" with "HE") as "%". iDestruct ("H2" with "HE") as "%".
    iPureIntro.
    by eapply lft_incl_syntactic_trans.
  Qed.

  Global Instance lctx_lft_incl_proper :
    Proper (lctx_lft_eq ==> lctx_lft_eq ==> iff) lctx_lft_incl.
  Proof. intros ??[] ??[]. split; intros; by etrans; [|etrans]. Qed.

  Global Instance lctx_lft_eq_equivalence : Equivalence lctx_lft_eq.
  Proof.
    split.
    - by split.
    - intros ?? Heq; split; apply Heq.
    - intros ??? H1 H2. split; etrans; (apply H1 || apply H2).
  Qed.

  Lemma lctx_lft_incl_static κ : lctx_lft_incl κ static.
  Proof. iIntros (qL) "_ !# _". iPureIntro. apply lft_incl_syntactic_static. Qed.


  Lemma lctx_lft_incl_local κ q0 κ0 κ' κs :
    (κ,(q0,κ0)) ⊑ₗ κs  ∈ L → κ' ∈ κs → lctx_lft_incl κ κ'.
  Proof.
    iIntros (? Hκ'κs qL) "H".
    iDestruct (big_sepL_elem_of with "H") as "H"; first done.
    iDestruct "H" as (κ'') "[EQ _]". iDestruct "EQ" as %EQ.
    simpl in EQ; subst. iIntros "!# #HE".
    iPureIntro.
    do 2 (eapply lft_incl_syntactic_trans; first apply lft_intersect_incl_syntactic_l).
    by apply lft_intersect_list_elem_of_incl_syntactic.
  Qed.

  Lemma lctx_lft_incl_local' κ q0 κ0 κ' κ'' κs :
    (κ,(q0,κ0)) ⊑ₗ κs ∈ L → κ' ∈ κs → lctx_lft_incl κ' κ'' → lctx_lft_incl κ κ''.
  Proof. intros. etrans; last done. by eapply lctx_lft_incl_local. Qed.

  Lemma lctx_lft_incl_external κ κ' : κ ⊑ₑ κ' ∈ E → lctx_lft_incl κ κ'.
  Proof.
    iIntros (??) "_ !# #HE".
    rewrite /elctx_interp /elctx_elt_interp big_sepL_elem_of //. done.
  Qed.

  Lemma lctx_lft_incl_external' κ κ' κ'' :
    κ ⊑ₑ κ' ∈ E → lctx_lft_incl κ' κ'' → lctx_lft_incl κ κ''.
  Proof. intros. etrans; last done. by eapply lctx_lft_incl_external. Qed.

  Lemma lctx_lft_incl_intersect κ κ' κ'' :
    lctx_lft_incl κ κ' → lctx_lft_incl κ κ'' →
    (*lctx_lft_incl κ (κ' ⊓ κ'')*)
    lctx_lft_incl (κ ⊓ κ) (κ' ⊓ κ'').
  Proof.
    iIntros (Hκ' Hκ'' ?) "HL".
    iDestruct (Hκ' with "HL") as "#Hκ'".
    iDestruct (Hκ'' with "HL") as "#Hκ''".
    iIntros "!# #HE".
    iDestruct ("Hκ'" with "HE") as "%".
    iDestruct ("Hκ''" with "HE") as "%".
    iPureIntro.
      (*apply lft_incl_syntactic_glb.*)
      apply lft_syntactic_intersect_mono. by apply H0. by  apply H1.
    (* rewrite <-  (lft_incl_syntactic_glb κ κ' κ'').
    iPureIntro. 
    iPureIntro. apply lft_incl_syntactic_glb. by apply "Hκ'". by iApply "Hκ''". *)
  Qed.

  Lemma lctx_lft_incl_intersect_l κ κ' κ'' :
    lctx_lft_incl κ κ' →
    lctx_lft_incl (κ ⊓ κ'') κ'.
  Proof.
    iIntros (Hκ' ?) "HL".
    iDestruct (Hκ' with "HL") as "#Hκ'".
    iIntros "!# #HE". iDestruct ("Hκ'" with "HE") as "%". iPureIntro.
    eapply lft_incl_syntactic_trans.
      by apply lft_intersect_incl_syntactic_l. by apply H0.
    (*iApply lft_incl_syntactic_trans.
      by iApply lft_intersect_incl_l. by iApply "Hκ'".*)
  Qed.

  Lemma lctx_lft_incl_intersect_r κ κ' κ'' :
    lctx_lft_incl κ κ' →
    lctx_lft_incl (κ'' ⊓ κ) κ'.
  Proof.
    iIntros (Hκ' ?) "HL".
    iDestruct (Hκ' with "HL") as "#Hκ'".
    iIntros "!# #HE". iDestruct ("Hκ'" with "HE") as "%". iPureIntro.
    eapply lft_incl_syntactic_trans.
      by apply lft_intersect_incl_syntactic_r. done.
     (*iApply lft_incl_trans.
      by iApply lft_intersect_incl_r. by iApply "Hκ'". *)
  
  Qed.

  (* Lifetime aliveness *)

  Definition lctx_lft_alive (κ : lft) : Prop :=
    ∀ F qL, ↑lftN ⊆ F → elctx_interp E -∗ llctx_interp L qL ={F}=∗
          ∃ q', q'.[κ] ∗ (q'.[κ] ={F}=∗ llctx_interp L qL).

  Lemma lctx_lft_alive_tok κ F q :
    ↑lftN ⊆ F →
    lctx_lft_alive κ → elctx_interp E -∗ llctx_interp L q ={F}=∗
      ∃ q', q'.[κ] ∗ llctx_interp L q' ∗
                   (q'.[κ] -∗ llctx_interp L q' ={F}=∗ llctx_interp L q).
  Proof.
    iIntros (? Hal) "#HE [HL1 HL2]".
    iMod (Hal with "HE HL1") as (q') "[Htok Hclose]"; first done.
    destruct (Qp_lower_bound (q/2) q') as (qq & q0  & q'0 & Hq & ->). rewrite Hq.
    iExists qq. iDestruct "HL2" as "[$ HL]". iDestruct "Htok" as "[$ Htok]".
    iIntros "!> Htok' HL'". iCombine "HL'" "HL" as "HL". rewrite -Hq. iFrame.
    iApply "Hclose". iFrame.
  Qed.

  Lemma lctx_lft_alive_tok_list κs F q :
    ↑lftN ⊆ F → Forall lctx_lft_alive κs →
      elctx_interp E -∗ llctx_interp L q ={F}=∗
         ∃ q', q'.[lft_intersect_list κs] ∗ llctx_interp L q' ∗
                   (q'.[lft_intersect_list κs] -∗ llctx_interp L q' ={F}=∗ llctx_interp L q).
  Proof.
    iIntros (? Hκs) "#HE". iInduction κs as [|κ κs] "IH" forall (q Hκs).
    { iIntros "HL !>". iExists _. iFrame "HL". iSplitL; first iApply lft_tok_static.
      iIntros "_ $". done. }
    inversion_clear Hκs.
    iIntros "HL". iMod (lctx_lft_alive_tok κ with "HE HL") as (q') "(Hκ & HL & Hclose1)"; [solve_typing..|].
    iMod ("IH" with "[//] HL") as (q'') "(Hκs & HL & Hclose2)".
    destruct (Qp_lower_bound q' q'') as (qq & q0  & q'0 & -> & ->).
    iExists qq. iDestruct "HL" as "[$ HL2]". iDestruct "Hκ" as "[Hκ1 Hκ2]".
    iDestruct "Hκs" as "[Hκs1 Hκs2]". iModIntro. simpl. rewrite -lft_tok_sep. iSplitL "Hκ1 Hκs1".
    { by iFrame. }
    iIntros "[Hκ1 Hκs1] HL1". iMod ("Hclose2" with "[$Hκs1 $Hκs2] [$HL1 $HL2]") as "HL".
    iMod ("Hclose1" with "[$Hκ1 $Hκ2] HL") as "HL". done.
  Qed.

  Lemma lctx_lft_alive_static : lctx_lft_alive static.
  Proof.
    iIntros (F qL ?) "_ $". iExists 1%Qp. iSplitL. by iApply lft_tok_static. auto.
  Qed.

  Lemma lctx_lft_alive_local κ q0 κ0 κs:
    (κ,(q0,κ0)) ⊑ₗ κs ∈ L → Forall lctx_lft_alive κs → lctx_lft_alive κ.
  Proof.
    iIntros ([i HL]%elem_of_list_lookup_1 Hκs F qL ?) "#HE HL".
    iDestruct "HL" as "[HL1 HL2]". rewrite {2}/llctx_interp /llctx_elt_interp.
    iDestruct (big_sepL_lookup_acc with "HL2") as "[Hκ Hclose]". done.
    iDestruct "Hκ" as (κ1) "(EQ & Htok & [Htok'1 Htok'2] & #Hend)". simpl. iDestruct "EQ" as %->.
    iAssert (∃ q', q'.[(foldr lft_intersect static κs) ⊓ κ0] ∗
      (q'.[(foldr lft_intersect static κs) ⊓ κ0] ={F}=∗ (qL / 2 * q0 / 2).[κ0] ∗ llctx_interp L (qL / 2)))%I
      with "[> HE HL1 Htok'1]" as "H".
    { move:(qL/2)%Qp=>qL'. clear HL. iClear "Hend".
      iInduction Hκs as [|κ κs Hκ ?] "IH" forall (qL').
      - iDestruct "Htok'1" as "[Htok'1 Htok'2]".
        iExists (*1*)(qL' * q0 / 2 / 2)%Qp.
        iFrame "Htok'2".
        iSplitL "Htok'1"; last auto.
        iModIntro.
        rewrite /=.
        by rewrite left_id.
        iModIntro.
        iIntros.
        rewrite /= left_id.
        by iFrame.
        (* iApply lft_tok_static. *)
      - iDestruct "HL1" as "[HL1 HL2]".
        rewrite -{3}(Qp_div_1 (qL')).
        rewrite -(Qp_div_S qL' 1).
        rewrite Qp_mult_plus_distr_l.
        rewrite Pos.mul_1_r.
        rewrite -Qp_mult_plus_distr_r.
        rewrite -{3 4}(Qp_mult_1_r q0).
        rewrite -Qp_mult_plus_distr_r.
        rewrite (assoc Qp_mult).
        (*                    (Qcanon.Qcmult (Qp_car (Qp_mult (Qp_div qL' (xO xH)) q0))
                      (Qp_car (Qp_plus Qp_one Qp_one)))
                   (numbers.Qp_mult_obligation_1 (Qp_mult (Qp_div qL' (xO xH)) q0)
                      (Qp_plus Qp_one Qp_one))) (xO xH)) κ0)) (xO (xI (xO xH)))) *)
        (* Qcanon.Qc eq *)
        assert (@eq Qcanon.Qc (Qcanon.Qcplus Qp_one Qp_one) (Qc_of_Z 2%Z)).
        { change 2 with (1 + 1).
          by rewrite Z2Qc_inj_add. }
        (*rewrite -H1.
          rewrite /Qcanon.Qcplus /=.
          rewrite /=.
        assert ().*)
        (* rewrite {2}/Qp_mult.
        rewrite {4}/Qp_div. *)
        (*rewrite (comm Qp_mult _ 2%Qp).*)
        (*assert (∀ k rk c r (*: Qcanon.Qc*), (mk_Qp k rk * 2 / 2)%Qp = mk_Qp c r →
               (∃ r', mk_Qp (k * 2 / 2)%Qp r' = mk_Qp k r'))%Qp.*)

        assert (∀ k : Qp, ∀ r, (k * ((*Qp_of_Qc*) (*(Qcanon.Q2Qc Qc_of_positive 2%positive)*)(mk_Qp ((*Qcanon.Q2Qc*) (Qc_of_Z (Zpos (xO xH)))) r))) / 2%positive = k)%Qp.
        { clear.
          intros.
          apply Qp_eq.
          rewrite /=.
          change 2%Qp with (Qc_of_Z (Zpos (xO xH))).
          by eapply Qcanon.Qcdiv_mult_l. }
        (*change 2%Qp with (Qc_of_Z (Zpos (xO xH))).*)
        (* rewrite {2}/Qp_mult. 
        rewrite /Qp_plus. *)
        rewrite -H1 in H2.
        rewrite H2.
        iDestruct "Htok'1" as "[Htok'1 Htok'2]".
        (*rewrite H2.
        rew
        Set Printing All.
        rewrite (Qp_eq _ _) in H1.
        rewrite H1.

        Set Printing All.
        assert (2c).
        rewrite (H1 (qL' / 2 * q0)%Qp).
        rewrite {4}/Qp_div.
          assert (Qcanon.Qcplus (Qcanon.Q2Qc (QArith_base.Qmake (Zpos xH) xH)) (Qcanon.Q2Qc (QArith_base.Qmake (Zpos xH) xH))= (Qc_of_Z 2)).
          { Set Printing All.
            rewrite /Qcanon.Qcplus /=.
            rewrite /Qreduction.Qred.
            rewrite /=.
            admit. }
          rewrite H.
          by apply Qcanon.Qcdiv_mult_l.
          done. *)
          (*apply 
            rewrite /Qcanon.Q2Qc /=.
            rewrite /Qc_of_Z.
            rewrite /=.
            rewrite /QArith_base.inject_Z.
            rewrite /=.
            rewrite /Qcanon.Qcplus.
            rewrite /=.
            rewrite /Qreduction.Qred.
            rewrite /=.
            rewrite /Qcanon.Q2Qc.
            rewrite /Qreduction.Qred.
            rewrite /=.
            rewrite /QArith_base.Qplus.
            rewrite /=.
            
            rewrite /inject_Z_Qred.
            reflexivity.
            rewrite /Qcanon.Qred_involutive.
            rewrite /QArith_base.Qmake.
            
            f_equal.
            rewrite Qp_eq.
          Set Printing All.
          eapply Qcanon.Qcdiv_mult_l.
          pose proof (Qcanon.Qcmult_div_r).
          pose proof (Qcanon.Qcdiv_mult_l).
          
          rewrite /Qc_of_Z /=.
          rewrite Qcanon.Qcmult_div_r.
          
          rewrite -Qp_eq.
          rewrite Qcanon.Qcmult_div_r. }
          rewrite /Qp_div /Qp_mult /=.
          rewrite (Qcanon.Qcdiv_mult_l k 2).

          rewrite Qcanon.Qcmult_div_r.

          (*destruct k.*)
          pose (Qp_prf) as Qp_prf'.
          rewrite /=.
          rewrite Qcanon.Qcmult_div_r.

            in Qp_prf'.
          
          split.
          f_equal.
          
          f_equal.
          
          rewrite /Qp.
          f_equiv.
          f_equal.
        rewrite {5}/Qp_div.
        rewrite {2}/Qp_mult.
        
        rewrite Qcanon.Qcmult_div_r.

        rewrite Qp_mult_plus_distr_l.
        
        rewrite {4}/Qp_div.
        rewrite -Qcanon.Qcdiv_mult_l.

        rewrite Qp_mult_plus_distr_l.
        rewrite /Qp_div.
        rewrite -Qcanon.Qcdiv_mult_l.
        rewrite 
        
O        
        
        rewrite Qp_div_S.
        rewrite -(Qp_div_S (qL' * q0) 2).
        rewrite /=.
        
        rewrite -(Qp_div_S (qL * q0) 2).
*)
        (*rewrite -{3}(Qp_div_1 (qL')).
        iDestruct "Htok'1" as "[Htok'1 Htok'2']".
        rewrite -{3}(Qp_div_1 (qL')).
        rewrite -(Qp_div_S qL' 1).
        rewrite Pos.mul_1_r.
        rewrite Qp_mult_plus_distr_l.
        rewrite -Qp_mult_assoc.*)
        (* change (2 * 2)%positive with 4%positive.
        rewrite Pos.mul_1_r.
        rewrite Qp_mult_plus_distr_l.
        rewrite -{3}(Qp_div_1 (qL')) -(Qp_div_S _ 1) Pos.mul_1_r Qp_mult_plus_distr_l.*)
        (*iDestruct "Htok'1" as "[Htok'1 Htok'2]".*)
        (* rewrite Pos.mul_1_r.
        rewrite (comm _ 2 1)%Qp.
        rewrite _mul_1_r.
        rewrite (Qp_mult_1_r 2).
        rewrite Qp_mult_comm.
        iDestruct "Htok'" as "[Htok'1 Htok'2]". *)
        iMod (Hκ with "HE HL1") as (q') "[Htok Hclose]". done.
        (* rewrite -frac.is_op_frac.
        rewrite Qp_div_S.
        rewrite Qp_div_comm. *)
        iMod ("IH" with "HL2 Htok'1") as (q'') "[Htok' Hclose']".
        rewrite -lft_tok_sep.
        iDestruct "Htok'" as "[Htok' Htok'1]".
        destruct (Qp_lower_bound q' q'') as (q1 & q'2 & q''2 & -> & ->).
        iExists q1. rewrite -lft_tok_sep. (*iDestruct "Htok'" as "[$ Hr']".*)
        rewrite /=.
        rewrite -lft_tok_sep.
        iDestruct "Htok" as "[$ Hr''']".
        iDestruct "Htok'" as "[$ Hr']".
        iDestruct "Htok'1" as "[$ Hr'']".
        iIntros "!>[[Hκ Hκ'] Hfold]".
        iMod ("Hclose" with "[$Hκ $Hr''']") as "$".
        replace (qL' / 2 * q0 / 2)%Qp with (qL' * q0 / 2 / 2)%Qp; last first.
        {
          clear.
          f_equal.
          apply Qp_eq.
          rewrite (comm _ (qL' / 2)%Qp q0).
          rewrite (comm _ qL').
          rewrite /Qp_div /=.
          (* Field_theory.field_theory *)
          pose proof (Field_theory.Fdiv_def Qcanon.Qcft qL' 2).
          rewrite H.
          by rewrite (Qcanon.Qcmult_assoc q0 qL' _). }
        iFrame "Htok'2".
        iApply ("Hclose'"). iFrame.
    }
    iDestruct "H" as (q') "[Htok' Hclose']". (*rewrite -{5}(Qp_div_2 qL).*)
(*    setoid_rewrite -Qp_div_2.
    replace (qL)%Qp with (qL /2 + qL/2)%Qp at 4; last by apply Qp_div_2.*)
    replace (llctx_interp L qL) with (llctx_interp L (qL / 2 + qL/2)); last first.
    { f_equal.
      by apply Qp_div_2. }
    (* assert (qL = qL/2 + qL/2). *)
    (* qL / 2 * q0).[κ0] *)
    destruct (Qp_lower_bound q' (qL/2)) as (q1 & q'2 & q''2 & -> & ->) eqn:Hql'.
    (* ((q1 + q''2) * q0).[κ0] *)
    (*   |={F}=> ((q1 + q''2) * q0 / 2).[κ0] *)
    iExists q1. rewrite -(assoc _ _ κ1 κ0) (comm _ κ1 κ0) (assoc _ _ κ0 κ1). rewrite -(lft_tok_sep q1). (*-(lft_tok_sep q1).*)
    iDestruct "Htok" as "[$ Htok]".
    iDestruct "Htok'" as "[$ Htok']".
    (*rewrite Qp_mult_plus_distr_l.*)
    rewrite -!lft_tok_sep.
    (* iDestruct "Htok'" as "[$ Htok']". *)
    iIntros "!>[Hfold Hκ0]".
    iMod ("Hclose'" with "[Hfold Htok']") as "[H1 Hclose']".
    { iDestruct "Hfold" as "[$ $]".
      iDestruct "Htok'" as "[$ $]". }
    (* rewrite /= in Hql'.
    iDestruct  *)
    iFrame.
    rewrite /llctx_interp /llctx_elt_interp. iApply "Hclose". iExists κ1.
    rewrite -(assoc _ _ κ0 κ1).
    rewrite (comm _ κ0 κ1).
    rewrite -assoc.
    iSplitR; first done.
    by iFrame.
  Qed.

  Lemma lctx_lft_alive_incl κ κ':
    lctx_lft_alive κ → lctx_lft_incl κ κ' → lctx_lft_alive κ'.
  Proof.
    iIntros (Hal Hinc F qL ?) "#HE HL".
    iAssert (κ ⊑ κ')%I with "[#]" as "#Hincl". rewrite Hinc.
    iDestruct ("HL" with "HE") as "%".
    by iApply lft_incl_syntactic_semantic.
    (*iDestruct "#HL" as "HL".*)
    (* iApply (Hinc with "HL HE"). *)
    iMod (Hal with "HE HL") as (q') "[Htok Hclose]". done.
    iMod (lft_incl_acc with "Hincl Htok") as (q'') "[Htok Hclose']". done.
    iExists q''. iIntros "{$Htok}!>Htok". iApply ("Hclose" with "[> -]").
    by iApply "Hclose'".
  Qed.

  Lemma lctx_lft_alive_external κ κ':
    κ ⊑ₑ κ' ∈ E → lctx_lft_alive κ → lctx_lft_alive κ'.
  Proof.
    intros. by eapply lctx_lft_alive_incl, lctx_lft_incl_external.
  Qed.

  (* External lifetime context satisfiability *)

  Definition elctx_sat E' : Prop :=
    ∀ qL, llctx_interp L qL -∗ □ (elctx_interp E -∗ elctx_interp E').

  Lemma elctx_sat_nil : elctx_sat [].
  Proof. iIntros (?) "_ !# _". by rewrite /elctx_interp /=. Qed.

  Lemma elctx_sat_lft_incl E' κ κ' :
    lctx_lft_incl κ κ' → elctx_sat E' → elctx_sat ((κ ⊑ₑ κ') :: E').
  Proof.
    iIntros (Hκκ' HE' qL) "HL".
    iDestruct (Hκκ' with "HL") as "#Hincl".
    iDestruct (HE' with "HL") as "#HE'".
    iClear "∗". iIntros "!# #HE". iSplit.
    - by iApply "Hincl".
    - by iApply "HE'".
  Qed.

  Lemma elctx_sat_app E1 E2 :
    elctx_sat E1 → elctx_sat E2 → elctx_sat (E1 ++ E2).
  Proof.
    iIntros (HE1 HE2 ?) "HL".
    iDestruct (HE1 with "HL") as "#HE1".
    iDestruct (HE2 with "HL") as "#HE2".
    iClear "∗". iIntros "!# #HE".
    iDestruct ("HE1" with "HE") as "#$".
    iApply ("HE2" with "HE").
  Qed.

  Lemma elctx_sat_refl : elctx_sat E.
  Proof. iIntros (?) "_ !# ?". done. Qed.
End lft_contexts.

Arguments lctx_lft_incl {_ _ _} _ _ _ _.
Arguments lctx_lft_eq {_ _ _} _ _ _ _.
Arguments lctx_lft_alive {_ _ _} _ _ _.
Arguments elctx_sat {_ _ _} _ _ _.
Arguments lctx_lft_incl_incl {_ _ _ _ _} _ _.
Arguments lctx_lft_alive_tok {_ _ _ _ _} _ _ _.

Lemma elctx_sat_submseteq `{invG Σ, lftG Σ} E E' L :
  E' ⊆+ E → elctx_sat E L E'.
Proof. iIntros (HE' ?) "_ !# H". by iApply big_sepL_submseteq. Qed.

Hint Resolve
     lctx_lft_incl_relf lctx_lft_incl_static lctx_lft_incl_local'
     lctx_lft_incl_external' lctx_lft_incl_intersect
     lctx_lft_incl_intersect_l lctx_lft_incl_intersect_r
     lctx_lft_alive_static lctx_lft_alive_local lctx_lft_alive_external
     elctx_sat_nil elctx_sat_lft_incl elctx_sat_app elctx_sat_refl
  : lrust_typing.

Hint Resolve elctx_sat_submseteq | 100 : lrust_typing.

Hint Opaque elctx_sat lctx_lft_alive lctx_lft_incl : lrust_typing.
