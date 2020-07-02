From stdpp Require Import gmap pmap sets.
From iris.proofmode Require Import tactics.
From iris.algebra Require Import auth csum frac excl agree gmap cmra coPset.
From iris.bi Require Import fractional.
From iris.base_logic.lib Require Import cancelable_invariants.
From lrust.lang Require Import proofmode notation.
From lrust.typing Require Import typing.
From lrust.typing.lib Require Import gsingleton.
Set Default Proof Using "Type".

(* Desired proof rule: ∀ f, v(f) → ∃ t . (_,, t) # f

  cmra structure:

    (map, reserved)

     "lft"                  (tokens for reservation, representation = disj union)
    (pos ->fin ag(gname)) × copset

    coq "invariant": dom(map) ## reserved (~reserved is infinite)

    the set of lifetimes/tokens already taken can be found from map domain.

    invariant is part of the validity predicate...

      v(a ⋅ b) → v(a) ∧ v(b).
      (a₁ ∪ b₁) # (a₂ ∪ b₂) ⇒ a₁ # a₂ ∧ b₁ # b₂

      if we used a sigma, we'd have to go the other way, which would not work.

    approach:
      (1) update reserved to allocate inf. many tokens that you own
           ~~> ∃ t. [(-, t)]

      (1.5) get fresh k ∈ t

      (2) trade *one* (not infinitely many) token *of our choice* to allocate.

      to do this, update Iris dependency to get a stronger "strong allocation"
      that lets us not only choose a finite set *not* to be in, but also an infinite set
      *to* be in (this has already been done for the own predicate).

      Now, True ≡ own ε always works, in fact
           True ≡> own γ ε
      is guaranteed by the logic. *)

Definition ghostcellN := lrustN .@ "ghostcell".
Definition ghosttokenN := lrustN .@ "ghosttoken".

(* States:
   Not borrowed, borrowed.

   Shared states for all borrowed entities:
     Not borrowed,
     ((lifetime at which borrowed, borrow r/w), borrow fraction).

   "Is borrowed" should agree.
*)

Definition ghosttoken_stR :=
  (optionUR (csumR (exclR unitO) ((prodR (agreeR lftO) fracR)))).

Class ghostcellG Σ := GhostcellG {
  ghostcell_inG :> inG Σ (authR (ghosttoken_stR));
  ghostcell_gsingletonG :> gsingletonG Σ;
  ghostcell_cinvG :> cinvG Σ;
}.

Definition ghostcellΣ : gFunctors
  := #[GFunctor (authR (ghosttoken_stR)) ; GFunctor gsingletonR; GFunctor fracR].

Instance subG_ghostcellΣ {Σ} : subG ghostcellΣ Σ → ghostcellG Σ.
Proof. solve_inG. Qed.

(* There are three possible states:
   - Some None: The GhostToken (GhsotSet) is currently used in some
     GhostCell::get_mut, to get mutable access.
   - Some Some: The GhostToken is currently used in many GhostCell::get, to get
     shared access.
   - None: The GhostToken is not currently used to open any GhostCell. *)
Definition ghosttoken_st := (option (option ((lft * frac))))%type.

Definition ghosttoken_st_to_R (st : ghosttoken_st) : ghosttoken_stR :=
  (option_bind _ _ (λ s, Some (match s with
                               | None => Cinl (Excl ())
                               | Some p => Cinr ((to_agree p.1, p.2))
                               end))) st.

Coercion ghosttoken_st_to_R : ghosttoken_st >-> ucmra_car.

Section ghostcell.
  Context `{!typeG Σ, !ghostcellG Σ}.
  Implicit Types (α β: lft) (γ: gname) (q: Qp) (ty: type) (l: loc).

  Definition ghosttoken_idx γ α :=
    (∃ α' : atomic_lft, ⌜α = encode_atomic α'⌝ ∧ gsingleton_own (encode α') γ)%I.

  Lemma ghosttoken_idx_neq E α γ1 γ2 :
    ↑ghostcellN ∪ ↑lftN ⊆ E →
    γ1 ≠ γ2 →
    ghosttoken_idx γ1 α -∗
    ghosttoken_idx γ2 α -∗
    □ |={E,E ∖ ↑ghostcellN}▷=> False.
  Proof.
    iIntros (HE Hγ) "Hγ1 Hγ2".
    iDestruct "Hγ2" as (α'2) "[-> Hγ2]".
    iDestruct "Hγ1" as (α') "[% Hγ1]".
    apply encode_atomic_inj in H as ->.
    iCombine "Hγ1 Hγ2" as "Hγ".
    rewrite -pair_op op_singleton own_valid.
    iDestruct "Hγ" as %[Hvalid _].
    by apply singleton_valid, agree_op_inv' in Hvalid.
  Qed.

  Program Definition ghosttoken α :=
    tc_opaque
    {| ty_size        := 0;
       ty_own tid vl  :=
         (⌜vl = []⌝ ∗ ∃ γ, ghosttoken_idx γ α ∗
          (|={↑lftN}=> own γ (● (ghosttoken_st_to_R None))))%I;
       ty_shr κ tid l :=
         (∃ γ, ▷ ghosttoken_idx γ α ∗
           ∃ κ', κ ⊑ κ' ∗
             &at{κ', ghosttokenN}(
               |={↑lftN}=> own γ (● (ghosttoken_st_to_R (Some (Some (κ', 1%Qp))))) ∗
                  (∃ q' q'', ⌜(q' + q'')%Qp = 1%Qp⌝%Qp ∗
                      own γ (◯ (ghosttoken_st_to_R (Some (Some (κ', q'))))) ∗
                      ([†κ'] ={↑lftN}=∗ own γ (◯ (ghosttoken_st_to_R (Some (Some (κ', q'')))))))))%I;
    |}.
  Next Obligation. by iIntros (??[|]) "[% ?]". Qed.
  Next Obligation.
    iIntros (α E κ l tid q ?) "#LFT Hvl [Htok Htok']".
    iMod (bor_exists with "LFT Hvl") as (vl) "Hvl"; first done.
    iMod (bor_sep with "LFT Hvl") as "[Hvl Hset]"; first done.
    iMod (bor_sep with "LFT Hset") as "[Hp Hset]"; first done.
    iMod (bor_exists with "LFT Hset") as (γ) "Hset"; first done.
    iMod (bor_sep with "LFT Hset") as "[Hdead Hset]"; first done.
    iMod (bor_persistent with "LFT Hdead Htok") as "[#Hdead Htok]"; first solve_ndisj.
    iDestruct "Htok" as "[Htok Hq]".
    iMod (bor_acc_strong with "LFT Hset Htok") as (κ') "(#Hκ & Hset & Hclose)"; first done.
    iAssert (▷ |={↑lftN}=>
             own γ (● (ghosttoken_st_to_R (Some (Some (κ', 1%Qp)))) ⋅
                      ◯ (ghosttoken_st_to_R (Some (Some (κ', 1%Qp))))))%I
      with "[Hset]" as "Hauth".
    { iApply (fupd_mask_mono (↑lftN)); first done.
      iModIntro.
      iMod "Hset".
      iApply (own_update with "Hset").
      by apply auth_update_alloc, alloc_option_local_update. }
    iFrame "Htok'".
    iFrame "Hq".
    iAssert ((▷ |={↑lftN}=>
              own γ (● (ghosttoken_st_to_R (Some (Some (κ', 1%Qp))))) ∗
              (∃ q' q'' : Qp, ⌜(q' + q'')%Qp = 1%Qp⌝%Qp ∗
                (own γ (◯ (ghosttoken_st_to_R (Some (Some (κ', q'%Qp)))))) ∗
                ([†κ'] ={↑lftN}=∗ own γ (◯ (ghosttoken_st_to_R (Some (Some (κ', q'')))))))))%I 
                 with "[Hauth]" as "H"; last first.
    { iMod ("Hclose" with "[] H") as "[Hbor $]".
      { iIntros "!> H #Hκ'†".
        iModIntro.
        iIntros "!>".
        iMod "H" as "[Hauth H]".
        iDestruct "H" as (q' q'' Hq) "(Hown & H†)".
        iMod ("H†" with "Hκ'†") as "Hown'".
        iApply (own_update_3 with "Hauth Hown Hown'").
        rewrite -assoc -auth_frag_op -Some_op -Cinr_op -pair_op frac_op' agree_idemp Hq.
        apply auth_update_dealloc, delete_option_local_update.
        apply _. }
      iExists γ.
      iFrame "Hdead".
      iExists κ'.
      iSplitR; first by iApply "Hκ".
      by iApply bor_share; first solve_ndisj. }
    iIntros "!>".
    iMod "Hauth" as "[$ Hown]".
    rewrite -Qp_half_half -{1}frac_op' /= -{1}(agree_idemp (to_agree κ')) pair_op Cinr_op.
    iExists (1/2)%Qp, (1/2)%Qp.
    iDestruct "Hown" as "[$ $]".
    by auto.
  Qed.
  Next Obligation.
    iIntros (?????) "#Hκ H".
    iDestruct "H" as (γ) "[#? H]".
    iDestruct "H" as (κ'') "[? ?]".
    iExists _. iFrame "#".
    iExists κ''.
    by iSplit; first iApply lft_incl_trans.
  Qed.
 
  Global Instance ghosttoken_wf α : TyWf (ghosttoken α) :=
    { ty_lfts := [α]; ty_wf_E := [] }.

  Global Instance ghosttoken_ne : NonExpansive ghosttoken := _.

  Global Instance ghosttoken_send α :
    Send (ghosttoken α).
  Proof. done. Qed.

  Global Instance ghosttoken_sync α :
    Sync (ghosttoken α).
  Proof. done. Qed.

  Global Instance ghosttoken_mono E L :
    Proper (lctx_lft_eq E L ==> subtype E L) ghosttoken.
  Proof.
    (* TODO : this proof is essentially [solve_proper], but within the logic.
              It would easily gain from some automation. *)
    iIntros (α1 α2 [EQ1 EQ2] qL) "HL".
    iDestruct (EQ1 with "HL") as "#EQ1'".
    iDestruct (EQ2 with "HL") as "#EQ2'".
    iIntros "!# #HE".
    iDestruct ("EQ1'" with "HE") as %EQ1'.
    iDestruct ("EQ2'" with "HE") as %EQ2'.
    iSplit; [|iSplit; iIntros "!# * H"]; simpl.
    - iPureIntro; congruence.
    - solve_proper_prepare.
      iDestruct "H" as "[$ H]".
      iDestruct "H" as (γ) "H".
      iExists γ; iDestruct "H" as "[H $]".
      by rewrite (lft_incl_syntactic_anti_symm _ _ EQ1' EQ2').
    - iDestruct "H" as (γ) "H".
      iExists γ; iDestruct "H" as "[H  $]".
      by rewrite (lft_incl_syntactic_anti_symm _ _ EQ1' EQ2').
  Qed.

  Global Instance ghosttoken_mono'
    E L : Proper (lctx_lft_eq E L ==> eqtype E L) ghosttoken.
  Proof.
    intros.
    split; by apply ghosttoken_mono.
  Qed.

  (** β is the total sharing lifetime of the GhostCell.
      (In the proofs below, β is often something else!) *)
  Definition ghostcell_inv tid l β α ty : iProp Σ :=
    (∃ st',
      match st' with
      | None => &{β}(l ↦∗: ty.(ty_own) tid) (* ghostcell is not currently being accessed *)
      | Some rw => ∃ γ, ghosttoken_idx γ α ∗
          match rw with
          | true => (* ghostcell is currently being write-accessed *)
              (* The κ' will be set to the lifetime β in get_mut, the lifetime
              for which we exclusively have the borrow token. *)
              ∃ κ', &{κ'} (own γ (◯ (ghosttoken_st_to_R (Some None)))) ∗
                    ([†κ'] ={↑lftN}=∗ &{β} (l ↦∗: ty_own ty tid))
          | false => (* ghostcell is currently being read-accessed *)
              (* The κ' will be set to the total lifetime for which the token is shared. *)
              ∃ κ' q', &{κ'} (own γ (◯ (ghosttoken_st_to_R (Some (Some ((κ', q'))))))) ∗
                       ([†κ'] ={↑lftN}=∗ &{β}(l ↦∗: ty.(ty_own) tid)) ∗
                       ty.(ty_shr) (β ⊓ κ') tid l
          end
      end)%I.

  Global Instance ghostcell_inv_type_ne n tid l β α :
    Proper (type_dist2 n ==> dist n) (ghostcell_inv tid l β α).
  Proof.
    solve_proper_core
      ltac:(fun _ => exact: type_dist2_S || f_type_equiv || f_contractive || f_equiv).
  Qed.

  Global Instance ghostcell_inv_ne tid l β α : NonExpansive (ghostcell_inv tid l β α).
  Proof.
    intros n ???. by eapply ghostcell_inv_type_ne, type_dist_dist2.
  Qed.

  Lemma ghostcell_inv_proper E L κ1 κ2 ty1 ty2 qL :
    lctx_lft_eq E L κ1 κ2 →
    eqtype E L ty1 ty2 →
    llctx_interp L qL -∗ ∀ tid l β, □ (elctx_interp E -∗
    ghostcell_inv tid l β κ1 ty1 -∗ ghostcell_inv tid l β κ2 ty2).
  Proof.
    (* TODO : this proof is essentially [solve_proper], but within the logic. *)
    (*             It would easily gain from some automation. *)
    rewrite eqtype_unfold. iIntros ([Hlft1 Hlft2] Hty) "HL".
    iDestruct (Hty with "HL") as "#Hty".
    iDestruct (Hlft1 with "HL") as "#Hlft1".
    iDestruct (Hlft2 with "HL") as "#Hlft2".
    iIntros "* !# #HE H".
    iDestruct ("Hty" with "HE") as "(% & #Hown & #Hshr)".
    iDestruct ("Hlft1" with "HE") as %Hκ1.
    iDestruct ("Hlft2" with "HE") as %Hκ2.
    iAssert (□ (&{β}(l ↦∗: ty_own ty1 tid) -∗
                &{β}(l ↦∗: ty_own ty2 tid)))%I as "#Hb".
    { iIntros "!# H". iApply bor_iff; last done.
      iNext; iAlways; iSplit; iIntros "H"; iDestruct "H" as (vl) "[Hf H]"; iExists vl;
      iFrame; by iApply "Hown". }
    iDestruct "H" as (rw) "H"; iExists rw; destruct rw as [rw|]; iFrame "∗";
      last by iApply "Hb"; last first.
    iDestruct "H" as (γc) "(#Hsing&H)".
    iExists γc.
    iSplitR.
    { by rewrite (lft_incl_syntactic_anti_symm _ _ Hκ1 Hκ2). }
    destruct rw.
    { iDestruct "H" as (κ') "H'".
      iExists κ'; iDestruct "H'" as "($ & H')".
      iIntros "Hκ'". iMod ("H'" with "Hκ'"). by iApply "Hb". }
    iDestruct "H" as (κ' q') "(Hag&Hh&H)"; iExists κ', q'; iFrame "Hag".
    iSplitL "Hh"; last by iApply "Hshr".
    iIntros "Hν". iMod ("Hh" with "Hν") as "Hh".
    by iApply "Hb".
  Qed.

  (* Idea:
     Ghostcell is basically a refcell/rwlock.  Main difference being that current r/w state is
     not directly tied to any physical state (for ty_shr); in other words, you can't really do
     anything with just a ghostcell.  The ghosttoken is responsible for tracking the r/w state of any
     ghostcells that are currently open.  A share of a ghosttoken always tracks the exact fraction
     that it is sharing.  It may not actually be necessary for the ghosttoken to track these things
     explicitly, since a read borrow is the same as a regular borrow.

     Key point: you don't really need to prove you can go from a borrow back to the original
     resource under normal circumstances.  For atomic borrows you just need to show that the
     thing inside the atomic borrow holds initially (which can just be the original borrow you
     got plus some ownership of ghost state, if you want).  To *update* an atomic borrow, you
     just have to show you can go back to the original resource *or* the token is dead.
     To update an original borrow (and not change the mask) you need to show that the token is
     alive initially, and that the resource to which you want to update it can move back to P
     with the empty mask and no access to the token you povided.  bor_acc_atomic and friends do
     other stuff.
     You just have to show you can do it when the lifetime
     is dead and when.

    (when the lifetime is dead it can
     be removed from the track set).
  *)
  Program Definition ghostcell (α : lft) (ty : type) :=
    tc_opaque
    {| ty_size        := ty.(ty_size);
       ty_own tid vl  := ty.(ty_own) tid vl;
       ty_shr κ tid l :=
         (∃ β, κ ⊑ β ∗ &at{β, ghostcellN}(ghostcell_inv tid l β α ty))%I |}.
  Next Obligation.
    iIntros (????) "H". by rewrite ty_size_eq.
  Qed.
  Next Obligation.
    iIntros (α ty E κ l tid q ?) "#LFT Hvl [Htok Htok']".
    iAssert ((q / 2).[κ] ∗ ▷ ghostcell_inv tid l κ α ty)%I with "[> -Htok]"
      as "[$ HQ]"; last first.
    { iFrame "Htok".
      iExists κ.
      iSplitR. by iApply lft_incl_refl.
      iMod (bor_create _ κ with "LFT HQ") as "[HQ HQ']"; first done.
      iApply bor_share; first solve_ndisj.
      iFrame "∗". }
    iFrame. iMod (own_alloc (● None)) as (γ) "Hst"; first by apply auth_auth_valid.
    iExists None. by iFrame.
  Qed.
  Next Obligation.
    iIntros (??????) "#Hκ H". iDestruct "H" as (β) "H".
    iExists β; iDestruct "H" as "[? $]".
    by iApply lft_incl_trans.
  Qed.

  Global Instance ghostcell_wf α `{!TyWf ty} : TyWf (ghostcell α ty) :=
    { ty_lfts := α::ty.(ty_lfts); ty_wf_E := ty.(ty_wf_E) }.

  Global Instance ghostcell_type_ne α : TypeNonExpansive (ghostcell α).
  Proof.
    constructor;
      solve_proper_core ltac:(
        fun _ => exact: type_dist2_S || (eapply ghostcell_inv_type_ne; try reflexivity) ||
                        (eapply ghostcell_inv_proj_type_ne; try reflexivity) ||
                                              f_type_equiv || f_contractive || f_equiv).
  Qed.

  Global Instance ghostcell_ne α : NonExpansive (ghostcell α).
  Proof.
    constructor; solve_proper_core ltac:(
                   fun _ => (eapply ty_size_ne; try reflexivity) || f_equiv).
  Qed.

  Global Instance ghostcell_mono E L : Proper (lctx_lft_eq E L ==> eqtype E L ==> subtype E L)
                                               (ghostcell).
  Proof.
    (* TODO : this proof is essentially [solve_proper], but within the logic.
              It would easily gain from some automation. *)
    iIntros (κ κ' [EQ1 EQ1'] ty1 ty2 EQ2 qL) "HL". generalize EQ2. rewrite eqtype_unfold=>EQ'2.
    iDestruct (EQ1 with "HL") as "#EQ1".
    iDestruct (EQ1' with "HL") as "#EQ1'".
    iDestruct (EQ'2 with "HL") as "#EQ'".
    iDestruct (ghostcell_inv_proper _ _ κ κ' with "HL") as "#Hty1ty2"; [done|done|].
    iDestruct (ghostcell_inv_proper _ _ κ' κ with "HL") as "#Hty2ty1"; [done|by symmetry|].
    iIntros "!# #HE". iDestruct ("EQ'" with "HE") as "(% & #Hown & #Hshr)".
    iSplit; [|iSplit; iIntros "!# * H"]; simpl.
    - iPureIntro; congruence.
    - by iApply "Hown".
    - iDestruct "H" as (a) "H".
      iExists a; iDestruct "H" as "[$ H]".
      iApply at_bor_iff; last done.
      iNext; iAlways; iSplit; iIntros "H"; by [iApply "Hty1ty2"|iApply "Hty2ty1"].
  Qed.

  Lemma ghostcell_mono' E L κ1 κ2 ty1 ty2 :
    lctx_lft_eq E L κ1 κ2 →
    eqtype E L ty1 ty2 →
    subtype E L (ghostcell κ1 ty1) (ghostcell κ2 ty2).
  Proof. intros. by eapply ghostcell_mono. Qed.

  Global Instance ghostcell_proper E L :
    Proper (lctx_lft_eq E L ==> eqtype E L ==> eqtype E L) ghostcell.
  Proof. by split; apply ghostcell_mono. Qed.

  Lemma ghostcell_proper' E L κ1 κ2 ty1 ty2 :
    lctx_lft_eq E L κ1 κ2 →
    eqtype E L ty1 ty2 →
    eqtype E L (ghostcell κ1 ty1) (ghostcell κ2 ty2).
  Proof. intros. by apply ghostcell_proper. Qed.

  Hint Resolve ghostcell_mono' ghostcell_proper' : lrust_typing.

  Global Instance ghostcell_send α ty :
    Send ty → Send (ghostcell α ty).
  Proof. by unfold ghostcell, Send. Qed.

  Global Instance ghostcell_sync α ty :
    Send ty → Sync ty → Sync (ghostcell α ty).
  Proof.
    intros Hsend Hsync ????.
    solve_proper_prepare.
    do 3 f_equiv.
    unfold ghostcell_inv.
    rewrite at_bor_proper; first done.
    do 7 f_equiv; last first.
    { by (iSplit; iIntros; by iApply Hsend). }
    do 6 f_equiv; last first.
    { by (iSplit; iIntros; by iApply Hsync). }
    do 6 f_equiv; last first.
    { by (iSplit; iIntros; by iApply Hsend). }
    do 9 f_equiv.
    iSplit; iIntros; by iApply Hsend.
  Qed.

  Definition ghosttoken_new (call_once : val) (R_F : type) : val :=
    funrec: <> ["f"] :=
      let: "call_once" := call_once in
      let: "n" := new [ #0] in
      letcall: "r" := "call_once" ["f";"n"]%E in
      letalloc: "r'" <-{ R_F.(ty_size)} !"r" in
      delete [ #R_F.(ty_size); "r"];;
      return: ["r'"].

  Lemma ghosttoken_new_type F R_F call_once `{!TyWf F, !TyWf R_F} :
    typed_val call_once (fn(∀ α, ∅; F, ghosttoken α) → R_F) →
    typed_val (ghosttoken_new call_once R_F) (fn(∅; F) → R_F).
  Proof.
    iIntros (Hf E L). iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros (_ ϝ ϝl qϝl ret args). inv_vec args=>env. simpl_subst.
    iApply type_let; [apply Hf|solve_typing|]. iIntros (f); simpl_subst.
    iApply type_new_subtype; [solve_typing..|].
    iIntros (n).
    simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hc (Hn & Hf & Henv & _)".
    iMod (lctx_lft_alive_tok (ϝ ⊓ lft_intersect_list ϝl) with "HE HL")
      as (qϝf) "(Hϝf & HL & Hclosef)"; [solve_typing..|].
    iMod (own_alloc (● (None : ghosttoken_stR))) as (γ) "Hown"; first by apply auth_auth_valid.
    iMod (lft_alloc_name γ with "LFT") as (α) "[Hsing [Htok #Hα]]"; first done.
    iAssert (ghosttoken_idx γ (encode_atomic α))%I with "[Hsing]" as "#Hidx".
    { iExists α; iSplit; by iFrame. }
    wp_let.
    rewrite !tctx_hasty_val.
    iDestruct (lft_intersect_acc with "Htok Hϝf") as (?) "[Hαϝ Hcloseα]".
    iApply (type_call_iris _ [encode_atomic α; ϝ ⊓ lft_intersect_list ϝl]
                           (encode_atomic α) [_;_] _ _ _ _
              with "LFT HE Hna [Hαϝ] Hf [Hn Henv Hown]"); try solve_typing.
    + by rewrite /= (right_id static).
    + rewrite /= (right_id emp%I) !tctx_hasty_val ownptr_uninit_own.
      iFrame "Henv".
      rewrite ownptr_own.
      iDestruct "Hn" as (l vl) "(% & Hl & Hfree)".
      iExists l, vl.
      iSplit; first done.
      simpl_subst.
      iFrame.
      iSplit; first by refine (match vl with Vector.nil => _ end).
      iExists γ.
      by iFrame "Hidx Hown".
    + iIntros (r) "Hna Hf Hown".
      simpl_subst.
      iDestruct ("Hcloseα" with "[Hf]") as "[Htok Hf]"; first by rewrite right_id.
      iMod ("Hclosef" with "Hf HL") as "HL".
      wp_let.
      iApply (type_type _ _ _ [ r ◁ box R_F ] with "[] LFT HE Hna HL Hc"); try solve_typing;
        last by rewrite !tctx_interp_singleton tctx_hasty_val.
      iApply type_letalloc_n; [solve_typing..|].
      iIntros (r').
      simpl_subst.
      iApply type_delete; [solve_typing..|].
      iApply type_jump; solve_typing.
  Qed.

  Definition ghostcell_new : val :=
    funrec: <> ["n"] :=
      return: ["n"].

  Lemma ghostcell_new_type `{!TyWf ty} :
    typed_val ghostcell_new (fn(∀ α, ∅; ty) → (ghostcell α ty))%T.
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros (α ϝ ϝl qϝl ret args). inv_vec args=>n. simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk Hn".
    rewrite tctx_interp_singleton tctx_hasty_val.
    iAssert (ty_own (box (ghostcell α ty)) tid [n])%I with "[Hn]" as "Hn".
    { rewrite !ownptr_own.
      iDestruct "Hn" as (l vl) "(% & Hl & Hown & Hfree)".
      by iExists l, vl; simpl; iFrame "Hl Hown Hfree". }
    rewrite -tctx_hasty_val -tctx_interp_singleton.
    iApply (type_type with "[] LFT HE Hna HL Hk Hn").
    iApply type_jump; solve_typing.
  Qed.

  Definition ghostcell_get : val :=
    funrec: <> ["s";"c"] :=
      (* as many Skip's needed for laters *)
      Skip ;; Skip ;;
      return: ["c"].

  Lemma ghostcell_share E qβ β κ' tid lc γ κ α ty :
    ↑lftN ⊆ E →
    (lft_ctx -∗
    β ⊑ κ -∗
    β ⊑ κ' -∗
    (qβ).[β] -∗
    ghosttoken_idx γ α -∗
    (∃ q' q'', ⌜(q' + q'')%Qp = 1%Qp⌝ ∗
      own γ (◯ (ghosttoken_st_to_R (Some (Some (κ', q'))))) ∗
      ([†κ'] ={↑lftN}=∗ own γ (◯ (ghosttoken_st_to_R (Some (Some (κ', q''))))))) -∗
    &{κ} (lc ↦∗: ty_own ty tid) ={E}=∗
    (∃ q' q'', ⌜(q' + q'')%Qp = 1%Qp⌝ ∗
                own γ (◯ (ghosttoken_st_to_R (Some (Some (κ', q'))))) ∗
                ([†κ'] ={↑lftN}=∗ own γ (◯ (ghosttoken_st_to_R (Some (Some (κ', q''))))))) ∗
    ▷ ghostcell_inv tid lc κ α ty ∗
    ty_shr ty β tid lc ∗ (qβ).[β] )%I.
  Proof.
    iIntros (HE) "#LFT #Hκ #Hβκ' Hβ3 Hsing Hset Hst'".
    iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first solve_ndisj.
    iDestruct "Hset" as (q' q'' Hq) "[Hown Hdead]".
    rewrite /= -{1}(agree_idemp (to_agree κ')) -(Qp_div_2 q') pair_op Cinr_op.
    iDestruct "Hown" as "[Hown Hown']".
    iMod (bor_create _ κ' with "LFT Hown") as "[Hown Hdead']"; first done.
    iAssert ([†κ'] ={↑lftN}=∗
             own γ (◯ (ghosttoken_st_to_R (Some (Some (κ', q'' + (q' / 2)))%Qp))))%I
      with "[Hdead Hdead']" as "Hdead".
    { iIntros "#Hκ'".
      rewrite /= -frac_op' -{3}(agree_idemp (to_agree κ')) pair_op
              Cinr_op Some_op auth_frag_op own_op.
      iMod ("Hdead" with "Hκ'") as "$".
      by iMod ("Hdead'" with "Hκ'") as "> $". }
    iDestruct "Hβ3" as "[Hβ3_1 Hβ3_2]".
    iMod (lft_incl_acc with "Hκ Hβ3_1") as (q''2) "[Hq'' Hcloseq'']"; first solve_ndisj.
    iMod (lft_incl_acc with "Hβκ' Hβ3_2") as (q''2_2) "[Hq''_2 Hcloseq''_2]";
      first solve_ndisj.
    iMod (rebor _ _ (κ ⊓ κ') (lc ↦∗: ty_own ty tid)%I with "LFT [] [Hst']")
      as "[Hvl Hh]"; [done|iApply lft_intersect_incl_l|done|].
    iDestruct (lft_intersect_acc with "Hq'' Hq''_2") as (q''3) "[Hq'' Hcloseq''2]".
    iMod (ty_share with "LFT Hvl Hq''") as "[#Hshr Hq'']"; first solve_ndisj.
    iDestruct ("Hcloseq''2" with "Hq''") as "[Hq'' Hq''_2]".
    iMod ("Hcloseq''" with "Hq''") as "$".
    iMod ("Hcloseq''_2" with "Hq''_2") as "$".
    iDestruct (ty_shr_mono with "[] Hshr") as "$"; first by iApply lft_incl_glb.
    iMod "Hclose" as "_".
    iSplitL "Hown' Hdead".
    - iExists (q'/2)%Qp, (q'' + q' / 2)%Qp.
      iSplitR;
        first by rewrite Qp_plus_assoc (Qp_plus_comm _ q'') -Qp_plus_assoc
                         Qp_div_2 Qp_plus_comm Hq.
      by iFrame.
    - iExists (Some false), γ; iFrame "Hsing".
      iExists κ', (q' / 2)%Qp; iFrame "#∗". iIntros "!> !> Htok".
      iApply "Hh". iApply lft_dead_or. by iRight.
  Qed.

  Lemma ghostcell_get_type `{!TyWf ty} :
    typed_val ghostcell_get
              (fn(∀ '(α, β), ∅; &shr{β} (ghosttoken α), &shr{β} (ghostcell α ty)) →
                  &shr{β} ty)%T.
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros ([α β] ϝ ϝl qϝl ret args). inv_vec args=>s c. simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL HC (Hs & Hc & _)".
    rewrite !tctx_hasty_val.
    iMod (lctx_lft_alive_tok β with "HE HL")
      as (qβ) "([Hβ1 [Hβ2 Hβ3]] & HL & Hclose)"; [solve_typing..|].
    iAssert (▷ |={⊤,⊤∖↑ghosttokenN∖↑ghostcellN}▷=>
             ▷ (ty_own (box (&shr{β} ty)) tid [c] ∗ (qβ).[β]))%I
      with "[Hβ1 Hβ2 Hβ3 Hs Hc]"as "Hc".
    { iClear "HE".
      rewrite (ownptr_own (_ (_ (ghostcell _ _))))
              (ownptr_own (_ (&shr{β} ty)))%T.
      rewrite ownptr_own.
      iDestruct "Hs" as (l' vl') "(_ & _ & Hats & _)".
      iDestruct "Hc" as (l vl) "(% & Hl & Hatc & Hfree)".
      subst.
      inv_vec vl'=>ls'.
      iAssert _ with "Hats" as "#Hats'".
      iDestruct (shr_is_ptr with "Hats'") as (ls) "> H". iDestruct "H" as %H.
      inversion H; subst; iClear (H) "Hats'".
      inv_vec vl=>lc'.
      iAssert _ with "Hatc" as "#Hatc'".
      iDestruct (shr_is_ptr with "Hatc'") as (lc)  "> H". iDestruct "H" as %H.
      inversion H; simpl_subst; iClear (H) "Hatc'".
      iDestruct "Hats" as (γ) "[Hsing Hats]".
      iDestruct "Hats" as (κ') "[#Hβκ' Hats]".
      iDestruct (at_bor_shorten with "Hβκ' Hats") as "Hats'".
      iDestruct "Hatc" as (κ) "[#Hκ Hatc]".
      iDestruct (at_bor_shorten with "Hκ Hatc") as "Hatc'".
      iIntros "!>".
      iMod (at_bor_acc_tok with "LFT Hats' Hβ2") as "[Hset Hcloses]"; [solve_ndisj..|].
      iMod (at_bor_acc_tok with "LFT Hatc' Hβ1") as "[Hcell Hclosec]"; [solve_ndisj..|].
      iDestruct "Hcell" as (st') "Hst'".
      destruct st' as [rw|].
      { iDestruct "Hst'" as (γ') "(Hsing' & Hst')".
        destruct (decide (γ = γ')) as [Hγ|Hγ]; last first.
        { iDestruct "Hsing'" as "#Hsing'".
          iMod ("Hclosec" with "[Hst' Hsing']") as "$".
          { iExists (Some rw). 
            iExists γ'.
            by iFrame. }
          iMod ("Hcloses" with "Hset") as "$".
          iFrame "Hβ3".
          iApply (step_fupd_mask_mono ⊤ ⊤ _ ⊤); [done..|]. 
          iExists l, (Vector.cons #lc Vector.nil).
          iIntros "!> !>".
          iPoseProof (ghosttoken_idx_neq ⊤ α γ γ' with "Hsing Hsing'") as "#Hγ"; try done.
          rewrite step_fupd_plain.
          iMod "Hγ".
          iApply fupd_except_0.
          iIntros "!> !> !>".
          iSplit; first done.
          iFrame "Hl Hfree".
          iDestruct "Hγ" as "> []". }
        subst γ'.
        iClear "Hsing'".
        iIntros "!> !>".
        iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first solve_ndisj.
        iMod "Hset" as "[Hauth Hset]".
        destruct rw as[|].
        { iDestruct "Hst'" as (κ'0) "(Hbor & Hdead)".
          iMod (bor_acc_atomic with "LFT Hbor") as "[[> Hst' Hcloseb]|[H† Hcloseb]]"; first done.
          - iDestruct (own_valid_2 with "Hauth Hst'") as %[Hvalid _]%auth_both_valid.
            apply Some_included_exclusive in Hvalid; [inversion Hvalid|apply _|done].
          - iMod "Hcloseb" as "_".
            iMod ("Hdead" with "H†") as "Hst'".
            iMod "Hclose" as "_".
            iMod (ghostcell_share with "LFT Hκ Hβκ' Hβ3 Hsing Hset Hst'")
              as "(Hset & Hinv' & Hshr & Hβ3)"; first solve_ndisj.
            iMod ("Hclosec" with "Hinv'") as "$".
            iMod ("Hcloses" with "[$Hauth $Hset //]") as "$".
            iFrame "Hβ3".
            iModIntro.
            iExists l, (Vector.cons #lc Vector.nil).
            by iFrame "Hshr Hl Hfree". }
        iDestruct "Hst'" as (κ'0 q'st) "(Hκ'0bor & Hνκ & #Hshrκ)".
        iMod (bor_acc_atomic with "LFT Hκ'0bor")
          as "[[>Hownκ'0 Hcloseκ'0]|[Hκ'0† > _]]"; first done; last first.
        { iMod ("Hνκ" with "Hκ'0†") as "Hst'".
          iClear "Hshrκ".
          iMod "Hclose" as "_".
          iMod (ghostcell_share with "LFT Hκ Hβκ' Hβ3 Hsing Hset Hst'")
            as "(Hset & Hinv' & Hshr & Hβ3)"; first solve_ndisj.
          iMod ("Hclosec" with "Hinv'") as "$".
          iFrame "Hβ3".
          iMod ("Hcloses" with "[$Hauth $Hset //]") as "$".
          iModIntro.
          iExists l, (Vector.cons #lc Vector.nil).
          by iFrame "Hshr Hl Hfree". }
        iDestruct (own_valid_2 with "Hauth Hownκ'0") as %[Hvalidκ'0 _]%auth_both_valid.
        assert (Hκ'κ'0 : κ' = κ'0).
        { apply Some_included in Hvalidκ'0.
          destruct Hvalidκ'0 as [Hvalidκ'0|Hvalidκ'0].
          { apply Cinr_inj, pair_equiv_inj in Hvalidκ'0.
            destruct Hvalidκ'0 as [Hvalidκ'0 _].
            by apply to_agree_inj in Hvalidκ'0. }
          apply csum_included in Hvalidκ'0.
          destruct Hvalidκ'0 as [|[|[b [b' [Hb[Hb' Hvalidκ'0]]]]]]; [done|set_solver|].
          inversion Hb; subst b; clear Hb.
          inversion Hb'; subst b'; clear Hb'.
          apply prod_included in Hvalidκ'0.
          destruct Hvalidκ'0 as [Hvalidκ'0 Hvalidq'st].
          apply to_agree_included in Hvalidκ'0.
          by inversion Hvalidκ'0; subst κ'0; clear Hvalidκ'0. }
        subst κ'0.
        iMod ("Hcloseκ'0" with "Hownκ'0") as "Hκ'0bor".
        iDestruct (ty_shr_mono with "[] Hshrκ") as "Hshrβ"; first by iApply lft_incl_glb.
        iMod "Hclose" as "_".
        iMod ("Hclosec" with "[Hνκ Hκ'0bor Hsing]") as "$".
        { iNext.
          iExists (Some false).
          iExists γ.
          iFrame "Hsing".
          iExists κ', q'st.
          by iFrame "Hνκ Hκ'0bor Hshrκ". }
        iMod ("Hcloses" with "[$Hauth $Hset //]") as "$".
        iFrame "Hβ3".
        iExists l, (Vector.cons #lc Vector.nil).
        by iFrame "Hshrβ Hl Hfree". }
      iIntros "!> !>".
      iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first solve_ndisj.
      iMod "Hset" as "[Hauth Hset]".
      iMod "Hclose" as "_".
      iMod (ghostcell_share with "LFT Hκ Hβκ' Hβ3 Hsing Hset Hst'")
        as "(Hset & Hinv' & Hshr & Hβ3)"; first solve_ndisj.
      iMod ("Hclosec" with "Hinv'") as "$".
      iMod ("Hcloses" with "[$Hauth $Hset //]") as "$".
      iFrame "Hβ3".
      iModIntro.
      iExists l, (Vector.cons #lc Vector.nil).
      by iFrame "Hshr Hl Hfree". }
    wp_let.
    iApply lifting.wp_pure_step_fupd; first done.
    iMod "Hc".
    iIntros "!> !>".
    iMod "Hc".
    iDestruct "Hc" as "[Hshr > Hβ]".
    iMod ("Hclose" with "Hβ HL") as "HL".
    iIntros "!>".
    do 2 wp_let.
    iApply (type_type _ _ _ [c ◁  box (&shr{β} ty)]
              with "[] LFT HE Hna HL HC [Hshr]"); last first.
    { by rewrite tctx_interp_singleton tctx_hasty_val. }
    iApply type_jump; solve_typing.
  Qed.

  (* Don't reevaluate *)
   Definition ghostcell_get_mut : val :=
    funrec: <> ["s";"c"] :=
      (* as many Skip's needed for laters *)
      Skip ;; Skip ;;
      return: ["c"].

  Lemma ghostcell_get_mut_type `{!TyWf ty} :
    typed_val ghostcell_get
              (fn(∀ '(α, β), ∅; &uniq{β} (ghosttoken α), &shr{β} (ghostcell α ty)) →
                  &uniq{β} ty)%T.
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros ([α β] ϝ ϝl qϝl ret args). inv_vec args=>s c. simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL HC (Hs & Hc & _)".
    rewrite !tctx_hasty_val.
    iMod (lctx_lft_alive_tok β with "HE HL") as (qβ) "([Hβ1 [Hβ2 Hβ3]] & HL & Hclose)";
      [solve_typing..|].
    iAssert (▷ |={⊤,⊤∖↑ghostcellN}▷=> ▷ (ty_own (box (&uniq{β} ty)) tid [c] ∗ (qβ).[β]))%I
      with "[Hβ1 Hβ2 Hβ3 Hs Hc]"as "Hc".
    { iClear "HE".
      rewrite (ownptr_own (_ (_ (ghostcell _ _))))
              (ownptr_own (_ (&uniq{β} ty)))%T.
      rewrite ownptr_own.
      iDestruct "Hs" as (l' vl') "(_ & _ & Hats & _)".
      iDestruct "Hc" as (l vl) "(% & Hl & Hatc & Hfree)".
      subst.
      inv_vec vl'=>ls'.
      destruct ls' as [[|ls|]|]; try by iDestruct "Hats" as "> []".
      inv_vec vl=>lc'.
      iAssert _ with "Hatc" as "#Hatc'".
      iDestruct (shr_is_ptr with "Hatc'") as (lc) "> H". iDestruct "H" as %H.
      inversion H; simpl_subst; iClear (H) "Hatc'".
      iDestruct "Hatc" as (κ) "[#Hκ Hatc]".
      iDestruct (at_bor_shorten with "Hκ Hatc") as "Hatc'".
      iIntros "!>".
      iMod (bor_acc_strong with "LFT Hats Hβ2") as (κ'1) "[Hκ'κ'1 [Hats Hcloses]]"; first done.
      iDestruct "Hats" as (vl) "(> Hls & > % & Hats)".
      subst vl.
      iDestruct "Hats" as (γ) "[#Hsing Hauth]".
      iMod (at_bor_acc_tok with "LFT Hatc' Hβ1") as "[Hcell Hclosec]"; [solve_ndisj..|].
      iDestruct "Hcell" as (st') "Hst'".
      iAssert ((|={⊤ ∖ ↑ghostcellN}▷=>
                (own γ ((● (ghosttoken_st_to_R (Some None))) ⋅
                        (◯ (ghosttoken_st_to_R (Some None)))) ∗
                 (&{κ} (lc ↦∗: ty_own ty tid)))) ∨
               (_ ∗ ▷ ghostcell_inv tid lc κ α ty ∗ |={⊤}▷=> ▷ ▷ False))%I
        with "[Hst' Hauth]" as "Hown".
      { destruct st' as [rw|].
        { iDestruct "Hst'" as (γ') "(Hsing' & Hst')".
          destruct (decide (γ = γ')) as [Hγ|Hγ]; last first.
          { iDestruct "Hsing'" as "#Hsing'".
            iRight.
            iSplitL "Hauth"; first by iExact "Hauth".
            iSplitL "Hst'".
            { iExists (Some rw), γ'.
              by iFrame. }
            iIntros "!> !>".
            iPoseProof (ghosttoken_idx_neq ⊤ α γ γ' with "Hsing Hsing'") as "#Hγ"; try done.
            rewrite step_fupd_plain.
            iMod "Hγ".
            iApply fupd_except_0.
            iIntros "!> !> !>".
            by iDestruct "Hγ" as "> []". }
          subst γ'.
          iClear "Hsing'".
          iLeft.
          iIntros "!> !>".
          iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first solve_ndisj.
          iMod "Hauth".
          destruct rw as [|].
          { iDestruct "Hst'" as (κ'0) "(Hbor & Hdead)".
            iMod (bor_acc_atomic with "LFT Hbor") as "[[> Hst' Hcloseb]|[H† Hcloseb]]";
              first done.
            { iDestruct (own_valid_2 with "Hauth Hst'") as %[Hvalid _]%auth_both_valid.
              destruct Hvalid as [[|] Hvalid]; inversion Hvalid. }
            iMod "Hcloseb" as "_".
            iMod ("Hdead" with "H†") as "Hst'".
            iMod (own_update with "Hauth") as "$".
            { by apply auth_update_alloc, alloc_option_local_update. }
            by iFrame. }
          iDestruct "Hst'" as (κ' qst) "(Hst' & Hνκ & #Hshrκ)".
          iDestruct "Hst'" as "Hκ'0bor".
          iClear "Hshrκ".
          iMod (bor_acc_atomic with "LFT Hκ'0bor") as "[[> H Hcloseb]|[H Hcloseb]]"; first done.
          { iDestruct (own_valid_2 with "Hauth H") as %[Hvalid _]%auth_both_valid.
              destruct Hvalid as [[|] Hvalid]; inversion Hvalid. }
          iMod "Hcloseb" as "_".
          iMod ("Hνκ" with "H") as "$".
          iMod "Hclose".
          iApply (own_update with "Hauth").
          by apply auth_update_alloc, alloc_option_local_update. }
        iLeft.
        iIntros "!> !>".
        iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first solve_ndisj.
        iMod "Hauth".
        iMod "Hclose" as "_".
        iFrame "Hst'".
        iApply (own_update with "Hauth").
        by apply auth_update_alloc, alloc_option_local_update. }
      iDestruct "Hown" as "[Hown|(Hset & Hst' & Hown)]"; last first.
      { iMod ("Hclosec" with "Hst'") as "$".
        iMod ("Hcloses" with "[Hls] Hset") as "[Hats $]".
        { iIntros "!> H _ !>".
          iExists _.
          iFrame "Hls".
          iSplit; first done.
          iExists γ.
          by iFrame "H". }
        iFrame "Hβ3".
        iApply (step_fupd_mask_mono ⊤ ⊤ _ ⊤); try done. 
        iExists l, (Vector.cons #lc Vector.nil).
        iMod "Hown".
        iAssert (⌜#l = #l⌝)%I as "$"; first done.
        iFrame "Hl Hfree".
        iModIntro.
        iIntros "!>".
        iMod "Hown".
        iIntros "!> !>".
        iMod "Hown" as "[]". }
      iMod "Hown".
      iIntros "!> !>".
      iMod "Hown" as "[[Hauth Hset] Hown]".
      iMod (fupd_intro_mask' _ (↑lftN)) as "Hclose"; first  solve_ndisj.
      iMod (bor_create (↑lftN) (β) with "LFT Hset") as "[Hset Hcloseb]"; first solve_ndisj.
      iMod (rebor with "LFT Hκ Hown") as "[Hbor Hcloseβ]"; first solve_ndisj.
      iMod "Hclose" as "_".
      iDestruct "Hκ'κ'1" as "#Hκ'κ'1".
      iMod ("Hclosec" with "[Hset Hcloseβ]") as "$".
      { iExists (Some true), γ.
        iFrame "Hsing". iExists β; by iFrame. }
      iMod ("Hcloses" $! (|={↑lftN}=> True)%I with "[Hls Hcloseb Hauth] []") as "[Hats $]".
      { iIntros "!> H Hdead !>".
        iExists _; iFrame "Hls".
        iSplit; first done.
        iExists γ; iFrame "Hsing".
        iModIntro.
        iMod (lft_incl_dead with "Hκ'κ'1 Hdead") as "Hβ"; first done.
        iMod ("Hcloseb" with "Hβ") as "> Hown".
        iApply (own_update_2 with "Hauth Hown").
        apply auth_update_dealloc, delete_option_local_update.
        apply _. }
      { done. }
      iFrame "Hβ3".
      iExists l, (Vector.cons #lc Vector.nil).
      iAssert (⌜#l = #l⌝)%I as "$"; first done.
      by iFrame "Hl Hfree Hbor". }
    wp_let.
    iApply lifting.wp_pure_step_fupd; first done.
    iMod "Hc".
    iIntros "!> !>".
    iMod "Hc".
    iDestruct "Hc" as "[Hshr > Hβ]".
    iMod ("Hclose" with "Hβ HL") as "HL".
    iIntros "!>".
    do 2 wp_let.
    iApply (type_type _ _ _ [c ◁  box (&uniq{β} ty)]
              with "[] LFT HE Hna HL HC [Hshr]"); last first.
    { by rewrite tctx_interp_singleton tctx_hasty_val. }
    iApply type_jump; solve_typing.
  Qed.

  Definition ghostcell_as_mut : val :=
    funrec: <> ["c"] :=
      return: ["c"].

  Lemma ghostcell_as_mut_type `{!TyWf ty} :
    typed_val ghostcell_as_mut (fn(∀ '(α, β), ∅; &uniq{β} (ghostcell α ty)) →
                                  &uniq{β} ty).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
    iIntros ([α β] ϝ ϝl qϝl ret args). inv_vec args=>c. simpl_subst.
    iIntros (tid) "#LFT #HE Hna HL Hk Hc".
    rewrite tctx_interp_singleton tctx_hasty_val.
    iAssert (ty_own (box (&uniq{β} ty)) tid [c])%I with "[Hc]" as "Hc".
    { rewrite !ownptr_own.
      iDestruct "Hc" as (l vl) "(% & Hl & Hown & Hfree)".
      iExists l, vl; rewrite /ty_own /=. by iFrame "Hl Hown Hfree". }
    rewrite -tctx_hasty_val -tctx_interp_singleton.
    iApply (type_type with "[] LFT HE Hna HL Hk Hc").
    iApply type_jump; solve_typing.
  Qed.

End ghostcell.
