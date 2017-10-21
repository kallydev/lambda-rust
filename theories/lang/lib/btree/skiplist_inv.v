From iris.program_logic Require Export weakestpre.
From iris.base_logic.lib Require Import invariants fractional cancelable_invariants auth own namespaces.
From iris.proofmode Require Import tactics notation.
From lrust.lang Require Import lang proofmode lifting notation tactics.
From lrust.lang.lib Require Import new_delete.
From iris.algebra Require Import gset gmap list auth excl frac agree.
From stdpp Require Import list hlist (*listset*) sorting.
From iris.algebra Require Import big_op gmap frac.
From iris.algebra Require Import excl auth agree cmra_big_op.
From lrust.lang.lib.btree Require Import atomic btree base history skiplist_code.
Import uPred.
Set Default Proof Using "Type".

Section skiplist.

  Context `{lrustG Σ, cinvG Σ}.

  Definition Domain' := positive.
  Definition Range' := loc.

  (* The CMRAs we need. *)

  Global Instance range'_countable : Countable Range'.
  Proof. apply _. Qed.

  Class skiplistG := SkiplistG {
    map_inG :> inG Σ (authR (optionUR (exclR (gmapC Domain' (leibnizC Range')))));
    head_inG :> inG Σ (authR (gmapUR loc (agreeR natC)));
    node_inG :> inG Σ (authR (gmapUR loc (prodR (gmapUR loc (agreeR natC)) (optionUR unitR))));
  }.

  Definition skiplistΣ: gFunctors :=
    #[
       GFunctor (authR (optionUR (exclR (gmapC Domain' (leibnizC Range')))));
       GFunctor (authR (gmapUR loc (agreeR natC)));
       GFunctor (authR (gmapUR loc (prodR (gmapUR loc (agreeR natC)) (optionUR unitR))))
   ].

  Instance subG_skiplistΣ: subG skiplistΣ Σ → skiplistG.
  Proof. solve_inG. Qed.

  Context `{!skiplistG}.

  Class func_name' := FuncName' {
    m: loc;
    null: loc;
    q_outer: frac;
    N: namespace;
    γmap: gname;
    γhead: gname;
    γnode: gname;
    γc: gname;
  }.

  Class map_name' := MapName' {
    func_name :> func_name';
    q: frac;
    q_sub: (q ≤ q_outer)%Qc;
  }.

  Definition is_node_inv (γ: map_name') (x: loc) (k: positive) (v: loc) (n: loc): iProp Σ :=
    (x ↦{q} LitV (Zpos k) ∗ shift_loc x 1 ↦∗ [LitV v; LitV n])%I.

  Definition is_node (γ: map_name') x k v n: iProp Σ :=
    (is_node_inv γ x k v n ∗ cinv N γc (∃ k v n, is_node_inv γ x k v n))%I.

  Definition is_index_inv (γ: map_name') (x p d n: loc): iProp Σ :=
    (x ↦∗{q} [LitV p; LitV d] ∗ shift_loc x 2 ↦ LitV n)%I.

  Definition is_index (γ: map_name') x p d n: iProp Σ :=
    (is_index_inv γ x p d n ∗ cinv N γc (∃ p d n, is_node_inv γ x p d n))%I.

  Definition is_head_inv (γ: map_name') (x: loc) (l: positive) (p d n: loc): iProp Σ :=
    (x ↦∗{q} [LitV p; LitV d] ∗ shift_loc x 2 ↦ LitV n ∗ shift_loc x 3 ↦{q} LitV (Zpos l))%I.

  Definition is_head (γ: map_name') x l p d n: iProp Σ :=
    (is_head_inv γ x l p d n ∗ cinv N γc (∃ l p d n, is_head_inv γ x l p d n))%I.

  Definition is_marker_inv γ (x n: loc): iProp Σ := is_node_inv γ x 1 x n.

  Definition is_marker γ x n: iProp Σ := is_node γ x 1 x n.

  Definition right_step γ (x n: loc): iProp Σ :=
    ((∃ p d, is_index_inv γ x p d n) ∨ (∃ l p d, is_head_inv γ x l p d n) ∨ (∃ k v, is_node_inv γ x k v n) ∨ is_marker_inv γ x n)%I.

  Definition right_reach γ x y: iProp Σ :=
    ⌜tc (right_step γ) x y⌝%I.

  Definition right_reach_set (γ: map_name') (n: loc) (B: gset loc): iProp Σ := (∃ b, ⌜b ∈ B⌝ ∧ right_reach γ n b)%I.

  Definition down_step γ (x d: loc): iProp Σ :=
    ((∃ p n, is_index_inv γ x p d n) ∨ (∃ l p n, is_head_inv γ x l p d n))%I.

  Definition down_reach γ x d: iProp Σ := ⌜tc (down_step γ) x d⌝%I.

  Fixpoint chain (γ: map_name') p d (D: list loc) :=
    match D with
    | [] => ⌜d = null⌝
    | d'::D' => d ↦∗{q} [LitV p; LitV d'] (* ∃ n, is_index d p d' n *) ∗ chain γ p d' D'
    end%I.

  Global Instance chain_timeless γ p d D: TimelessP (chain γ p d D).
  Proof.
    rewrite /TimelessP.
    iInduction D as [|d' D'] "IH" forall (d).
    - iIntros "H". by iMod "H".
    - iIntros "H". iDestruct "H" as (*(n)*) "[Hindex H]"; fold chain.
      (*iExists n; fold chain.*)
      iSplitL "Hindex"; first by iMod "Hindex".
      by iApply "IH".
  Qed.     

  Fixpoint well_form γ P :=
    match P with
    | [] => True
    | (p, D)::P' =>
      ∃ k d D', ⌜D = d::D'⌝ ∧ well_form γ P' ∧
           (∃ v n, is_node_inv γ p k v n) ∧
           chain γ p d D' ∧
           (∀ p', ⌜p' ∈ map fst P'⌝ →
               ∃ k' v n, is_node_inv γ p' k v n ∧ ⌜(k < k')%positive⌝)
    end%I.

  Global Instance well_form_timeless γ P: TimelessP (well_form γ P).
  Proof.
    rewrite /TimelessP.
    iInduction P as [|p D] "IH"; first by iIntros "H".
    iIntros "H".
    destruct p.
    iDestruct "H" as (k d D') "H"; fold well_form.
    iExists k, d, D'; fold well_form.
    repeat (iSplit; [iDestruct "H" as "[H _]"|iDestruct "H" as "[_ H]"]);
      try by iMod "H".
    by iApply "IH".
  Qed.

  Fixpoint i_tail (γ: map_name') i I: iProp Σ :=
    match I with
    | [] => ⌜i = null⌝
    | i'::I' =>
        ∃ (i'': loc), ⌜null ∉ I ∧ i'' ∈ null::I ∧ i ≠ null⌝ ∧
        ((*∃ p d, is_index i p d i''*)shift_loc i 2 ↦ (LitV i'')) ∗ i_tail γ i' I'
    end%I.

  Global Instance i_tail_timeless γ I: TimelessP (i_tail γ i I).
  Proof.
    iIntros (i).
    rewrite /TimelessP.
    iInduction I as [|i' I'] "IH" forall (i).
    - iIntros "H". by iMod "H".
    - iIntros "H".
      iDestruct "H" as (i'') "H"; fold i_tail.
      iExists i''; fold i_tail.
      repeat (iSplit; [iDestruct "H" as "[H _]"|iDestruct "H" as "[_ H]"]);
        try by iMod "H".
      repeat (iSplit; [iDestruct "H" as "[H _]"|iDestruct "H" as "[_ H]"]);
        try by iMod "H".
      iDestruct "H" as "[H1 H2]".
      iSplitL "H1".
      + by iMod "H1".
      + by iApply "IH".
  Qed.

  Fixpoint rows (γ: map_name') m H (P: list (loc * _)) (l: nat) :=
    match H, l with
    | [h], 0%nat => ⌜h = null⌝
    | h::hn::H', S l' =>
       (∃ i I,
        is_head_inv γ h (Pos.of_nat l) m hn i ∗
        ⌜omap (λ il, (reverse il) !! l) (map snd P) = i::I⌝ ∧
        i_tail γ i I ∗
        rows γ m (hn::H') P l'%nat)
    | _, _ => False
    end%I.

  Definition foo (P: list (loc * list loc)) (H: list loc) (p: (loc * list loc)) := (map_of_list (M := gmap loc (agree nat)) (imap (λ (i: nat) (x: loc), (x, to_agree i)) (reverse (p.2)))).

  Definition bar (P: list (loc * list loc)) (H: list loc) (N: gset loc) := (λ p, (p.1, (foo P H p,
                    if bool_decide ((p.1) ∈ N) then Some () else None))).

  Definition baz P H N := map_of_list (M := gmap loc _) (bar P H N <$> P).

  Definition i_lists (γ: map_name') (h m: loc) (N B: gset loc): iProp Σ :=
    (∃ (P: list (loc * list loc)) (H: list loc),
     ⌜N ⊥ B ∧ NoDup (h::H) ∧ NoDup (map fst P) ∧ (∀ p, p ∈ (map snd P) → NoDup p) ∧ of_list (map fst P) ⊆ N ∪ B ∧ h ≠ null⌝ ∧
     well_form γ P ∗
     own γnode (● (map_of_list (
       (λ p, (p.1, (map_of_list (imap (λ i x, (x, to_agree i)) (reverse (p.2))),
                    if bool_decide ((p.1) ∈ N) then Some () else None))) <$> P))) ∗
     own γhead (● (map_of_list (imap (λ i x, (x, to_agree i)) (reverse (h::H))))) ∗
     rows γ m (h::H) P (length H)%nat)%I.

  Definition to_list (M: gmap Domain' Range') :=
    merge_sort (λ x y, (fst x <= fst y)%positive) (gmap_to_list M)%I.

  Fixpoint n_tail_pre (γ: map_name') (n: loc) (L: list (positive * loc)) (N B: gset loc) (len: nat): iProp Σ :=
    (⌜len = length (elements (N ∪ B))⌝ ∧
     match len with
     | 0%nat => ⌜N = ∅ ∧ L = [] ∧ n = null⌝
     | S len' =>
       (∃ n' k v L', ⌜N ⊥ B ∧ n' ∈ N ∪ B ∧ n ∈ N ∧ L = (k,v)::L'⌝ ∧
                     is_node_inv γ n k v n' ∗ n_tail_pre γ n' L' (N ∖ {[ n ]}) B len') ∨
       (∃ n', ⌜N ⊥ B ∧ n' ∈ N ∪ B ∧ n ∈ B⌝ ∧ n_tail_pre γ n' L N (B ∖ {[ n ]}) len' ∗
        ∃ n'' k, is_node_inv γ n'' k null n' ∨
                     (is_node_inv γ n k null n'' ∗ is_marker_inv γ n'' n))
    end)%I.

  Definition n_tail (γ: map_name') (n: loc) (L: list (positive * loc)) (N B: gset loc): iProp Σ :=
    n_tail_pre γ n L N B (length (elements (N ∪ B))).

  Global Instance n_tail_timeless γ n L N B: TimelessP (n_tail γ n L N B).
  Proof.
    rewrite /TimelessP.
    iIntros "H".
    rewrite /n_tail /n_tail_pre.
    remember (length (elements (N0 ∪ B))) as len.
    clear Heqlen.
    iInduction len as [|len'] "IH" forall (n L N0 B).
    - repeat (iSplit; [iDestruct "H" as "[H _]"|iDestruct "H" as "[_ H]"]);
        try by iMod "H".
    - fold n_tail n_tail_pre.
      repeat (iSplit; [iDestruct "H" as "[H _]"|iDestruct "H" as "[_ H]"]);
        try by iMod "H".
      iDestruct "H" as "[H|H]"; [iLeft|iRight].
      + iDestruct "H" as (n' k v L') "H".
        iExists n', k, v, L'.
        repeat (iSplit; [iDestruct "H" as "[H _]"|iDestruct "H" as "[_ H]"]);
          try by iMod "H".
        iDestruct "H" as "[H1 H]".
        iSplitL "H1"; first by iMod "H1".
        by iApply "IH".
      + iDestruct "H" as (n') "H".
        iExists n'.
        repeat (iSplit; [iDestruct "H" as "[H _]"|iDestruct "H" as "[_ H]"]);
          try by iMod "H".
        iDestruct "H" as "[H1 H]".
        iSplitL "H1"; first by iApply "IH".
        by iMod "H".
  Qed.
  
  Definition n_list γ m M N B: iProp Σ :=
    (∃ n L k v, own γmap (● (Excl' ((λ v, v : leibnizC _) <$> M : gmapC _ _))) ∗
                is_node_inv γ m k v n ∗
                ⌜to_list M = (*n::L FIXME: WTF? *)L ∧ null ∉ N⌝ ∧
                n_tail γ n L N B ∧ (∀ n, ⌜n ∈ B⌝ → right_reach_set γ n (N ∪ ∅))
    )%I.

  Global Instance n_list_timeless γ m M N B: TimelessP (n_list γ m M N B).
  Proof. apply _. Qed.

  (* Typeclasses eauto := debug. *)
  Definition map_inv γ x (M: gmap Domain' Range') N B m: iProp Σ :=
    (∃ h : loc,
       x ↦ LitV h ∗ i_lists γ h m N B ∗ n_list γ m M N B)%I.

  Definition is_map' γ x (M: gmap Domain' Range'): iProp Σ :=
    (∃ N' B', cinv N γc (∃ q HQ, map_inv {| func_name := γ; q := q; q_sub := HQ; |} x M N' B' m))%I.

  Definition is_map_func' γ (E: coPset) x (M: gmap Domain' Range'): iProp Σ :=
    (⌜↑N ⊆ E⌝ ∗
     ∃ (l: loc), ⌜x = #l⌝ ∗ cinv_own γc q_outer ∗ is_map' γ l M)%I.

  Definition make_map' := {|
    call_expr := λ (γ: func_name') (E: coPset) (arg: unit) (e: expr),
      (False ∗ ⌜e = ((make_map_impl [])%E)⌝)%I;
    val_ret := λ γ E (v: val) (ret: gmap Domain' Range'),
      (⌜∃ (l: loc), v = #l ∧ ret = ∅⌝)%I;
  |}.

  Definition get' := {|
    call_expr := λ (γ: func_name') (E: coPset) arg (e: expr),
      (∃ (x: loc) (k: Domain'),
         ⌜arg = (LitV x, k) ∧ e = (get_impl null [ #x; #(Zpos k) ])%E⌝)%I;
    val_ret := λ γ E (v: val) (ret: option loc),
      (∃ (l: loc),
          ⌜v = #l ∧
           if bool_decide (l = null) then ret = None else ret = Some l⌝)%I;
  |}.

  Definition put' := {|
    call_expr := λ (γ: func_name') (E: coPset) arg (e: expr),
      (False ∗ ∃ (x: loc) (k: Domain') (v: loc),
        ⌜arg = (LitV x, k, v) ∧
         v ≠ null ∧
         e = (put_impl [ #x; #(Zpos k); #(v)%V ])%E⌝)%I;
    val_ret := λ γ E (v: val) (ret: option loc),
      (∃ (l: loc),
          ⌜v = #l ∧
           if bool_decide (l = null) then ret = None else ret = Some l⌝)%I;
  |}.

  Definition remove' := {|
    call_expr := λ (γ: func_name') (E: coPset) arg (e: expr),
      (False ∗ ∃ (x: loc) (k: Domain'),
         ⌜arg = (LitV x, k) ∧ e = (remove_impl [ #x; #(Zpos k) ])%E⌝)%I;
    val_ret := λ γ E (v: val) (ret: option loc),
      (∃ (l: loc),
          ⌜v = #l ∧
           if bool_decide (l = null) then ret = None else ret = Some l⌝)%I;
  |}.

  Lemma make_map_spec' γ' E e:
    {{{ call_expr make_map' γ' E () e }}}
      e @ E
    {{{ γ x, RET x; is_map_func' γ E x ∅ ∗ val_ret make_map' γ' E x ∅ }}}.
  Proof.
    by iIntros (Φ []).
  Qed.
  (*Notation "P ⊣⊢ Q" := (equiv (A:=uPred _) P%I Q%I). (* Force implicit argument M *)*)

  Lemma index_i_tail γ i Itail r:
    r ∈ i::Itail →
    (∃ Itail' Q, (i_tail γ r Itail' ∗ Q) ↔ (i_tail γ i Itail)%I)%I.
  Proof.
    iIntros (Hr).
    inversion Hr as [i'' I''|i'' i''' I'' Hr'].
    { subst.
      iExists Itail, True%I.
      rewrite sep_True.
      iSplit; eauto. }
    subst.
    clear Hr.
    rename Hr' into Hr.
    destruct Itail as [|i' Itail']; first by inversion Hr.
    iInduction Hr as [i'' I''|i'' i''' I'' Hr] "IH" forall (i).
    - iExists I'', _. 
      rewrite /i_tail /= -/i_tail.
      iSplitL.
      + iIntros "[??]". by iFrame .
      + iIntros "?". by iDestruct "~" as (?) "[?[?$]]"; auto.
    - iDestruct ("IH" $! i''') as (Itail'' Q) "IH'".
      iExists Itail'', (Q ∗ _)%I.
      iSplit.
      + iIntros "[Hitail [Q Q']]".
        simpl.
        setoid_rewrite (and_comm (⌜_⌝)%I _).
        setoid_rewrite (sep_comm _ (i_tail _ _ _)).
        setoid_rewrite <- (sep_and (_ ∗ _) _). 
        setoid_rewrite <- sep_assoc.
        setoid_rewrite <- (sep_exist_l (i_tail _ _ _)).
        iSplitL "Hitail Q"; first by iApply "IH'"; by iFrame.
        iExact "Q'".
      + iIntros "Hitail".
        iDestruct "Hitail" as (i_) "[% [? Hitail]]".
        rewrite sep_assoc.
        iSplitL "Hitail"; first by iApply "IH'".
        iExists _. by iFrame.
  Qed.

  (* Lemma index_well_form γ P:
    (∃ p', p' ∈ P' ∧ (p').1 = rlocreach ∧
           (reverse ((p').2)) !! S level = Some rloc) →
    (∃ P' Q, (i_tail γ P' ∗ Q) ↔ (i_tail γ i Itail)%I)%I.
  Proof.
    iIntros (Hr).
    inversion Hr as [i'' I''|i'' i''' I'' Hr'].
    { subst.
      iExists Itail, True%I.
      rewrite sep_True.
      iSplit; eauto. }
    subst.
    clear Hr.
    rename Hr' into Hr.
    destruct Itail as [|i' Itail']; first by inversion Hr.
    iInduction Hr as [i'' I''|i'' i''' I'' Hr] "IH" forall (i).
    - iExists I'', _. 
      rewrite /i_tail /= -/i_tail.
      iSplitL.
      + iIntros "[??]". by iFrame .
      + iIntros "?". by iDestruct "~" as (?) "[?[?$]]"; auto.
    - iDestruct ("IH" $! i''') as (Itail'' Q) "IH'".
      iExists Itail'', (Q ∗ _)%I.
      iSplit.
      + iIntros "[Hitail [Q Q']]".
        simpl.
        setoid_rewrite (and_comm (⌜_⌝)%I _).
        setoid_rewrite (sep_comm _ (i_tail _ _ _)).
        setoid_rewrite <- (sep_and (_ ∗ _) _). 
        setoid_rewrite <- sep_assoc.
        setoid_rewrite <- (sep_exist_l (i_tail _ _ _)).
        iSplitL "Hitail Q"; first by iApply "IH'"; by iFrame.
        iExact "Q'".
      + iIntros "Hitail".
        iDestruct "Hitail" as (i_) "[% [? Hitail]]".
        rewrite sep_assoc.
        iSplitL "Hitail"; first by iApply "IH'".
        iExists _. by iFrame.
  Qed. *)

  Lemma head_rows γ m Hlist P level h :
    NoDup Hlist →
    reverse Hlist !! level = Some h →
    (∃ Hlist' Q, ⌜(length Hlist') = level⌝ ∧ (rows γ m (h::Hlist') P (length Hlist') ∗ Q) ↔ (rows γ m Hlist P (length Hlist - 1)%nat)%I)%I.
  Proof.
    iIntros (Hnodup Hh).
    iInduction Hlist as [|h' H'] "IH" forall (Hnodup level Hh).
    - inversion Hh.
    - destruct H' as [|h'' H'']; rewrite /= in Hh.
      + iExists [], True%I.
        rewrite sep_True%I /=.
        assert (level = 0%nat) by
            (apply lookup_lt_Some in Hh; rewrite /= in Hh; omega); subst.
        rewrite /= in Hh.
        iPureIntro. intuition congruence.
      + rewrite reverse_cons in Hh.
        apply lookup_app_Some in Hh.
        apply NoDup_cons in Hnodup.
        destruct Hnodup as [Hnodup' Hnodup''].
        iAssert (⌜NoDup (h''::H'')⌝%I) as "#Hnodup''"; first done.
        iSpecialize ("IH" with "Hnodup''").
        iSpecialize ("IH" $! level).
        setoid_rewrite <- reverse_Permutation in Hnodup''.
        destruct Hh as [Hh|[Hlen Hh]].
        * iAssert (⌜reverse (h'' :: H'') !! level = Some h⌝%I) as "#Hh"; first done.
          iSpecialize ("IH" with "Hh").
          iDestruct "IH" as (Hlist' Q) "IH".
          iExists Hlist', (Q ∗ _)%I.
          iSplit.
          { iIntros "[#Hlevel [Hrows [Q Q']]]".
            iDestruct "Hlevel" as "%".
            rewrite /=.
            (* iDestruct "Q'" as (i I) "Q'".
            iExists i, I. *)
            setoid_rewrite (and_comm (⌜_⌝)%I _).
            setoid_rewrite (sep_comm (i_tail _ _ _) _).
            setoid_rewrite (sep_comm (is_head_inv _ _ _ _ _ _) _).
            setoid_rewrite <- (sep_and (rows γ m (h'' :: H'') _ _ ∗ _)).
            setoid_rewrite <- sep_assoc.
            setoid_rewrite <- sep_assoc.
            setoid_rewrite <- (sep_exist_l (rows _ _ _ _ _)).
            setoid_rewrite <- (sep_exist_l (rows _ _ _ _ _)).
            replace (length H'' - 0)%nat with (length H''); last by omega.
            iSplitL "Hrows Q"; first by iApply "IH"; by iFrame.
            iExact "Q'". }
          { iIntros "Hrows".
            iDestruct "Hrows" as (i I) "[Hhead [Heq [Htail Hrows]]]".
            rewrite -/rows.
            setoid_rewrite <- (sep_and (⌜length Hlist' = level⌝) (_ ∗ _ ∗ _)).
            setoid_rewrite (sep_assoc (⌜length Hlist' = level⌝)%I ).
            setoid_rewrite (sep_assoc (⌜length Hlist' = level⌝ ∗ _)%I ).
            iSplitL "Hrows".
            + setoid_rewrite <- sep_assoc.
              setoid_rewrite <- (always_and_sep_l _ (_ ∗ Q)).
              iApply "IH".
              by destruct H''.
            + iExists _, _. by iFrame. }
        * assert (level = length (reverse (h''::H''))%nat) by
            (apply lookup_lt_Some in Hh; rewrite /= in Hh; omega); subst.
          rewrite minus_diag /= in Hh.
          inversion Hh; subst; clear Hh.
          rewrite reverse_length.
          iExists (h''::H''), True%I.
          rewrite /=.
          rewrite sep_True.
          iSplit; first by iIntros "[_ Hrows]".
          iIntros "Hrows".
          by iSplit.
  Qed.

  Lemma head_list_ext' γ h H' qloc level :
    NoDup (h::H') →
    (own (@γhead γ)
      (● map_of_list
           (imap (λ (i : nat) (x : loc), (x, to_agree i))
              (reverse (h :: H')))) -∗
     own (@γhead γ) (◯ {[qloc := to_agree (S level)]}) →
     ⌜reverse (h :: H') !! S level = Some qloc⌝)%I.
  Proof.
    clear.
    iIntros "*" (H3) "Hexcl Hqloc".
    iCombine "Hexcl Hqloc" as "Hexcl".
    rewrite !own_op.
    iDestruct (mono_auth_max (A := gmapUR loc (agreeR natC)) with "Hexcl") as %[Hmono Hvalid].
    iPureIntro.
    apply gmap_singleton_ext in Hmono.
    destruct Hmono as [levelA [Hmono Hext]].
    apply (lookup_valid_Some _ qloc levelA) in Hvalid; last by (by rewrite Hmono).
    apply (NoDup_imap_map_of_list' (λ i x, (x, to_agree i))) in Hmono=>//;
      last by (by setoid_rewrite reverse_Permutation).
    destruct Hmono as [level' [qloc' [Hmono Heq]]].
    inversion Heq; subst.
    apply to_agree_included in Hext.
    intuition congruence.
  Qed.

  Lemma mjoin_node_list_omap level (I': list loc) (P' : list (loc * list loc)) rloc rloc' :
    omap (λ il : list loc, reverse il !! S level) (map snd P') = rloc :: I' →
    rloc' ∈ rloc::I' →
    (S level, rloc') ∈ (mjoin (map (imap (uncurry id) ∘ reverse ∘ snd) P')).
  Proof.
    clear.
    intros H7 Hrloc'.
    rewrite -/omap in H7.
    rewrite elem_of_list_join.
    rewrite -/fmap.
    rewrite list_fmap_compose.
    setoid_rewrite (elem_of_list_lookup _ (S level, rloc')).
    assert (Hex: (∃ l, reverse l !! S level = Some rloc' ∧ l ∈ map snd P') →
                 (∃ l: list (nat * _),
                  (∃ i, l !! i = Some (S level, rloc')) ∧
                  l ∈ imap (uncurry id) ∘ reverse <$> P'.*2)).
    { intros He. destruct He as [l0 [? ?]]. exists (imap (uncurry id) (reverse l0)).
      split=>//.
      - exists (S level).
        rewrite list_lookup_imap.
        rewrite /uncurry /id /=.
        rewrite H.
        reflexivity.
      - rewrite list_fmap_compose.
        apply elem_of_list_fmap.
        exists (reverse l0); split; first done.
        by apply elem_of_list_fmap; eauto.
    }
    apply Hex; clear Hex.
    setoid_rewrite Logic.and_comm.
    apply elem_of_list_omap.
    destruct (omap (λ x0, reverse x0 !! S level) (map snd P')) as [|? ?]=>//.
    intuition congruence.
  Qed.

  Lemma mjoin_node_list_ext level (N': gset loc) P' rloc :
    NoDup (map fst P')  →
    (∀ p : list loc, p ∈ map snd P' → NoDup p) →
    (S level, rloc) ∈ (mjoin (map (imap (uncurry id) ∘ reverse ∘ snd) P')) →
    ∃ (x: loc),
    {[ x := ({[ rloc := to_agree (S level) ]}, ε) ]} ⊑ map_of_list
            (M := (gmapUR loc (prodR (gmapUR loc (agreeR natC)) (optionUR unitR))))
            ((λ p : loc * list loc,
              (p.1,
              (map_of_list (imap (λ i x, (x, to_agree i)) (reverse (p.2))),
              if bool_decide (p.1 ∈ N') then Some () else None))) <$> P').
  Proof.
    clear.
    intros H4 H5.
    replace map with list_fmap in *; last done.
    intros H7.
    apply elem_of_list_join in H7.
    destruct H7 as [l_ [HP_ HQ_]].
    setoid_rewrite elem_of_list_fmap in H5.
    apply elem_of_list_fmap in HQ_.
    destruct HQ_ as [x' [H_ H']].
    destruct x' as (x0, l_'); subst.
    exists x0.
    apply gmap_singleton_ext.
    apply (elem_of_map_of_list (M := gmap loc)) in H'; last done.
    rewrite lookup_map_of_list_fmap; last done.
    eexists.
    rewrite H' /=.
    split; first done.
    f_equiv; last done.
    apply gmap_singleton_ext.
    eexists.
    split; last done.
    apply (NoDup_imap_map_of_list (M := gmap loc) (λ i x, (x, _))); first done.
    { rewrite reverse_Permutation. apply H5.
      exists (x0, l_'). by apply elem_of_map_of_list in H'. }
    simpl in HP_.
    setoid_rewrite elem_of_list_lookup in HP_.
    destruct HP_ as [i HP_].
    rewrite list_lookup_imap in HP_.
    assert (Hx: (λ (i: nat) (x: loc), (x, to_agree i)) i <$> reverse l_' !! i = Some (rloc, to_agree (S level))).
    { apply (f_equal (λ x, (λ x, (x.2, to_agree (x.1))) <$> x)) in HP_.
      simpl in HP_.
      rewrite -option_fmap_compose in HP_.
      by rewrite /compose /= in HP_. }
    exists i.
    by rewrite Hx.
  Qed.

  Lemma node_list_ext' (γ: func_name') rlocreach P' (N': gset loc) rloc level :
    NoDup (map fst P') →
    (∀ p : list loc, p ∈ map snd P' → NoDup p) →
    (own (@γnode γ)
      (● map_of_list
            ((λ p : loc * list loc,
              (p.1,
              (map_of_list
                 (imap (λ (i : nat) (x0 : loc), (x0, to_agree i))
                    (reverse (p.2))),
              if bool_decide (p.1 ∈ N') then Some () else None))) <$> P')) -∗
     own (@γnode γ) (◯ {[rlocreach := ({[ rloc := to_agree (S level) ]}, ε)]}) →
     ⌜∃ p', p' ∈ P' ∧ (p').1 = rlocreach ∧ (reverse ((p').2)) !! S level = Some rloc⌝)%I.
  Proof.
    iIntros "*" (H4 H5) "Hexcl Hrloc".
    iCombine "Hexcl Hrloc" as "Hexcl".
    rewrite !own_op.
    iDestruct (mono_auth_max (A := gmapUR loc (prodR (gmapUR loc (agreeR natC)) (optionUR unitR))) with "Hexcl") as %[Hmono Hvalid].
    iPureIntro.
    apply gmap_singleton_ext in Hmono.
    destruct Hmono as [levelA [Hmono Hext]].
    apply (lookup_valid_Some _ rlocreach levelA) in Hvalid; last by (by rewrite Hmono).
    rewrite lookup_map_of_list_fmap in Hmono; last done.
    apply fmap_Some in Hmono.
    destruct Hmono as [p' [Hex Hmono]].
    exists (rlocreach, p').
    rewrite /= in Hmono.
    rewrite /=.
    apply elem_of_map_of_list in Hex; last done.
    do 2 split=>//.
    rewrite Hmono in Hvalid Hext. clear Hmono levelA.
    destruct Hext as [Hextl Hextr]; rewrite /= in Hextl Hextr.
    destruct Hvalid as [Hvalidl Hvalidr]; rewrite /= in Hvalidl Hvalidr.
    apply gmap_singleton_ext in Hextl.
    destruct Hextl as [levelB [Hmono Hextl]].
    apply (lookup_valid_Some _ rloc levelB) in Hvalidl; last by (by rewrite Hmono).
    apply (NoDup_imap_map_of_list' (λ i x, (x, to_agree i))) in Hmono=>//; last first.
    { setoid_rewrite reverse_Permutation.  apply H5.
      apply elem_of_list_In.
      apply in_map_iff.
      exists (rlocreach, p').
      by rewrite -elem_of_list_In. }
    destruct Hmono as [level' [rloc' [Hmono Heq]]].
    inversion Heq; subst.
    apply to_agree_included in Hextl.
    intuition congruence.
  Qed.

  Lemma node_list_ext_elem level rloc rloc' rlocreach P' (H'': list loc) I':
    S (length H'') = S level → 
    omap (λ il : list loc, reverse il !! S (length H'')) (map snd P') = rloc' :: I' →
    (∃ p' : loc * list loc,
        p' ∈ P' ∧ p'.1 = rlocreach ∧ reverse (p'.2) !! S level = Some rloc) →
    rloc ∈ rloc'::I'.
  Proof.
    clear.
    intros * H9 H11 Hrloc.
    rewrite -H11.
    apply elem_of_list_omap.
    destruct Hrloc as [p' Hrloc].
    exists (p'.2).
    rewrite elem_of_list_In.
    rewrite in_map_iff.
    setoid_rewrite <- elem_of_list_In.
    split; last by (rewrite H9; intuition congruence).
    exists p'. intuition congruence.
  Qed.

End skiplist.