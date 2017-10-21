From iris.program_logic Require Export weakestpre.
From iris.base_logic.lib Require Import invariants fractional cancelable_invariants auth own namespaces.
From iris.proofmode Require Import tactics notation.
From lrust.lang Require Import lang proofmode lifting notation tactics.
From lrust.lang.lib Require Import new_delete.
From iris.algebra Require Import gset gmap list auth excl frac agree.
From stdpp Require Import list hlist (*listset*) sorting.
From iris.algebra Require Import big_op gmap frac.
From iris.algebra Require Import excl auth agree cmra_big_op.
From lrust.lang.lib.btree Require Import atomic btree base history skiplist_code skiplist_inv.
Set Default Proof Using "Type".
Import uPred.

Section skiplist.
  Import skiplist_inv.

  Context `{lrustG Σ, cinvG Σ, skiplistG Σ}.

  Lemma find_predecessor_spec
        (γ: func_name') (Eo Ei: coPset)
        (m: gmap Domain' Range') (γ': func_name') (N' B': gset loc)
        (k0: Domain') (l: loc):
    ↑(@N γ) ⊆ Ei →
    cinv (@N γ) (@γc γ)
              (∃ (q0 : Qp) (HQ : (q0 ≤ q_outer)%Qc),
               map_inv {| func_name := γ; q := q0; q_sub := HQ |} l m N' B'
                 skiplist_inv.m) -∗
    (atomic_wp (λ (mγ': gmap Domain' Range' * func_name'),
                is_map_func' γ Ei #l (mγ'.1) ∗
                (* ⌜(find_predecessor γ' [ #l; #(Z.pos k0)])%E =
                 (find_predecessor (mγ'.2)) [ #l; (Z.pos k0)]⌝ *)
                ⌜γ' = (mγ'.2)⌝)
               (λ (mγ': gmap Domain' Range' * func_name') (ret: val),
                is_map_func' γ Ei #l (mγ'.1) ∗
                (∃ l0 : loc,
                 ⌜ret = #l0
                  (*∧ (if bool_decide (l0 = null)
                     then (mγ'.1) !! k0 = None
                     else (mγ'.1) !! k0 = Some l0)*)⌝))
               Ei Eo (find_predecessor (@null γ) [LitV l; #(Z.pos k0)]%E))%I.
  Proof.
    iIntros (HE) "#Hinv".
    iIntros (Φ) "Hvss".
    iLöb as "IH".
    wp_rec.
    wp_op.
    wp_bind (!ˢᶜ _)%E.
    rewrite shift_loc_0.
    rewrite {2}atomic_shift_unfold.
    iMod "Hvss" as (x) "[[[_ Hmap] %] Hclose_atomic]"; destruct x as [x f]; simpl in H2; subst f.
    iDestruct "Hmap" as (l_) "[% [Hown Hinv']]"; inversion H2; subst l_; clear H2.
    iMod (cinv_open with "Hinv Hown") as "[Hmap [Hown Hclose]]"; first done. 
    rewrite /is_map'.
    iDestruct "Hmap" as (q) "Hmap".
    rewrite {1}later_exist_false. 
    iDestruct "Hmap" as "[Hcontra|Hmap]"; first by iMod "Hcontra".
    iDestruct "Hmap" as (HQ qloc) "[>Hl [Hi_lists >Hmap]]".
    iDestruct "Hi_lists" as (P' H') "[>[% [% [% [% [% %]]]]] [>Hwf [>Hindex [>Hexcl Hrows]]]]".
    destruct (length H') as [|level] eqn:Hl', H' as [|h'' H'']; try (by iDestruct "Hrows" as ">%").
    rewrite /rows -/rows.
    iDestruct "Hrows" as (rloc I') "[[Head [Hnext Hlevel]] [>% [Htail Hrows]]]".
    (* pose (exp :=
(map_of_list
        (imap (λ (i : nat) (x : loc), (x, to_agree i))
           (reverse (qloc :: h'' :: H''))) : gmap loc (agree nat))
      ). *)
    (* pose (Ty := gmap loc (agree nat)). *)
    (* assert (Hempty: Empty (gmap loc (agree nat))) by (apply _).
    assert (Join Ty) by (apply gmap_Join).
    { apply gmap_Join. } *)
    (* assert (LeftId (A := Ty) (equiv) (@empty Ty X) (gmap_Join)). *)
    (* assert (LeftId (A := gmap loc (agree nat)) (equiv) (empty) (gmap_Join)).
    { 
      by apply _. } *)
    (* rewrite -/exp. *)
    iPoseProof (own_mono_auth_fork (A := gmapUR loc (agreeR natC)) _ _) as "Hcore".
    iMod ("Hcore" with "Hexcl") as "[Hexcl Hqloc]". iClear "Hcore".
    rewrite /omap in H8.
    assert (({[ qloc := to_agree (S level) ]} ⊑ map_of_list
                    (M := (gmapUR _ (agreeR _)))
                    (imap (λ i x, (x, to_agree i: agreeR _)) (reverse (qloc::h''::H''))))).
    { clear -H3 Hl'.
      apply gmap_singleton_ext.
      exists (to_agree (S level)).
      split; last done.
      assert (Hqloc': qloc ∈ qloc::h''::H'') by constructor.
      apply elem_of_reverse in Hqloc'.
      apply elem_of_list_lookup in Hqloc'.
      destruct Hqloc' as [i Hqloc'].
      assert (i = (length (h''::H''))); subst.
      {
        clear -H3 Hqloc'.
        rewrite reverse_cons in Hqloc'.
        apply NoDup_cons in H3.
        destruct H3 as [H3' H3''].
        setoid_rewrite <- reverse_Permutation in H3''.
        apply lookup_app_Some in Hqloc'.
        destruct Hqloc' as [Hqloc'|[Hlen Hqloc']].
        - contradiction H3'.
          apply elem_of_reverse.
          apply elem_of_list_lookup.
          by eauto.
        - apply lookup_lt_Some in Hqloc'.
          simpl in Hqloc'.
          rewrite -reverse_length.
          remember (reverse (h''::H'')) as j.
          omega.
      }
      rewrite -Hl'.
      apply (NoDup_imap_map_of_list (M := gmap loc) (λ i x, (x, _))); first done.
      { by setoid_rewrite reverse_Permutation. }
      rewrite -Hqloc'.
      by eexists.
    }
    rewrite (own_mono_downclosed _ _ {[qloc := to_agree (S level)]}); last done.
    assert (rloc ∈ rloc::I') by (apply elem_of_cons; auto).
    destruct (mjoin_node_list_ext level N' P' rloc H4 H5 (mjoin_node_list_omap level I' P' rloc rloc H8 H10)) as [rlocreach H11].
    iMod (own_mono_auth_fork (A := (gmapUR loc (prodR (gmapUR loc (agreeR natC)) (optionUR unitR)))) (@γnode γ) with "Hindex") as "[Hindex Hrloc]".
    rewrite (own_mono_downclosed (*(gmapUR loc (gmapUR loc (prodR (agreeR natC) (optionUR unitR))))*) _ _ ({[rlocreach := ({[rloc := to_agree (S level)]}, ε)]})); last done.
    (* iDestruct "Hi_lists" as (P' H') "[>[% [% %]] [>Hwf Hrows]]". *)
    (* remember {| func_name := γ; q := q'; q_sub := HQ |} as γf.
    assert (@func_name γf = γ) by (by subst).
    clear Heqγf q' HQ; subst. *)
    wp_read.
    (* destruct H' as [|rloc H']; first by iDestruct "Hrows" as "%". *)
    (*iDestruct "Hrows" as "[Hfrag Hrows]".*)
    (* iAssert (True%I) with "[Hexcl Hfrag]" as "Hfoo". *)
    iMod ("Hclose" with "[-Hown Hinv' Hclose_atomic Hqloc Hrloc]") as "_".
    { iExists _, _. (*rewrite heap_mapsto_vec_cons heap_mapsto_vec_singleton. *)
      iFrame.
      iExists _. iFrame.
      iExists _, (h''::H'').
      rewrite Hl'.
      iFrame.
      iSplit; first done.
      iExists _, _. by iFrame.
    }
    iModIntro.
    iDestruct "Hclose_atomic" as "[Hclose_atomic _]".
    iMod ("Hclose_atomic" with "[$Hown Hinv']") as "Hvss"=>//.
    { iSplitL; last done. auto. }
    iModIntro.
    destruct ({| func_name := γ; q := q; q_sub := HQ |}) as [x' q' HQ'] eqn:e; inversion e; subst x' q'; simpl in H7. clear x H2 H3 H4 H5 H6 HQ e P' h'' H'' Hl' H8 H9 H10 H11 q HQ' I'.
    wp_lam.
    wp_op.
    wp_bind(!ˢᶜ _)%E.
    rewrite {2}atomic_shift_unfold.
    iMod "Hvss" as (x) "[[[_ Hmap] %] Hclose_atomic]"; destruct x as [x f]; simpl in H2; subst f.
    iDestruct "Hmap" as (l_) "[% [Hown Hinv']]"; inversion H2; subst l_; clear H2.
    iMod (cinv_open with "Hinv Hown") as "[Hmap [Hown Hclose]]"; first done. 
    rewrite /is_map'.
    iDestruct "Hmap" as (q) "Hmap".
    rewrite {1}later_exist_false. 
    iDestruct "Hmap" as "[Hcontra|Hmap]"; first by iMod "Hcontra".
    iDestruct "Hmap" as (HQ h) "[>Hl [Hi_lists >Hmap]]".
    iDestruct "Hi_lists" as (P' H') "[>[% [% [% [% [% %]]]]] [>Hwf [>Hindex [>Hexcl Hrows]]]]".
    iDestruct (head_list_ext' with "Hexcl Hqloc") as %Hqloc; first done.
    iPoseProof (head_rows {| func_name := γ; q := q; q_sub := HQ |} skiplist_inv.m (h::H') P' (S level) qloc H3 Hqloc) as (H'' HQloc) "HQeq".
    iAssert (▷ (⌜length H'' = S level⌝ ∧ (rows {| func_name := γ; q := q; q_sub := HQ |} skiplist_inv.m
             (qloc :: H'') P' (length H'') ∗ HQloc)))%I with "[Hrows]" as "[>% [Hrows HQ]]".
    { replace (length (h::H') - 1)%nat with (length H') by (simpl; omega).
      by iApply "HQeq". }
    rewrite -!H9.
    rewrite -H9 in Hqloc.
    iClear (rloc rlocreach level H9) "Hrloc".
    destruct (length H'') as [|level], H'' as [|h'' H'']; try (by iDestruct "Hrows" as ">%").
    iDestruct "Hrows" as (rloc I') "[[Head [Hnext Hlevel]] [>% [Htail Hrows]]]".
    rewrite -/rows.
    assert (rloc ∈ rloc::I') by (apply elem_of_cons; auto).
    destruct (mjoin_node_list_ext level N' P' rloc H4 H5 (mjoin_node_list_omap level I' P' rloc rloc H9 H10)) as [rlocreach H11].
    iMod (own_mono_auth_fork (A := (gmapUR loc (prodR (gmapUR loc (agreeR natC)) (optionUR unitR)))) (@γnode γ) with "Hindex") as "[Hindex Hrloc]".
    rewrite (own_mono_downclosed (*(gmapUR loc (gmapUR loc (prodR (agreeR natC) (optionUR unitR))))*) _ _ ({[rlocreach := ({[rloc := to_agree (S level)]}, ε)]})); last done.
    wp_read.
    iMod ("Hclose" with "[-Hown Hinv' Hclose_atomic Hqloc Hrloc]") as "_".
    { iExists _, _. (*rewrite heap_mapsto_vec_cons heap_mapsto_vec_singleton. *)
      iFrame.
      iExists _. iFrame.
      iExists _, _.
      iFrame.
      iAssert (rows {| func_name := γ; q := q; q_sub := HQ |} skiplist_inv.m 
                 (h :: H') P' (length H')) with "[-]" as "Foo".
      { replace (length H' - 0)%nat with (length H') by omega.
        iApply "HQeq".
        iSplit; first done.
        iFrame.
        iExists _, _.
        by iFrame. }
      by iFrame. }
    iModIntro.
    iDestruct "Hclose_atomic" as "[Hclose_atomic _]".
    iMod ("Hclose_atomic" with "[$Hown Hinv']") as "Hvss"=>//.
    { iSplitL; last done. auto. }
    iModIntro.
    destruct ({| func_name := γ; q := q; q_sub := HQ |}) as [x' q' HQ'] eqn:e; inversion e; subst x' q'; simpl in H7. iClear (x H2 H3 H4 H5 H8 H9 H10 H11 q HQ' HQ e P' H' I' Hqloc H6 HQloc H'' h h'') "HQeq".
    iLöb as "IHinner" forall (qloc rloc H7).
    wp_rec.
    iDestruct "Hqloc" as "#Hqloc".
    iDestruct "Hrloc" as "#Hrloc".
    wp_if.
    wp_rec.
    wp_bind (_ = _)%E.
    rewrite {3}atomic_shift_unfold.
    iMod "Hvss" as (x) "[[[_ Hmap] %] Hclose_atomic]"; destruct x as [x f]; simpl in H2; subst f.
    iDestruct "Hmap" as (l_) "[% [Hown Hinv']]"; inversion H2; subst l_; clear H2.
    iMod (cinv_open with "Hinv Hown") as "[Hmap [Hown Hclose]]"; first done. 
    rewrite /is_map'.
    iDestruct "Hmap" as (q) "Hmap".
    rewrite {1}later_exist_false. 
    iDestruct "Hmap" as "[Hcontra|Hmap]"; first by iMod "Hcontra".
    iDestruct "Hmap" as (HQ h) "[>Hl [Hi_lists >Hmap]]".
    iDestruct "Hi_lists" as (P' H') "[>[% [% [% [% [% %]]]]] [>Hwf [>Hindex [>Hexcl Hrows]]]]".
    iDestruct (head_list_ext' with "Hexcl Hqloc") as %Hqloc; first done.
    iPoseProof (head_rows {| func_name := γ; q := q; q_sub := HQ |} skiplist_inv.m (h::H') P' (S level) qloc H3 Hqloc) as (H'' HQloc) "HQeq".
    iAssert (▷ (⌜length H'' = S level⌝ ∧ (rows {| func_name := γ; q := q; q_sub := HQ |} skiplist_inv.m
             (qloc :: H'') P' (length H'') ∗ HQloc)))%I with "[Hrows]" as "[>% [Hrows HQ]]".
    { replace (length (h::H') - 1)%nat with (length H') by (simpl; omega).
      by iApply "HQeq". }
    destruct (length H'') as [|l''] eqn:Hlength, H'' as [|h'' H'']; try (by iDestruct "Hrows" as ">%").
    inversion Hlength; subst l''; clear Hlength.
    iDestruct "Hrows" as (rloc' I') "[[Head [Hnext Hlevel]] [>% [Htail Hrows]]]".
    iDestruct (node_list_ext' with "Hindex Hrloc") as %Hrloc=>//.
    assert (rloc ∈ rloc'::I') by (by apply (node_list_ext_elem level rloc rloc' rlocreach P' H'' I')).
    (* destruct (Hext (length H'') N' P' rloc H4 H5 (Hmjoin (length H'') I' P' rloc' rloc H11 H12)) as [rlocreach' H13]. *)
    iPoseProof (index_i_tail {| func_name := γ; q := q; q_sub := HQ |} rloc' I' rloc H11) as (H''' HRloc) "HReq".
    iAssert (▷ (i_tail {| func_name := γ; q := q; q_sub := HQ |} rloc H''' ∗ HRloc))%I with "[Htail]" as "Htail".
    { by iApply "HReq". }
    iAssert ((@null γ) ↦{1} #())%I as "Hnull". { admit. }
    destruct (H''') as [|h''' H''''] eqn:eH''''.
    - rewrite /i_tail -/i_tail.
      iDestruct "Htail" as "[>% Htail]".
      subst.
      wp_op; try by eauto.
      iIntros (_).
      iMod ("Hclose" with "[-Hown Hinv' Hclose_atomic Hqloc Hrloc]") as "_".
      { iExists _, _. (*rewrite heap_mapsto_vec_cons heap_mapsto_vec_singleton. *)
        iFrame.
        iExists _. iFrame.
        iExists _, _.
        iFrame.
        iAssert (rows {| func_name := γ; q := q; q_sub := HQ |} skiplist_inv.m 
                   (h :: H') P' (length H')) with "[-]" as "Foo".
        { replace (length H' - 0)%nat with (length H') by omega.
          iApply "HQeq".
          iSplit; first done.
          iFrame.
          iExists _, _.
          iFrame.
          iSplit; first done.
          iApply "HReq".
          by iFrame. }
        by iFrame. }
      iModIntro.
      iDestruct "Hclose_atomic" as "[Hclose_atomic _]".
      iMod ("Hclose_atomic" with "[$Hown Hinv']") as "Hvss"=>//.
      { iSplitL; last done. auto. }
      iModIntro.
      destruct ({| func_name := γ; q := q; q_sub := HQ |}) as [x' q' HQ'] eqn:e; inversion e; subst x' q'; simpl in H7. iClear (x H2 H3 H4 H5 H8 H9 H10 H11 q HQ' HQ e P' H' I' Hqloc Hrloc H6 HQloc rloc' HRloc H'' h h'') "HQeq HReq".
      wp_if. wp_rec. do 2 wp_if.
      wp_op.
      rewrite {3}atomic_shift_unfold.
      wp_bind (!ˢᶜ _)%E.
      iMod "Hvss" as (x) "[[[_ Hmap] %] Hclose_atomic]"; destruct x as [x f]; simpl in H2; subst f.
      iDestruct "Hmap" as (l_) "[% [Hown Hinv']]"; inversion H2; subst l_; clear H2.
      iMod (cinv_open with "Hinv Hown") as "[Hmap [Hown Hclose]]"; first done. 
      rewrite /is_map'.
      iDestruct "Hmap" as (q) "Hmap".
      rewrite {1}later_exist_false. 
      iDestruct "Hmap" as "[Hcontra|Hmap]"; first by iMod "Hcontra".
      iDestruct "Hmap" as (HQ h) "[>Hl [Hi_lists >Hmap]]".
      iDestruct "Hi_lists" as (P' H') "[>[% [% [% [% [% %]]]]] [>Hwf [>Hindex [>Hexcl Hrows]]]]".
      iDestruct (head_list_ext' with "Hexcl Hqloc") as %Hqloc; first done.
      iPoseProof (head_rows {| func_name := γ; q := q; q_sub := HQ |} skiplist_inv.m (h::H') P' (S level) qloc H3 Hqloc) as (H'' HQloc) "HQeq".
      iAssert (▷ (⌜length H'' = S level⌝ ∧ (rows {| func_name := γ; q := q; q_sub := HQ |} skiplist_inv.m
               (qloc :: H'') P' (length H'') ∗ HQloc)))%I with "[Hrows]" as "[>% [Hrows HQ]]".
      { replace (length (h::H') - 1)%nat with (length H') by (simpl; omega).
        by iApply "HQeq". }
      destruct (length H'') as [|l''] eqn:Hlength, H'' as [|h'' H'']; try (by iDestruct "Hrows" as ">%").
      inversion Hlength; subst l''; clear Hlength.
      iDestruct "Hrows" as (rloc' I') "[[Head [Hnext Hlevel]] [>% [Htail Hrows]]]".
      rewrite heap_mapsto_vec_cons heap_mapsto_vec_singleton.
      iDestruct "Head" as "[Hhead >Hdown]".
      wp_read.
      iMod ("Hclose" with "[-Hown Hinv' Hclose_atomic Hqloc Hrloc]") as "_".
      { iExists _, _. (*rewrite heap_mapsto_vec_cons heap_mapsto_vec_singleton. *)
        iFrame.
        iExists _. iFrame.
        iExists _, _.
        iFrame.
        iAssert (rows {| func_name := γ; q := q; q_sub := HQ |} skiplist_inv.m 
                   (h :: H') P' (length H')) with "[-]" as "Foo".
        { replace (length H' - 0)%nat with (length H') by omega.
          iApply "HQeq".
          iSplit; first done.
          iFrame.
          iExists _, _.
          rewrite heap_mapsto_vec_cons heap_mapsto_vec_singleton.
          by iFrame. }
        by iFrame. }
      iModIntro.
      iDestruct "Hclose_atomic" as "[Hclose_atomic _]".
      iMod ("Hclose_atomic" with "[$Hown Hinv']") as "Hvss"=>//.
      { iSplitL; last done. auto. }
      iModIntro.
      destruct ({| func_name := γ; q := q; q_sub := HQ |}) as [x' q' HQ'] eqn:e; inversion e; subst x' q'; simpl in H7. iClear (x H2 H3 H4 H5 H8 H9 H10 q HQ' HQ e P' H' I' Hqloc H6 HQloc rloc' H'' h) "HQeq".
      wp_rec.
      wp_op; [admit|admit| |]; last first.
      { intros Hnotnull.
        wp_if.
        wp_bind (!ˢᶜ _)%E.
        wp_op.
        iAssert ((h'' +ₗ 2) ↦{1} #h'')%I as "Hloc"; first by admit.
        wp_read.
        iAssert (⌜h'' ≠ @null γ⌝)%I as "Hnull"; first done.
        iApply ("IHinner" $! h'' h'' with "Hnull [] [] Hvss").
        { admit. } { admit. }
        (*iApply "IHinner". *)
      }
      {
        iIntros (?); subst.
        wp_if.
        wp_op.
        iAssert ((qloc +ₗ 0) ↦{1} #qloc)%I as "Hloc"; first by admit.
        rewrite {3}atomic_shift_unfold.
        iMod "Hvss" as (x) "[[[_ Hmap] %] Hclose_atomic]"; destruct x as [x f]; simpl in H2; subst f.
        wp_read.
        iDestruct "Hclose_atomic" as "[_ Hclose_atomic]".
        iDestruct "Hmap" as (l_) "[% [Hown Hinv']]"; inversion H2; subst l_; clear H2.
        iMod ("Hclose_atomic" with "[$Hown Hinv']") as "Hvss"=>//.
        by iSplit; eauto.
      }
    - rewrite -/rows /i_tail -/i_tail.
      iDestruct "Htail" as "[Htail HR]".
      iDestruct "Htail" as (rloc'') "[[>% [>% >%]] [Hrloc' Htail]]".
      subst.
      wp_op; [by eauto|by eauto| |].
      wp_op.
      { }
      wp_op; [admit|admit| |]; last first.
      { intros Hnotnull.
        wp_if.
      wp_if.
        iMod ("IHinner" with "Hvss").
      wp_bind (!ˢᶜ _)%E.

      wp_bind (

      (* iDestruct (heap_mapsto_vec_cons with "Hl_") as "[Ht1 Hl_]".


      wp_op.
      wp_rec.
      


      i
    - 
    - rewrite /i_tail.
      subst.
    wp_op=>//.
    { iIntros (?). contradiction H13. Set Printing All.
      apply H13.
      assert (@func_name (MapName' γ q HQ) = γ') by done.
      rewrite H14.
      assert ().
      destruct γ'; subst.
      rewrite /=.
      destruct γ; subst.
      subst.
      rewrite /=.
      rewrite /=. } done. naive_solver. intuition congruence. exfalso.
    rewrite /i_tail.

    apply (index_i_tail {| func_name := γ; q := q; q_sub := HQ |} rloc' I').
    wp_op=>//.
    wp_bind (_ = _)%E.
    wp_bind (if: _ then _ else _)%E.
    wp_op.
    wp_if.
    wp_op.
    wp_bind (_  +ₗ _).
    wp_op.
    wp_bind(!ˢᶜ _)%E.
wp_op=>//.
    wp_bind(!ˢᶜ _)%E.
    wp_bind (!ˢᶜ _)%E.
    wp_rec.
    (*iPoseProof ("HQeq" with "[Hrows]") as "Hrows"=>//.
    {
    iRewrite ("HQeq" with "[Hrows]").
    iDestruct "Hrows" as (i' I') "[[Head [Hnext Hlevel]] [% [Htail Hrows]]]".
    iInduction H' as [|h' H'] "IH'" forall (γf H4 H5)(* "Hmap Hrows"*); first by iDestruct "Hrows" as "%".
    simpl.
    (* destruct γf; subst. *)
    iDestruct "Hrows" as (i' I') "[[Head [Hnext Hlevel]] [% [Htail Hrows]]]".
    rewrite /is_head_inv.*)
    γ : func_name'
  Eo, Ei : coPset
  Φ : language.val lrust_lang → iProp Σ
  m : gmap Domain' Range'
  γ' : btree.func_name get'
  H2 : ↑N ⊆ Ei
  k0 : Domain'
  l : loc
  N', B' : gset loc
  ============================
   "Hinv" : cinv N γc
              (∃ (q0 : Qp) (HQ : (q0 ≤ q_outer)%Qc),
               map_inv {| func_name := γ; q := q0; q_sub := HQ |} l m N' B'
                 skiplist_inv.m)
  --------------------------------------□
   "Hvss" : atomic_shift
              (λ mγ' : gmap Domain' Range' * func_name',
               is_map_func' γ Ei #l (mγ'.1)
               ∗ (∃ (x : loc) (k : Domain'),
                  ⌜(#l, k0) = (#x, k)
                   ∧ (get_impl γ') [#l; #(Z.pos k0)]%E =
                     (get_impl (mγ'.2)) [#x; #(Z.pos k)]%E⌝))
              (λ (mγ' : gmap Domain' Range' * func_name') 
               (ret : val),
               is_map_func' γ Ei #l (mγ'.1)
               ∗ (∃ l0 : loc,
                  ⌜ret = #l0
                   ∧ (if bool_decide (l0 = null)
                      then mγ'.1 !! k0 = None
                      else mγ'.1 !! k0 = Some l0)⌝)) Ei Eo Φ

  Lemma get_spec' γ Eo Ei x k e:
    (* ↑N ⊆ Eo → Eo ⊆ Ei →
    (∀ M, is_map' γ Eo x M) -∗ *)
    (*∀ M, is_map' γ Eo x M -∗ *)(* map_ex γ x -∗*)
    (atomic_wp (λ mγ', is_map_func' γ Ei x (mγ'.1) ∗
                       call_expr get' (mγ'.2) Ei (x, k) e)
               (λ mγ' ret, is_map_func' γ Ei x (mγ'.1) ∗
                           val_ret get' (mγ'.2) Ei ret (mγ'.1 !! k))
               Ei Eo e)%I.
  Proof.
    (* iIntros (HEo HEi) "Hex". *)
    (*iIntros (HEo HEi M) "[_ [Hown_ Hmap_]]".
    iDestruct "Hmap_" as (l_ m'_ N'_ B'_) "[% #Hinv_]"; subst.*)
    (*iMod (cinv_open with "Hex Hγc").
    iDestruct "Hex" as (M) "[Hγc Hex]".
    iDestruct "Hex" as (l_ m'_ N'_ B'_) "[% Hex]"; subst.
    iDestruct "Hex" as (h_ t_) "[Ht [Hi_lists [Hn_list Hex]]]".
    (*iDestruct "Hex" as (l m' N' B') "[ Hex]".
    iDestruct "Hex" as (l_ h_ t_) "[% [Ht [Hγn Hγc]]]"; subst.
    (*iPoseProof (cinv_open Eo _ _ _ _ _ with "Hinv_ Hown_") as "Hcinv".
    iClear "Hinv_".*)*)*)
    iIntros (Φ) "Hvss".
    rewrite atomic_shift_unfold.
    iApply fupd_wp.
    iMod "Hvss" as ((m, γ')) "[[[% Hmap] #Hget] Hclose_atomic]".
    iDestruct "Hget" as (x0 k0) "[% %]"; inversion H3; subst; clear H3.
    (* iDestruct ("Hex" $! m) as "[_ [Hγc #Hex]]".
    iDestruct "Hex" as (l_ m'_ N'_ B'_) "[% Hex]"; inversion H3; subst; clear H3. *)
    iDestruct "Hmap" as (q l ) "[% [Hown #Hmap]]"; inversion H3; subst; clear H3.
    iDestruct "Hmap" as (N' B') "#Hinv".
    iDestruct "Hclose_atomic" as "[Hclose_atomic _]".
    iMod("Hclose_atomic" with "[Hown]") as "Hvss".
    { iFrame.
      iSplit.
      iSplit=>//.
      iExists q, l.
      iFrame.
      iSplit; auto.
      by iExists N', B'. 
      by iExists l, k0.
      (*iExists l_, m'_, N'_, B'_. iSplit=>//.
      rewrite /=. by iExists l_, k0. *)
    }
    clear q.
    (* iClear "Hmap". *)
    iModIntro.
    (* rewrite {(*4*)2}/get_impl /do_get /find_node /find_predecessor /unlink /cas_right /compare /help_delete /is_marker' /is_node /make_marker /cas_next /new. *)
    (* iMod (cinv_open with "Hex Hγc") as "[Hmap [Hown Hclose]]"; first done.
    iApply wp_fupd.
    iApply (wp_wand _ _ (λ v, ▷ map_inv γ l_ m N'_ B'_ m'_ -∗ Φ v)%I); last first.
    { iIntros (v) "Hv". iModIntro.
    iMod (cinv_open with "Hex Hγc") as "[Hmap [Hown Hclose]]"; first done.
    iIntros 
    iApply (wp_mask_mono (Eo ∖ ↑N)); first set_solver.
    iMod ("Hclose" with "Hmap").
    iModIntro.
    iApply (wp_step_fupd _ (Eo ∖ ↑N)); first done; first set_solver.
    rewrite {(*4*)2}/get_impl /do_get /find_node /find_predecessor /unlink /cas_right /compare /help_delete /is_marker' /is_node /make_marker /cas_next /new.
    iApply wp_bind.
    rewrite {(*4*)2}/get_impl /do_get /find_node /find_predecessor /unlink /cas_right /compare /help_delete /is_marker' /is_node /make_marker /cas_next /new.
    wp_bind (_ _)%E.
    iModIntro.
    (* iLöb as "IH". *)
    (*rewrite {(*4*)2}/get_impl /do_get /=.*)
    rewrite {(*4*)2}/get_impl /do_get /find_node /find_predecessor /unlink /cas_right /compare /help_delete /is_marker' /is_node /make_marker /cas_next /new.*)
    do 5 wp_rec.
    (*fold new.
    fold cas_right.
    iApply wp_rec.
    - wp_done.
    - wp_done.
    - 
      wp_done.
    - wp_done.
      match goal with
  | |- Closed ?X ?e =>
     idtac e; let e' := of_expr e in change (Closed X (W.to_expr e'));
     apply W.is_closed_correct; vm_compute end. simpl. exact I
  end.
      of_expr (
((Lam ["n"]%RustB
        (If ("n" = #null) (#null)%E
           ((Lam ["v"]%RustB (If ("v" = #null)%E ((Var "do_get") [(Var "x"); "k"]%E) (Var "v"))%E)
              [!ˢᶜ("n" + #1)]%E))) [(find_node γ') ["x"; "k"]]%E)
      )%E.
      remember (((Lam ["n"]%RustB
    (If ("n" = #null) (#null)%E
       ((Lam ["v"]%RustB (If ("v" = #null) ("do_get" ["x"; "k"]%E)%E (Var "v"))%E)
          [!ˢᶜ("n" + #1)]%E)) [(find_node γ') ["x"; "k"]]%E))).
      of_expr e.
W.of_expr ((Lam ["n"]%RustB
    (If ("n" = #null) (#null)%E
       ((Lam ["v"]%RustB (If ("v" = #null) ("do_get" ["x"; "k"]%E)%E (Var "v"))%E)
          [!ˢᶜ("n" + #1)]%E))) [(find_node γ') ["x"; "k"]]%E).
       match goal with
  | |- Closed ?X ?e =>
     idtac e; let e' := W.of_expr e in change (Closed X (W.to_expr e'));
     apply W.is_closed_correct; vm_compute; exact I
  end.
 solve_closed.
      rewrite /Closed /is_closed.
      fold is_closed.
      assert (bool_decide ("n" ∈ <> :b: ["n"]%RustB +b+ ["do_get"; "x"; "k"]) = true).
      { done. }
      assert (forallb (is_closed ["do_get"; "x"; "k"]) [(find_node γ') ["x"; "k"]]%E = true).
      { fold Closed. solve_closed.
        rewrite /find_node /is_closed. fold is_closed.
        rewrite /find_predecessor /is_closed. fold is_closed.
        rewrite /unlink /cas_right /compare /is_closed. fold is_closed.
        solve_closed.
        simpl.
      rewrite H3. clear H3.
      rewrite /find_node.
      assert (
 forallb
    ((fix is_closed (X : list string) (e : expr) {struct e} : bool :=
        match e with
        | Var x => bool_decide (x ∈ X)
        | (#_)%E => true
        | (rec: f xl := e0)%E => is_closed (f :b: xl +b+ X) e0
        | BinOp _ e1 e2 => is_closed X e1 && is_closed X e2
        | App e0 el => is_closed X e0 && forallb (is_closed X) el
        | Read _ e0 => is_closed X e0
        | Write _ e1 e2 => is_closed X e1 && is_closed X e2
        | CAS e0 e1 e2 => is_closed X e0 && is_closed X e1 && is_closed X e2
        | Alloc e0 => is_closed X e0
        | Free e1 e2 => is_closed X e1 && is_closed X e2
        | (case: e0 of el)%E => is_closed X e0 && forallb (is_closed X) el
        | Fork e0 => is_closed X e0
        end) (<> :b: ["n"]%RustB +b+ ["do_get"; "x"; "k"]))
      ).
      done.
      rewrite /= in H3.
      split.
      clear .
      iSplit.
    - rewrite /Forall.
    lazymatch goal with
    | |- _ ⊢ wp ?E ?e ?Q =>
      reshape_expr e ltac:(fun K e' =>
                             match eval hnf in e' with App ?e1 _ => etrans end)
    (*idtac e*)(*reshape_expr e ltac:(fun K e' =>
    match eval hnf in e' with App ?e1 _ =>
(* hnf does not reduce through an of_val *)
(*      match eval hnf in e1 with Rec _ _ _ => *)
    wp_bind_core K; etrans;
      [|eapply wp_rec; [solve_of_val_unlock|wp_done..]]; simpl_subst; wp_finish
(*      end *) end) || fail "wp_rec: cannot find 'Rec' in" e*)
  | _ => fail "wp_rec: not a 'wp'"
    end.
    - shelve.
    - eapply wp_rec. solve_of_val_unlock. wp_done. simpl_subst. wp_finish.
    - 
 [|eapply wp_rec; [solve_of_val_unlock|wp_done..]]; simpl_subst; wp_finish end    wp_apply id.
    wp_rec.
    rewrite /get_impl /=.
    rewrite /do_get.
    rewrite /find_node.
    rewrite /find_predecessor.
    rewrite /compare.
    wp_bind (#l).
    wp_bind (((do_get γ') [ #l; #(Z.pos k0) ])%E).
    rewrite /do_get.
    rewrite /=.
    
    rewrite (wp_bind (_ [ _; _ ])). *)
    (* rewrite {1}(atomic_shift_unfold_coind (cinv N γc (map_inv γ l m N' B' m'))). *)
    (*wp_bind (!ˢᶜ _)%E.
    wp_bind (_ +ₗ _)%E.*)
    (*rewrite atomic_shift_unfold.
    iApply fupd_wp.
    iMod "Hvss" as (x) "[[[% [Hown _]] _] Hclose_atomic]".
    iMod (cinv_open with "Hinv Hown") as "[Hmap [Hown Hclose]]"; first done.
    iMod ("Hclose" with "Hmap").

    }
    iApply (wp_step_fupd with "[Hclose]"); first done; first done.
    {
      iModIntro.
      iNext.
      
      iApply "Hclose". }
      iModIntro.
      iDestruct "Hget" as (x0 k0) "[% %]"; inversion H3; subst; clear H3.
    iDestruct "Hmap" as (l m' N' B') "[% #Hinv]"; inversion H3; subst; clear H3.
    iDestruct "Hclose_atomic" as "[Hclose_atomic _]".

     }
    iClear "Hinv".*)
    (*wp_bind (_ +ₗ _)%E.
    iApply fupd_wp.
    iMod (cinv_open with "Hinv_ Hown_") as "[Hmap_ [Hown_ Hclose_]]"; first done.
    iApply (wp_mask_mono (Eo ∖ ↑N)); first set_solver.
    wp_op.
    rewrite fupd_mask_frame_r.
    iAssert (cinv_own γc q ={Eo ∖ ↑N,Eo ∖ ↑N}=∗ ▷ map_inv γ l M N'_ B'_ m'_
                                                    ∗ 
                                                    cinv_own γc q
                                                    ∗ 
                                                    (▷ map_inv γ l M N'_ B'_ m'_ ={
                                                     Eo ∖ ↑N,
                                                     Eo ∖ ↑N}=∗ 
                                                             True))%I as "Hcinv".
    { iPoseProof (cinv_open (Eo ∖ ↑N) _ _ q _ HEo with "Hinv_") as "Hcinv".
      iIntros "HΦ".
      iModIntro.
      rewrite (={Eo ∖ ↑N,Eo ∖ ↑N ∖ ↑N}=∗)%I.
      iApply "Hcinv".
      iFrame.
      iApply "Hcinv".
      iApply "Hcinv".
      }
    iPoseProof (cinv_open (Eo ∖ ↑N) _ _ q _ HEo with "Hinv_") as "Hcinv".
    iMod (cinv_open with "Hinv_ Hown_") as "[Hmap_ [Hown_ Hclose_]]".
    iApply fupd_wp.
    iMod "Hcinv".
    iApply (wp_mask_mono (Eo ∖ ↑N) Eo).
    { set_solver. }
    wp_op.
    iPoseProof (cinv_open Eo N _ q _ HEo with "Hinv_") as "Hcinv".
    iMod ("Hcinv").
    iMod (cinv_open with "Hinv_ Hown_") as "[Hmap_ [Hown_ Hclose_]]".
    iApply fupd_wp.
    iMod (cinv_open with "Hinv_ Hown_") as "[Hmap_ [Hown_ Hclose_]]"; first done.
    iModIntro.
    iApply (wp_step_fupd Eo Eo with "[Hmap_]"); first done; first done.
    { iModIntro. iNext. iExact "Hmap_". }
    iApply wp_wand.
    rewrite atomic_shift_unfold.
    iMod "Hvss" as (x) "[[[% [Hown _]] _] Hclose_atomic]".
    iMod ("Hclose_" with "[Hown_]").
    rewrite -fupd_wp.
    rewrite -wp_fupd.
    iModIntro.
    rewrite atomic_shift_unfold.
    iMod "Hvss" as (x) "[[[% [Hown _]] _] Hclose_atomic]".
    (*iMod (cinv_open with "Hinv_ Hown_") as "[Hmap_ [Hown_ Hclose_]]"; first done.*)
    iDestruct "Hclose_atomic" as "[Hclose_atomic _]".
    iMod("Hclose_atomic" with "[Hown]") as "Hvss".
    { iFrame.
      iSplit.
      iSplit=>//.
      iExists l, m', N', B'. iSplit=>//.
      by iExists l, k0.
    }*)
    wp_op.
    wp_bind (!ˢᶜ _)%E.
    rewrite atomic_shift_unfold.
    iMod "Hvss" as (x) "[[[_ Hmap] Hget] Hclose_atomic]".
    (* iDestruct "Hmap" as (q l_) "[% [Hown Hmap]]"; inversion H3; subst; clear H3. *)
    iDestruct "Hmap" as (q l_) "[% [Hown Hinv']]"; inversion H3; subst; clear H3.
    (* iDestruct "Hmap" as (N'_ B'_) "Hinv'". *)
    (* iDestruct "Hmap" as (l_ m'_ N'_ B'_) "[% Hinv']"; inversion H4; subst; clear H4. *)
    (* iDestruct "Hown" as "[Hown1 Hown2]". *)
    iMod (cinv_open with "Hinv Hown") as "[Hmap [Hown Hclose]]"; first done. 
    rewrite /is_map'.
    (* iMod (cinv_open with "Hex Hγc") as "[> Hmap_ [Hγc Hclose_]]"; first done. *)
    (* iDestruct "Hmap_" as (h_) "[Hl_ [Hi_lists Hmap_]]". *)
    iDestruct "Hmap" as (q') "Hmap".
    (* destruct (decide ((q' ≤ q_outer)%Qc)); last first. *)
    rewrite {1}later_exist_false. 
    iDestruct "Hmap" as "[Hcontra|Hmap]"; first by iMod "Hcontra".
    (* destruct (decide ((q' ≤ q_outer)%Qc)).
    admit.
    rewrite -later_exist.
    rewrite later_exist.
    iDestruct "Hmap" as (HQ) "Hmap".
    iDestruct "Hmap" as (q' HQ h) "[Hl [Hi_lists Hmap]]". *)
    iDestruct "Hmap" as (HQ h) "[>Hl [Hi_lists >Hmap]]".
    rewrite shift_loc_0.
    (* iDestruct (heap_mapsto_vec_cons with "Hl_") as "[Ht1 Hl_]".
    iDestruct (heap_mapsto_vec_singleton with "Hl_") as "Ht2". *)
    iDestruct "Hi_lists" as (P' H') "[>[% [% %]] [>Hwf Hrows]]".
    (* simpl.
    destruct γ.
    simpl in HQ, H5.
    iRevert "Hinv' Hget Hclose_atomic Hwf".
    iInductionRevert (HQ). *)
    remember {| func_name := γ; q := q'; q_sub := HQ |} as γf.
    assert (@func_name γf = γ) by (by subst).
    clear Heqγf q' HQ.
    wp_read.
    iInduction H' as [|h' H'] "IH" forall (γf H5 H6)(* "Hmap Hrows"*); first by iDestruct "Hrows" as "%".
    simpl.
    (* destruct γf; subst. *)
    iDestruct "Hrows" as (i' I') "[[Head [Hnext Hlevel]] [% [Htail Hrows]]]".
    rewrite /is_head_inv.
    (* - simpl. admit.
    - simpl. iExact "Hrows".
    - simpl. iExact "Hrows".
    - simpl. destruct p. destruct l1. iExact "Hrows".
      iDestruct "Hrows" as "[Hl_ [Hi_tail Hrows]]".
      iDestruct (heap_mapsto_vec_cons with "Hl_") as "[Ht1 Hl_]".
      iDestruct (heap_mapsto_vec_cons with "Hl_") as "[Ht2 Hl_]".
      iDestruct (heap_mapsto_vec_cons with "Hl_") as "[Ht3 Hl_]".
      iDestruct (heap_mapsto_vec_singleton with "Hl_") as "Ht4". *)
    (* iPoseProof (impl_and_persistent_r (rows γ skiplist_inv.m (h :: H') P' (length H')) ⌜h = null ∨ P' ≠ []⌝%I (well_form γ P') with "[] Hi_lists") as "[Hi_lists %]".
    { destruct H' as [|h' H'], P' as [|p P']=>//; rewrite /=.
      - iIntros "Hnull". by iLeft.
      - destruct p as (p', D), p' as [|i' I']=>//.
        (* iIntros "[Hhead [Htail Hrows]]". *)
        iIntros "_". by iRight.
    } *)
    (* wp_read. *)
    (* rewrite impl_alt.
    destruct H' as [|
    destruct (length H')%nat as [|l0'] eqn:lenH'.
    [by omega|clear lenH'].
    rewrite /rows; fold rows.
    rewrite /well_form.
    iDestruct "Hi_lists" as "[X Hi_lists]".
    rewrite /well_form.
    fold well_form.
    fold rows.*)
    (* iDestruct "Hi_lists" as "[_ Hi_lists]".
    rewrite /rows /=. *)
    (* iDestruct "Hmap_" as "[Hi_lists Hmap]". *)
    (* iDestruct "Hi_lists" as (P H_) "[[% %] Hi_lists]". *)
    (* (∃ (P: list (loc * list loc)) (H: list loc),
     ⌜N ⊥ B ∧ of_list (map fst P) ⊆ N ∪ B⌝ ∧
     well_form γ P ∧
    rows γ m (h::H) P (length H + 1)%nat)%I. *)
    (* iMod ("Hclose_" with "[-Hvss]"). *)
    iMod ("Hclose" with "[-Hown Hinv' Hget Hclose_atomic]") as "_".
    { iExists _, _. (*rewrite heap_mapsto_vec_cons heap_mapsto_vec_singleton. *)
      iFrame.
      iExists _. iFrame.
      iExists _, _. by iFrame. }
    (* Definition foo (X: Prop → Prop) (P Q: Prop): (∀ (P Q: Prop), (P → Q) → X Q → X P) → (P → Q) → X Q → X P.
    Proof.
      intros Hcontra HPQ HNQ.
      apply (Hcontra P Q HPQ).
      apply HNQ.
    Qed. *)
    (* Definition trans (X: Type) (R: X → X → Prop) := ∀ x y z, R x y → R y z → R x z.
    Definition impl_trans: trans Prop (→) :=
      λ _ P Q HPQ HNQ Hcontra, HNQ (HPQ Hcontra).
    Definition impl_contra P Q := impl_trans P Q False.
    Print impl_contra.
    Example foo : impl_contra = ∀ (P Q: Prop), P → Q → ¬Q → ¬P.
    Definition impl_contra (X P Q : Prop): (P → Q) → (Q → X) → (P → X) :=
    Print not_contra.
    Proof.
      clear Σ H H0 H1.
      intros HPQ HNQ Hcontra.
      apply HNQ.
      apply HPQ.
      apply Hcontra.
    Qed.
    Print foo.
      apply HPQ in Hcontra.
      apply HNQ in Hcontra.
      apply Hcontra.
    Qed. *)
    iModIntro.
    iDestruct "Hclose_atomic" as "[Hclose_atomic _]".
    iMod ("Hclose_atomic" with "[Hown Hinv' $Hget]") as "Hvss"=>//.
    { iSplitR=>//. auto. }
    iModIntro.
    wp_lam.
    wp_lam.
    wp_op.
    (*wp_read.*)
    (* iApply (wp_step_fupd with ""); first done; first done. *)
    subst.
    wp_bind(!ˢᶜ _)%E.
    rewrite atomic_shift_unfold.
    clear x q(* H3 H4*).
    iMod "Hvss" as (x) "[[[_ Hmap] Hget] Hclose_atomic]".
    iDestruct "Hmap" as (q l_') "[% [Hown Hinv']]"; inversion H5; subst; clear H5.
    iMod (cinv_open with "Hinv Hown") as "[> Hmap [Hγc Hclose]]"; first done. 
    clear q' HQ.
    rewrite /is_map'.
    iDestruct "Hmap" as (q' HQ h') "[Hl [Hi_lists Hmap]]".
    clear H3 H4 P' H'.
    iDestruct "Hi_lists" as (P' H') "[[% %] [Hwf Hrows]]".
    simpl.
    destruct H', P'.
    - admit.
    - simpl. iExact "Hrows".
    - simpl. iExact "Hrows".
    - simpl. destruct p. destruct l1. iExact "Hrows".
      iDestruct "Hrows" as "[Hl_ [Hi_tail Hrows]]".
      iDestruct (heap_mapsto_vec_cons with "Hl_") as "[Ht1 Hl_]".
      iDestruct (heap_mapsto_vec_cons with "Hl_") as "[Ht2 Hl_]".
      iDestruct (heap_mapsto_vec_cons with "Hl_") as "[Ht3 Hl_]".
      iDestruct (heap_mapsto_vec_singleton with "Hl_") as "Ht4".
      
      iDestruct (heap_mapsto_vec_singleton with "Hl_") as "Ht2".
    inversion He.
    (* clear h_ t_. *)
    iDestruct "Hmap_" as (h_ t_) "[Hl_ Hmap_]".
    rewrite shift_loc_0.
    iDestruct (heap_mapsto_vec_cons with "Hl_") as "[Ht1 Hl_]".
    iDestruct (heap_mapsto_vec_singleton with "Hl_") as "Ht2".
    (* wp_bind (_ +ₗ _)%E. *)
    (*iApply fupd_wp.
    iMod (cinv_open with "Hex Hγc"); first set_solver.
    iApply (wp_step_fupd _ ∅); first done; first set_solver.*)
    
    (*iApply fupd_wp.
    iApply (wp_mask_mono (Eo ∖ ↑N)); first set_solver.
    iModIntro.*)
    rewrite /cinv.
    iPoseProof ("Hex") as "Hex'".
    iDestruct "Hex'" as (P') "Hnext".
    iDestruct "Hnext" as "[Hnext HexP]".
    rewrite
    rewrite vs_inv.
    iMod ("Hnext") as "[_ Hnext]".
    wp_op.
    wp_bind (!ˢᶜ _)%E.
    iInv N as "[HP | >Hγ']" "Hclose".
    - iApply wp_step_fupd; first done; first done.
      iDestruct "Hex" as (P'0) "Hnext".
      iDestruct "Hnext" as "[Hnext HexP'0]".
      iMod ("Hnext") as "[_ Hnext]".
      iModIntro. iNext.
      iMod ("Hnext") as "[_ Hnext]".
      iDest
      iIntros "!> {$Hγc}". iSplitL "HP".
      + iNext. iApply "HP'". done.
      + iIntros "HP". iApply "Hclose". iLeft. iNext. by iApply "HP'".
    - iDestruct (cinv_own_1_l with "Hγ' Hγ") as %[].

    iDestruct "Hnext" as "[_ Hnext]".
    iDestruct "Hnext" as "!# Hnext'".
    iMod (cinv_open with "Hex Hγc"); first done.
    subst.
    wp_op.
    iApply step_fupd_intro.
    iMod (cinv_open with "Hex Hγc"); first done.
    rewrite shift_loc_0.
    iDestruct (heap_mapsto_vec_cons with "Ht") as "[Ht1 Ht]".
    iDestruct (heap_mapsto_vec_singleton with "Ht") as "Ht2".
    (*wp_bind (!ˢᶜ _)%E.
    iMod (cinv_open with "Hinv Hγc") as "[Hmap [Hown Hclose]]"; first done.*)
    
    (* iMod (cinv_open with "Hinv Hown") as "[Hmap [Hown Hclose]]"; first done. *)
    (*iApply (wp_atomic _ (Ei ∖ ↑N)); first solve_atomic.*)
    (*rewrite atomic_shift_unfold.
    iMod "Hvss" as (x) "[[[% [Hown _]] _] Hclose_atomic]".
    iMod (cinv_open with "Hinv Hown") as "[Hmap [Hown Hclose]]"; first done.*)
    wp_read.
    (*(* rewrite atomic_shift_unfold. *)
    iApply fupd_mono; last first.
    { iAssert (). iSpecialize ("Hclose" with "Hown"). iMod ("Hclose" with "Hown"). }
    rewrite fupd_mask_mono.
    iApply (wp_step_fupd with "[Hmap]"); first done; first done.
    iApply fupd_mono.
    iMod ("Hclose" with "Hown").*)
    (*iApply (wp_step_fupd with "[Hclose Hmap]"); first done; first done.
    { iMod ("Hclose" with "Hmap").
    iMod (cinv_open with "Hinv Hown") as "[Hmap' [Hown' Hclose']]".
    rewrite atomic_shift_unfold.
    iMod "Hvss" as (x) "[[[% [Hown _]] _] Hclose_atomic]".*)
    wp_lam.
    wp_lam.
    wp_op.
    (*wp_read.*)
    (* iApply (wp_step_fupd with ""); first done; first done. *)
    subst.
    wp_bind(!ˢᶜ _)%E.
    iApply wp_atomic; first solve_atomic.
    iMod (cinv_open with "Hinv Hγc") as "[Hmap' [Hown' Hclose']]"; first done.
    iModIntro.

    iApply wp_step_fupd; first done; first done.
    { done. }
    { iApply step_fupd_intro. done. }
    wp_read.
    iApply (wp_mono _ _ (fun v => ⌜v = #l_⌝ ∗ (∃ k v n, is_node l_ k v n))%I); last first.
    - subst.
      wp_read.
    - iIntros (v) "[% Hnode]"; subst.
      iDestruct "Hnode" as (k v n) "Hnode".
      iDestruct (heap_mapsto_vec_cons with "Hnode") as "[Hk Hnode]".
      iDestruct (heap_mapsto_vec_cons with "Hnode") as "[Hv Hnode]".
      rewrite shift_loc_assoc.
      iDestruct (heap_mapsto_vec_singleton with "Hnode") as "Hn".
      assert (Hduh: 1 + 1 = 2) by lia; rewrite Hduh; clear Hduh.
      wp_rec.
      subst.
      wp_op.
      subst.
      wp_read.
      subst.
      wp_rec.
      subst.
      wp_bind (_ = _)%E.
      iAssert ((@null γ') ↦{1} #())%I as "Hnull". { admit. }
      iAssert (n ↦{1} #())%I as "Hn'". { admit. }
      iApply (wp_eq_loc with "[Hnull Hn']"); first fast_done; try (iExists _; eauto); iIntros; subst.
      + iNext. wp_if.
        subst.
        wp_op.
        subst.
        wp_read.
        wp_lam.
        wp_if.
      + eauto 7.
      wp_finish.
      wp_op.
      wp_value.
      destruct (decide (n = null)).
      rewrite e.
      wp_opnnn.
      Set Printing All.
      wp_op=>[_|//].
      (bool_decide ()).
      wp_op=> ?.
      wp_bind (
      wp_op.
      wp_if.
      wp_bind (_ = _)%E.
      wp_rec.
    iApply (wp_step_fupd with "[Hmap]"); first done; first done.
    { iModIntro. iNext. iModIntro. iExact "Hmap". }
    iApply wp_bind_inv.
    iApply (wp_wand with "[Hmap]").
    { iApply (wp_step_fupd with "[Hmap]"); first done; first done.
      { iModIntro. iNext. iModIntro. iExact "Hmap". }
      iApply wp_wand.

    }
    iApply (wp_step with "[Hmap] [Hown Hclose Hclose_atomic]"); first done; first done.
    { iModIntro. iNext. iDestruct "Hmap" as "[]". iExact "Hmap". }
    iApply (wp_wand with "Hmap").
    iModIntro.
    rewrite /shift_loc /.*)
    wp_op.
    wp_read.
    iMod ("Hclose" with "Hmap").
    done.
  Qed.

  Lemma put_spec' γ Eo Ei x k v e:
    (* Ei ⊆ Eo → *)
    (atomic_wp (λ mγ', is_map' γ Ei x (mγ'.1) ∗
                       call_expr put' (mγ'.2) Ei (x, k, v) e)
               (λ mγ' ret, is_map' γ Ei x (<[k:=v]> (mγ'.1)) ∗
                           val_ret put' (mγ'.2) Ei ret (mγ'.1 !! k))
               Ei Eo e)%I.
  Proof.
    iIntros ((*HE *)Φ) "Hvss".
    rewrite atomic_shift_unfold.
    iApply fupd_wp.
    iMod "Hvss" as ((m, γ')) "[[[% [Hown Hmap]] [? #Hput]] Hclose_atomic]".
    iDestruct "Hput" as (x0 k0 v0) "[% [% %]]"; inversion H3; subst; clear H3.
    iDestruct "Hmap" as (l m' N' B') "[% #Hinv]"; inversion H3; subst; clear H3.
    iDestruct "Hclose_atomic" as "[Hclose_atomic _]".
    iMod("Hclose_atomic" with "[Hown ~1]") as "Hvss".
    { iFrame.
      iSplit.
      iSplit=>//.
      iExists l, m', N', B'. iSplit=>//.
      by iExists l, k0, v0.
    }
    iModIntro.
    rewrite /put_impl.
    wp_rec.
    (*iApply wp_atomic. solve_atomic.
    rewrite atomic_shift_unfold.*)
    (*iApply wp_fupd. *)
    (* iApply wp_mask_mono.
    { assert (Ei ∖ ↑N ⊆ Eo) by set_solver. exact H3. } *)    
    rewrite atomic_shift_unfold.
    (* wp_bind (#l)%E. *)
    rewrite -fupd_wp.
    iMod "Hvss" as (x) "[[[% [Hown _]] [? _]] Hclose_atomic]".
    (*iApply wp_strong_mono; first exact HE. *)
    iMod (cinv_open with "Hinv Hown") as "[Hmap [Hown Hclose]]"; first done.
    (* iDestruct "Hmap" as (h t) "[Hl [Hi [Hn Hmap]]]". *)
    (*wp_read.
    (*iApply wp_mask_mono.
    { assert (Ei ∖ ↑N ⊆ Eo). set_solver. exact H5. }
    { _rec.*)
    iApply (wp_step_fupd with "[Hclose Hmap]"); first done.
    { exact HE. }
    { iMod ("Hclose" with "Hmap"). iIntros "!>". }
    iModIntro.
    (* iApply wp_strong_mono; first exact HE. *)
    i
    iApply wp_step_fupd; first done; last first.
    iApply wp_wand.
    *)
    iMod ("Hclose" with "Hmap").
    done.
  Qed.

  Lemma remove_spec' γ Eo Ei x k e:
    (atomic_wp (λ mγ', is_map' γ Ei x (mγ'.1) ∗
                       call_expr remove' (mγ'.2) Ei (x, k) e)
               (λ mγ' ret, is_map' γ Ei x (delete k (mγ'.1)) ∗
                           val_ret remove' (mγ'.2) Ei ret (mγ'.1 !! k))
               Ei Eo e)%I.
  Proof.
    iIntros (Φ) "Hvss".
    rewrite atomic_shift_unfold.
    iApply fupd_wp.
    iMod "Hvss" as ((m, γ')) "[[[% [Hown Hmap]] [? #Hremove]] Hclose_atomic]".
    iDestruct "Hremove" as (x0 k0) "[% %]"; inversion H3; subst; clear H3.
    iDestruct "Hmap" as (l m' N' B') "[% #Hinv]"; inversion H3; subst; clear H3.
    iDestruct "Hclose_atomic" as "[Hclose_atomic _]".
    iMod("Hclose_atomic" with "[Hown ~1]") as "Hvss".
    { iFrame.
      iSplit.
      iSplit=>//.
      iExists l, m', N', B'. iSplit=>//.
      by iExists l, k0.
    }
    iModIntro.
    rewrite atomic_shift_unfold.
    iApply fupd_wp.
    iMod "Hvss" as (x) "[[[% [Hown _]] [? _]] Hclose_atomic]".
    iMod (cinv_open with "Hinv Hown") as "[Hmap [Hown Hclose]]"; first done.
    iMod ("Hclose" with "Hmap").
    done.
  Qed.

  Definition skip_list : concurrent_map := {|
    is_map := is_map';
    make_map_spec := make_map_spec';
    get_spec := get_spec';
    put_spec := put_spec';
    remove_spec := remove_spec';
  |}.

End skiplist.