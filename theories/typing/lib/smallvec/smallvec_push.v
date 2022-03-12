From lrust.typing Require Export type.
From lrust.typing Require Import array_util typing.
From lrust.typing.lib.smallvec Require Import smallvec.
From lrust.typing.lib.vec Require Import vec_pushpop vec.

Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.


Section smallvev_push.
    Context `{!typeG Σ}.

    (* 
        check the tag,
        if its an array and there's room, store it there
        otherwise, push to the vector
    *)
    Definition smallvec_push {𝔄} (ty: type 𝔄) (n : nat ) : val :=
        fn: ["self"; "v"] :=    
            let: "self'" := !"self" in delete [ #1; "self"];;
            let: "tag" := !"self'" in 
            withcont: "push":
            if: "tag" then (* array mode *)
                let: "len" := !("self'" +ₗ #2) in
                if: ( "len" + #1)  ≤ #n then
                    "self'" +ₗ #4 +ₗ "len" * #ty.(ty_size) <-{ty_size ty} !"v";;
                    ("self'" +ₗ #2) <- "len" + #1;;
                    let: "r" := new [ #0] in return: ["r"]
                else (* ruh-roh gotta allocate a vector and copy everything over*) 
                    ("self'" +ₗ #1) <- ("self'" +ₗ #4);;
                    "self'" <- #false;; "push" []
            else 
                "push" []
            (* vector mode *)
            cont: "push" [] := 
                let: "vec_push" := vec_push ty in
                let: "vec" := new [ #1] in
                "vec" <- "self'" +ₗ #1;;
                letcall: "r" := "vec_push" ["vec"; "v"]  in
                return: ["r"]

           .

    Definition smallvec_push_type {𝔄} (ty: type 𝔄) (n : nat ) :
        typed_val (smallvec_push ty n) (fn<α>(∅; &uniq{α} (smallvec n ty), ty) → ())
            (λ post '-[(al, al'); a], al' = al ++ [a] → post ()).
    Proof.
        eapply type_fn; [apply _|]=> α ??[v[x[]]]. simpl_subst.
        {

        
        iIntros (tid (vπ & aπ &[]) ?) "#LFT #TIME #PROPH #UNIQ #E Na L C /=(v & x &_) #Obs".
        rewrite tctx_hasty_val. iDestruct "v" as ([|dv]) "[_ v]"=>//.
        case v as [[|v|]|]=>//. iDestruct "v" as "[(%vl & >↦ & [#LftIn uniq]) †]".
        case vl as [|[[|v'|]|][]]; try by iDestruct "uniq" as ">[]".
        (* iDestruct "x" as ([|dx]) "[⧖x x]"=>//. case x as [[|x|]|]=>//. *)
        rewrite heap_mapsto_vec_singleton. wp_read. wp_let. wp_bind (delete _).
        rewrite -heap_mapsto_vec_singleton freeable_sz_full.
        (* iApply (wp_persistent_time_receipt with "TIME ⧖x"); [done|]. *)
        iApply (wp_delete with "[$↦ $†]"); [done|]. 
        iIntros "!>_".
        (* iIntros "!>_ ⧖x". *)
        iDestruct "uniq" as (du ξi [? Eq2]) "[Vo Bor]".
        move: Eq2. set ξ := PrVar _ ξi=> Eq2.
        iMod (lctx_lft_alive_tok α with "E L") as (?) "(α & L & ToL)"; [solve_typing..|].
        iMod (bor_acc_cons with "LFT Bor α") as "[(%&%& #⧖u & Pc & ↦vec) ToBor]"; [done|].
        set bor_body := (∃ (vπ'0 : proph (pv_ty ξ)) (d'0 : nat), ⧖(S d'0) ∗ .PC[ξ] vπ'0 d'0 ∗ (∃ vl : list val, v' ↦∗ vl ∗ ty_own (smallvec n ty) vπ'0 d'0 tid vl))%I.
        wp_seq. iDestruct (uniq_agree with "Vo Pc") as %[<-<-].

        rewrite split_mt_smallvec. case du as [|du]=>//.
        iDestruct "↦vec" as (tag ? len ex aπl Eq1) "(↦ & ↦tys)".
        rewrite !heap_mapsto_vec_cons shift_loc_assoc. iDestruct "↦" as "(↦₀ & ? & ↦len & ↦v)".

        wp_read. wp_let.
        
        set push := (rec: "push" _ := _)%E.

        iAssert (
            v' ↦ #false  -∗
            (∃ wl' : list val,
                           ⌜(n * ty_size ty)%nat =
                            (len * ty_size ty + length wl')%nat⌝
                           ∗ (v' +ₗ 4 +ₗ[ty] len) ↦∗ wl') -∗
            (* (∃ vl : list val, (v' +ₗ 1) ↦∗ vl ∗ ty_own (vec_ty ty) vπ' (S du) tid vl) -∗ *)
              (cctx_interp tid postπ _) -∗
              na_own tid ⊤ -∗
              (q'.[α] ={⊤}=∗ llctx_interp [_ ⊑ₗ []] 1)%I -∗
              tctx_elt_interp tid (x ◁ box ty) aπ -∗
              (∀ Q : iPropI Σ, ▷ (▷ Q ={↑lft_userN}=∗ ▷ bor_body) -∗ ▷ Q ={⊤}=∗ &{α} Q ∗ q'.[α]) -∗
             WP push [] {{ _, cont_postcondition }})%I with "[]" as "push".
        {   
            iIntros "/= ↦₀ ↦tl C Na ToL Tx ToBor".
        (* rewrite !heap_mapsto_vec_cons. iDestruct "↦" as "(↦₀ & ↦₁ & ↦₂ &_)". *)
        rewrite /push. wp_rec.
          
        iMod ("ToBor" $! (∃ (vπ' : proph _) d', ((v' +ₗ 1) ↦∗: (vec_ty ty).(ty_own) vπ' d' tid) ∗ .PC[ξ] vπ' d' ∗ ⧖ (S d'))%I 
        with "[↦₀ ↦tl] []") as "[? tok]".
        {   iIntros "!> Hvec". iDestruct "Hvec" as (vπ' d') "(Hvals & ? & ?)". rewrite /bor_body.
            iExists vπ', d'. iFrame. iDestruct "Hvals" as (vl) "(>v1 & Hvec)".
            case d' as [|d]=>//; [admit|]. (*trivial false in left case*)
            iModIntro. iNext. (*provs wrong, forgot how to eliminate modalities *)
            iDestruct "Hvec" as (l' len' ex' aπl') "([-> %] & ?)".
            iCombine "↦₀ v1" as "v0".
            rewrite -heap_mapsto_vec_cons.
            (* iCombine "v0 ↦tl" as "v0".
            rewrite -heap_mapsto_vec_app. *)
            iExists _. iFrame. iExists false. simpl. 
            iExists false, l', len', ex', _, aπl'.
            simpl. iFrame. done.

         } {admit. }
        iMod ("ToL" with "tok") as "L".
        (* with "[↦₀ ↦tl] [↦v ↦vec Pc ]") as "[o tok]". *)

        iAssert (tctx_elt_interp tid (#v' +ₗ #1 ◁ &uniq{α} (vec_ty ty)) vπ ) with "[]" as "te".
        { admit. }
        iApply (type_val (ℭ := ()) (𝔅l := [(listₛ 𝔄 * listₛ 𝔄)%ST;𝔄]) _ _ 
            (fn<α>(∅; &uniq{α} (vec_ty ty), ty) → ()) +[_; _] _ _ _ _ _ 
            (λ p '(-[Φ; a; b]), Φ p -[a; b]) $! _  _ -[vπ;aπ]
             with "LFT TIME PROPH UNIQ E Na L C [] [Obs]"). apply vec_push_type.
            admit.
            admit.
        Unshelve.
             [$] [Obs]").

        
        
        rewrite /=. rewrite -shift_loc_assoc -!heap_mapsto_vec_cons.
            iDestruct "↦tys" as (?) "(% & ↦tl & ↦vec)".

        }
        rewrite /push. wp_let. wp_if. case tag.
        {  iDestruct "↦tys" as "(Z & ↦vec)". iDestruct "↦vec" as (tl) "(% & ↦tl)".
            set vπ' := λ π, (lapply (vsnoc aπl aπ) π, π ξ).
            wp_op. wp_read. wp_let. wp_op. wp_op. wp_if. case_eq (bool_decide (len + 1 ≤ n)%Z) => ?.
            { 
                rewrite tctx_hasty_val. iDestruct "x" as ([|dx]) "[⧖x x]"=>//. case x as [[|x|]|]=>//.

                wp_op. wp_op. wp_op. wp_bind (_ <-{_} !_)%E.
                (* move: (lookup_lt_is_Some_2 aπl len) => [lia|]. *)
                assert (length tl = ty_size ty + (n - len) * ty_size ty) by admit.
                move: {H1}(app_length_ex tl _ _ H1)=> [vl'[?[->[Len ?]]]].
                rewrite heap_mapsto_vec_app shift_loc_assoc_nat Len -Nat2Z.inj_mul.
                iDestruct "↦tl" as "[↦ ↦tl]".
                iDestruct "x" as "[(%& ↦x & ty) †x]".
                iDestruct (ty_size_eq with "ty") as %Sz. rewrite freeable_sz_full.
                iApply (wp_memcpy with "[$↦ $↦x]") ; [lia..|].
                iIntros "!> [↦ ↦x]". wp_seq. wp_op. wp_op. wp_write.

                iMod ("ToBor" $! (∃ (vπ' : proph _) d', (v' ↦∗: (smallvec n ty).(ty_own) vπ' d' tid) ∗ .PC[ξ] vπ' d' ∗ ⧖ (S d'))%I with "[] []") as "[? tok]".
                { admit. } { admit. }
                iMod ("ToL" with "tok L") as "L".
                (* wp_bind (new _). *)
                (* iApply wp_new. done. done. iIntros "!>" (?) "[†' ↦']". wp_let. *)
                iApply (type_type +[#v' ◁ &uniq{α} (smallvec n ty)] -[vπ'] with "[] LFT TIME PROPH UNIQ E Na L C [-] []").
                - iApply type_new; [done|]. intro_subst.
                iApply type_jump; [solve_typing|solve_extract|solve_typing].
                -  rewrite/= right_id (tctx_hasty_val #_). iExists _.
                iFrame "⧖u LftIn". iExists _, _. rewrite /uniq_body.
                iFrame.
                (* rewrite (proof_irrel (@prval_to_inh (listₛ 𝔄) (fst ∘ vπ'))
                (@prval_to_inh (listₛ 𝔄) (fst ∘ vπ))). by iFrame. *)
                admit.
                - iApply proph_obs_impl;[|done] => π //=.
                move: (equal_f Eq1 π) (equal_f Eq2 π)=>/=. case (vπ π)=>/= ??->-> Imp Eq.
                apply Imp. move: Eq. by rewrite vec_to_list_snoc lapply_app.
            }
            { wp_op. wp_op. wp_write. wp_write.
                iApply ( "push" with "[] ToBor"). admit.

            }
        
        
        
        }
        { iApply ("push" with "[] ToBor"). admit.
        } 
            rewrite /=. rewrite -shift_loc_assoc -!heap_mapsto_vec_cons.
            iDestruct "↦tys" as (?) "(% & ↦tl & ↦vec)".
            iMod ("ToBor" $! (∃ (vπ' : proph _) d', ((v' +ₗ 1) ↦∗: (vec_ty ty).(ty_own) vπ' d' tid) ∗ .PC[ξ] vπ' d' ∗ ⧖ (S d'))%I with "[↦₀ ↦tl] [↦v ↦vec Pc ]") as "[o tok]".
            - iIntros "!> Hvec". iDestruct "Hvec" as (vπ' d') "(Hvals & ? & ?)".
                iExists vπ', d'. iFrame. iDestruct "Hvals" as (vl) "(>v1 & Hvec)".
                case d' as [|d]=>//; [admit|]. (*trivial false in left case*)
                iModIntro. iNext. (*provs wrong, forgot how to eliminate modalities *)
                iDestruct "Hvec" as (l' len' ex' aπl') "([-> %] & ?)".
                iCombine "↦₀ v1" as "v0".
                rewrite -heap_mapsto_vec_cons.
                iCombine "v0 ↦tl" as "v0".
                rewrite -heap_mapsto_vec_app.
                iExists _. iFrame. 
                iExists false, l', len', ex', _, aπl'.
                simpl. iFrame. done.
            - iExists (fst ∘ vπ), (S du). iFrame "# Pc".
                iDestruct "↦vec" as "(? & e & ?)".
                iDestruct "e" as (?) "?".
                iExists _. iFrame. simpl.
                iExists l, len, ex, aπl. iFrame. iSplitR;[done|]. iExists vl. done.
            - iMod ("ToL" with "tok L") as "L".
                iAssert (tctx_elt_interp tid (#v' +ₗ #1 ◁ &uniq{α} (vec_ty ty)) vπ ) with "[o ⧖u Vo]" as "te".
                { iExists #(v' +ₗ 1),( S (S du)).
                  iFrame "# ∗". iSplitR;[done|].
                  iExists (S du), ξi. rewrite /uniq_body. iFrame. iSplitR; [done|].
                  subst ξ. simpl.
                  admit.
                 }
               rewrite -/(tctx_interp _ +[_ ◁ &uniq{_} (vec_ty _)] -[vπ]).
               iApply (type_val (ℭ := ()) (𝔅l := [(listₛ 𝔄 * listₛ 𝔄)%ST;𝔄]) _ _ (fn<α>(∅; &uniq{α} (vec_ty ty), ty) → ()) +[_; _] _ _ _ _ _ (λ p '(-[Φ; a; b]), Φ p -[a; b]) $! _  _ -[vπ;aπ] with "LFT TIME PROPH UNIQ E Na L C [$] [Obs]").
               apply vec_push_type. simpl. iExact "Obs".
               
               Unshelve.
               intro_subst. via_tr_impl.

               iApply type_new; [done|]. intro_subst.
               iApply type_assign.
               solve_typing.
               solve_typing.
               solve_typing.
               iApply (type_letcall α);[solve_typing|solve_extract|solve_typing|..]. intro_subst.
               iApply type_jump. solve_typing. solve_extract. solve_typing. 
                move => ? [? [? [? []]]] //=.
            }
        }
        
        wp_read.
End smallvec_push.