From iris.bi Require Import fractional.
From iris.proofmode Require Import tactics.
From lrust.lang Require Import proofmode.
From lrust.typing Require Export uniq_bor shr_bor own.
From lrust.typing Require Import lft_contexts type_context programs.
Set Default Proof Using "Type".

(** The rules for borrowing and derferencing borrowed non-Copy pointers are in
  a separate file so make sure that own.v and uniq_bor.v can be compiled
  concurrently. *)

Section borrow.
  Context `{typeG Σ}.

  Lemma tctx_borrow E L p n ty κ :
    tctx_incl E L [p ◁ own_ptr n ty] [p ◁ &uniq{κ}ty; p ◁{κ} own_ptr n ty].
  Proof.
    iIntros (tid ?)  "#LFT _ $ [H _]".
    iDestruct "H" as ([[]|]) "[% Hown]"; try done. iDestruct "Hown" as "[Hmt ?]".
    iMod (bor_create with "LFT Hmt") as "[Hbor Hext]". done.
    iModIntro. rewrite /tctx_interp /=. iSplitL "Hbor"; last iSplit; last done.
    - iExists _. auto.
    - iExists _. iSplit. done. by iFrame.
  Qed.

  Lemma tctx_share E L p κ ty :
    lctx_lft_alive E L κ → tctx_incl E L [p ◁ &uniq{κ}ty] [p ◁ &shr{κ}ty].
  Proof.
    iIntros (Hκ ??) "#LFT #HE HL Huniq".
    iMod (Hκ with "HE HL") as (q) "[Htok Hclose]"; [try done..|].
    rewrite !tctx_interp_singleton /=.
    iDestruct "Huniq" as ([[]|]) "[% Huniq]"; try done.
    iMod (ty.(ty_share) with "LFT Huniq Htok") as "[#Hown Htok]"; [solve_ndisj|].
    iMod ("Hclose" with "Htok") as "[$ $]". iExists _.
    iFrame "%∗".
    rewrite /=.
    (*iIntros "!> !>" (κ') "#Hκ'".*)
    iApply "Hown".
  Qed.

  (* When sharing during extraction, we do the (arbitrary) choice of
     sharing at the lifetime requested (κ). In some cases, we could
     actually desire a longer lifetime and then use subtyping, because
     then we get, in the environment, a shared borrow at this longer
     lifetime.

     In the case the user wants to do the sharing at a longer
     lifetime, she has to manually perform the extraction herself at
     the desired lifetime. *)
  Lemma tctx_extract_hasty_share E L p ty ty' κ κ' T :
    lctx_lft_alive E L κ → lctx_lft_incl E L κ κ' → subtype E L ty' ty →
    tctx_extract_hasty E L p (&shr{κ}ty) ((p ◁ &uniq{κ'}ty')::T)
                       ((p ◁ &shr{κ}ty')::(p ◁{κ} &uniq{κ'}ty')::T).
  Proof.
    intros. apply (tctx_incl_frame_r _ [_] [_;_;_]).
    rewrite tctx_reborrow_uniq //. apply (tctx_incl_frame_r _ [_] [_;_]).
    rewrite tctx_share // {1}copy_tctx_incl.
    by apply (tctx_incl_frame_r _ [_] [_]), subtype_tctx_incl, shr_mono'.
  Qed.

  Lemma tctx_extract_hasty_share_samelft E L p ty ty' κ T :
    lctx_lft_alive E L κ → subtype E L ty' ty →
    tctx_extract_hasty E L p (&shr{κ}ty) ((p ◁ &uniq{κ}ty')::T)
                                         ((p ◁ &shr{κ}ty')::T).
  Proof.
    intros. apply (tctx_incl_frame_r _ [_] [_;_]).
    rewrite tctx_share // {1}copy_tctx_incl.
    by apply (tctx_incl_frame_r _ [_] [_]), subtype_tctx_incl, shr_mono'.
  Qed.

  Lemma tctx_extract_hasty_borrow E L p n ty ty' κ T :
    subtype E L ty' ty →
    tctx_extract_hasty E L p (&uniq{κ}ty) ((p ◁ own_ptr n ty')::T)
                       ((p ◁{κ} own_ptr n ty)::T).
  Proof.
    intros. apply (tctx_incl_frame_r _ [_] [_;_]). rewrite subtype_tctx_incl.
    by apply tctx_borrow. by f_equiv.
  Qed.

  (* See the comment above [tctx_extract_hasty_share]. *)
  Lemma tctx_extract_hasty_borrow_share E L p ty ty' κ n T :
    lctx_lft_alive E L κ → subtype E L ty' ty →
    tctx_extract_hasty E L p (&shr{κ}ty) ((p ◁ own_ptr n ty')::T)
                       ((p ◁ &shr{κ}ty')::(p ◁{κ} own_ptr n ty')::T).
  Proof.
    intros. apply (tctx_incl_frame_r _ [_] [_;_;_]). rewrite ->tctx_borrow.
    apply (tctx_incl_frame_r _ [_] [_;_]). rewrite ->tctx_share; solve_typing.
  Qed.

  Lemma type_deref_uniq_own_instr {E L} κ p n ty :
    lctx_lft_alive E L κ →
    typed_instruction_ty E L [p ◁ &uniq{κ}(own_ptr n ty)] (!p) (&uniq{κ} ty).
  Proof.
    iIntros (Hκ tid) "#LFT HE $ HL Hp".
    rewrite tctx_interp_singleton.
    iMod (Hκ with "HE HL") as (q) "[Htok Hclose]"; first solve_ndisj.
    wp_apply (wp_hasty with "Hp"). iIntros ([[]|]) "_ Hown"; try done.
    iMod (bor_acc_cons with "LFT Hown Htok") as "[H↦ Hclose']". done.
    iDestruct "H↦" as ([|[[|l'|]|][]]) "[>H↦ Hown]"; try iDestruct "Hown" as ">[]".
      iDestruct "Hown" as "[Hown H†]". rewrite heap_mapsto_vec_singleton -wp_fupd. wp_read.
    iMod ("Hclose'" $! (l↦#l' ∗ freeable_sz n (ty_size ty) l' ∗ _)%I
          with "[] [H↦ Hown H†]") as "[Hbor Htok]"; last 1 first.
    - iMod (bor_sep with "LFT Hbor") as "[_ Hbor]". done.
      iMod (bor_sep with "LFT Hbor") as "[_ Hbor]". done.
      iMod ("Hclose" with "Htok") as "($ & $)".
      by rewrite tctx_interp_singleton tctx_hasty_val' //=.
    - iIntros "!>(?&?&?)!>". iNext. iExists _.
      rewrite -heap_mapsto_vec_singleton. iFrame. by iFrame.
    - iFrame.
  Qed.

  Lemma type_deref_uniq_own {E L} κ x p e n ty C T T' :
    Closed (x :b: []) e →
    tctx_extract_hasty E L p (&uniq{κ}(own_ptr n ty)) T T' →
    lctx_lft_alive E L κ →
    (∀ (v:val), typed_body E L C ((v ◁ &uniq{κ}ty) :: T') (subst' x v e)) -∗
    typed_body E L C T (let: x := !p in e).
  Proof. iIntros. iApply type_let; [by apply type_deref_uniq_own_instr|solve_typing|done]. Qed.

  Lemma type_deref_shr_own_instr {E L} κ p n ty :
    lctx_lft_alive E L κ →
    typed_instruction_ty E L [p ◁ &shr{κ}(own_ptr n ty)] (!p) (&shr{κ} ty).
  Proof.
    iIntros (Hκ tid) "#LFT HE $ HL Hp".
    rewrite tctx_interp_singleton.
    iMod (Hκ with "HE HL") as (q) "[[Htok1 Htok2] Hclose]"; first solve_ndisj.
    wp_apply (wp_hasty with "Hp"). iIntros ([[]|]) "_ Hown"; try done.
    iDestruct "Hown" as (l') "#[H↦b #Hown]".
    iMod (frac_bor_acc with "LFT H↦b Htok1") as (q''') "[>H↦ Hclose']". done.
    iApply (wp_step_fupd _ _ (_∖_) with "[Hown Htok2]"); try done.
    - iApply ("Hown" with "[%] Htok2"); first solve_ndisj.
    - iApply wp_fupd. wp_read. iIntros "!>[#Hshr Htok2]".
      iMod ("Hclose'" with "[H↦]") as "Htok1"; first by auto.
      iMod ("Hclose" with "[Htok1 Htok2]") as "($ & $)"; first by iFrame.
      rewrite tctx_interp_singleton tctx_hasty_val' //. auto.
  Qed.

  Lemma type_deref_shr_own {E L} κ x p e n ty C T T' :
    Closed (x :b: []) e →
    tctx_extract_hasty E L p (&shr{κ}(own_ptr n ty)) T T' →
    lctx_lft_alive E L κ →
    (∀ (v:val), typed_body E L C ((v ◁ &shr{κ} ty) :: T') (subst' x v e)) -∗
    typed_body E L C T (let: x := !p in e).
  Proof. iIntros. iApply type_let; [by apply type_deref_shr_own_instr|solve_typing|done]. Qed.

  Lemma type_deref_uniq_uniq_instr {E L} κ κ' p ty :
    lctx_lft_alive E L κ → lctx_lft_incl E L κ κ' →
    typed_instruction_ty E L [p ◁ &uniq{κ}(&uniq{κ'}ty)] (!p) (&uniq{κ} ty).
  Proof.
    iIntros (Hκ Hincl tid) "#LFT #HE $ HL Hp".
    rewrite tctx_interp_singleton.
    iDestruct (Hincl with "HL HE") as "%".
    iMod (Hκ with "HE HL") as (q) "[Htok Hclose]"; first solve_ndisj.
    wp_apply (wp_hasty with "Hp"). iIntros ([[]|]) "_ Hown"; try done.
    iMod (bor_exists with "LFT Hown") as (vl) "Hbor". done.
    iMod (bor_sep with "LFT Hbor") as "[H↦ Hbor]". done.
    destruct vl as [|[[]|][]];
      try by iMod (bor_persistent with "LFT Hbor Htok") as "[>[] _]".
    iMod (bor_acc with "LFT H↦ Htok") as "[>H↦ Hclose']". done.
    rewrite heap_mapsto_vec_singleton.
    iMod (bor_unnest with "LFT Hbor") as "Hbor"; [done|].
    iApply wp_fupd. wp_read.
    iMod ("Hclose'" with "[H↦]") as "[H↦ Htok]"; first by auto.
    iMod ("Hclose" with "Htok") as "($ & $)".
    rewrite tctx_interp_singleton tctx_hasty_val' //.
    iApply (bor_shorten with "[] Hbor").
    iApply lft_incl_glb. by iApply lft_incl_syntactic_semantic. iApply lft_incl_refl.
  Qed.

  Lemma type_deref_uniq_uniq {E L} κ κ' x p e ty C T T' :
    Closed (x :b: []) e →
    tctx_extract_hasty E L p (&uniq{κ}(&uniq{κ'}ty))%T T T' →
    lctx_lft_alive E L κ → lctx_lft_incl E L κ κ' →
    (∀ (v:val), typed_body E L C ((v ◁ &uniq{κ}ty) :: T') (subst' x v e)) -∗
    typed_body E L C T (let: x := !p in e).
  Proof. iIntros. iApply type_let; [by apply type_deref_uniq_uniq_instr|solve_typing|done]. Qed.

  Lemma foo' (PROP : bi) (P Q R : PROP) : Persistent R → Affine R → R -∗ (P -∗ R -∗ Q ∗ R) -∗ R ∗ (P -∗ Q).
  Proof.
    clear.
    iIntros (HR HR').
    iIntros "R H".
    iSplit; first done.
    iIntros "P".
    iSpecialize ("H" with "P R").
    iDestruct "H" as "[H1 H2]".
    iFrame.
  Qed.

  Lemma type_deref_shr_uniq_instr {E L} κ κ' p ty :
    lctx_lft_alive E L κ → lctx_lft_incl E L κ κ' →
    typed_instruction_ty E L [p ◁ &shr{κ}(&uniq{κ'}ty)] (!p) (&shr{κ}ty).
  Proof.
    iIntros (Hκ Hincl tid) "#LFT HE $ HL Hp". rewrite tctx_interp_singleton.
    iDestruct (Hincl with "HL HE") as "%". (*#Hincl*)
    iMod (Hκ with "HE HL") as (q) "[[Htok1 Htok2] Hclose]"; first solve_ndisj.
    wp_apply (wp_hasty with "Hp"). iIntros ([[]|]) "_ Hshr"; try done.
    iDestruct "Hshr" as (l') "[H↦ Hown]".
    iMod (frac_bor_acc with "LFT H↦ Htok1") as (q'') "[>H↦ Hclose']". done.
    (* iAssert (κ ⊑ κ' ⊓ κ)%I as "#Hincl'".
    { iApply (lft_incl_glb with "Hincl []"). iApply lft_incl_refl. } *)
    iMod (lft_incl_acc with "[] Htok2") as (q2) "[Htok2 Hclose'']"; first solve_ndisj.
    (* admit. *)
    iApply lft_incl_glb.
    by iApply lft_incl_syntactic_semantic.
    iApply lft_incl_refl.
    iApply (wp_step_fupd _ _ (_∖_) with "[Hown Htok2]"); try done.
    - iApply ("Hown" with "[%] Htok2"); first solve_ndisj.
    - iApply wp_fupd. wp_read. iIntros "!>[#Hshr Htok2]".
      iMod ("Hclose''" with "Htok2") as "Htok2".
      iMod ("Hclose'" with "[H↦]") as "Htok1"; first by auto.
      iMod ("Hclose" with "[Htok1 Htok2]") as "($ & $)"; first by iFrame.
      rewrite tctx_interp_singleton tctx_hasty_val' //.
      (*by iApply (ty_shr_mono with "Hincl' Hshr").*)
      iApply ty_shr_mono; last done.
      iApply lft_incl_glb; last by iApply lft_incl_refl.
      by iApply lft_incl_syntactic_semantic.
      (*iApply (ty_shr_mono (*_ _ _ _ _ 1*) with "Hshr").
      apply lft_syntactic_intersect_mono; first done.
      apply lft_incl_syntactic_refl.*)


    (*assert (∃ κ'', κ = κ'' ⊓ κ') as Hincl' by admit.
    destruct Hincl' as [κ'' Hincl'].
    iDestruct (Hincl with "HL HE") as "%".
    (*rewrite /tctx_interp /tctx_elt_interp.
    iMod (Hκ with "HE HL") as (q) "[[Htok1 Htok2] Hclose]"; first solve_ndisj.*)
    wp_apply (wp_hasty with "Hp"). iIntros ([[]|]) "% Hshr"; try done.
    iDestruct "Hshr" as (l') "[#H↦ #Hown]".

    (*iMod (frac_bor_acc with "LFT H↦ [Htok1]") as (q'') "[>H↦ Hclose']". done.
-    iAssert (κ ⊑ κ' ⊓ κ)%I as "#Hincl'".
-    { iApply (lft_incl_glb with "Hincl []"). iApply lft_incl_refl. }
-    iMod (lft_incl_acc with "Hincl' Htok2") as (q2) "[Htok2 Hclose'']"; first solve_ndisj.*)

    (*iApply (wp_step_fupd _ _ (_∖_) with "[Hown Htok2]"); try done.

    iDestruct "Hshr" as (l') "[#H↦ #Hown]".*)
    setoid_rewrite <- lft_tok_sep.
    (* rewrite /frac_bor. *)
    assert (ty_shr ty κ tid l' -∗ ty_shr ty (κ' ⊓ κ) tid l').
    { iIntros "H1".
      iApply ty_shr_mono.
      apply lft_syntactic_intersect_mono.
      apply lft_incl_syntactic_static.
      apply lft_incl_syntactic_refl.
        by rewrite left_id. }
    
    
    iAssert (∀ (F : coPset) (q : Qp),
             ⌜↑shrN ∪ lftE ⊆ F⌝
             -∗ (q).[κ'] ∗ (q).[κ]
                ={F,F ∖ ↑shrN}▷=∗ ty_shr ty κ'' tid l' ∗ (q).[κ'] ∗ (q).[κ])%I as "Hown'".
    { iIntros (F q Hshr) "Hκκ'".
      iSpecialize ("Hown" $! F q Hshr with "[Hκκ']"); first done.
      rewrite ty_shr_mono; last first.
      assert (∃ κ0, κ0 ⊑₀ κ ∧ κ0 ⊑₀ κ') . ⊓ κ'' ⊑₀ κ' ⊓ κ'') by admit. (*∨ κ'' ⊑₀ κ') by admit.*)
      assert (κ ⊓ κ'' ⊑₀ κ' ⊓ κ'') by admit. (*∨ κ'' ⊑₀ κ') by admit.*)
      (* k = k'' * k' → ∃ κ0, k * k'' = k' * k'' * k0; yes, let k0 = k'', then
      κ * k'' = κ'' * k' * κ'', *)
      apply (lft_incl_syntactic_trans _ (κ ⊓ κ'')).
      assert (κ ⊑₀ κ'' ⊓ κ'' ∨ κ ⊑₀ κ' ⊓ κ') by admit. (*∨ κ'' ⊑₀ κ') by admit.*)
      destruct H2.

      apply H2.

      apply lft_syntactic_intersect_mono.
      
      apply H0.
      apply lft_incl_syntactic_refl.
      assert (κ ⊑₀ κ'') by admit.
      apply (lft_incl_syntactic_trans _ _ κ).
      apply H2.
      rewrite (comm _ κ' κ'').
        by rewrite -Hincl'. }
    iMod (Hκ with "HE HL") as (q) "[Htok Hclose]"; first solve_ndisj.
    iDestruct "Htok" as "[Htok1 Htok2]".
    rewrite {8}Hincl' -lft_tok_sep.
    iDestruct "Htok1" as "[Htok1' Htok1]".
(*-    iDestruct "Hshr" as (l') "[H↦ Hown]".
-    iMod (frac_bor_acc with "LFT H↦ Htok1") as (q'') "[>H↦ Hclose']". done.
-    iAssert (κ ⊑ κ' ⊓ κ)%I as "#Hincl'".
-    { iApply (lft_incl_glb with "Hincl []"). iApply lft_incl_refl. }
-    iMod (lft_incl_acc with "Hincl' Htok2") as (q2) "[Htok2 Hclose'']"; first solve_ndisj.*)
    iAssert (&frac{κ''} (λ q' : Qp, l ↦{q'} #l'))%I as "#H↦''".
    { iApply frac_bor_shorten.
      iApply lft_incl_syntactic_semantic.
      assert (κ'' ⊑₀ κ) by admit.
      apply H2.
      done. }
    iMod (frac_bor_acc with "LFT H↦'' Htok1'") as (q'') "[>H↦' Hclose']"; first done.
    (*iMod (frac_bor_acc with "LFT H↦ Htok2 []") as (q'') "[>H↦ Hclose']". done.*)
    iApply (wp_step_fupd _ _ (_∖_) with "[Hown' Htok1 Htok2]"); [done| done | | ].
    - (*iDestruct "Htok2" as "[Htok2' Htok2]".*)
      iApply ("Hown'" with "[] [Htok1 Htok2]"); first solve_ndisj.
      iFrame.
    - iApply wp_fupd. wp_read. iIntros "!>[#Hshr Htok2]".
      iMod ("Hclose'" with "[H↦']") as "Htok1"; first by auto.
      iCombine "Htok1" "Htok2" as "Htok".
      rewrite assoc lft_tok_sep -Hincl'.
      iDestruct "Htok" as "[Htok1 Htok2]".
      iCombine "Htok1" "Htok2" as "Htok".
      iMod ("Hclose" with "Htok").
      iFrame.
      rewrite tctx_interp_singleton tctx_hasty_val' //.
      done.
      (* by iApply (ty_shr_mono with "[] Hshr").*)



     
      iMod ("Hclose''" with "Htok2") as "Htok2".

      rewrite -lft_tok_sep.
      iDestruct "Htok2" as "[Htok2 Htok2']".
      (* iMod ("Hclose''" with "Htok2'") as "Htok2". *)
      iMod ("Hclose'" with "[H↦'']") as "Htok1"; first by auto.
      iMod ("Hclose" with "[Htok1 Htok2 Htok2']") as "($ & $)".
      iCombine "Htok2" "Htok2'" as "Htok2".
      rewrite lft_tok_sep.
      iCombine "Htok1" "Htok2" as "Htok".
      rewrite -lft_tok_sep.
 
      rewrite /=.
      simpl in *.
      wp_read. iIntros "!>[#Hshr Htok2]".


    iMod (lft_incl_acc with "[] Htok2") as (q2) "[Htok2 Hclose']"; first solve_ndisj.
    iApply lft_incl_syntactic_semantic.
    rewrite {1}Hincl'.
    apply lft_incl_syntactic_refl.
    (* assert (κ ⊑₀ κ'' ⊓ κ') by apply Hincl. *)

    
    iApply (wp_step_fupd _ _ (_∖_) with "[Hown' Htok2]"); [done| done | | ].
    - (*iDestruct "Htok2" as "[Htok2 Htok2']".
      rewrite {8}Hincl'.
      rewrite -lft_tok_sep.
      iDestruct "Htok2'" as "[Htok2' Htok2'']".
      iApply ("Hown" with "[%] [Htok2 Htok2'']"); first solve_ndisj.
      rewrite -lft_tok_sep. *)
      iDestruct "Htok2" as "[Htok2' Htok2]".
      iApply ("Hown'" with "[] [Htok2]"); first solve_ndisj.
      admit.
    - iApply wp_fupd. wp_read. iIntros "!>[#Hshr Htok2]".
      rewrite -lft_tok_sep.
      iDestruct "Htok2" as "[Htok2 Htok2']".
      (* iMod ("Hclose''" with "Htok2'") as "Htok2". *)
      iMod ("Hclose'" with "[H↦'']") as "Htok1"; first by auto.
      iMod ("Hclose" with "[Htok1 Htok2 Htok2']") as "($ & $)".
      iCombine "Htok2" "Htok2'" as "Htok2".
      rewrite lft_tok_sep.
      iCombine "Htok1" "Htok2" as "Htok".
      rewrite -lft_tok_sep.
      (* by iFrame. *)
      admit.
      rewrite tctx_interp_singleton tctx_hasty_val' //.
      rewrite /=.
      iApply ety_shr_mono.
      (* iAssert (κ' ). *)
      iApply (ty_shr_mono with "[] Hshr").
      { rewrite -lft_intersect_incl_r.
%
    - (*iDestruct "Htok2" as "[Htok2 Htok2']".
      rewrite {8}Hincl'.
      rewrite -lft_tok_sep.
      iDestruct "Htok2'" as "[Htok2' Htok2'']".
      iApply ("Hown" with "[%] [Htok2 Htok2'']"); first solve_ndisj.
      rewrite -lft_tok_sep. *)
      iApply ("Hown'" with "[] [Htok2]"); first solve_ndisj.


      iApply "Hown'".
      iIntros "!>".
      done.

    iMod (frac_bor_acc with "LFT H↦ Htok1") as (q'') "[>H↦ Hclose']"; first done.

      
      iFrame.
      iMod "Hown".
      iApply "Hown".
      done.
      rewrite /=.

       iMod ("Hown" with "[]").
      iMod (frac_bor_acc with  fi"LFT H↦") as (q'') "[>H↦'' Hclose']"; first done.
      
      rewrite ty_shr_mono; las t first.
      apply lft_syntactic_intersect_mono.
      apply H0.
      apply H0.
      apply Hincl'.
      apply lft_incl_syntactic_refl.
      apply lft_incl_syntactic_static.

      iRewrite H1.
      rewrite -H1.
      done.
      iApply "Hown".
      iS
      iApply "Hown".
      iFrame.
      iSplitR; last first.
      "Hq".
      iFrame.
      iApply (bi.sep_intro_emp_valid_l).
   with "[Hown]").
      iSpecialize ("Hown" $! F q Hshr).
      iApply step_fupd_intro; first solve_ndisj.
      rewrite -step_fupd_intro.
      ; last solve_ndisj.
      
      iIntros ">".
      iApply (fupd_mask_frame_acc with "[Hown]"); try solve_ndisj.

      iApply "Hown".
      iApply fupd_elim; first done.
      iApply "Hown".
      iMod ("Hown" with "[]").
      iMod "Hown".
      iDestruct "Hown" as "!> ".
      iMod "Hown".
      iApply step_fupd_plain.
      iSplit.
      with with 
      iFrame.
      iMod (fpd
      iMod ("Hown" with "[Hq]").
      iApply "Hown".
      ; try solve_ndisj.
      iFrame.
      iRewrite "Hown"
      iApply "Hown".
      rewrite fupd_frame_r.
      rewrite fupd_mono.
      iFrame "#".
      iApply "Hown".
      iFrame.
      rewrite fupd_mono.
      iApply "Hown".
      iFrame
        "#".
      iApply "Hown".
      iFrame "[# Hown]".
      rewrite fupd_upd.
      Set Printing All.
      rewrite wp_fupd.
      iAssert ((q).[κ'] ∗ (q).[κ] ={F,F ∖ ↑shrN}▷=∗ ty_shr ty (κ' ⊓ κ) tid l' ∗ (q).[κ'] ∗ (q).[κ]).
      iDestruct ("Hown" with "[$Hq]") as "Hown'".
      iMod "Hown" as ">[]".
      iApply "Hown".
      iIntros "!>".
      iFrame "{$Hown}".
      iApply "Hown".
      iFrame.
      iMod "Hown".
      
      iMod ("Hown" with "Hq").
      iFrame.
      iApply "Hown".
      rewrite H1.
      iApply "Hown".
      iPoseProof ("Hown" Hshr as "Hown'".
      iSpecialize "Hown" Hshr.
      specialize ("Hown" with 

    iRewrite -H1.
    setoid_rewrite <- H1.
      apply H0.

    }
      
    rewrite /ty_shr.
    rewrite /=.
    rewrite Hincl'.
    rewrite {1}/frac_bor.
    rewrite lft_incl_mono.
    rewrite lft_incl_glb.
    setoid_rewrite <- fractional.
    rewrite -
    setoid_rewrite <- Hincl.

    rewrite /=.
    rewrite /ty_own /=.

    (*iMod (Hκ with "HE HL") as (q) "[Htok Hclose]"; first solve_ndisj.*)
    iMod (Hκ with "HE HL") as (q) "[[Htok1 Htok2] Hclose]"; first solve_ndisj.
    (* iAssert ((q / 2).[κ] ∗ (q / 2).[κ])%I with "[Htok1 Htok2]" as "Htok"; first by iFrame.
    rewrite lft_tok_sep.
    iDestruct "Htok" as "[Htok1 Htok2]". *)
    wp_apply (wp_hasty with "Hp"). iIntros ([[]|]) "_ Hshr"; try done.
    iDestruct "Hshr" as (l') "[#H↦ Hown]".
    (* iPoseProof (frac_bor_shorten _ (κ ⊓ κ) with "[] H↦") as "H↦".
    { rewrite -{3}(right_id _ _ κ).
      iApply lft_intersect_mono; [iApply lft_incl_refl | iApply lft_incl_static]. } *)
    (* ∃ k', k * k = k * k' **)
    (* iAssert (&frac{κ})
    iIntros "Hκκ' H". iDestruct "H" as (γ κ0) "[#H⊑ ?]". iExists γ, κ0. iFrame.
    iApply (lft_incl_trans with "Hκκ' []"). auto. *)
    iAssert (&frac{κ ⊓ κ'} ((λ q' : Qp, l ↦{q'} #l')))%I as "H↦'".
    { rewrite /frac_bor.
      iDestruct "H↦" as (γ κ0) "[#H⊑ #H]".
      iExists γ, κ0.
      iFrame "#".
      iApply (lft_incl_trans _ κ). 
      by rewrite -lft_intersect_incl_l.
      done. }
    (*rewrite fractional.*)
    (* rewrite {1}Hincl'. *)
    iMod (frac_bor_acc with "LFT H↦ Htok1") as (q'') "[>H↦'' Hclose']"; first done.
    (* iAssert (κ ⊓ κ ⊑ κ' ⊓ κ)%I as "#Hincl'".
    { iApply lft_intersect_mono. by iApply lft_incl_syntactic_semantic. iApply lft_incl_refl. }*)
    iAssert (κ ⊑ κ)%I as "#Hincl'".
    { (*by iApply lft_incl_syntactic_semantic.*)by iApply lft_incl_refl. }
    (* iAssert (κ ⊓ κ ⊑ κ')%I as "#Hincl'".
    { iApply lft_incl_trans. iApply lft_intersect_mono. iApply lft_incl_refl. iApply lft_incl_static. rewrite right_id. by iApply lft_incl_syntactic_semantic. } *)

    (* iAssert (κ ⊓ κ ⊑ κ')%I as "#Hincl".
    { iApply lft_incl_trans. iApply lft_intersect_mono. iApply lft_incl_refl. iApply lft_incl_static. rewrite right_id. by iApply lft_incl_syntactic_semantic. } *)
    iApply (wp_step_fupd _ _ (_∖_) with "[Hown Htok2]"); try done.
    - 
      iDestruct "Htok2" as "[Htok2 Htok2']".
      rewrite {8}Hincl'.
      rewrite -lft_tok_sep.
      iDestruct "Htok2'" as "[Htok2' Htok2'']".
      iApply ("Hown" with "[%] [Htok2 Htok2'']"); first solve_ndisj.
      rewrite -lft_tok_sep.
      iFrame.
    - iApply wp_fupd. wp_read. iIntros "!>[#Hshr Htok2]".
      rewrite -lft_tok_sep.
      iDestruct "Htok2" as "[Htok2 Htok2']".
      (* iMod ("Hclose''" with "Htok2'") as "Htok2". *)
      iMod ("Hclose'" with "[H↦'']") as "Htok1"; first by auto.
      iMod ("Hclose" with "[Htok1 Htok2 Htok2']") as "($ & $)".
      iCombine "Htok2" "Htok2'" as "Htok2".
      rewrite lft_tok_sep.
      iCombine "Htok1" "Htok2" as "Htok".
      rewrite -lft_tok_sep.
      (* by iFrame. *)
      admit.
      rewrite tctx_interp_singleton tctx_hasty_val' //.
      rewrite /=.
      iApply ety_shr_mono.
      (* iAssert (κ' ). *)
      iApply (ty_shr_mono with "[] Hshr").
      { rewrite -lft_intersect_incl_r.


    rewrite {2 4}Hincl'.
    rewrite -lft_tok_sep.
    iDestruct "Htok2" as "[Htok2 Htok2']".
    iMod (lft_incl_acc with "[Hincl'] Htok2") as (q2) "[Htok2 Hclose'']"; first solve_ndisj.
    iApply (wp_step_fupd _ _ (_∖_) with "[Hown Htok2]"); try done.
    - 
      iDestruct "Htok2" as "[Htok2 Htok2']".
      rewrite {8}Hincl'.
      rewrite -lft_tok_sep.
      iDestruct "Htok2'" as "[Htok2' Htok2'']".
      iApply ("Hown" with "[%] [Htok2 Htok2'']"); first solve_ndisj.
      rewrite -lft_tok_sep.
      iFrame.
    - Iapply wp_fupd. wp_read. iIntros "!>[#Hshr Htok2]".
      rewrite -lft_tok_sep.
      iDestruct "Htok2" as "[Htok2 Htok2']".
      iMod ("Hclose''" with "Htok2'") as "Htok2".
      iMod ("Hclose'" with "[H↦]") as "Htok1"; first by auto.
      iMod ("Hclose" with "[Htok1 Htok2]") as "($ & $)".
      iCombine "Htok1" "Htok2" as "Htok".
      rewrite -lft_tok_sep.
      iDestruct "Htok" as "[Htok1 Htok2]".
      by iFrame.
      rewrite tctx_interp_singleton tctx_hasty_val' //.
      iAssert (κ' ).
      iApply (ty_shr_mono with "[Hincl Hincl'] Hshr").*)
  Qed.

  Lemma type_deref_shr_uniq {E L} κ κ' x p e ty C T T' :
    Closed (x :b: []) e →
    tctx_extract_hasty E L p (&shr{κ}(&uniq{κ'}ty))%T T T' →
    lctx_lft_alive E L κ → lctx_lft_incl E L κ κ' →
    (∀ (v:val), typed_body E L C ((v ◁ &shr{κ}ty) :: T') (subst' x v e)) -∗
    typed_body E L C T (let: x := !p in e).
  Proof. iIntros. iApply type_let; [by apply type_deref_shr_uniq_instr|solve_typing|done]. Qed.
End borrow.

Hint Resolve tctx_extract_hasty_borrow tctx_extract_hasty_borrow_share
               | 10 : lrust_typing.
Hint Resolve tctx_extract_hasty_share | 10 : lrust_typing.
Hint Resolve tctx_extract_hasty_share_samelft | 9 : lrust_typing.
