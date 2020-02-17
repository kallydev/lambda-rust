From iris.proofmode Require Import tactics.
From lrust.typing Require Import typing lib.option.
From lrust.typing Require Import shr_bor.

(* Typing "problem case #3" from:
     http://smallcultfollowing.com/babysteps/blog/2016/04/27/non-lexical-lifetimes-introduction/

  Differences with the original implementation:

   We ignore dropping.
   We have to add a Copy bound on the key type.
   We do not support panic, hence we do not support option::unwrap. We use
   unwrap_or as a replacement.
*)

Section non_lexical.
  Context `{!typeG Σ} (HashMap K V : type)
          `{!TyWf hashmap, !TyWf K, !TyWf V, !Copy K}
          (defaultv get_mut insert: val).

  Hypothesis defaultv_type :
    typed_val defaultv (fn(∅) → V).

  Hypothesis get_mut_type :
    typed_val get_mut (fn(∀ '(α, β), ∅; &uniq{α} hashmap, &shr{β} K) →
                       option (&uniq{α} V)).

  Hypothesis insert_type :
    typed_val insert (fn(∀ α, ∅; &uniq{α} hashmap, K, V) → option V).

  (* Lemma lctx_equalize_lft qL κ1 κ2 `{!frac_borG Σ} :
    lft_ctx -∗ llctx_elt_interp (κ1 ⊑ₗ [κ2]%list) qL ={⊤}=∗
      elctx_elt_interp (κ1 ⊑ₑ κ2) ∗ elctx_elt_interp (κ2 ⊑ₑ κ1).
  *)

  (* Lemma lctx_equalize_lft qL κ1 κ2 κs qκs `{!frac_borG Σ} :
    lft_ctx -∗ llctx_elt_interp ((κ1,(qκs,κs)) ⊑ₗ [κ2]%list) qL ={⊤}=∗
      elctx_elt_interp (κ1 ⊑ₑ κ2) ∗ elctx_elt_interp (κ2 ⊑ₑ κ1). *)

  Lemma lctx_equalize_lft qL κ1 κ2 `{!frac_borG Σ} :
    lft_ctx -∗ llctx_elt_interp (κ1 ⊑ₗ [κ2]%list) qL ={⊤}=∗
      elctx_elt_interp (κ1.1 ⊑ₑ κ2) ∗ (*elctx_elt_interp (κ2 ⊑ₑ κ1.1)*)κ2 ⊑ κ1.1.
  Proof.
    iIntros "#LFT". iDestruct 1 as (κ) "(H & Hκ & Hκ' & _)"; simplify_eq/=.
    iDestruct "H" as %H. rewrite right_id -assoc in H.
    iMod (lft_eternalize with "Hκ") as "#Hincl".
    iMod (lft_eternalize with "Hκ'") as "#Hincl'".
    rewrite /elctx_elt_interp /=.
    iModIntro. rewrite H. iSplit.
    - iPureIntro. by apply lft_intersect_incl_syntactic_l.
    - iApply lft_incl_glb; first iApply lft_incl_refl.
      iApply lft_incl_glb; by (iApply lft_incl_trans; first iApply lft_incl_static).
  Qed.

  (*Lemma type_equivalize_lft (*p*) E L C (T : (*type*)tctx) (*(κ : lft)*) κ1 κ2 κs qκs e :
    typed_body ((κ1 ⊑ₑ κ2) :: (κ2 ⊑ₑ κ1) :: E) L C (*(&shr{κ} T)%T*)(*[p ◁ &uniq{κ2} T]*)T e →
    typed_body E (((κ1,(κs,qκs)) ⊑ₗ [κ2]) :: L) C (*(&shr{κ} T)%T*)(*[p ◁ &uniq{κ2} T]*)T e.
  Proof.
    iIntros (He tid) "#LFT #HE Htl [Hκ HL] HC HT".
    iApply (He with "LFT [Hκ HE] Htl HL HC HT").
  Qed.*)

  Lemma type_equivalize_lft' (*p*) E L C (T : (*type*)tctx) (*(κ : lft)*) κ1 κ2 κs qκs e :
    (κ2 ⊑ κ1 -∗ typed_body ((κ1 ⊑ₑ κ2) :: E) L C (*(&shr{κ} T)%T*)(*[p ◁ &uniq{κ2} T]*)T e) →
    typed_body E (((κ1,(κs,qκs)) ⊑ₗ [κ2]) :: L) C (*(&shr{κ} T)%T*)(*[p ◁ &uniq{κ2} T]*)T e.
  Proof.
    iIntros (He tid) "#LFT #HE Htl [Hκ HL] HC HT".
    iMod (lctx_equalize_lft with "LFT Hκ") as "[#Hκ1 #Hκ2]".
    rewrite /=.
    iApply (He with "Hκ2 LFT [Hκ1 HE] Htl HL HC HT").
    rewrite /elctx_interp /=. iFrame "∗#".
  Qed.

  Definition get_default : val :=
    funrec: <> ["map"; "key"] :=
      let: "get_mut" := get_mut in
      let: "map'" := !"map" in

      Newlft;;

      Newlft;;
      letalloc: "map0" <- "map'" in
      letalloc: "key0" <- "key" in
      letcall: "o" := "get_mut" ["map0"; "key0"]%E in
      Endlft;;
    withcont: "k":
      case: !"o" of
      [ (* None *)
        Endlft;;

        let: "insert" := insert in
        Newlft;;
        letalloc: "map0" <- "map'" in
        letalloc: "key0" <-{K.(ty_size)} !"key" in
        let: "defaultv" := defaultv in
        letcall: "default0" := "defaultv" [] in
        letcall: "old" := "insert" ["map0"; "key0"; "default0"]%E in
        Endlft;;
        delete [ #(option V).(ty_size); "old"];; (* We should drop here. *)

        Newlft;;
        letalloc: "map0" <- "map'" in
        letalloc: "key0" <- "key" in
        letcall: "r'" := "get_mut" ["map0"; "key0"]%E in
        Endlft;;
        let: "unwrap" := option_unwrap (&uniq{static}V) in
        letcall: "r" := "unwrap" ["r'"]%E in
        "k" ["r"];

        (* Some *)
        letalloc: "r" <-{1} !("o" +ₗ #1) in
        "k" ["r"]
      ]
    cont: "k" ["r"] :=
      delete [ #(option (&uniq{static}V)).(ty_size); "o"];;
      delete [ #1; "map"];; delete [ #K.(ty_size); "key"];; (* We should drop key here *)
      return: ["r"].

Definition tctx_incl' := 
λ (*(Σ : gFunctors) (H : typeG Σ) *)(E : elctx) (L : llctx) (T1 T2 : tctx),
  (∀ (tid : thread_id) (q2 : Qp),
    lft_ctx
    -∗ elctx_interp E
       -∗ llctx_interp L q2 -∗ tctx_interp tid T1 ={⊤}=∗ llctx_interp L q2 ∗ tctx_interp tid T2)%I.

  Global Instance tctx_incl_subrelation E L :
    subrelation (tctx_incl' E L) (tctx_incl E L).
  Proof.
    intros ??.
    rewrite /tctx_incl' /tctx_incl.
    iIntros (Hincl tid q) "#LFT #E L Ht".
    by iApply (Hincl with "[] [] [L]").
  Qed.

  Global Instance tctx_incl_subrelation' E L :
    subrelation (tctx_incl E L) (tctx_incl' E L).
  Proof.
    intros ??.
    rewrite /tctx_incl' /tctx_incl.
    iIntros (Hincl tid q) "#LFT #E L Ht".
    by iApply (Hincl with "[] [] [L]").
  Qed.

  Global Instance tctx_incl'_preorder E L : PreOrder (tctx_incl' E L).
  Proof.
    split.
    - by iIntros (???) "_ _ $ $".
    - iIntros (??? H1 H2 ??) "#LFT #HE HL H".
      iMod (H1 with "LFT HE HL H") as "(HL & H)".
      by iMod (H2 with "LFT HE HL H") as "($ & $)".
  Qed.

  Lemma tctx_incl'_trans E L T1 T2 T3 :
    tctx_incl' E L T1 T2 -∗ tctx_incl' E L T2 T3 -∗ tctx_incl' E L T1 T3.
  Proof.
    iIntros "H1 H2" (??) "#LFT #HE HL H".
    iMod ("H1" with "LFT HE HL H") as "(HL & H)".
    by iMod ("H2" with "LFT HE HL H") as "($ & $)".
  Qed.

  Lemma contains_tctx_incl' E L T1 T2 : T1 ⊆+ T2 → tctx_incl' E L T2 T1.
  Proof.
    rewrite /tctx_incl.
    iIntros (Hc ??) "_ _ $ H". by iApply big_sepL_submseteq.
  Qed.

  Global Instance tctx_incl'_app E L :
    Proper (tctx_incl' E L ==> tctx_incl' E L ==> tctx_incl' E L) app.
  Proof.
    intros ?? Hincl1 ?? Hincl2.
    (*iIntros "?".*) rewrite /tctx_incl'.
    iIntros (??).
    rewrite /tctx_interp !big_sepL_app.
    iIntros "#LFT #HE HL [H1 H2]".
    iMod (Hincl1 with "LFT HE HL H1") as "(HL & $)".
    iApply (Hincl2 with "LFT HE HL H2").
  Qed.

  Lemma tctx_incl'_app' E L x y x' y' :
    tctx_incl' E L x y -∗ tctx_incl' E L x' y' -∗ tctx_incl' E L (x ++ x') (y ++ y').
  Proof.
    rewrite /tctx_incl'.
    iIntros "Hincl1 Hincl2" (??).
    rewrite /tctx_interp !big_sepL_app.
    iIntros "#LFT #HE HL [H1 H2]".
    iMod ("Hincl1" with "LFT HE HL H1") as "(HL & $)".
    iApply ("Hincl2" with "LFT HE HL H2").
  Qed.

  Global Instance tctx_incl'_cons E L x :
    Proper (tctx_incl' E L ==> tctx_incl' E L) (cons x).
  Proof.
    apply (tctx_incl'_app E L [_] [_]).
    by iApply tctx_incl_subrelation'.
  Qed.

  Lemma tctx_incl'_cons' E L x a b :
    tctx_incl' E L a b -∗ tctx_incl' E L (x::a) (x::b).
  Proof.
    iIntros "H".
    iApply (tctx_incl'_app' E L [x] [x] a b with "[] [H]"); last done.
    by iApply tctx_incl_subrelation'.
  Qed.

  Lemma tctx_incl'_frame_l {E L} T T1 T2 :
    tctx_incl' E L T1 T2 -∗ tctx_incl' E L (T++T1) (T++T2).
  Proof. iApply tctx_incl'_app'. by iApply tctx_incl_subrelation'. Qed.
  Lemma tctx_incl'_frame_r {E L} T T1 T2 :
    tctx_incl' E L T1 T2 -∗ tctx_incl' E L (T1++T) (T2++T).
  Proof. iIntros "H"; iApply (tctx_incl'_app' with "[H]"); first done.
         by iApply tctx_incl_subrelation'. Qed.

  Lemma copy_tctx_incl' E L p `{!Copy ty} :
    tctx_incl' E L [p ◁ ty] [p ◁ ty; p ◁ ty].
  Proof. apply tctx_incl_subrelation'. by apply copy_tctx_incl. Qed.

  Lemma copy_elem_of_tctx_incl' E L T p `{!Copy ty} :
    p ◁ ty ∈ T → tctx_incl' E L T ((p ◁ ty) :: T).
  Proof.
    iIntros.
    iApply tctx_incl_subrelation'.
    by apply copy_elem_of_tctx_incl.
  Qed.

  Lemma subtype_tctx_incl' E L p ty1 ty2 :
    subtype E L ty1 ty2 → tctx_incl' E L [p ◁ ty1] [p ◁ ty2].
  Proof.
    iIntros.
    iApply tctx_incl_subrelation'.
    by apply subtype_tctx_incl.
  Qed.

  Lemma subtype'_tctx_incl' E L p ty1 ty2 :
    (∀ qL, llctx_interp L qL -∗ □ (elctx_interp E -∗ type_incl ty1 ty2)) -∗ tctx_incl' E L [p ◁ ty1] [p ◁ ty2].
  Proof.
    iIntros "Hst" (??) "#LFT #HE HL [H _]".
    iDestruct "H" as (v) "[% H]". iDestruct ("Hst" with "HL HE") as "#(_ & Ho & _)". 
    iFrame "HL". iApply big_sepL_singleton. iExists _. iFrame "%". by iApply "Ho".
  Qed.

  Global Instance typed_body_mono' E L:
    Proper (flip (cctx_incl E) ==> flip (tctx_incl' E L) ==> eq ==> (⊢))
           (typed_body E L).
  Proof.
    iIntros (C1 C2 HC T1 T2 HT e ? <-) "H".
    iIntros (tid) "#LFT #HE Htl HL HC HT".
    iMod (HT with "LFT HE HL HT") as "(HL & HT)".
    iApply ("H" with "LFT HE Htl HL [HC] HT").
    by iApply (HC with "LFT HE HC").
  Qed.

  Lemma typed_body'_mono' E L x y x1 y1 x2 y2 :
    flip (cctx_incl E) x y →
    tctx_incl' E L y1 x1 -∗
    ⌜x2 = y2⌝ -∗
    typed_body E L x x1 x2 -∗ typed_body E L y y1 y2.
  Proof.
    rewrite /=.
    iIntros (HC) "HT1 % HT2".
    subst y2.
    iIntros (tid) "#LFT #HE Htl HL HC HT".
    iMod ("HT1" with "LFT HE HL HT") as "(HL & HT)".
    iApply ("HT2" with "LFT HE Htl HL [HC] HT").
    by iApply (HC with "LFT HE HC").
  Qed.

  Global Instance typed_body_mono_flip' E L:
    Proper (cctx_incl E ==> tctx_incl' E L ==> eq ==> flip (⊢))
           (typed_body E L).
  Proof. intros ?????????. by eapply typed_body_mono'. Qed.

  Lemma typed_body_mono'_flip' E L x y x1 y1 x2 y2 :
    cctx_incl E x y →
    tctx_incl' E L x1 y1 -∗
    ⌜x2 = y2⌝ -∗
            (typed_body E L y y1 y2) -∗
            (typed_body E L x x1 x2).
  Proof.
    iIntros (HC) "HT % Hb".
    subst.
    by iApply (typed_body'_mono' with "HT [%] Hb").
  Qed.

  Definition tctx_extract_hasty' E L p ty T T' : iProp Σ :=
    tctx_incl' E L T ((p ◁ ty)::T').

  Global Instance tctx_extract_hasty_subrelation :
    subrelation (tctx_extract_hasty' E L p ty) (tctx_extract_hasty E L p ty).
  Proof.
    intros ??????.
    by apply tctx_incl_subrelation.
  Qed.

  Global Instance tctx_extract_hasty_subrelation' :
    subrelation (tctx_extract_hasty E L p ty) (tctx_extract_hasty' E L p ty).
  Proof.
    intros ??????.
    by apply tctx_incl_subrelation'.
  Qed.

  Lemma tctx_extract_hasty'_further E L p ty T T' x :
    tctx_extract_hasty' E L p ty T T' -∗
    tctx_extract_hasty' E L p ty (x::T) (x::T').
  Proof. unfold tctx_extract_hasty'.
         iIntros "Htctx".
         (*   tctx_incl E L (x :: (p ◁ ty) :: T') ((p ◁ ty) :: x :: T') *)
         iApply (tctx_incl'_trans with "[Htctx]").
         iApply (tctx_incl'_cons' with "Htctx").
         iApply contains_tctx_incl'.
         apply submseteq_swap.
  Qed.

  Lemma tctx_extract_hasty'_here_copy E L p1 p2 ty ty' T :
    p1 = p2 → Copy ty → (*subtype E L ty ty'*)(*type_incl ty ty'*)
    (∀ qL, llctx_interp L qL -∗ □ (elctx_interp E -∗ type_incl ty ty')) -∗
    tctx_extract_hasty' E L p1 ty' ((p2 ◁ ty)::T) ((p2 ◁ ty)::T).
  Proof.
    intros -> ?.
    iIntros "Ht".
    rewrite /tctx_extract_hasty'.
    iApply (tctx_incl'_frame_r _ [_] [_;_]).
    iApply tctx_incl'_trans; first by iApply copy_tctx_incl'.
    iApply (tctx_incl'_frame_r _ [_] [_]).
    by iApply subtype'_tctx_incl'.
  Qed.

  Lemma tctx_extract_hasty'_here E L p1 p2 ty ty' T :
    p1 = p2 → subtype E L ty ty' → tctx_extract_hasty' E L p1 ty' ((p2 ◁ ty)::T) T.
  Proof.
    intros -> ?.
    apply tctx_extract_hasty_subrelation'.
    by apply tctx_extract_hasty_here.
  Qed.
  Lemma tctx_extract_hasty'_here' E L p1 p2 ty ty' T :
    p1 = p2 → (*type_incl ty ty'*)
    (∀ qL, llctx_interp L qL -∗ □ (elctx_interp E -∗ type_incl ty ty')) -∗
    tctx_extract_hasty' E L p1 ty' ((p2 ◁ ty)::T) T.
  Proof.
    intros ->.
    iIntros "Hincl".
    iApply (tctx_incl'_frame_r _ [_] [_] with "[Hincl]").
    by iApply subtype'_tctx_incl'.
  Qed.

  Lemma tctx_extract_hasty'_here_eq E L p1 p2 ty T :
    p1 = p2 → tctx_extract_hasty' E L p1 ty ((p2 ◁ ty)::T) T.
  Proof. intros ->. by apply tctx_extract_hasty_subrelation', tctx_extract_hasty_here_eq. Qed.

  Definition tctx_extract_blocked' E L p κ ty T T' : iProp Σ :=
    tctx_incl' E L T ((p ◁{κ} ty)::T').

  Global Instance tctx_extract_blocked_subrelation E L p κ ty :
    subrelation (tctx_extract_blocked' E L p κ ty) (tctx_extract_blocked E L p κ ty).
  Proof.
    intros ???.
    by apply tctx_incl_subrelation.
  Qed.

  Global Instance tctx_extract_blocked_subrelation' E L p κ ty :
    subrelation (tctx_extract_blocked E L p κ ty) (tctx_extract_blocked' E L p κ ty).
  Proof.
    intros ??.
    by apply tctx_incl_subrelation'.
  Qed.

  Lemma tctx_extract_blocked'_cons E L p κ ty T T' x :
    tctx_extract_blocked' E L p κ ty T T' -∗
    tctx_extract_blocked' E L p κ ty (x::T) (x::T').
  Proof.
    iIntros "Hb".
    rewrite /tctx_extract_blocked'.
    rewrite (tctx_incl'_frame_l [x]) /=.
    iApply (tctx_incl'_trans with "Hb").
    iApply contains_tctx_incl'.
    apply submseteq_swap.
  Qed.

  Lemma tctx_extract_blocked'_here E L p κ ty T :
    tctx_extract_blocked' E L p κ ty ((p ◁{κ} ty)::T) T.
  Proof. intros. iApply tctx_extract_blocked_subrelation'. apply tctx_extract_blocked_here. Qed.

  Definition tctx_extract_ctx' :=
    λ (*(Σ : gFunctors) (H : typeG Σ)*) (E : elctx) (L : llctx) (T T1 T2 : tctx),
    tctx_incl' E L T1 (T ++ T2).

  Global Instance tctx_extract_ctx_subrelation T :
    subrelation (tctx_extract_ctx' E L T) (tctx_extract_ctx E L T).
  Proof.
    intros ??????.
    by apply tctx_incl_subrelation.
  Qed.

  Global Instance tctx_extract_ctx_subrelation' E L T:
    subrelation (tctx_extract_ctx E L T) (tctx_extract_ctx' E L T).
  Proof.
    intros ???.
    by apply tctx_incl_subrelation'.
  Qed.

  Lemma tctx_extract_ctx'_nil E L T:
    tctx_extract_ctx' E L [] T T.
  Proof. apply tctx_incl_subrelation', tctx_extract_ctx_nil. Qed.

  Lemma tctx_extract_ctx_hasty' E L T T1 T2 T3 p ty:
    tctx_extract_hasty' E L p ty T1 T2 -∗ tctx_extract_ctx' E L T T2 T3 -∗
    tctx_extract_ctx' E L ((p ◁ ty)::T) T1 T3.
  Proof.
    unfold tctx_extract_ctx', tctx_extract_hasty'.
    iIntros "HT1 HT2".
    iApply (tctx_incl'_trans with "HT1").
    iApply (tctx_incl'_trans with "[HT2]").
    iApply (tctx_incl'_cons' with "HT2").
    by iApply tctx_incl_subrelation'.
  Qed.

  Lemma type_let'' E L T T' T1 T2 C xb e e' :
    Closed (xb :b: []) e' →
    typed_instruction E L T1 e T2 →
    tctx_extract_ctx' E L T1 T T' -∗
    (∀ v : val, typed_body E L C (T2 v ++ T') (subst' xb v e')) -∗
    typed_body E L C T (let: xb := e in e').
  Proof.
    unfold tctx_extract_ctx'.
    iIntros (? TI) "Hincl Hval".
    iApply (typed_body'_mono' E L with "Hincl [] [Hval]").
    done.
    done.
    iApply type_let'; last done.
    iApply TI.
  Qed.


  Lemma type_seq' E L T T' T1 T2 C e e' :
    Closed [] e' →
    typed_instruction E L T1 e (λ _, T2) →
    tctx_extract_ctx' E L T1 T T' -∗
    typed_body E L C (T2 ++ T') e' -∗
    typed_body E L C T (e ;; e').
  Proof.
    iIntros (??) "T' T''".
    iApply (type_let'' E L T T' T1 (λ _, T2) with "[T']"); auto.
  Qed.

  Lemma type_memcpy' {E L} ty ty1 ty2 (n : Z) C T T' ty1' ty2' p1 p2 e:
    Closed [] e →
    typed_write E L ty1 ty ty1' →
    typed_read E L ty2 ty ty2' →
    Z.of_nat (ty.(ty_size)) = n →
    tctx_extract_ctx' E L [p1 ◁ ty1; p2 ◁ ty2] T T' -∗
    typed_body E L C ((p1 ◁ ty1') :: (p2 ◁ ty2') :: T') e -∗
    typed_body E L C T (p1 <-{n} !p2;; e).
  Proof.
    iIntros (????) "Ht Hb".
    iApply (type_seq' _ _ _ T' with "[Ht]"). eapply (type_memcpy_instr ty ty1 ty1')=>//.
    done.
    solve_typing.
  Qed.

  Lemma type_letalloc_n' {E L} ty ty1 ty2 C T T' (x : string) p e :
    Closed [] p → Closed (x :b: []) e →
    typed_read E L ty1 ty ty2 →
    tctx_extract_hasty' E L p ty1 T T' -∗
    (∀ (v : val),
        typed_body E L C ((v ◁ own_ptr (ty.(ty_size)) ty)::(p ◁ ty2)::T') (subst x v e)) -∗
    typed_body E L C T (letalloc: x <-{ty.(ty_size)} !p in e).
  Proof.
    iIntros (H0 H1 H2) "Ht TB". iApply type_new.
    - rewrite /Closed /=. rewrite !andb_True.
      eauto 10 using is_closed_of_val, is_closed_weaken with set_solver.
    - lia.
    - done.
    - iIntros (xv) "/=".
      assert (subst x xv (x <-{ty.(ty_size)} !p ;; e)%E =
              (xv <-{ty.(ty_size)} !p ;; subst x xv e)%E) as ->.
      { (* TODO : simpl_subst should be able to do this. *)
        unfold subst=>/=. repeat f_equal.
        - eapply (is_closed_subst []). apply is_closed_of_val. set_solver.
        - by rewrite bool_decide_true.
        - eapply is_closed_subst. done. set_solver. }
      rewrite Nat2Z.id. iApply (type_memcpy' with "[Ht]").
      + apply subst_is_closed; last done. apply is_closed_of_val.
      + by eapply (write_own ty (uninit _)).
      + solve_typing.
      + solve_typing.
      + iApply (tctx_extract_ctx_hasty' with "[]").
        by iApply tctx_extract_hasty'_here.
        iApply (tctx_extract_ctx_hasty' with "[Ht]"); first done.
        iApply tctx_extract_ctx'_nil.
      + done.
  Qed.

  Lemma uniq_mono_2 E L κ1 κ2 ty1 ty2:
    eqtype E L ty1 ty2 →
    flip lft_incl κ1 κ2 -∗
    (∀ qL, llctx_interp L qL -∗ □ (elctx_interp E -∗ type_incl (&uniq{κ1} ty1) (&uniq{κ2} ty2)%T)).
  Proof.
    rewrite eqtype_unfold=>Hty.
    iIntros "#Hκ" (?) "HL".
    iDestruct (Hty with "HL") as "#Hty". (*iDestruct ("Hκ" with "HL") as "#Hκ".*)
    iIntros "!# #HE". iSplit; first done.
    iDestruct ("Hty" with "HE") as "(_ & #Ho & #Hs)"; [done..|clear Hty].
    iSplit; iAlways.
    - iIntros (? [|[[]|][]]) "H"; try done.
      iApply (bor_shorten with "Hκ"). iApply bor_iff; last done.
      iNext. iAlways. iSplit; iIntros "H"; iDestruct "H" as (vl) "[??]";
      iExists vl; iFrame; by iApply "Ho".
    - iIntros (κ ??) "H". iAssert (κ2 ⊓ κ ⊑ κ1 ⊓ κ)%I as "#Hincl'".
      { iApply lft_intersect_mono. done. iApply lft_incl_refl. }
      iDestruct "H" as (l') "[Hbor #Hupd]". iExists l'. iIntros "{$Hbor}!# %%% Htok".
      iMod (lft_incl_acc with "Hincl' Htok") as (q') "[Htok Hclose]"; first solve_ndisj.
      iMod ("Hupd" with "[%] Htok") as "Hupd'"; try done. iModIntro. iNext.
      iMod "Hupd'" as "[H Htok]". iMod ("Hclose" with "Htok") as "$".
      iApply ty_shr_mono; last by iApply "Hs".
      iApply lft_intersect_mono; by [iApply lft_incl_refl|done].
  Qed.

  Lemma own_mono_2 E L n ty1 ty2 :
    (∀ qL, llctx_interp L qL -∗ □ (elctx_interp E -∗ type_incl ty1 ty2)) -∗
    (∀ qL, llctx_interp L qL -∗ □ (elctx_interp E -∗ type_incl (own_ptr n ty1) (own_ptr n ty2))).
  Proof.
    iIntros "Hincl" (qL) "HL".
    iDestruct ("Hincl" with "HL") as "#Hincl".
    iClear "∗". iIntros "!# #HE".
    iApply own_type_incl; first by auto. iApply "Hincl"; auto.
  Qed.

  Lemma get_default_type :
    typed_val get_default (fn(∀ m, ∅; &uniq{m} hashmap, K) → &uniq{m} V).
  Proof.
    intros E L. iApply type_fn; [solve_typing..|]. iIntros "/= !#".
      iIntros (m ϝ ϝl qϝl ret p). inv_vec p=>map key. simpl_subst.
    iApply type_let; [iApply get_mut_type|solve_typing|].
      iIntros (get_mut'). simpl_subst.
    iApply type_deref; [solve_typing..|]. iIntros (map'). simpl_subst.
    iApply (type_newlft [m]). iIntros ([κ [? ?]]).
    iApply (type_newlft [ϝ ⊓ lft_intersect_list ϝl]). iIntros ([α [? ?]]).
    iApply (type_letalloc_1 (&uniq{κ}_)); [solve_typing..|]. iIntros (map0). simpl_subst.
    iApply (type_letalloc_1 (&shr{α}K)); [solve_typing..|]. iIntros (key0). simpl_subst.
    iApply (type_letcall (κ, α)); [solve_typing..|]. iIntros (o). simpl_subst.
    iApply type_endlft.
    iApply (type_cont [_] [(ϝ ⊓ lft_intersect_list ϝl, (qϝl, lft_intersect_list ϝl)) ⊑ₗ []]
          (λ r, [o ◁ box (Π[uninit 1;uninit 1]); map ◁ box (uninit 1);
                 key ◁ box K; (r!!!0%fin:val) ◁ box (&uniq{m} V)])).
    { iIntros (k). simpl_subst.
      iApply type_case_own;
        [solve_typing| constructor; [|constructor; [|constructor]]; left].
      - iApply type_endlft.
        iApply type_let; [iApply insert_type|solve_typing|].
          iIntros (insert'). simpl_subst.
        iApply (type_newlft [ϝ ⊓ lft_intersect_list ϝl]). iIntros ([β [? ?]]). clear map0 key0.
        iApply (type_letalloc_1 (&uniq{β}_)); [solve_typing..|].
          iIntros (map0). simpl_subst.
        iApply (type_letalloc_n _(box K)); [solve_typing..|]. iIntros (key0). simpl_subst.
        iApply type_let; [iApply defaultv_type|solve_typing|].
          iIntros (defaultv'). simpl_subst.
        iApply (type_letcall ()); [solve_typing..|]. iIntros (default0). simpl_subst.
        iApply (type_letcall β); [solve_typing..|]. iIntros (old). simpl_subst.
        iApply type_endlft.
        iApply type_delete; [solve_typing..|].
        iApply (type_newlft [ϝ ⊓ lft_intersect_list ϝl]). iIntros ([γ [? ?]]). clear map0 key0.
        iApply (type_letalloc_1 (&uniq{m}_)); [solve_typing..|].
          iIntros (map0). simpl_subst.
        iApply (type_letalloc_1 (&shr{γ}K)); [solve_typing..|].
          iIntros (key0). simpl_subst.
        iApply (type_letcall (m, γ)); [solve_typing..|]. iIntros (r'). simpl_subst.
        iApply type_endlft.
        iApply type_let; [iApply (option_unwrap_type (&uniq{m}V))|solve_typing|].
          iIntros (unwrap'). simpl_subst.
        iApply (type_letcall ()); [solve_typing..|]. iIntros (r). simpl_subst.
        iApply type_jump; solve_typing.
      - iApply type_equivalize_lft'.
        iIntros "#Hmκ".
        iApply (type_letalloc_n' (&uniq{m}V) (own_ptr _ (&uniq{m}V))); [try solve_typing..|].
        iApply tctx_extract_hasty'_further.
        iApply tctx_extract_hasty'_here'; first done.
        iApply own_mono_2.
        by iApply uniq_mono_2.
        iIntros (r). simpl_subst.
        iApply type_jump; solve_typing. }
    iIntros "!# *". inv_vec args=>r. simpl_subst.
    iApply type_delete; [solve_typing..|].
    iApply type_delete; [solve_typing..|].
    iApply type_delete; [solve_typing..|].
    iApply type_jump; solve_typing.
  Qed.
End non_lexical.
