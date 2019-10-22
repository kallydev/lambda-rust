From lrust.lang Require Import proofmode memcpy.
From lrust.lang.lib Require Import new_delete.
From lrust.typing Require Export type lft_contexts type_context cont_context.
From lrust.typing Require Import uninit.
Set Default Proof Using "Type".

Definition place := expr.
Bind Scope expr_scope with place.

(* TODO: move to lang/tactics.v?*)
Class IntoPlaceExpr (e : expr) (K : _) (l : loc) := into_place_expr : e = fill K #l.
Ltac solve_into_place_expr :=
  match goal with
  | |- IntoPlaceExpr ?e1 ?K1 ?l1 =>
    let H := fresh "H" in
    reshape_expr e1 ltac:(fun K2 e2 =>
                            (* idtac K2 e2; *)
                            match e2 with
                            | Lit (LitLoc ?l2) => have H : (e1 = fill K2 #l2) by []; exact H
                            end
                         )
  end.
Hint Extern 0 (IntoPlaceExpr _ _ _) => solve_into_place_expr : typeclass_instances.

Section typing.
  Context `{!typeG Σ}.

  (** Function Body *)
  (* This is an iProp because it is also used by the function type. *)
  Definition typed_body (E : elctx) (L : llctx) (C : cctx) (T : tctx)
                        (e : expr) : iProp Σ :=
    (∀ tid, lft_ctx -∗ elctx_interp E -∗ na_own tid ⊤ -∗ llctx_interp L 1 -∗
               cctx_interp tid C -∗ tctx_interp tid T -∗
               WP e {{ _, cont_postcondition }})%I.
  Global Arguments typed_body _ _ _ _ _%E.

  Global Instance typed_body_llctx_permut E :
    Proper ((≡ₚ) ==> eq ==> eq ==> eq ==> (⊢)) (typed_body E).
  Proof.
    intros L1 L2 HL C ? <- T ? <- e ? <-. rewrite /typed_body.
    by setoid_rewrite HL.
  Qed.

  Global Instance typed_body_elctx_permut :
    Proper ((≡ₚ) ==> eq ==> eq ==> eq ==> eq ==> (⊢)) typed_body.
  Proof.
    intros E1 E2 HE L ? <- C ? <- T ? <- e ? <-. rewrite /typed_body.
    by setoid_rewrite HE.
  Qed.

  Global Instance typed_body_mono E L:
    Proper (flip (cctx_incl E) ==> flip (tctx_incl E L) ==> eq ==> (⊢))
           (typed_body E L).
  Proof.
    intros C1 C2 HC T1 T2 HT e ? <-. iIntros "H".
    iIntros (tid) "#LFT #HE Htl HL HC HT".
    iMod (HT with "LFT HE HL HT") as "(HL & HT)" => //.
    iApply ("H" with "LFT HE Htl HL [HC] HT").
    by iApply (HC with "LFT HE HC").
  Qed.

  Global Instance typed_body_mono_flip E L:
    Proper (cctx_incl E ==> tctx_incl E L ==> eq ==> flip (⊢))
           (typed_body E L).
  Proof. intros ?????????. by eapply typed_body_mono. Qed.

  (** Statement *)
  Definition typed_statement (E : elctx) (L : llctx)
             (T1 : tctx) (e : expr) (T2 : tctx) : iProp Σ :=
    (∀ Φ tid, lft_ctx -∗ elctx_interp E -∗ na_own tid ⊤ -∗
              llctx_interp L 1 -∗ tctx_interp tid T1 -∗
              (∀ v, na_own tid ⊤ -∗ llctx_interp L 1 -∗ tctx_interp tid T2 -∗ Φ v) -∗
              WP e {{ Φ }})%I.
  Global Arguments typed_statement _ _ _ _%E _.

  Global Instance typed_statement_mono E L:
    Proper (flip (tctx_incl E L) ==> eq ==> (tctx_incl E L) ==> (⊢))
           (typed_statement E L).
  Proof.
    intros T11 T12 HT1 e ? <- T21 T22 HT2. iIntros "H".
    iIntros (Φ tid) "#LFT #HE Htl HL HT HΦ".
    iMod (HT1 with "LFT HE HL HT") as "(HL & HT)" => //.
    iApply wp_fupd. iApply ("H" with "LFT HE Htl HL HT").
    iIntros (v) "Htl HL HT".
    iMod (HT2 with "LFT HE HL HT") as "(HL & HT)" => //.
    by iApply ("HΦ" with "Htl HL HT").
  Qed.

  Global Instance typed_statement_mono_flip E L:
    Proper (tctx_incl E L ==> eq ==> flip (tctx_incl E L) ==> flip (⊢))
           (typed_statement E L).
  Proof. intros ?????????. by eapply typed_statement_mono. Qed.

  (** Value Expression *)
  Definition typed_val_expr (E : elctx) (L : llctx)
             (T1 : tctx) (e : expr) (ty : type) (T2 : tctx) : iProp Σ :=
    (∀ Φ tid qL, lft_ctx -∗ elctx_interp E -∗ na_own tid ⊤ -∗
              llctx_interp L qL -∗ tctx_interp tid T1 -∗
              (∀ v, na_own tid ⊤ -∗ llctx_interp L qL -∗
                     ty.(ty_own_val) tid [v] -∗ tctx_interp tid T2 -∗ Φ v) -∗
              WP e {{ Φ }})%I.
  Global Arguments typed_val_expr _ _ _%T _%E _%T _%T.

  (* we have to use [eq] instead of [subtype E L] for ty since
  [subtype] is defined using [ty_own_place] instead of [ty_own_val] *)
  Global Instance typed_val_expr_mono E L:
    Proper (flip (tctx_incl E L) ==> eq ==> eq ==> (tctx_incl E L) ==> (⊢))
           (typed_val_expr E L).
  Proof.
    intros T11 T12 HT1 e ? <- ty ? <- T21 T22 HT2. iIntros "H".
    iIntros (Φ tid qL) "#LFT #HE Htl HL HT HΦ".
    iMod (HT1 with "LFT HE HL HT") as "(HL & HT)" => //.
    iApply wp_fupd. iApply ("H" with "LFT HE Htl HL HT").
    iIntros (v) "Htl HL Hv HT".
    iMod (HT2 with "LFT HE HL HT") as "(HL & HT)" => //.
    by iApply ("HΦ" with "Htl HL Hv HT").
  Qed.

  Global Instance typed_val_expr_mono_flip E L:
    Proper (tctx_incl E L ==> eq ==> eq ==> (flip (tctx_incl E L)) ==> flip (⊢))
           (typed_val_expr E L).
  Proof. intros ????????????. by eapply typed_val_expr_mono. Qed.

  (** Writing and Reading places **)
  (* TODO: why don't we give the full mask? If we did, we could also give type_incl the full mask.  *)
  Definition typed_write (E : elctx) (L : llctx) (T1 : tctx) (p : place) (ty : type) (T2 : tctx) : iProp Σ :=
    (□ ∀ Φ tid F qL, ⌜lftE ∪ (↑lrustN) ⊆ F⌝ →
      lft_ctx -∗ elctx_interp E -∗ llctx_interp L qL -∗ tctx_interp tid T1 -∗
       (∀ (l : loc) vl, ⌜length vl = ty.(ty_size)⌝ -∗ l ↦∗ vl -∗
        ▷ (ty.(ty_own_place) tid l ={F}=∗ llctx_interp L qL ∗ tctx_interp tid T2) -∗ Φ (#l)) -∗
       WP p @ F {{ Φ }})%I.
  Global Arguments typed_write _ _ _%T _%E _%T _%T.

  (* Technically speaking, we could remove the vl quantifiaction here and use
     mapsto_pred instead (i.e., l ↦∗: ty.(ty_own) tid). However, that would
     make work for some of the provers way harder, since they'd have to show
     that nobody could possibly have changed the vl (because only half the
     fraction was given). So we go with the definition that is easier to prove. *)
  Definition typed_read (E : elctx) (L : llctx) (T1 : tctx) (p : place) (ty : type) (T2 : tctx) : iProp Σ :=
    (□ ∀ Φ tid F qL, ⌜lftE ∪ ↑lrustN ⊆ F⌝ →
      lft_ctx -∗ elctx_interp E -∗ na_own tid F -∗ llctx_interp L qL -∗ tctx_interp tid T1 -∗
       (∀ (l : loc) vl q, l ↦∗{q} vl -∗ ▷ ty.(ty_own_val) tid vl -∗
                    ▷ (l ↦∗{q} vl ={F}=∗ na_own tid F ∗
                              llctx_interp L qL ∗ tctx_interp tid T2) -∗ Φ #l) -∗
       WP p @ F {{ Φ }})%I.
  Global Arguments typed_read _ _ _%T _%E _%T _%T.

  Definition typed_borrow_uniq (E : elctx) (L : llctx) (T1 : tctx) (p : place) (κ : lft) (ty : type) (T2 : tctx) : iProp Σ :=
    (□ ∀ Φ tid F qL, ⌜lftE ∪ ↑lrustN ⊆ F⌝ →
      lft_ctx -∗ elctx_interp E -∗ na_own tid F -∗ llctx_interp L qL -∗ tctx_interp tid T1 -∗
       (∀ (l : loc), &{κ}(ty.(ty_own_place) tid l) -∗ na_own tid F -∗
                              llctx_interp L qL -∗ tctx_interp tid T2 -∗ Φ #l) -∗
       WP p @ F {{ Φ }})%I.

  Definition typed_borrow_shr (E : elctx) (L : llctx) (T1 : tctx) (p : place) (κ : lft) (ty : type) (T2 : tctx) : iProp Σ :=
    (□ ∀ Φ tid F qL, ⌜lftE ∪ ↑lrustN ⊆ F⌝ →
      lft_ctx -∗ elctx_interp E -∗ na_own tid F -∗ llctx_interp L qL -∗ tctx_interp tid T1 -∗
       (∀ (l : loc), ▷ ty.(ty_shr) κ tid l -∗ na_own tid F -∗
                              llctx_interp L qL -∗ tctx_interp tid T2 -∗ Φ #l) -∗
       WP p @ F {{ Φ }})%I.

End typing.

Definition typed_val `{!typeG Σ} (v : val) (ty : type) : Prop :=
  ∀ E L, typed_val_expr E L [] (of_val v) ty [].
Arguments typed_val _ _ _%V _%T.

Section typing_rules.
  Context `{!typeG Σ}.

  (* This lemma is helpful when switching from proving unsafe code in Iris
     back to proving it in the type system. *)
  Lemma type_type E L C T e :
    typed_body E L C T e -∗ typed_body E L C T e.
  Proof. done. Qed.

  (* TODO: Proof a version of this that substitutes into a compatible context...
     if we really want to do that. *)
  Lemma type_equivalize_lft E L C T κ1 κ2 e :
    typed_body ((κ1 ⊑ₑ κ2) :: (κ2 ⊑ₑ κ1) :: E) L C T e →
    typed_body E ((κ1 ⊑ₗ [κ2]) :: L) C T e.
  Proof.
    iIntros (He tid) "#LFT #HE Htl [Hκ HL] HC HT".
    iMod (lctx_equalize_lft with "LFT Hκ") as "[Hκ1 Hκ2]".
    iApply (He with "LFT [Hκ1 Hκ2 HE] Htl HL HC HT").
    rewrite /elctx_interp /=. by iFrame.
  Qed.

  (** Typing of function bodies *)
  (* TODO: give local variables a lifetime? *)
  Lemma type_letlocal {E L} C T (x : string) n e :
    Closed (x :b: []) e →
    (∀ (l : loc), typed_body E L C ((l ◁ₗ ◁ uninit n)::T) (subst x #l e)) -∗
    typed_body E L C T (letlocal: x : n in e).
  Proof.
    iIntros (HC) "He". iIntros (tid) "#? #? ????".
    wp_bind (new _). iApply wp_new => //. lia.
    iIntros "!#" (l) "[Hf Hl]". wp_let. iApply ("He" with "[//] [//] [$] [$] [$]").
    rewrite tctx_interp_cons Nat2Z.id /=. iFrame.
    iExists _. iFrame. rewrite repeat_length //.
  Qed.

  (* Lemma type_let' E L T1 T2 (T : tctx) C xb e e' : *)
  (*   Closed (xb :b: []) e' → *)
  (*   typed_instruction E L T1 e T2 -∗ *)
  (*   (∀ v : val, typed_body E L C (T2 v ++ T) (subst' xb v e')) -∗ *)
  (*   typed_body E L C (T1 ++ T) (let: xb := e in e'). *)
  (* Proof. *)
  (*   iIntros (Hc) "He He'". iIntros (tid) "#LFT #HE Htl HL HC HT". rewrite tctx_interp_app. *)
  (*   iDestruct "HT" as "[HT1 HT]". wp_bind e. iApply (wp_wand with "[He HL HT1 Htl]"). *)
  (*   { iApply ("He" with "LFT HE Htl HL HT1"). } *)
  (*   iIntros (v) "/= (Htl & HL & HT2)". wp_let. *)
  (*   iApply ("He'" with "LFT HE Htl HL HC [HT2 HT]"). *)
  (*   rewrite tctx_interp_app. by iFrame. *)
  (* Qed. *)

  (* Lemma type_let E L T T' T1 T2 C xb e e' : *)
  (*   Closed (xb :b: []) e' → *)
  (*   typed_instruction E L T1 e T2 → *)
  (*   tctx_extract_ctx E L T1 T T' → *)
  (*   (∀ v : val, typed_body E L C (T2 v ++ T') (subst' xb v e')) -∗ *)
  (*   typed_body E L C T (let: xb := e in e'). *)
  (* Proof. *)
  (*   unfold tctx_extract_ctx. iIntros (? He ->) "?". iApply type_let'; last done. *)
  (*   iApply He. *)
  (* Qed. *)

  Lemma type_seq E L T1 T2 C e e' :
    Closed [] e' →
    typed_statement E L T1 e T2 -∗
    typed_body E L C (T2) e' -∗
    typed_body E L C (T1) (e ;; e').
  Proof.
    iIntros (Hc) "He He'". iIntros (tid) "#LFT #HE Htl HL HC HT1". wp_bind e.
    iApply ("He" with "LFT HE Htl HL HT1").
    iIntros (v) "/= Htl HL HT2". wp_seq.
    iApply ("He'" with "LFT HE Htl HL HC HT2").
  Qed.

  Lemma type_endlocal {E L} C T T' (n : Z) e ty p :
    Closed [] e →
    (* TODO: automate the conversion to types *)
    tctx_extract_tyl E L p (◁ ty) T T' →
    n = ty.(ty_size) →
    typed_body E L C T' e -∗
    typed_body E L C T (endlocal: (#p) : n ;; e)%E.
  Proof.
    unfold tctx_extract_tyl.
    iIntros (HC -> Hsz) "He". iIntros (tid) "#? #? ???".
    rewrite tctx_interp_cons. iIntros "[[Hp Hf] HT]".
    iDestruct (ty_deref with "Hp") as (vl) "[Hmt Hval]".
    iDestruct (ty_size_eq with "Hval") as %Hsz'.
    wp_bind (delete _). iApply (wp_delete with "[$Hmt Hf]"). congruence. by rewrite Hsz Hsz'.
    iIntros "!# _". wp_seq. by iApply ("He" with "[//] [//] [$] [$] [$]").
  Qed.

  Lemma type_newlft {E L C T} κs e :
    Closed [] e →
    (∀ κ, typed_body E ((κ ⊑ₗ κs) :: L) C T e) -∗
    typed_body E L C T (Newlft ;; e).
  Proof.
    iIntros (Hc) "He". iIntros (tid) "#LFT #HE Htl HL HC HT".
    iMod (lft_create with "LFT") as (Λ) "[Htk #Hinh]"; first done.
    set (κ' := lft_intersect_list κs). wp_seq.
    iApply ("He" $! (κ' ⊓ Λ) with "LFT HE Htl [HL Htk] HC HT").
    rewrite /llctx_interp /=. iFrame "HL".
    iExists Λ. iSplit; first done. iFrame. done.
  Qed.

  (* We need the two steps here *)
  Lemma type_endlft E L C T1 T2 T2' κ κs e :
    Closed [] e → UnblockTctx κ T1 T2 → fold_tctx E L T2' T2 →
    typed_body E L C T2' e -∗ typed_body E ((κ ⊑ₗ κs) :: L) C T1 (Endlft ;; e).
  Proof.
    iIntros (Hc Hub [_ <-]) "He". iIntros (tid) "#LFT #HE Htl [Hκ HL] HC HT".
    iDestruct "Hκ" as (Λ) "(% & Htok & #Hend)".
    iSpecialize ("Hend" with "Htok"). wp_bind Endlft.
    iApply (wp_mask_mono _ (↑lftN)); first done.
    iApply (wp_step_fupd with "Hend"). done. set_solver. wp_seq.
    iIntros "#Hdead !>".
    iMod (Hub with "[] HT") as "HT".
    { simpl in *. subst κ. rewrite -lft_dead_or. auto. }
    wp_seq. by iApply ("He" with "LFT HE Htl HL HC [> -]").
  Qed.

  (** Typing of statements *)
  Lemma type_assign {E L} ty T T' T1 T1' T2 T2' p1 p2:
    typed_write E L T1 p1 ty T1' →
    typed_val_expr E L T2 p2 ty T2' →
    tctx_extract_ctx E L (T1 ++ T2) T T' →
    typed_statement E L T (p1 <- p2) (T1' ++ T2' ++ T').
  Proof.
    unfold tctx_extract_ctx. iIntros (Hp1 Hp2 ->).
    iIntros (Φ tid) "#LFT #HE Htl [HL1 HL2] HT HΦ".
    rewrite ! tctx_interp_app. iDestruct "HT" as "[[HT1 HT2] HT']".
    wp_bind p1. iApply (Hp1 with "[] [] [] HL1 HT1") => //.
    iIntros (l vl Hvl) "Hmt Hclose".
    wp_bind p2. iApply (Hp2 with "[] [] Htl HL2 HT2") => //.
    iIntros (v) "HT HL1 Hv HT2'".
    iDestruct (ty_size_eq with "Hv") as %Hsz. rewrite -Hsz /= in Hvl.
    move: vl Hvl => [] // v' [] // _. rewrite heap_mapsto_vec_singleton.
    iApply wp_fupd. wp_write. rewrite -heap_mapsto_vec_singleton.
    iDestruct (ty_ref with "Hmt Hv") as "Hl".
    iMod ("Hclose" with "Hl") as "[HL2 HT1']". iModIntro.
    iCombine "HL1" "HL2" as "HL".
    iApply ("HΦ" with "HT HL [$]").
  Qed.

  Lemma type_memcpy_iris E L qL tid ty T1 T1' T2 T2' (n : Z) p1 p2 :
    Z.of_nat (ty.(ty_size)) = n →
    typed_write E L T1 p1 ty T1' -∗ typed_read E L T2 p2 ty T2' -∗
    {{{ lft_ctx ∗ elctx_interp E ∗ na_own tid ⊤ ∗ llctx_interp L qL ∗
        tctx_interp tid T1 ∗ tctx_interp tid T2 }}}
      (p1 <-{n} !p2)
    {{{ RET #☠; na_own tid ⊤ ∗ llctx_interp L qL ∗
                 tctx_interp tid T1' ∗ tctx_interp tid T2' }}}.
  Proof.
    iIntros (<-) "#Hwrt #Hread !#".
    iIntros (Φ) "(#LFT & #HE & Htl & [HL1 HL2] & [HT1 HT2]) HΦ".
    wp_bind p1. iApply ("Hwrt" with "[] [] [] HL1 HT1") => //. iIntros (l1 vl1 Hvl) "Hown1 Hclose1".
    wp_bind p2. iApply ("Hread" with "[] [] [] Htl HL2 HT2") => //. iClear "Hwrt Hread".
    iIntros (l2 vl2 q2) "Hown2 Hval2 Hclose2".
    iDestruct (ty_size_eq with "Hval2") as "#>%". iApply wp_fupd.
    iApply (wp_memcpy with "[$Hown1 $Hown2]"); try congruence.
    iIntros "!# [Hl1 Hl2]". iDestruct (ty_ref with "Hl1 Hval2") as "Hl".
    iMod ("Hclose1" with "Hl") as "[HL1 HT1']".
    iMod ("Hclose2" with "Hl2") as "[Htl [HL2 HT2']]".
    iCombine "HL1" "HL2" as "HL".
    iApply "HΦ". by iFrame.
  Qed.

  Lemma type_memcpy {E L} T1 ty T1' T2 T2' T T' (n : Z) p1 p2 :
    Z.of_nat (ty.(ty_size)) = n →
    typed_write E L T1 p1 ty T1' → typed_read E L T2 p2 ty T2' →
    tctx_extract_ctx E L (T1 ++ T2) T T' →
    typed_statement E L T (p1 <-{n} !p2) (T1' ++ T2' ++ T').
  Proof.
    unfold tctx_extract_ctx. iIntros (Hsz Hwrt Hread -> Φ tid) "#LFT #HE HL Htl HT HΦ".
    rewrite !tctx_interp_app. iDestruct "HT" as "[[HT1 HT2] HT']".
    iApply (type_memcpy_iris with "[] [] [$LFT $Htl $HE $HL $HT1 $HT2]"); try done.
    { iApply Hwrt. }
    { iApply Hread. }
    iIntros "!# [? [? [??]]]". by iApply ("HΦ" with "[$] [$] [$]").
  Qed.

  (** Typing of value expressions *)
  Lemma type_val_ctx {E L} ty T T' v :
    tctx_extract_val E L [v] ty T T' →
    typed_val_expr E L T v ty (T').
  Proof.
    unfold tctx_extract_val => ->.
    iIntros (Φ tid qL) "#LFT #HE Htl HL [Hv HT'] HΦ".
    iApply wp_value. by iApply ("HΦ" with "[$] [$] [$] [$]").
  Qed.

  Lemma type_deref {E L} ty T T' p :
    ty.(ty_size) = 1%nat →
    typed_read E L T p ty T' →
    typed_val_expr E L T (!p) ty T'.
  Proof.
    iIntros (Hsz Hread Φ tid qL) "#LFT #HE Htl HL HT HΦ".
    wp_bind p. iApply (Hread with "[] [] [] [$] [$] [$]") => //.
    iIntros (l vl q) "Hl Hvl Hclose".
    iDestruct (ty_size_eq with "Hvl") as "#>%". rewrite ->Hsz in *.
    destruct vl as [|v [|]]; try done.
    rewrite heap_mapsto_vec_singleton. iApply wp_fupd. wp_read.
    iMod ("Hclose" with "Hl") as "(Htl & HL & Hown2)".
    by iApply ("HΦ" with "[$] [$] [$] [$]").
  Qed.

  Lemma type_borrow_uniq {E L} p ty T T' κ:
    typed_borrow_uniq E L T p κ ty T' →
    typed_val_expr E L T p (&uniq{κ} ty) T'.
  Proof.
    iIntros (Hbor Φ tid qL) "#HLFT #HE Htl HL HT HΦ".
    iApply (Hbor with "[] [$] [$] [$] [$] [$]") => //. iIntros (l) "Hl Htl HL HT2".
    iApply ("HΦ" with "[$] [$] [Hl] [$]") => /=.
    iSplit => //=. iIntros (l') "Hl'". rewrite heap_mapsto_vec_singleton. eauto with iFrame.
  Qed.

  Lemma type_borrow_shr {E L} p ty T T' κ:
    typed_borrow_shr E L T p κ ty T' →
    typed_val_expr E L T p (&shr{κ} ty) T'.
  Proof.
    iIntros (Hbor Φ tid qL) "#HLFT #HE Htl HL HT HΦ".
    iApply (Hbor with "[] [$] [$] [$] [$] [$]") => //. iIntros (l) "Hl Htl HL HT2".
    iApply ("HΦ" with "[$] [$] [Hl] [$]") => /=.
    iSplit => //=. iIntros (l') "Hl'". rewrite heap_mapsto_vec_singleton. eauto with iFrame.
  Qed.

End typing_rules.

Section places.
  Context `{!typeG Σ}.

  Definition bor_kind_min (b1 b2 : bor_kind) : bor_kind :=
    match b1, b2 with
    | Owned _, _ => b2
    | _, Owned _ => b1
    | Uniq κ1, Uniq κ2 => Uniq (κ1 ⊓ κ2)
    | Shr κ1, Uniq κ2 => Shr (κ1 ⊓ κ2)
    | Uniq κ1, Shr κ2 => Shr (κ1 ⊓ κ2)
    | Shr κ1, Shr κ2 => Shr (κ1 ⊓ κ2)
    end.
  Arguments bor_kind_min : simpl nomatch.

  Definition bor_kind_incl (b1 b2 : bor_kind) : iProp Σ :=
    match b1, b2 with
    | _, Owned _ => True
    | Uniq κ1, Uniq κ2 => κ1 ⊑ κ2
    | Shr κ1, Uniq κ2 => κ1 ⊑ κ2
    | Shr κ1, Shr κ2 => κ1 ⊑ κ2
    | _, _ => False
    end%I.

  Arguments bor_kind_incl : simpl nomatch.

  Infix "⊑ₖ" := bor_kind_incl (at level 70) : bi_scope.
  Infix "⊓ₖ" := bor_kind_min (at level 40) : stdpp_scope.

  Global Instance bor_kind_incl_pers b1 b2 : Persistent (b1 ⊑ₖ b2).
  Proof. move: b1 b2 => [?|?|?] [?|?|?]; apply _. Qed.

  Lemma bor_kind_incl_refl b:
    (b ⊑ₖ b)%I.
  Proof. move: b => [|?|?] //; iApply lft_incl_refl. Qed.

  Lemma bor_kind_min_incl_l b1 b2 :
    (b1 ⊓ₖ b2 ⊑ₖ b1)%I.
  Proof. move: b1 b2 => [?|?|?] [?|?|?] //=; eauto using lft_incl_refl, lft_intersect_incl_l. Qed.

  Lemma bor_kind_min_incl_r b1 b2 :
    (b1 ⊓ₖ b2 ⊑ₖ b2)%I.
  Proof. move: b1 b2 => [?|?|?] [?|?|?] //=; eauto using lft_incl_refl, lft_intersect_incl_r. Qed.

  Lemma bor_kind_incl_trans b1 b2 b3 :
    (b1 ⊑ₖ b2 -∗ b2 ⊑ₖ b3 -∗ b1 ⊑ₖ b3)%I.
  Proof.
    move: b1 b2 b3 => [?|?|?] [?|?|?] [?|?|?] /=; iIntros "#?? //"; by iApply lft_incl_trans.
  Qed.

  Definition lctx_bor_kind_incl (E : elctx) (L : llctx) b1 b2 : Prop :=
    match b1, b2 with
    | _, Owned _ => True
    | Uniq κ1, Uniq κ2 => lctx_lft_incl E L κ1 κ2
    | Shr κ1, Uniq κ2 => lctx_lft_incl E L κ1 κ2
    | Shr κ1, Shr κ2 => lctx_lft_incl E L κ1 κ2
    | _, _ => False
    end.

  Lemma lctx_bor_kind_incl_use E L b1 b2 q :
    lctx_bor_kind_incl E L b1 b2 → llctx_interp L q -∗ elctx_interp E -∗ b1 ⊑ₖ b2.
  Proof. move: b1 b2 => [?|?|?] [?|?|?] //= Hincl; iIntros "HL #HE//"; iApply (Hincl with "HL HE").  Qed.

  Definition bor_kind_alive (E : elctx) (L : llctx) (b : bor_kind) : Prop :=
    match b with
    | Owned _ => True
    | Uniq κ => lctx_lft_alive E L κ
    | Shr κ => lctx_lft_alive E L κ
    end.

  Definition typed_place_cond (b : bor_kind) (tyli tyli2 : typelike) : iProp Σ :=
    match b with
    | Owned _ => ⌜tyli.(tyl_size) = tyli2.(tyl_size)⌝
    | Uniq κ => unblockable κ tyli2 tyli
    | Shr _ => typelike_eq tyli tyli2
    end%I.

  Global Instance typed_place_cond_pers b tyli tyli2 : Persistent (typed_place_cond b tyli tyli2).
  Proof. destruct b; apply _. Qed.

  Lemma typed_place_cond_mono b1 b2 tyli tyli' tyli2 :
   b1 ⊑ₖ b2 -∗ typelike_eq tyli tyli' -∗ typed_place_cond b1 tyli tyli2 -∗ typed_place_cond b2 tyli' tyli2.
  Proof.
    move: b1 b2 => [?|?|?] [?|?|?] /=; iIntros "? #Heq Hcond//".
    all: iPoseProof "Heq" as (Hsz) "#Hb".
    - by rewrite Hsz.
    - by iDestruct "Hcond" as (->) "?".
    - by iApply (unblockable_mono with "[$] Heq").
    - by iDestruct "Hcond" as (<-) "?".
    - iApply unblockable_eq. iApply (typelike_eq_trans with "[Hcond] Heq"). by iApply typelike_eq_sym.
    - iApply (typelike_eq_trans with "[] Hcond"). by iApply typelike_eq_sym.
  Qed.

  Lemma typed_place_cond_sz b tyli tyli2 :
    typed_place_cond b tyli tyli2 -∗ ⌜tyli.(tyl_size) = tyli2.(tyl_size)⌝.
  Proof.
    iIntros "Hcond". iDestruct (typed_place_cond_mono _ (Owned false) with "[] [] Hcond") as "$".
      by destruct b.
      by iApply typelike_eq_refl.
  Qed.

  Lemma typed_place_cond_refl b tyl :
   typed_place_cond b tyl tyl.
  Proof. destruct b => /=. by iPureIntro. iApply unblockable_eq. all: iApply typelike_eq_refl. Qed.

  Lemma box_tyl_cond b ty1 ty2 :
    typed_place_cond b ty1 ty2 -∗ typed_place_cond b (!box ty1) (!box ty2).
  Proof.
    move: b => [?|κ|κ] //=; iIntros "? //".
      by iApply unblockable_box.
        by iApply box_tyl_mono'.
  Qed.

  Lemma uniq_bor_tyl_cond b κ ty1 ty2 :
    typed_place_cond b ty1 ty2 -∗ typed_place_cond b (!uniq{κ} ty1) (!uniq{κ} ty2).
  Proof.
    move: b => [?|κ'|κ'] //=; iIntros "? //".
      by iApply unblockable_uniq_bor.
        by iApply uniq_tyl_mono'.
  Qed.

  Lemma shr_bor_tyl_cond b κ ty1 ty2 κ' :
    b ⊑ₖ Shr κ' -∗ typed_place_cond b ty1 ty2 -∗ typed_place_cond b (!shr{κ} ty1) (!shr{κ} ty2).
  Proof. move: b => [?|κ''|κ''] //=; iIntros "? //". by iApply shr_tyl_mono'. Qed.

  Lemma product2_tyl_cond b ty1 ty1' ty2 ty2' :
    typed_place_cond b ty1 ty1' -∗ typed_place_cond b ty2 ty2' -∗ typed_place_cond b (product2_tyl ty1 ty2) (product2_tyl ty1' ty2').
  Proof.
    move: b => [?|κ'|κ'] //=.
    - by iIntros (-> ->).
    - iIntros "H1 H2". by iApply (unblockable_prod with "H1 H2").
    - iIntros "H1 H2". by iApply (product2_tyl_mono' with "H1 H2").
  Qed.

  Definition owned_later_false (b : bor_kind) : bool :=
    match b with
    | Owned with_later => negb with_later
    | Uniq κ => true
    | Shr κ => true
    end.

  (* TODO: make cond a Prop to make it more amendable for automatic solving? *)
  (* TODO: should tyli2 be on the outside? this might be a problem for
  case as there it is only known which variant is the correct one
  after the read has taken place *)
  (**
     tylo: outer type
     b1: the kind at which tylo is borrowed
     P: the program which is needed to reach a location of tyli borrowed at b2 from a location tylo borrowed at b1
     tyli: inner type
     b2: the kind at which tyli is borrowed
     tylp: a function that returns the new tlyo if instantiated with a tyl that replaces tyli
     bmin: the most restrictive borrow kind that is found on the way to tyli (might be different from b2 since b2 for &uniq{κ} box t would be Owned false whereas bmin would be Uniq κ)
   *)
  (* Theoretically there should be a [={F}=∗ |={F, ∅}▷=>^(steps_bor_kind b1)] after [(tylo).(tyl_own) b1 tid l] where [steps_bor_kind] is 0 for Owned and 1 otherwise as conceptually one step is needed to get from Uniq to Owned. Thus two steps are needed in [place_box_uniq]. However, we can hack around this by exploiting the fact that Read Na1Ord actually takes two steps.  *)
  Definition typed_place (E : elctx) (L : llctx) (tylo : typelike) (b1 : bor_kind) (P : list ectx_item) (tyli : typelike) (b2 : bor_kind) (bmin : bor_kind) (tylp : typelike → typelike) : iProp Σ :=
    (□ ∀ l Φ tid F qL, ⌜lftE ∪ ↑lrustN ⊆ F⌝ →
      lft_ctx -∗ elctx_interp E -∗ llctx_interp L qL -∗ (tylo).(tyl_own) b1 tid l -∗
       (∀ (l' : loc), tyli.(tyl_own) b2 tid l' -∗
                    (∀ tyli2 bmin', typed_place_cond bmin' tyli tyli2 -∗ bmin' ⊑ₖ bmin -∗ tyli2.(tyl_own) b2 tid l' ={F}=∗
                       typed_place_cond bmin' tylo (tylp tyli2) ∗
                              llctx_interp L qL ∗ (tylp tyli2).(tyl_own) b1 tid l) -∗ Φ #l') -∗
       WP (fill P #l) @ F {{ Φ }})%I.

  Lemma place_id E L tyl tyl' b:
    fold_typelike E L tyl' tyl →
    typed_place E L tyl b [] tyl' b (Owned false) id.
  Proof.
    iIntros (Hfold l Φ tid F qL ?) "!# #HLFT #HE HL HP HΦ /=".
    iDestruct (Hfold with "HL HLFT HE") as (Hsz) "#Ho".
    iApply wp_value. iApply ("HΦ" with "[HP]"). by iApply "Ho".
    iIntros (? ?) "Hcond _ $ !#". iFrame.
    iApply (typed_place_cond_mono with "[] [] Hcond"). by iApply bor_kind_incl_refl.
    by iSplit.
  Qed.

  Lemma place_box_owned tyl2 tylp b2 tyli P E L bmin :
    typed_place E L tyl2 (Owned false) P tyli b2 bmin tylp →
    typed_place E L (!box tyl2) (Owned false) (ReadCtx Na1Ord :: P) tyli b2 bmin (!box%T ∘ tylp).
  Proof.
    move => Hp. iIntros (l Φ tid F qL ?) "!# #LFT #HE HL HP HΦ/=".
    iDestruct "HP" as (l') "(Hl' & Hf & Hown)".
    iMod (fupd_mask_mono with "Hown") as "Hown"; first solve_ndisj.
    iDestruct (tyl_own_to_later with "Hown") as "Hown".
    apply tac_wp_bind. wp_read.
    iApply (Hp with "[//] LFT HE HL Hown").
    iIntros (l'') "Hl'' H2". iApply ("HΦ" with "Hl'' [-]").
    iIntros  (tyli2 bmin') "Hcond #Hincl Hown".
    iMod ("H2" with "Hcond Hincl Hown") as "(#Hcond & $ & Hown)" => //.
    iDestruct (typed_place_cond_sz with "Hcond") as %->.
    iSplitR; first by iApply box_tyl_cond.
    iExists _. iFrame. by iApply tyl_own_from_later.
  Qed.

  Lemma place_box_uniq tyl2 tylp b2 tyli κ P E L bmin :
    lctx_lft_alive E L κ →
    typed_place E L tyl2 (Owned false) P tyli b2 bmin tylp →
    typed_place E L (!box tyl2) (Uniq κ) (ReadCtx Na1Ord :: P) tyli b2 (Uniq κ ⊓ₖ bmin) (!box%T ∘ tylp).
  Proof.
    move => Halive Hp. iIntros (l Φ tid F qL ?) "!# #LFT #HE [HL1 HL2] Hown HΦ/=".
    iMod (fupd_mask_mono with "Hown") as "Hown"; first solve_ndisj.
    iMod (Halive with "HE HL2") as (q') "[Htok Hclose1]"; first solve_ndisj.
    iMod (bor_acc_strong with "LFT Hown Htok") as (κ') "(#Hκ' & Hown & Hclose2)"; first solve_ndisj.
    iDestruct "Hown" as (l') "(>Hl' & Hf & Hown)".
    apply tac_wp_bind. iApply (wp_read_na_strong with "Hl'").
    iApply step_fupd_intro; first solve_ndisj. iIntros "!# Hl'".
    iMod (fupd_mask_mono with "Hown") as "Hown"; first solve_ndisj.
    iDestruct (tyl_own_to_later with "Hown") as "Hown".
    iApply step_fupd_intro; first solve_ndisj. iIntros "!#".
    iApply (Hp with "[//] LFT HE HL1 Hown").
    iIntros (l'') "Hl'' H2". iApply ("HΦ" with "Hl'' [-]").
    iIntros  (tyli2 bmin') "Hcond #Hincl Hown".
    iMod ("H2" with "Hcond [] Hown") as "(#Hcond2 & $ & Hown)" => //.
    { iApply bor_kind_incl_trans => //. iApply bor_kind_min_incl_r. }
    iSplitR; first by iApply box_tyl_cond.
    iDestruct (typed_place_cond_sz with "Hcond2") as %->.
    iMod ("Hclose2" with "[] [Hown Hl' Hf]") as "[Hbor Htok]". 3: {
      iMod ("Hclose1" with "Htok") as "$". do 2 iModIntro. by iApply bor_shorten.
    } 2: {
      iModIntro. iExists _. iFrame. by iApply tyl_own_from_later.
    }
    iIntros "!# Hown #Hdead !# !#". iDestruct "Hown" as (?) "(Hmt & Hf & Hown)".
    iExists _. iFrame.
    iDestruct (typed_place_cond_mono _ (Uniq κ') with "[] [] Hcond2") as "(_ & _ & Hcond3 & _)".
    { iApply bor_kind_incl_trans => //. iApply bor_kind_incl_trans. by iApply bor_kind_min_incl_l. done. }
    { by iApply typelike_eq_refl. }
    by iApply "Hcond3".
  Qed.

  Lemma place_box_shr tyl2 tylp b2 tyli κ P E L bmin :
    lctx_lft_alive E L κ →
    typed_place E L tyl2 (Shr κ) P tyli b2 bmin tylp →
    typed_place E L (!box tyl2) (Shr κ) (ReadCtx Na1Ord :: P) tyli b2 bmin (!box%T ∘ tylp).
  Proof.
    move => Halive Hp. iIntros (l Φ tid F qL ?) "!# #LFT #HE [HL1 HL2] Hown HΦ/=".
    iDestruct "Hown" as (l') "[#Hl' #Hshr]".
    iMod (Halive with "HE HL2") as (q') "[[Htok1 Htok2] Hclose1]"; first solve_ndisj.
    iMod (frac_bor_acc with "LFT Hl' Htok1") as (q2) "[>Hown Hclose2]"; first solve_ndisj.
    apply tac_wp_bind. iApply (wp_read_na_strong with "Hown").
    iApply (step_fupd_mask_mono F _ _ (F ∖ ↑shrN)); [solve_ndisj..|].
    iMod ("Hshr" with "[] Htok2") as "Hs"; first solve_ndisj.
    iIntros "!# !#". iMod "Hs" as "[Hs Htok2]". iIntros "!# Hl".
    iApply step_fupd_intro; first solve_ndisj. iIntros "!#".
    iApply (Hp with "[//] LFT HE HL1 Hs").
    iIntros (l'') "Hl'' H2". iApply ("HΦ" with "Hl''"). iIntros  (tyli2 bmin') "Hcond #Hincl Hown".
    iMod ("H2" with "Hcond [] Hown") as "(#Hcond2 & $ & #Hown)" => //.
    iSplitR; first by iApply box_tyl_cond.
    iMod ("Hclose2" with "Hl") as "Htok1". iMod ("Hclose1" with "[$]") as "$".
    iExists _. iFrame "Hl'".
    iIntros "!# !#" (???) "$". by iApply step_fupd_intro; first solve_ndisj.
  Qed.

  Lemma place_uniq_owned κ tyl2 tylp b2 tyli P E L bmin:
    typed_place E L tyl2 (Uniq κ) P tyli b2 bmin tylp →
    typed_place E L (!uniq{κ} tyl2) (Owned false) (ReadCtx Na1Ord :: P) tyli b2 bmin (!uniq{κ}%T ∘ tylp).
  Proof.
    move => Hp. iIntros (l Φ tid F qL ?) "!# #LFT #HE HL HP HΦ/=".
    iDestruct "HP" as (l') "(Hl' & Hown)".
    apply tac_wp_bind. wp_read.
    iApply (Hp with "[//] LFT HE HL Hown").
    iIntros (l'') "Hl'' H2". iApply ("HΦ" with "Hl'' [-]").
    iIntros (tyli2 bmin') "Hcond #Hincl Hown".
    iMod ("H2" with "Hcond [] Hown") as "(#Hcond & $ & Hown)" => //.
    iSplitR; first by iApply uniq_bor_tyl_cond.
    iExists _. by iFrame.
  Qed.

  Lemma place_uniq_uniq κ κ' tyl2 tylp b2 tyli P E L bmin:
    lctx_lft_alive E L κ' →
    typed_place E L tyl2 (Uniq κ) P tyli b2 bmin tylp →
    typed_place E L (!uniq{κ} tyl2) (Uniq κ') (ReadCtx Na1Ord :: P) tyli b2 (Uniq κ' ⊓ₖ bmin) (!uniq{κ}%T ∘ tylp).
  Proof.
    move => Halive Hp. iIntros (l Φ tid F qL ?)"!# #LFT #HE [HL1 HL2] Hown HΦ/=".
    iMod (fupd_mask_mono with "Hown") as "Hown"; first solve_ndisj.
    iMod (Halive with "HE HL2") as (q') "[Htok Hclose1]"; first solve_ndisj.
    iMod (bor_acc_strong with "LFT Hown Htok") as (κ'') "(#Hκ' & Hown & Hclose2)"; first solve_ndisj.
    iDestruct "Hown" as (l') "(>Hl' & Hown)".
    apply tac_wp_bind. wp_read.
    iApply (Hp with "[//] LFT HE HL1 Hown").
    iIntros (l'') "Hl'' H2". iApply ("HΦ" with "Hl'' [-]"). iIntros (tyli2 bmin') "Hcond #Hincl Hown".
    iMod ("H2" with "Hcond [] Hown") as "(#Hcond & $ & Hown)" => //.
    { iApply bor_kind_incl_trans => //. iApply bor_kind_min_incl_r. }
    iSplitR; first by iApply uniq_bor_tyl_cond.
    iMod ("Hclose2" with "[] [Hown Hl']") as "[Hbor Htok]". 3: {
      iMod ("Hclose1" with "Htok") as "$". do 2 iModIntro. by iApply bor_shorten.
    } 2: { iModIntro. iExists _. by iFrame. }
    iIntros "!# Hown #Hdead !# !#". iDestruct "Hown" as (?) "(Hmt & Hown)".
    iExists _. iFrame.
    iDestruct (typed_place_cond_mono _ (Uniq κ') with "[] [] Hcond") as "(_ & _ & _ & #Hcond2)".
    { iApply bor_kind_incl_trans => //. iApply bor_kind_incl_trans. by iApply bor_kind_min_incl_l. iApply bor_kind_incl_refl. }
    { by iApply typelike_eq_refl. }
    by iApply "Hcond2".
  Qed.

  Lemma place_uniq_shr κ κ' tyl2 tylp b2 tyli P E L bmin:
    (* TODO: why do we need to have the outer (shorter) reference here whereas we usually only have the inner (longer) reference *)
    typed_place E L tyl2 (Shr κ') P tyli b2 bmin tylp →
    lctx_lft_alive E L κ' →
    (* TODO understand why we need the lifetime inclusion here and not for any other typed_place else *)
    (* TODO: it feels like the answer to this questions is because we give a lifetime token to ty_share *)
    lctx_lft_incl E L κ' κ →
    typed_place E L (!uniq{κ} tyl2) (Shr κ') (ReadCtx Na1Ord :: P) tyli b2 bmin (!uniq{κ}%T ∘ tylp).
  Proof.
    move => Hp Halive Hincl. iIntros (l Φ tid F qL ?)"!# #LFT #HE (HL1 & HL2) Hown HΦ/=".
    iDestruct "Hown" as (l') "(#Hfrac & #Hown)".
    iDestruct (Hincl with "HL2 HE") as "#Hincl1".
    iMod (Halive with "HE HL2") as (q') "[[Htok1 Htok2] Hclose1]"; first solve_ndisj.
    iMod (lft_incl_acc _ _ (κ ⊓ κ') with "[] Htok1") as (q2) "[Htoki Hclose3]"; first solve_ndisj.
    { iApply lft_incl_glb => //. iApply lft_incl_refl. }
    iMod (frac_bor_acc with "LFT Hfrac Htok2") as (q3) "[>Hl' Hclose4]"; first solve_ndisj.
    apply tac_wp_bind. iApply (wp_read_na_strong with "Hl'").
    iApply (step_fupd_mask_mono F _ _ (F ∖ ↑shrN)); [solve_ndisj..|].
    iMod ("Hown" with "[] Htoki") as "{Hown} Hown"; first solve_ndisj. iIntros "!# !#".
    iMod "Hown" as "[Hown Htoki]".
    iIntros "!# Hl'". iApply step_fupd_intro; first solve_ndisj. iModIntro.
    iApply (Hp with "[//] LFT HE HL1 [Hown]").
    { iApply (tyl_shr_mono with "[] Hown"). iApply lft_incl_glb => //. iApply lft_incl_refl. }
    iIntros (l'') "Hl'' H2". iApply ("HΦ" with "Hl''"). iIntros (tyli2 bmin') "Hcond #Hincl Hown".
    iMod ("H2" with "Hcond Hincl Hown") as "(#Hcond & $ & #Hown)" => //.
    iSplitR; first by iApply uniq_bor_tyl_cond.
    iMod ("Hclose4" with "Hl'") as "Htok2".
    iMod ("Hclose3" with "Htoki") as "Htok1".
    iMod ("Hclose1" with "[$]") as "$".
    iExists _. iFrame "Hfrac". iIntros "!# !#" (???) "$".
    iApply step_fupd_intro; first solve_ndisj.
    iApply (tyl_shr_mono with "[] Hown").
      by iApply lft_intersect_incl_r.
  Qed.

  Lemma place_shr_owned κ tyl2 tylp b2 tyli P E L bmin:
    typed_place E L tyl2 (Shr κ) P tyli b2 bmin tylp →
    typed_place E L (!shr{κ} tyl2) (Owned false) (ReadCtx Na1Ord :: P) tyli b2 (Shr κ ⊓ₖ bmin) (!shr{κ}%T ∘ tylp).
  Proof.
    move => Hp. iIntros (l Φ tid F qL ?) "!# #LFT #HE HL HP HΦ/=".
    iDestruct "HP" as (l') "(Hl' & Hown)".
    apply tac_wp_bind. wp_read.
    iApply (Hp with "[//] LFT HE HL Hown").
    iIntros (l'') "Hl'' H2". iApply ("HΦ" with "Hl'' [-]").
    iIntros (tyli2 bmin') "Hcond #Hincl Hown".
    iMod ("H2" with "Hcond [] Hown") as "(#Hcond & $ & Hown)" => //.
    { iApply bor_kind_incl_trans => //. iApply bor_kind_min_incl_r. }
    iSplitR.
    - iApply (shr_bor_tyl_cond with "[] Hcond").
      iApply bor_kind_incl_trans => //.
      by iApply bor_kind_min_incl_l.
    - iExists _. by iFrame.
  Qed.

  Lemma place_shr_uniq κ κ' tyl2 tylp b2 tyli P E L bmin:
    lctx_lft_alive E L κ' →
    typed_place E L tyl2 (Shr κ) P tyli b2 bmin tylp →
    typed_place E L (!shr{κ} tyl2) (Uniq κ') (ReadCtx Na1Ord :: P) tyli b2 (Shr κ ⊓ₖ bmin) (!shr{κ}%T ∘ tylp).
  Proof.
    move => Halive Hp. iIntros (l Φ tid F qL ?) "!# #LFT #HE [HL1 HL2] Hown HΦ/=".
    iMod (fupd_mask_mono with "Hown") as "Hown"; first solve_ndisj.
    iMod (Halive with "HE HL2") as (q') "[Htok Hclose1]"; first solve_ndisj.
    iMod (bor_acc_cons with "LFT Hown Htok") as "(Hown & Hclose2)"; first solve_ndisj.
    iDestruct "Hown" as (l') "(>Hl' & Hown)".
    apply tac_wp_bind. iApply (wp_read_na_strong with "Hl'").
    iApply step_fupd_intro; first solve_ndisj. iIntros "!# Hl'".
    iApply step_fupd_intro; first solve_ndisj. iIntros "!#".
    iApply (Hp with "[//] LFT HE HL1 Hown").
    iIntros (l'') "Hl'' H2". iApply ("HΦ" with "Hl''"). iIntros (tyli2 bmin') "Hcond #Hincl Hown".
    iMod ("H2" with "Hcond [] Hown") as "(#Hcond & $ & Hown)" => //.
    { iApply bor_kind_incl_trans => //. iApply bor_kind_min_incl_r. }
    iSplitR. {
      iApply (shr_bor_tyl_cond with "[] Hcond").
      iApply bor_kind_incl_trans => //. by iApply bor_kind_min_incl_l.
    }
    iMod ("Hclose2" with "[] [Hown Hl']") as "[Hbor Htok]".
    3: {
      iMod ("Hclose1" with "Htok") as "$". do 2 iModIntro. by iApply "Hbor".
    }
    2: by iExists _; iFrame.
    iIntros "!# Hown !# !#".
    iDestruct "Hown" as (?) "[Hmt Hown]".
    iExists _. iFrame.
    iDestruct (typed_place_cond_mono _ (Shr κ) with "[] [] Hcond") as "[_ #Heq]".
    { iApply bor_kind_incl_trans => //. by iApply bor_kind_min_incl_l. }
    { by iApply typelike_eq_refl. }
      by iApply "Heq".
  Qed.

  Lemma place_shr_shr κ κ' tyl2 tylp b2 tyli P E L bmin:
    lctx_lft_alive E L κ' →
    typed_place E L tyl2 (Shr κ) P tyli b2 bmin tylp →
    typed_place E L (!shr{κ} tyl2) (Shr κ') (ReadCtx Na1Ord :: P) tyli b2 (Shr κ ⊓ₖ bmin) (!shr{κ}%T ∘ tylp).
  Proof.
    move => Halive Hp. iIntros (l Φ tid F qL ?) "!# #LFT #HE [HL1 HL2] Hown HΦ/=".
    iMod (Halive with "HE HL2") as (q') "[Htok Hclose1]"; first solve_ndisj.
    iDestruct "Hown" as (l') "[#Hfrac Hown]".
    iMod (frac_bor_acc with "LFT Hfrac Htok") as (q) "(>Hl' & Hclose2)"; first solve_ndisj.
    apply tac_wp_bind. iApply (wp_read_na_strong with "Hl'").
    iApply step_fupd_intro; first solve_ndisj. iIntros "!# Hl'".
    iApply step_fupd_intro; first solve_ndisj. iIntros "!#".
    iApply (Hp with "[//] LFT HE HL1 Hown").
    iIntros (l'') "Hl'' H2". iApply ("HΦ" with "Hl''"). iIntros (tyli2 bmin') "Hcond #Hincl Hown".
    iMod ("H2" with "Hcond [] Hown") as "(#Hcond & $ & Hown)" => //.
    { iApply bor_kind_incl_trans => //. iApply bor_kind_min_incl_r. }
    iSplitR. {
      iApply (shr_bor_tyl_cond with "[] Hcond").
      iApply bor_kind_incl_trans => //. by iApply bor_kind_min_incl_l.
    }
    iMod ("Hclose2" with "Hl'") as "Htok".
    iMod ("Hclose1" with "Htok") as "$".
    iExists _. by iFrame "Hfrac Hown".
  Qed.

  Lemma place_prod_l tyl1 tyl2 tylp b2 tyli b P E L bmin:
    typed_place E L tyl1 b P tyli b2 bmin tylp →
    typed_place E L (product2_tyl tyl1 tyl2) b (BinOpLCtx OffsetOp (#(LitInt 0)) :: P) tyli b2 bmin ((flip product2_tyl tyl2) ∘ tylp).
  Proof.
    move => Hp. iIntros (l Φ tid F qL ?) "!# #LFT #HE HL HP HΦ /=".
    iMod (product2_tyl_split with "HP") as "(Hown1 & Hown2)"; first solve_ndisj.
    apply tac_wp_bind. wp_op. rewrite shift_loc_0 /=.
    iApply (Hp with "[//] LFT HE HL Hown1").
    iIntros (l') "Hown Hcl". iApply ("HΦ" with "Hown"). iIntros (tyli2 bmin') "Hcond Hincl Hown".
    iMod ("Hcl" with "Hcond Hincl Hown") as "(#Hcond & $ & Hown)" => //.
    iDestruct (typed_place_cond_sz with "Hcond") as %->.
    iSplitR; last by iApply (product2_tyl_combine with "[$] [$]").
    iApply (product2_tyl_cond with "Hcond"). by iApply typed_place_cond_refl.
  Qed.

  Lemma place_prod_r tyl1 tyl2 tylp b2 tyli b P E L bmin (n : Z):
    n = (tyl1.(tyl_size)) →
    typed_place E L tyl2 b P tyli b2 bmin tylp →
    typed_place E L (product2_tyl tyl1 tyl2) b (BinOpLCtx OffsetOp ((Lit $ LitInt n)) :: P) tyli b2 bmin ((product2_tyl tyl1) ∘ tylp).
  Proof.
    move => -> Hp. iIntros (l Φ tid F qL ?) "!# #LFT #HE HL HP HΦ /=".
    iMod (product2_tyl_split with "HP") as "(Hown1 & Hown2)"; first solve_ndisj.
    apply tac_wp_bind. wp_op => /=.
    iApply (Hp with "[//] LFT HE HL Hown2").
    iIntros (l') "Hown Hcl". iApply ("HΦ" with "Hown"). iIntros (tyli2 bmin') "Hcond Hincl Hown".
    iMod ("Hcl" with "Hcond Hincl Hown") as "(#Hcond & $ & Hown)" => //.
    iSplitR.
    { iApply (product2_tyl_cond with "[] Hcond"). by iApply typed_place_cond_refl. }
    by iApply (product2_tyl_combine with "Hown1").
  Qed.

  Lemma use_typed_place tyli2 E L tylo tylo' tylend ty b bmin tylp P p F Φ qL tid T T':
    lftE ∪ ↑lrustN ⊆ F →
    tctx_extract_tyl E L p tylo T T' →
    fold_typelike E L tylo tylo' →
    fold_typelike E L tylend (tylp (tyli2)) →
    typed_place E L tylo' (Owned false) P (◁ ty) b bmin tylp →
    lft_ctx -∗ elctx_interp E -∗ llctx_interp L qL -∗ tctx_interp tid T -∗
      typed_place_cond bmin (◁ ty) tyli2 -∗
            (∀ (l: loc), tyl_own (◁ ty) b tid l -∗ (tyl_own tyli2 b tid l
                  ={F}=∗ tctx_interp tid ((p ◁ₗ tylend) :: T') ∗ llctx_interp L qL) ={F}=∗ Φ #l) -∗
    WP fill P #p @ F {{ Φ }}.
  Proof.
    iIntros (? Hex Hfold Hfoldend HP) "#LFT #HE HL HT Hcond HΦ".
    iMod (Hex with "LFT HE HL HT") as "[HL [[Hp Hf] HT]]"; first solve_ndisj.
    iDestruct (Hfold with "HL LFT HE") as (->) "#Ho".
    iDestruct (Hfoldend with "HL LFT HE") as (Hsz) "#Hend". iApply wp_fupd.
    iApply (HP with "[//] LFT HE HL [Hp]"). by iApply "Ho". iIntros (l') "Hown Hcl".
    iApply ("HΦ" with "Hown"). iIntros "Hown".
    iMod ("Hcl" $! tyli2 bmin with "Hcond [] Hown") as "(Hcond & $ & Hown)".
    { by iApply bor_kind_incl_refl. }
    iDestruct (typed_place_cond_sz with "Hcond") as %->.
    rewrite tctx_interp_cons -Hsz. iFrame.
    by iApply "Hend".
  Qed.

  Lemma read_move tylo tylo' tylend tylp P E L ty p b bmin e T T':
    IntoPlaceExpr e P p →
    tctx_extract_tyl E L p tylo T T' →
    fold_typelike E L tylo tylo' →
    typed_place E L tylo' (Owned false) P (◁ ty) b bmin tylp →
    fold_typelike E L tylend (tylp (◁ (uninit ty.(ty_size)))) →
    Owned false = b →
    Owned false = bmin →
    typed_read E L T e ty ((p ◁ₗ tylend) :: T').
  Proof.
    iIntros (-> ? Hf1 HP Hf2 <- <- Φ tid F qL ?) "!# #LFT #HE Htl HL HT HΦ".
    iApply (use_typed_place (◁ (uninit ty.(ty_size))) with "LFT HE HL HT"); [
      done | done | apply Hf1| done | done | done|..
    ].
    iIntros (l) "Hown Hcl".
    iDestruct (ty_deref with "Hown") as (vl) "[Hl'' Hvl]".
    iDestruct (ty_size_eq with "Hvl") as %?.
    iApply ("HΦ" with "[$] [$]").
    iIntros "!# !# Hl''". iFrame.
    iMod ("Hcl" with "[Hl'']") as "($ & $)" => //.
    iExists _. by iFrame.
  Qed.
  Lemma read_copy tylo tylo' tylend tylp e P E L ty p b bmin T T' `{!Copy ty} :
    IntoPlaceExpr e P p →
    tctx_extract_tyl E L p tylo T T' →
    fold_typelike E L tylo tylo' →
    typed_place E L tylo' (Owned false) P (◁ ty) b bmin tylp →
    fold_typelike E L tylend (tylp (◁ ty)) →
    owned_later_false b →
    bor_kind_alive E L b →
    typed_read E L T e ty ((p ◁ₗ tylend) :: T').
  Proof.
    iIntros (-> ? Hf1 HP ? Hlater Halive Φ tid F qL ?) "!# #LFT #HE Htl [HL1 HL2] HT HΦ".
     iApply (use_typed_place (◁ ty) with "LFT HE HL1 HT"); [
      done | done | apply Hf1| done | done |..
    ].
    { by iApply typed_place_cond_refl. }
    iIntros (l) "Hown Hcl".
    destruct b as [[]|κ|κ] => //=.
    - iDestruct (copy_own with "Hown") as (vl) "[Hl'' #Hvl]".
      iDestruct (ty_size_eq with "Hvl") as %?.
      iApply ("HΦ" with "[$] [$]").
      iIntros "!# !# Hl''". iFrame.
      iMod ("Hcl" with "[Hl'']") as "(H & $)" => //.
      by iApply (ty_ref with "Hl''").
    - iMod (fupd_mask_mono with "Hown") as "Hown"; first solve_ndisj.
      iMod (Halive with "HE HL2") as (q') "[Htok Hclose1]"; first solve_ndisj.
      iMod (bor_acc with "LFT Hown Htok") as "[Hown Hclose2]"; first solve_ndisj.
      iDestruct (copy_own with "Hown") as (vl) "[>Hl'' #Hvl]".
      iApply ("HΦ" with "Hl'' []"); first by iModIntro; iApply "Hvl".
      iIntros "!# !# Hl''". iFrame.
      iMod ("Hclose2" with "[Hl'']") as "[Hown Htok]". by iApply (ty_ref with "Hl''").
      iMod ("Hclose1" with "Htok") as "$".
      by iMod ("Hcl" with "[$Hown //]") as "($ & $)".
    - iDestruct "Hown" as "#Hown".
      iMod (Halive with "HE HL2") as (q') "[Htok Hclose1]"; first solve_ndisj.
      iMod (copy_shr_acc with "LFT Hown [$Htl] Htok") as (q vl) "(Htl & H↦ & Hvl & Hcl2)"; first solve_ndisj.
      { rewrite ->shr_locsE_shrN. solve_ndisj. }
      iApply ("HΦ" with "H↦ Hvl"). iIntros "!# !# Hl''".
      iMod ("Hcl2" with "Htl Hl''") as "[$ Htok]".
      iMod ("Hclose1" with "Htok") as "$".
      by iMod ("Hcl" with "Hown") as "($ & $)".
  Qed.

  Lemma write_own tylo tylo' tylp tylend e P E L ty ty2 p b bmin T T':
    IntoPlaceExpr e P p →
    tctx_extract_tyl E L p tylo T T' →
    fold_typelike E L tylo tylo' →
    typed_place E L tylo' (Owned false) P (◁ ty) b bmin tylp →
    fold_typelike E L tylend (tylp (◁ ty2)) →
    Owned false = b →
    Owned false = bmin →
    ty.(ty_size) = ty2.(ty_size) →
    typed_write E L T e ty2 ((p ◁ₗ tylend) :: T').
  Proof.
    iIntros (-> ? Hf1 HP ? <- <- Hsz Φ tid F qL ?) "!# #LFT #HE HL HT HΦ".
    iApply (use_typed_place (◁ ty2) with "LFT HE HL HT"); [
      done | done | apply Hf1| done | done | done|..
    ].
    iIntros (l') "Hown Hcl".
    iDestruct (ty_deref with "Hown") as (vl) "[Hl'' Hvl]".
    iDestruct (ty_size_eq with "Hvl") as %?.
    iApply ("HΦ" with "[] Hl''"); first by iPureIntro; congruence.
    iIntros "!# !# Hl''". iFrame.
    by iMod ("Hcl" with "[$]") as "($ & $)".
  Qed.

  Lemma write_uniq tylo tylo' tylend tylp e P E L ty p b bmin κ T T':
    IntoPlaceExpr e P p →
    tctx_extract_tyl E L p tylo T T' →
    fold_typelike E L tylo tylo' →
    typed_place E L tylo' (Owned false) P (◁ ty) b bmin tylp →
    fold_typelike E L tylend (tylp (◁ ty)) →
    Uniq κ = b →
    lctx_lft_alive E L κ →
    typed_write E L T e ty ((p ◁ₗ tylend) :: T').
  Proof.
    iIntros (-> ? Hf1 HP ? <- Halive Φ tid F qL ?) "!# #LFT #HE [HL1 HL2] HT HΦ".
    iApply (use_typed_place (◁ ty) with "LFT HE HL1 HT"); [
      done | done | apply Hf1| done | done | ..
    ].
    { by iApply typed_place_cond_refl. }
    iIntros (l') "Hown Hcl /=".
    iMod (fupd_mask_mono with "Hown") as "Hown"; first solve_ndisj.
    iMod (Halive with "HE HL2") as (q') "[Htok Hclose1]"; first solve_ndisj.
    iMod (bor_acc with "LFT Hown Htok") as "[Hown Hclose2]"; first solve_ndisj.
    iDestruct (ty_deref with "Hown") as (vl) "[>Hl' Hvl]".
    iDestruct (ty_size_eq with "Hvl") as ">Hsz".
    iApply ("HΦ" with "Hsz Hl'"). iIntros "!# !# Hown".
    iMod ("Hclose2" with "Hown") as "[Hown Htok]". iMod ("Hclose1" with "Htok") as "$".
    by iMod ("Hcl" with "Hown") as "($ & $)".
  Qed.

  Definition borrowable_uniq (E : elctx) (L : llctx) (κ : lft) (b : bor_kind) : Prop :=
    match b with
    | Owned with_later => with_later = false
    | Uniq κ' => lctx_lft_incl E L κ κ'
    | Shr _ => False
    end.

  Lemma borrow_uniq tylo tylo' tylend tylp e P E L ty p b bmin κ T T':
    IntoPlaceExpr e P p →
    tctx_extract_tyl E L p tylo T T' →
    fold_typelike E L tylo tylo' →
    typed_place E L tylo' (Owned false) P (◁ ty) b bmin tylp →
    fold_typelike E L tylend (tylp (blocked κ ty)) →
    borrowable_uniq E L κ b →
    lctx_bor_kind_incl E L (Uniq κ) bmin →
    typed_borrow_uniq E L T e κ ty ((p ◁ₗ tylend) :: T').
  Proof.
    iIntros (-> ? Hf1 HP ? Hbor Hincl Φ tid F qL ?) "!# #LFT #HE Htl [HL1 HL2] HT HΦ".
    iDestruct (lctx_bor_kind_incl_use with "HL2 HE") as "#Hincl" => //.
    iApply (use_typed_place (blocked κ ty) with "LFT HE HL1 HT"); [
      done | done | apply Hf1| done | done | ..
    ].
    { iApply typed_place_cond_mono => //. by iApply typelike_eq_refl. by iApply unblockable_blocked. }
    iIntros (l') "Hown Hcl /=".
    destruct b as [[]|κ'|κ'] => //=.
    2: iDestruct (Hbor with "HL2 HE") as "#Hincl2".
    2: iMod (fupd_mask_mono with "Hown") as "Hown"; first solve_ndisj.
    all: iMod (fupd_intro_mask' _ lftE) as "Hc"; first solve_ndisj.
    1: iMod (bor_create _ κ with "LFT Hown") as "[Hbor Hinh]"; first solve_ndisj.
    2: iMod (rebor' with "LFT Hincl2 Hown") as "[Hbor Hinh]"; first solve_ndisj.
    all: iMod "Hc" as "_".
    all: iMod ("Hcl" with "Hinh") as "(HT & HL1)".
    all: iApply ("HΦ" with "Hbor Htl [$HL1 $HL2] HT").
  Qed.

  Lemma borrow_shr_uniq tylo tylo' tylend tylp e P E L ty p b bmin κ T T':
    IntoPlaceExpr e P p →
    tctx_extract_tyl E L p tylo T T' →
    fold_typelike E L tylo tylo' →
    typed_place E L tylo' (Owned false) P (◁ ty) b bmin tylp →
    fold_typelike E L tylend (tylp (blocked κ ty)) →
    lctx_lft_alive E L κ →
    borrowable_uniq E L κ b →
    lctx_bor_kind_incl E L (Uniq κ) bmin →
    typed_borrow_shr E L T e κ ty ((p ◁ₗ tylend) :: T').
  Proof.
    iIntros (-> ? Hf1 HP ? Halive Hbor Hincl Φ tid F qL ?) "!# #LFT #HE Htl (HL1 & HL2 & HL3) HT HΦ".
    iDestruct (lctx_bor_kind_incl_use with "HL2 HE") as "#Hincl" => //.
    iMod (Halive with "HE HL2") as (q) "[Htok Hclose1]"; first solve_ndisj.
    iApply (use_typed_place (blocked κ ty) with "LFT HE HL1 HT"); [
      done | done | apply Hf1| done | done | ..
    ].
    { iApply typed_place_cond_mono => //. by iApply typelike_eq_refl. by iApply unblockable_blocked. }
    iIntros (l') "Hown Hcl /=".
    destruct b as [[]|κ'|κ'] => //=.
    2: iDestruct (Hbor with "HL3 HE") as "#Hincl2".
    2: iMod (fupd_mask_mono with "Hown") as "Hown"; first solve_ndisj.
    all: iMod (fupd_intro_mask' _ lftE) as "Hc"; first solve_ndisj.
    1: iMod (bor_create _ κ with "LFT Hown") as "[Hbor Hinh]"; first solve_ndisj.
    2: iMod (rebor' with "LFT Hincl2 Hown") as "[Hbor Hinh]"; first solve_ndisj.
    all: iMod "Hc" as "_".
    all: iMod ("Hcl" with "Hinh") as "(HT & HL1)".
    all: iMod (ty_share with "LFT Hbor Htok") as "[Hshr Htok]"; first solve_ndisj.
    all: iMod ("Hclose1" with "Htok") as "HL2".
    all: iApply ("HΦ" with "Hshr Htl [$HL1 $HL2 $HL3] HT").
  Qed.

  Lemma borrow_shr_shr tylo tylo' tylend tylp e P E L ty p b bmin κ κ' T T':
    IntoPlaceExpr e P p →
    tctx_extract_tyl E L p tylo T T' →
    fold_typelike E L tylo tylo' →
    typed_place E L tylo' (Owned false) P (◁ ty) b bmin tylp →
    fold_typelike E L tylend (tylp (◁ ty)) →
    Shr κ' = b →
    lctx_lft_incl E L κ κ' →
    typed_borrow_shr E L T e κ ty ((p ◁ₗ tylend) :: T').
  Proof.
    iIntros (-> ? Hf1 HP ? <- Hincl Φ tid F qL ?) "!# #LFT #HE Htl (HL1 & HL2) HT HΦ".
    iDestruct (Hincl with "HL2 HE") as "#Hincl".
    iApply (use_typed_place (◁ ty) with "LFT HE HL1 HT"); [
      done | done | apply Hf1| done | done | ..
    ].
    { by iApply typed_place_cond_refl. }
    iIntros (l') "#Hown Hcl /=".
    iMod ("Hcl" with "Hown") as "(HT & HL1)".
    iApply ("HΦ" with "[] Htl [$HL1 $HL2] HT").
     by iApply ty_shr_mono.
  Qed.
End places.
Hint Opaque blocked : typeclass_instances lrust_typing.
(* Hint Resolve read_place_copy | 20 : lrust_typing. *)
(* Hint Resolve write_place read_place_move | 50 : lrust_typing. *)
Hint Resolve place_id place_box_owned place_box_uniq place_box_shr
     place_uniq_owned place_uniq_uniq place_uniq_shr
     place_shr_owned place_shr_uniq place_shr_shr : lrust_typing.
Hint Resolve place_prod_l | 10 : lrust_typing.
Hint Resolve place_prod_r | 20 : lrust_typing.
Hint Mode typed_place + + + + + + + - - - - : lrust_typing.
Hint Opaque typed_read typed_write typed_borrow_uniq typed_borrow_shr typed_place : lrust_typing.
Hint Unfold bor_kind_alive borrowable_uniq lctx_bor_kind_incl : lrust_typing.

Section tests.
  Context `{!typeG Σ}.

  Example test_read_move ty l : ty_size ty = 1%nat → ∃ T2,
    typed_val_expr [] [] [l ◁ₗ ◁ box ty] (
                     ! ! #l
               ) ty T2 ∧ T2 = [l ◁ₗ (◁ box (uninit (ty_size ty)))].
  Proof.
    eexists. split.
    iApply type_deref; [solve_typing..|].
    iApply read_move; solve_typing.
    done. Unshelve. Fail idtac.
  Abort.

  Example test_read_copy ty l `{!Copy ty} κ1 κ2 κ3 : ty_size ty = 1%nat → ∃ T2,
    typed_val_expr [] [κ1 ⊑ₗ [κ2]; κ2 ⊑ₗ [κ3]; κ3 ⊑ₗ []]
                   [l ◁ₗ ◁ box (&uniq{κ1} (&shr{κ2} (&uniq{κ3} ty)))] (
                     ! ! ! ! ! #l
               ) ty T2 ∧ T2 = [l ◁ₗ (◁ box (&uniq{κ1} (&shr{κ2} (&uniq{κ3} ty))))].
  Proof.
    eexists. split.
    iApply type_deref; [solve_typing..|].
    iApply read_copy; solve_typing.
    done. Unshelve. Fail idtac.
  Abort.

  Example test_borrow_uniq ty l κ1 κ2 κ3 e `{!Copy ty} `{!Closed [] e} : ty_size ty = 1%nat →
        typed_body [] [κ1 ⊑ₗ [κ2]; κ2 ⊑ₗ [κ3]; κ3 ⊑ₗ []] []
                   [l ◁ₗ ◁ &uniq{κ2} (&uniq{κ1} (Π [ty; ty]))] e -∗
        typed_body [] [κ1 ⊑ₗ [κ2]; κ2 ⊑ₗ [κ3]; κ3 ⊑ₗ []] []
                   [l ◁ₗ ◁ &uniq{κ2} (&uniq{κ1} (Π [ty; ty]))] (
                     letlocal: "x" : 1%nat in
                     Newlft;;
                     "x" <- (((! ! #l) +ₗ #(ty.(ty_size))) +ₗ #0);;
                     ((! !#l) +ₗ #0) <- (! ! "x");;
                     Endlft;;
                     endlocal: "x" : 1%nat;;
                     e
).
  Proof.
    move => ?. iIntros "He".
    iApply type_letlocal. iIntros (x). simpl_subst.
    iApply (type_newlft [κ1]). iIntros (κ).
    iApply type_seq. {
      iApply (type_assign (&shr{κ} ty) _ _ [x ◁ₗ (◁ uninit 1)] _ [l ◁ₗ (◁ &uniq{κ2} (&uniq{κ1} (Π [ty; ty])))]).
      - iApply write_own; solve_typing.
      - iApply type_borrow_shr.
        iApply borrow_shr_uniq; [simpl; solve_typing..].
      - solve_typing.
    }
    simpl.
    iApply type_seq. {
      iApply (type_assign ty _ _ [l ◁ₗ !uniq{κ2} (!uniq{κ1} (product2_tyl (◁ ty) (product2_tyl (blocked κ ty) (◁ Π []))))] _ [x ◁ₗ (◁ &shr{κ} ty)]).
      - iApply write_uniq; solve_typing.
      - iApply type_deref; [solve_typing..|].
        iApply read_copy; solve_typing.
      - solve_typing.
    }
    simpl.
    iApply (type_endlft); [solve_typing..|].
    iApply type_endlocal; [solve_typing..|].
    iApply "He".
    Unshelve. Fail idtac.
  Abort.

End tests.
