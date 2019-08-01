From lrust.lang Require Import proofmode memcpy.
From lrust.lang.lib Require Import new_delete.
From lrust.typing Require Export type lft_contexts type_context cont_context.
From lrust.typing Require Import uninit.
Set Default Proof Using "Type".

Definition place := expr.
Bind Scope expr_scope with place.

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
    iMod (HT with "LFT HE HL HT") as "(HL & HT)".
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
    iMod (HT1 with "LFT HE HL HT") as "(HL & HT)".
    iApply wp_fupd. iApply ("H" with "LFT HE Htl HL HT").
    iIntros (v) "Htl HL HT".
    iMod (HT2 with "LFT HE HL HT") as "(HL & HT)".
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
    iMod (HT1 with "LFT HE HL HT") as "(HL & HT)".
    iApply wp_fupd. iApply ("H" with "LFT HE Htl HL HT").
    iIntros (v) "Htl HL Hv HT".
    iMod (HT2 with "LFT HE HL HT") as "(HL & HT)".
    by iApply ("HΦ" with "Htl HL Hv HT").
  Qed.

  Global Instance typed_val_expr_mono_flip E L:
    Proper (tctx_incl E L ==> eq ==> eq ==> (flip (tctx_incl E L)) ==> flip (⊢))
           (typed_val_expr E L).
  Proof. intros ????????????. by eapply typed_val_expr_mono. Qed.

  (** Writing and Reading places **)
  (* TODO: write this as a hoare triple? *)
  Definition typed_write (E : elctx) (L : llctx) (T1 : tctx) (p : place) (ty : type) (T2 : tctx) : iProp Σ :=
    (□ ∀ Φ tid F qL, ⌜lftE ∪ (↑lrustN) ⊆ F⌝ →
      lft_ctx -∗ elctx_interp E -∗ llctx_interp L qL -∗ tctx_interp tid T1 -∗
       (∀ (l : loc) vl, ⌜length vl = ty.(ty_size)⌝ -∗ l ↦∗ vl -∗
        ▷ (ty.(ty_own_place) tid l ={F}=∗ llctx_interp L qL ∗ tctx_interp tid T2) -∗ Φ (#l)) -∗
       WP p @ F {{ Φ }})%I.
  Global Arguments typed_write _ _ _%T _%E _%T _%T.

  Lemma typed_write_direct E L ty1 p ty ty2:
    ty1.(ty_size) = ty2.(ty_size) →
    (∀ tid F qL l, ⌜lftE ∪ (↑lrustN) ⊆ F⌝ →
      lft_ctx -∗ elctx_interp E -∗ llctx_interp L qL -∗ ty1.(ty_own_place) tid l ={F}=∗
      ∃ vl, ⌜length vl = ty.(ty_size)⌝ ∗ l ↦∗ vl ∗
        ▷ (ty.(ty_own_place) tid l ={F}=∗ llctx_interp L qL ∗ ty2.(ty_own_place) tid l))%I →
       typed_write E L [p ◁ ty1] p ty [p ◁ ty2].
  Proof.
    iIntros (Hsz Hwrt) "!#". iIntros (Φ tid F qL ?) "#?#? HL HT HΦ".
    rewrite tctx_interp_singleton. iApply wp_fupd.
    iApply (wp_hasty with "HT"). iIntros (l ?) "HT Hf".
    iMod (Hwrt with "[//] [$] [$] HL HT") as (vl) "(% & Hmt & Hcl)".
    iApply ("HΦ" with "[//] Hmt"). iIntros "!# !# ?".
    iMod ("Hcl" with "[$]") as "[$ ?]".
    rewrite tctx_interp_singleton tctx_hasty_loc' // Hsz. by iFrame.
  Qed.

  Lemma typed_write_deref E L ty1 p ty ty2:
    ty1.(ty_size) = ty2.(ty_size) →
    (∀ tid F qL l, ⌜lftE ∪ (↑lrustN) ⊆ F⌝ →
      lft_ctx -∗ elctx_interp E -∗ llctx_interp L qL -∗ ty1.(ty_own_place) tid l ={F}=∗
      ∃ (l' : loc) q, l ↦{q} #l' ∗ |={F}▷=> (∃ vl, l ↦{q} #l' ={F}=∗ ⌜length vl = ty.(ty_size)⌝ ∗ l' ↦∗ vl ∗
        ▷ (ty.(ty_own_place) tid l' ={F}=∗ llctx_interp L qL ∗ ty2.(ty_own_place) tid l)))%I →
       typed_write E L [p ◁ ty1] (!p) ty [p ◁ ty2].
  Proof.
    iIntros (Hsz Hwrt) "!#". iIntros (Φ tid F qL ?) "#?#? HL HT HΦ".
    rewrite tctx_interp_singleton. iApply wp_fupd. wp_bind p.
    iApply (wp_hasty with "HT"). iIntros (l ?) "HT Hf".
    iMod (Hwrt with "[//] [$] [$] HL HT") as (l' q) "[Hmt >Hwrt]".
    wp_read. iMod "Hwrt" as (vl) "Hwrt".
    iMod ("Hwrt" with "[$]") as "(% & Hmt & Hcl)". iModIntro.
    iApply ("HΦ" with "[//] [$]"). iIntros "!# ?".
    iMod ("Hcl" with "[$]") as "[$ ?]".
    rewrite tctx_interp_singleton tctx_hasty_loc' // Hsz. by iFrame.
  Qed.

  (* Technically speaking, we could remvoe the vl quantifiaction here and use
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

  Lemma typed_read_direct E L ty1 p ty ty2:
    ty1.(ty_size) = ty2.(ty_size) →
    (∀ tid F qL l, ⌜lftE ∪ (↑lrustN) ⊆ F⌝ →
      lft_ctx -∗ elctx_interp E -∗ na_own tid F -∗ llctx_interp L qL -∗ ty1.(ty_own_place) tid l ={F}=∗
      ∃ vl q, l ↦∗{q} vl ∗ ▷ ty.(ty_own_val) tid vl ∗
        ▷ (l ↦∗{q} vl ={F}=∗ na_own tid F ∗ llctx_interp L qL ∗ ty2.(ty_own_place) tid l))%I →
       typed_read E L [p ◁ ty1] p ty [p ◁ ty2].
  Proof.
    iIntros (Hsz Hrd) "!#". iIntros (Φ tid F qL ?) "#? #? Htk HL HT HΦ".
    rewrite tctx_interp_singleton. iApply wp_fupd.
    iApply (wp_hasty with "HT"). iIntros (l ?) "HT Hf".
    iMod (Hrd with "[//] [$] [$] [$] HL HT") as (vl q) "(Hmt & Hown & Hcl)".
    iApply ("HΦ" with "Hmt [$]"). iIntros "!# !# ?".
    iMod ("Hcl" with "[$]") as "[$ [$ ?]]".
    rewrite tctx_interp_singleton tctx_hasty_loc' // Hsz. by iFrame.
  Qed.

  Lemma typed_read_deref E L ty1 p ty ty2:
    ty1.(ty_size) = ty2.(ty_size) →
    (∀ tid F qL l, ⌜lftE ∪ (↑lrustN) ⊆ F⌝ →
      lft_ctx -∗ elctx_interp E -∗ na_own tid F -∗ llctx_interp L qL -∗ ty1.(ty_own_place) tid l ={F}=∗
      ∃ (l':loc) q, l↦{q}#l' ∗ |={F}▷=> ∃ vl q', l↦{q}#l' ={F}=∗ l' ↦∗{q'} vl ∗ ▷ ty.(ty_own_val) tid vl ∗
        ▷ (l' ↦∗{q'} vl ={F}=∗ na_own tid F ∗ llctx_interp L qL ∗ ty2.(ty_own_place) tid l))%I →
       typed_read E L [p ◁ ty1] !p ty [p ◁ ty2].
  Proof.
    iIntros (Hsz Hrd) "!#". iIntros (Φ tid F qL ?) "#? #? Htk HL HT HΦ".
    rewrite tctx_interp_singleton. iApply wp_fupd. wp_bind p.
    iApply (wp_hasty with "HT"). iIntros (l ?) "HT Hf".
    iMod (Hrd with "[//] [$] [$] [$] HL HT") as (l' q) "(Hmt & >Hrd)".
    wp_read. iMod "Hrd" as (vl q') "Hrd".
    iMod ("Hrd" with "[$]") as "(Hmt & Hown & Hcl)".
    iApply ("HΦ" with "Hmt [$]"). iIntros "!# !# ?".
    iMod ("Hcl" with "[$]") as "[$ [$ ?]]".
    rewrite tctx_interp_singleton tctx_hasty_loc' // Hsz. by iFrame.
  Qed.
End typing.

(* Definition typed_val_expr_ty `{!typeG Σ} (E : elctx) (L : llctx) (T : tctx) *)
    (* (e : expr) (ty : type) : iProp Σ := *)
  (* typed_val_expr E L T e ty []. *)
(* Arguments typed_val_expr_ty {_ _} _ _ _ _%E _%T. *)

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
    (∀ (l : loc), typed_body E L C ((#l ◁ uninit n)::T) (subst x #l e)) -∗
    typed_body E L C T (letlocal: x : n in e).
  Proof.
    iIntros (HC) "He". iIntros (tid) "#? #? ????".
    wp_bind (new _). iApply wp_new => //. lia.
    iIntros "!#" (l) "[Hf Hl]". wp_let. iApply ("He" with "[//] [//] [$] [$] [$]").
    rewrite tctx_interp_cons tctx_hasty_loc Nat2Z.id /=. iFrame.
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

  Lemma type_seq' E L T T1 T2 C e e' :
    Closed [] e' →
    typed_statement E L T1 e T2 -∗
    typed_body E L C (T2 ++ T) e' -∗
    typed_body E L C (T1 ++ T) (e ;; e').
  Proof.
    iIntros (Hc) "He He'". iIntros (tid) "#LFT #HE Htl HL HC HT". rewrite tctx_interp_app.
    iDestruct "HT" as "[HT1 HT]". wp_bind e.
    iApply ("He" with "LFT HE Htl HL HT1").
    iIntros (v) "/= Htl HL HT2". wp_seq.
    iApply ("He'" with "LFT HE Htl HL HC [HT2 HT]").
    rewrite tctx_interp_app. by iFrame.
  Qed.

  (* We do not make the [typed_statement] hypothesis part of the
     Iris hypotheses, because we want to preserve the order of the
     hypotheses. The is important, since proving [typed_statement]
     will instantiate [T1] and [T2], and hence we know what to search
     for the following hypothesis. *)
  Lemma type_seq E L T T' T1 T2 C e e' :
    Closed [] e' →
    typed_statement E L T1 e T2 →
    tctx_extract_ctx E L T1 T T' →
    typed_body E L C (T2 ++ T') e' -∗
    typed_body E L C T (e ;; e').
  Proof.
    unfold tctx_extract_ctx. iIntros (? He ->) "?". iApply type_seq'; last done.
    iApply He.
  Qed.

  Lemma type_endlocal {E L} C T (n : Z) e ty p :
    Closed [] e → n = ty.(ty_size) →
    typed_body E L C T e -∗
    typed_body E L C ((p ◁ ty)::T) (endlocal: p : n ;; e)%E.
  Proof.
    iIntros (HC Hsz) "He". iIntros (tid) "#? #? ???".
    rewrite tctx_interp_cons. iIntros "[Hp HT]".
    wp_bind p. iApply (wp_hasty with "Hp"). iIntros (l ?) "Hp Hf".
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
  Lemma type_endlft E L C T1 T2 κ κs e :
    Closed [] e → UnblockTctx κ T1 T2 →
    typed_body E L C T2 e -∗ typed_body E ((κ ⊑ₗ κs) :: L) C T1 (Endlft ;; e).
  Proof.
    iIntros (Hc Hub) "He". iIntros (tid) "#LFT #HE Htl [Hκ HL] HC HT".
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

  Lemma type_deref {E L} ty T1 T1' T T' p :
    ty.(ty_size) = 1%nat → typed_read E L T1 p ty T1' →
    tctx_extract_ctx E L T1 T T' →
    typed_val_expr E L T (!p) ty (T1' ++ T').
  Proof.
    unfold tctx_extract_ctx. iIntros (Hsz Hread -> Φ tid qL) "#LFT #HE Htl HL HT HΦ".
    rewrite tctx_interp_app. iDestruct "HT" as "[HT1 HT']".
    wp_bind p. iApply (Hread with "[] [] [] [$] [$] [$]") => //.
    iIntros (l vl q) "Hl Hvl Hclose".
    iDestruct (ty_size_eq with "Hvl") as "#>%". rewrite ->Hsz in *.
    destruct vl as [|v [|]]; try done.
    rewrite heap_mapsto_vec_singleton. iApply wp_fupd. wp_read.
    iMod ("Hclose" with "Hl") as "(Htl & HL & Hown2)".
    by iApply ("HΦ" with "[$] [$] [$] [$]").
  Qed.

  Lemma write_place E L p ty ty':
    ty.(ty_size) = ty'.(ty_size) →
    typed_write E L [p ◁ ty'] p ty [p ◁ ty].
  Proof.
    move => Hsz. apply typed_write_direct => //.
    iIntros (tid F qL l ?) "_ _ $ HT !#".
    iDestruct (ty_deref with "HT") as (vl) "[Hmt Hl]".
    iDestruct (ty_size_eq with "Hl") as %?.
    iExists _. iFrame. iSplit; first by iPureIntro; congruence.
    by iIntros "!# ?".
  Qed.

  Lemma read_place_copy E L p ty `{!Copy ty} :
    typed_read E L [p ◁ ty] p ty [p ◁ ty].
  Proof.
    apply typed_read_direct => //. iIntros (???? _) "_ _ $ $ HT".
    iDestruct (copy_own with "HT") as (vl) "[Hmt #Hvl]".
    iModIntro. iExists _, _. iFrame "Hvl∗".
    iIntros "!# Hl !#". by iApply (ty_ref with "Hl Hvl").
  Qed.

  Lemma read_place_move E L p ty :
    typed_read E L [p ◁ ty] p ty [p ◁ uninit (ty.(ty_size))].
  Proof.
    apply typed_read_direct => //. iIntros (???? _) "_ _ $ $ HT".
    iDestruct (ty_deref with "HT") as (vl) "[Hmt Hvl]".
    iDestruct (ty_size_eq with "Hvl") as %?.
    iModIntro. iExists _, _. iFrame "Hvl∗".
    iIntros "!# Hl !#". iExists _. by iFrame.
  Qed.

End typing_rules.

Hint Resolve read_place_copy | 20 : lrust_typing.
Hint Resolve write_place read_place_move | 50 : lrust_typing.
Hint Opaque typed_read typed_write : lrust_typing.
