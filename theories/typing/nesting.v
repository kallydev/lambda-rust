From Coq Require Import Qcanon.
From iris.proofmode Require Import tactics.
From lrust.typing Require Export type.
From lrust.typing Require Import programs uninit int bool type_context lft_contexts product own uniq_bor shr_bor.
Set Default Proof Using "Type".

From lrust.typing Require Import bool.
From iris.bi Require Import big_op derived_laws_sbi.
Import interface.bi derived_laws_bi.bi derived_laws_sbi.bi.
Section sep_list.
  Context {PROP : bi}.
  Implicit Types Ps Qs : list PROP.
  Implicit Types A : Type.
  Context {A : Type}.
  Implicit Types l : list A.
  Implicit Types Φ Ψ : nat → A → PROP.

  Lemma big_sepL_insert Φ l i x y:
    l !! i = Some y →
    ([∗ list] k↦y ∈ l, Φ k y) ∗ Φ i x ⊣⊢
    ([∗ list] k↦y ∈ <[i := x]> l, Φ k y) ∗ Φ i y.
  Proof.
    move => Hlen. have ? := lookup_lt_Some _ _ _ Hlen.
    rewrite -(take_drop_middle _ _ _ Hlen) insert_app_r_alt take_length_le; try lia.
    rewrite -minus_diag_reverse /= !big_sepL_app !big_sepL_cons take_length_le -? plus_n_O; last lia.
    by rewrite 2!(sep_comm (Φ i _) _) -!(sep_assoc _ _ (Φ i _)) (sep_comm (Φ _ _)).
  Qed.
End sep_list.


Section product_split.
  Context `{!typeG Σ}.

  Program Definition blocked (κ:lft) (ty:type) : type :=
    {| ct_size := (ty).(ty_size);
       ct_own tid l := ([†κ] ={lftE}=∗ ty.(ty_own_place) tid l) ∨ ty.(ty_own_place) tid l;
       ct_shr κ' tid l := True
    |}%I.
  Next Obligation. Admitted.
  Next Obligation. by iIntros (????????) "?? $". Qed.
  Next Obligation. by iIntros (??????) "? ?". Qed.

  Class UnblockTctx (κ : lft) (T1 T2 : tctx) : Prop :=
    unblock_tctx : ∀ tid, [†κ] -∗ tctx_interp tid T1 ={⊤}=∗ ▷ tctx_interp tid T2.

  Global Instance unblock_tctx_nil κ : UnblockTctx κ [] [].
  Proof. by iIntros (tid) "_ $". Qed.

  Global Instance unblock_tctx_cons_unblock T1 T2 p κ ty :
    UnblockTctx κ T1 T2 →
    UnblockTctx κ ((p ◁{κ} ty)::T1) ((p ◁ ty)::T2).
  Proof.
    iIntros (H12 tid) "#H†". rewrite !tctx_interp_cons. iIntros "[H HT1]".
    iMod (H12 with "H† HT1") as "$". iDestruct "H" as (v) "[% [H Hf]]".
    iExists (v). iMod ("H" with "H†") as "$". by iFrame.
  Qed.

  Global Instance unblock_tctx_cons κ T1 T2 x :
    UnblockTctx κ T1 T2 → UnblockTctx κ (x::T1) (x::T2) | 100.
  Proof.
    iIntros (H12 tid) "#H†". rewrite !tctx_interp_cons. iIntros "[$ HT1]".
    by iMod (H12 with "H† HT1") as "$".
  Qed.

  Class UnblockTy (κ : lft) (ty1 ty2 : type) : Prop :=
    unblock_ty : ∀ l tid E, ⌜lftE ⊆ E⌝ -∗ [†κ] -∗ ty1.(ty_own_place) tid l  ={E}▷=∗ ty2.(ty_own_place) tid l.

  Global Instance unblock_blocked κ ty : UnblockTy κ (blocked κ ty) ty.
  Proof.
    iIntros (l tid E ?) "HK".
    iDestruct 1 as "[Hun|?]" => //. iApply (fupd_mask_mono lftE) => //.
    iMod ("Hun" with "HK"). done.
  Qed.

  Global Instance unblock_uniq κ κ' ty1 ty2 `{!UnblockTy κ ty1 ty2} :
    UnblockTy κ (&uniq{κ'}ty1) (&uniq{κ'}ty2).
  Proof.
    iIntros (l tid E ?) "HK".
    iDestruct 1 as (l') "[Hm Hfrac]". iExists _. iFrame.
    (* atomic access? *)
  Abort.
    (* iMod bor_acc_atomic. *)
    (* => //. iApply (fupd_mask_mono lftE) => //. *)
    (* iMod ("Hun" with "HK"). done. *)
  (* Qed. *)


  Definition typed_readable_ptr (E : elctx) (L : llctx) (ptr : type → type) (P : list ectx_item) (ty1 : type) (ty2 : type) : iProp Σ :=
    (□ ∀ l Φ tid F qL, ⌜lftE ∪ ↑lrustN ⊆ F⌝ → ⌜ty1.(ty_size) = ty2.(ty_size)⌝ →
      lft_ctx -∗ elctx_interp E -∗ llctx_interp L qL -∗ (ptr ty1).(ty_own_place) tid l  -∗
       (∀ (l' : loc), ty1.(ty_own_place) tid l' ={F}=∗
                    (ty2.(ty_own_place) tid l' ={F}=∗ ⌜(ptr ty1).(ty_size) = (ptr ty2).(ty_size)⌝ ∗
                              llctx_interp L qL ∗ (ptr ty2).(ty_own_place) tid l) ={F}=∗ Φ #l') -∗
       WP (fill (reverse P) #l) @ F {{ Φ }})%I.

  Definition typed_readable_shr_ptr (E : elctx) (L : llctx) (ptr : type → type) (P : list ectx_item) (κ : lft) (ty1 : type) (ty2 : type) : iProp Σ :=
    (□ ∀ l Φ tid F qL, ⌜lftE ∪ ↑lrustN ⊆ F⌝ → ⌜ty1.(ty_size) = ty2.(ty_size)⌝ →
      lft_ctx -∗ elctx_interp E -∗ llctx_interp L qL -∗ (ptr ty1).(ty_own_place) tid l  -∗
       (∀ (l' : loc), ty1.(ty_shr) κ tid l' ={F}=∗
                    (ty2.(ty_shr) κ tid l' ={F}=∗ ⌜(ptr ty1).(ty_size) = (ptr ty2).(ty_size)⌝ ∗
                              llctx_interp L qL ∗ (ptr ty2).(ty_own_place) tid l) -∗ Φ #l') -∗
       WP (fill P #l) @ F {{ Φ }})%I.

  Lemma readable_own ptr P E L n ty1 ty2:
    typed_readable_ptr E L ptr P (own_ptr n ty1) (own_ptr n ty2) →
    typed_readable_ptr E L (ptr ∘ own_ptr n) (ReadCtx Na1Ord :: P) ty1 ty2.
  Proof.
    move => Hread. iIntros (l Φ tid F qL ? Hsz) "!# #HLFT #HE HL HP HΦ/=".
    rewrite reverse_cons fill_app. apply tac_wp_bind. iApply (Hread with "[//] [//] [$] [$] [$] [$]").
    iIntros (l') "Hown !# Hcl". iDestruct "Hown" as (l'') "[Hl' [Hp Hfree]]". iModIntro.
    iApply wp_fupd. wp_read. iMod ("HΦ" with "[$]") as "HΦ". iApply "HΦ".
    iIntros "Hp". iMod ("Hcl" with "[-]") as "($ & $)" => //.
    iExists _. rewrite Hsz. iFrame.
  Qed.

  Lemma readable_id E L ty1 ty2:
    typed_readable_ptr E L id [] ty1 ty2.
  Proof.
    iIntros (l Φ tid F qL ? ?) "!# #HLFT #HE HL HP HΦ/=".
    iApply wp_fupd. iApply wp_value. iMod ("HΦ" with "[$]") as "HΦ". iApply "HΦ". iIntros "$".
      by iFrame.
  Qed.

  Definition updatable_uniq κ ty1 ty2 : iProp Σ :=
    (∀ l tid, [†κ] -∗ ty2.(ty_own_place) tid l ={lftE}=∗ ty1.(ty_own_place) tid l)%I.

  Lemma updatable_uniq_blocked κ κ' ty :
    κ' ⊑ κ -∗
    □ updatable_uniq κ ty (blocked κ' ty).
  Proof.
    iIntros "#Hleq !#" (??) "#H Hb !# !#".
    iMod "Hb" as "[Hb|$]" => //.
    iMod ("Hb" with "[]") => //. admit.
  Admitted.

  Lemma readable_uniq ptr P E L ty1 ty2 κ:
    (* lctx_lft_alive E L κ → subtype E L ty2 ty1 → *)
    lctx_lft_alive E L κ →
    typed_readable_ptr E L ptr P (&uniq{κ}ty1) (&uniq{κ}ty2) →
    □updatable_uniq κ ty1 ty2 -∗
    typed_readable_ptr E L (ptr ∘ uniq_bor κ) (ReadCtx Na1Ord :: P) ty1 ty2.
  Proof.
    move => Halive Hread. iIntros "#Hsub" (l Φ tid F qL ? Hsz) "!# #LFT #HE [HL1 HL2] HP HΦ/=".
    (* iDestruct (Hsub with "[$] [$]") as "#(_ & #Hsub & _)". *)
    rewrite reverse_cons fill_app. apply tac_wp_bind. iApply (Hread with "[//] [//] [$] [$] HL1 [$]").
    iMod (Halive with "HE HL2") as (q) "[Hκ Hclose]"; first solve_ndisj.
    iIntros (l') "Hown !# Hcl". iDestruct "Hown" as (l'') "[Hl' Hbor]".
    iMod (bor_acc_strong with "LFT Hbor Hκ") as (κ') "(#Hκ' & Hp & Hclose')"; first solve_ndisj.
    iApply wp_fupd. iModIntro. wp_read.
    iMod (fupd_intro_mask' _ lftE) as "Hc"; first solve_ndisj. iMod "Hp". iMod "Hc" as "_".
    iMod ("HΦ" with "[$]") as "HΦ". iApply "HΦ". iIntros "Hp".
    iMod ("Hclose'" $! (|={lftE}=> ty_own_place ty2 tid l'')%I with "[] Hp") as "[? Htok]".
    - iIntros "!# H1 #H2". do 2 iModIntro.
      iMod (lft_incl_dead with "Hκ' H2") => //.
      iApply "Hsub" => //.   admit.
    - iMod ("Hclose" with "Htok") as "$".
      iMod ("Hcl" with "[-]") as "($ & $)" => //.
      iExists _. iFrame. by iApply bor_shorten.
  (* Qed. *)
  Admitted.

  (* Lemma readable_shr ptr P E L ty1 ty2 κ: *)
  (*   lctx_lft_alive E L κ → ty1 = ty2 → *)
  (*   typed_readable_ptr E L ptr P (&shr{κ}ty1) (&shr{κ}ty2) → *)
  (*   typed_readable_ptr E L (ptr ∘ shr_bor κ) (P ++ [ReadCtx Na1Ord]) ty1 ty2. *)
  (* Proof. *)
  (*   move => Halive <- Hread. iIntros (l Φ tid F qL ? Hsz) "!# #LFT #HE [HL1 HL2] HP HΦ/=". *)
  (*   rewrite fill_app. apply tac_wp_bind. iApply (Hread with "[//] [//] [$] [$] HL1 [$]"). *)
  (*   iMod (Halive with "HE HL2") as (q) "[Hκ Hclose]"; first solve_ndisj. *)
  (*   iIntros (l') "Hown Hcl". iDestruct "Hown" as ([|[[|l''|]|] []]) "[Hl' Hbor]" => //=. *)
  (*   rewrite heap_mapsto_vec_singleton. wp_read. *)
  (* Abort. *)

  Lemma product_split tid l tyl :
    (Π tyl).(ty_own_place) tid l ⊣⊢ [∗ list] i↦ty ∈ tyl, ty.(ty_own_place) tid (l +ₗ (Π (take i tyl)).(ty_size)).
  Proof.
    elim: tyl l => // ty tyl IH l /=. rewrite IH shift_loc_0.
    by setoid_rewrite <-shift_loc_assoc_nat.
  Qed.

  Lemma readable_product ptr P (n : nat) tyl E L ty1 ty2:
    (n < length tyl)%nat →
    typed_readable_ptr E L ptr P (Π (<[n := ty1]>tyl)) (Π (<[n := ty2]>tyl)) →
    typed_readable_ptr E L (ptr ∘ (λ t, Π (<[n := t]>tyl))) (BinOpLCtx OffsetOp #(ty_size (Π (take n tyl))) :: P) ty1 ty2.
  Proof.
    move => ? Hread. iIntros (l Φ tid F qL ? Hsz) "!# #HLFT #HE HL HP HΦ/=".
    (* rewrite fill_app. apply tac_wp_bind. iApply (Hread with "[//] [] [$] [$] [$] [$]"). { *)
      (* admit. *)
    (* } *)
    (* iIntros (l') "Hown Hcl". rewrite product_split. *)
    (* iDestruct "Hown" as (l'') "[Hl' [Hp Hfree]]". *)
    (* wp_read. iApply ("HΦ" with "[$]"). *)
    (* iIntros "Hp". iMod ("Hcl" with "[-]") as "($ & $)" => //. *)
    (* iExists _. rewrite Hsz. iFrame. *)
  Admitted.

  Lemma read_move ptr P E L ty p:
    typed_readable_ptr E L ptr P ty (uninit ty.(ty_size)) →
    typed_read E L [p ◁ ptr ty] (fill (reverse P) p) ty [p ◁ ptr $ uninit ty.(ty_size)].
  Proof.
    iIntros (HP Φ tid F qL ?) "!# #HLFT #HE Htl HL HT HΦ".
    apply tac_wp_bind. rewrite tctx_interp_singleton.
    iApply (wp_hasty with "[$]"). iIntros (l ?) "Hp ?".
    iApply (HP with "[//] [//] [$] [$] HL [$]").
    iIntros (l') "Hown !# Hcl".
    iDestruct (ty_deref with "Hown") as (vl) "[Hl'' Hvl]".
    iDestruct (ty_size_eq with "Hvl") as %?.
    iApply ("HΦ" with "[$] [$]").
    iIntros "!# !# Hl''". iFrame.
    iMod ("Hcl" with "[Hl'']") as (Hsz) "($ & ?)".
    - iExists _. by iFrame.
    - rewrite tctx_interp_singleton tctx_hasty_loc' // Hsz. by iFrame.
  Qed.

  Lemma read_copy ptr P E L ty p `{!Copy ty} :
    typed_readable_ptr E L ptr P ty ty →
    typed_read E L [p ◁ ptr ty] (fill (reverse P) p) ty [p ◁ ptr ty].
  Proof.
    iIntros (HP Φ tid F qL ?) "!# #HLFT #HE Htl HL HT HΦ".
    apply tac_wp_bind. rewrite ->tctx_interp_singleton.
    iApply (wp_hasty with "[$]"). iIntros (l ?) "Hp ?".
    iApply (HP with "[//] [//] [$] [$] HL [$]").
    iIntros (l') "Hown !# Hcl".
    iDestruct (copy_own with "Hown") as (vl) "[Hl'' #Hvl]".
    iDestruct (ty_size_eq with "Hvl") as %?.
    iApply ("HΦ" with "[$] [$]").
    iIntros "!# !# Hl''". iFrame.
    iMod ("Hcl" with "[Hl'']") as (Hsz) "($ & ?)".
    - by iApply (ty_ref with "Hl''").
    - rewrite tctx_interp_singleton tctx_hasty_loc' //. by iFrame.
  Qed.

  Lemma write ptr P E L ty1 ty2 p :
    ty1.(ty_size) = ty2.(ty_size) →
    typed_readable_ptr E L ptr P ty1 ty2 →
    typed_write E L [p ◁ ptr ty1] (fill (reverse P) p) ty2 [p ◁ ptr ty2].
  Proof.
    iIntros (? HP Φ tid F qL ?) "!# #HLFT #HE HL HT HΦ".
    apply tac_wp_bind. rewrite ->tctx_interp_singleton.
    iApply (wp_hasty with "[$]"). iIntros (l ?) "Hp ?".
    iApply (HP with "[//] [//] [$] [$] HL [$]").
    iIntros (l') "Hown !# Hcl".
    iDestruct (ty_deref with "Hown") as (vl) "[Hl' Hvl]".
    iDestruct (ty_size_eq with "Hvl") as %?.
    iApply ("HΦ" with "[] [$]"). by iPureIntro; congruence.
    iIntros "!# !# Hl'".
    iDestruct (ty_deref with "Hl'") as (vl') "[Hl' Hvl']".
    iMod ("Hcl" with "[Hl' Hvl']") as (Hsz) "($ & ?)".
    - by iApply (ty_ref with "Hl'").
    - rewrite tctx_interp_singleton tctx_hasty_loc' // Hsz. by iFrame.
  Qed.

  Lemma borrow_uniq ptr P E L ty p κ :
    typed_readable_ptr E L ptr P ty (blocked κ ty) →
    typed_borrow_uniq E L [p ◁ ptr ty] (fill (reverse P) p) κ ty [p ◁ ptr (blocked κ ty)].
  Proof.
    iIntros (HP Φ tid F qL ?) "!# #HLFT #HE Htl HL HT HΦ".
    apply tac_wp_bind. rewrite ->tctx_interp_singleton.
    iApply (wp_hasty with "[$]"). iIntros (l ?) "Hp ?".
    iApply (HP with "[//] [//] [$] [$] HL [$]").
    iIntros (l') "Hown". iApply (fupd_mask_mono lftE); first solve_ndisj.
    iMod (bor_create lftE κ (|={lftE}=> ty_own_place ty tid l')%I with "[//] Hown") as "[Hbor Hend]"; first solve_ndisj.
    iIntros "!# Hp". iMod ("Hp" with "[Hend]") as (Hsz) "[HL Hl]".
    - iLeft.
      iIntros "Hk". iApply (fupd_mask_mono F) => //. iApply ("Hend" with "Hk").
    - iModIntro. iApply ("HΦ" with "[$] [$] [$]").
      rewrite tctx_interp_singleton tctx_hasty_loc' // Hsz. by iFrame.
  Qed.
    (*   iDestruct (ty_deref with "Hown") as (vl) "[Hl' Hvl]". *)
  (*   iDestruct (ty_size_eq with "Hvl") as %?. *)
  (*   iApply ("HΦ" with "[] [$] [$]"). by iPureIntro; congruence.     *)
  (*   iIntros "!# Hl'". *)
  (*   iDestruct (ty_deref with "Hl'") as (vl') "[Hl' Hvl']". *)
  (*   iMod ("Hcl" with "[Hl' Hvl']") as (Hsz) "($ & ?)". *)
  (*   - by iApply (ty_ref with "Hl'"). *)
  (*   - rewrite tctx_interp_singleton tctx_hasty_loc' // Hsz. by iFrame.  *)
  (* Qed. *)

  Example test0 E L p κ:
    lctx_lft_alive E L κ →
    typed_write E L [p ◁ &uniq{κ} int] (!p) bool [p ◁ &uniq{κ} bool].
  Proof.
    intros ?.
    eapply (write (λ t, uniq_bor κ t)  [ReadCtx Na1Ord]) => //.
    eapply (readable_uniq id) => //. admit.
    eapply readable_id.
  Admitted.


  Example test E L p n ty:
    typed_read E L [p ◁ own_ptr n (own_ptr n ty)] (! !p) ty [p ◁ own_ptr n $ own_ptr n $ uninit ty.(ty_size)].
  Proof.
    eapply (read_move (λ t, own_ptr n (own_ptr n t)) [ReadCtx Na1Ord; ReadCtx Na1Ord]).
    eapply (readable_own ((λ t, own_ptr n t))).
    eapply (readable_own id).
    eapply readable_id.
  Qed.

  Example test2 E L p n κ ty `{!Copy ty} :
    lctx_lft_alive E L κ →
    typed_read E L [p ◁ own_ptr n (&uniq{κ} (own_ptr n ty))] (! ! !p) ty [p ◁ own_ptr n (&uniq{κ} (own_ptr n ty))].
  Proof.
    move => ?.
    eapply (read_copy (λ t, own_ptr n (&uniq{κ} (own_ptr n t))) [ReadCtx Na1Ord; ReadCtx Na1Ord; ReadCtx Na1Ord]) => //.
    eapply (readable_own ((λ t, own_ptr n (&uniq{κ} t)))).
    eapply (readable_uniq ((λ t, own_ptr n t))) => //.
    eapply (readable_own id).
    eapply readable_id.
  Qed.

  Example test3 E L p n ty:
    typed_read E L [p ◁ own_ptr n (Π[bool; ty])] ((!p +ₗ #1)) ty [p ◁ own_ptr n (Π[bool; uninit ty.(ty_size)])].
  Proof.
    eapply (read_move (λ t, own_ptr n (Π[bool;t])) [BinOpLCtx OffsetOp #1; ReadCtx Na1Ord]).
    Eval cbn in (readable_product (λ t, own_ptr n t) [ReadCtx Na1Ord] 1%nat [bool; ty]).
    eapply (readable_product (λ t, own_ptr n t) _ 1%nat [bool; ty]) => /=. lia.
    eapply (readable_own id []).
    eapply readable_id.
  Qed.


(*   (** General splitting / merging for pointer types *) *)
(*   Fixpoint hasty_ptr_offsets (p : path) (ptr: type → type) tyl (off : nat) : tctx := *)
(*     match tyl with *)
(*     | [] => [] *)
(*     | ty :: tyl => *)
(*       (p +ₗ #off ◁ ptr ty) :: hasty_ptr_offsets p ptr tyl (off + ty.(ty_size)) *)
(*     end. *)

(*   Lemma hasty_ptr_offsets_offset (l : loc) p (off1 off2 : nat) ptr tyl tid : *)
(*     eval_path p = Some #l → *)
(*     tctx_interp tid $ hasty_ptr_offsets (p +ₗ #off1) ptr tyl off2 ≡ *)
(*     tctx_interp tid $ hasty_ptr_offsets p ptr tyl (off1 + off2)%nat. *)
(*   Proof. *)
(*     intros Hp. *)
(*     revert off1 off2; induction tyl; intros off1 off2; simpl; first done. *)
(*     rewrite !tctx_interp_cons. f_equiv; last first. *)
(*     { by rewrite IHtyl assoc_L. } *)
(*     apply tctx_elt_interp_hasty_path. clear Hp. simpl. *)
(*     clear. destruct (eval_path p); last done. destruct v; try done. *)
(*     destruct l; try done. rewrite shift_loc_assoc Nat2Z.inj_add //. *)
(*   Qed. *)

(*   Lemma tctx_split_ptr_prod E L ptr tyl : *)
(*     (∀ p ty1 ty2, *)
(*         tctx_incl E L [p ◁ ptr $ product2 ty1 ty2] *)
(*                       [p ◁ ptr ty1; p +ₗ #ty1.(ty_size) ◁ ptr ty2]) → *)
(*     (∀ tid ty vl, (ptr ty).(ty_own) tid vl -∗ ⌜∃ l : loc, vl = [(#l) : val]⌝) → *)
(*     ∀ p, tctx_incl E L [p ◁ ptr $ product tyl] (hasty_ptr_offsets p ptr tyl 0). *)
(*   Proof. *)
(*     iIntros (Hsplit Hloc p tid q) "#LFT #HE HL H". *)
(*     iInduction tyl as [|ty tyl IH] "IH" forall (p). *)
(*     { rewrite tctx_interp_nil. auto. } *)
(*     rewrite product_cons. iMod (Hsplit with "LFT HE HL H") as "(HL & H)". *)
(*     cbn -[tctx_elt_interp]. *)
(*     iDestruct "H" as "[Hty Htyl]". iDestruct "Hty" as (v) "[Hp Hty]". iDestruct "Hp" as %Hp.  *)
(*     iDestruct (Hloc with "Hty") as %[l [=->]]. *)
(*     iAssert (tctx_elt_interp tid (p +ₗ #0 ◁ ptr ty)) with "[Hty]" as "$". *)
(*     { iExists #l. iSplit; last done. simpl; by rewrite Hp shift_loc_0. } *)
(*     iMod ("IH" with "HL [Htyl]") as "($ & Htyl)". *)
(*     { auto. } *)
(*     iClear "IH". rewrite (hasty_ptr_offsets_offset l) // -plus_n_O //. *)
(*   Qed. *)

(*   Lemma tctx_merge_ptr_prod E L ptr tyl : *)
(*     (Proper (eqtype E L ==> eqtype E L ) ptr) → tyl ≠ [] → *)
(*     (∀ p ty1 ty2, *)
(*         tctx_incl E L [p ◁ ptr ty1; p +ₗ #ty1.(ty_size) ◁ ptr ty2] *)
(*                       [p ◁ ptr $ product2 ty1 ty2]) → *)
(*     (∀ tid ty vl, (ptr ty).(ty_own) tid vl -∗ ⌜∃ l : loc, vl = [(#l) : val]⌝) → *)
(*     ∀ p, tctx_incl E L (hasty_ptr_offsets p ptr tyl 0) [p ◁ ptr $ product tyl]. *)
(*   Proof. *)
(*     iIntros (Hptr Htyl Hmerge Hloc p tid q) "#LFT #HE HL H". *)
(*     iInduction tyl as [|ty tyl IH] "IH" forall (p Htyl); first done. *)
(*     rewrite product_cons. rewrite /= tctx_interp_singleton tctx_interp_cons. *)
(*     iDestruct "H" as "[Hty Htyl]". iDestruct "Hty" as (v) "[Hp Hty]". *)
(*     iDestruct "Hp" as %Hp. iDestruct (Hloc with "Hty") as %[l [=->]]. *)
(*     assert (eval_path p = Some #l) as Hp'. *)
(*     { move:Hp. simpl. clear. destruct (eval_path p); last done. *)
(*       destruct v; try done. destruct l0; try done. rewrite shift_loc_0. done. } *)
(*     clear Hp. destruct tyl. *)
(*     { assert (eqtype E L (ptr ty) (ptr (product2 ty unit))) as [Hincl _]. *)
(*       { rewrite right_id. done. } *)
(*       iDestruct (Hincl with "HL HE") as "#(_ & #Heq & _)". *)
(*       iFrame. iClear "IH Htyl". iExists #l. rewrite product_nil. iSplitR; first done. *)
(*       by iApply "Heq". } *)
(*     iMod ("IH" with "[] HL [Htyl]") as "(HL & Htyl)"; first done. *)
(*     { change (ty_size ty) with (0+ty_size ty)%nat at 1. *)
(*       rewrite plus_comm -hasty_ptr_offsets_offset //. } *)
(*     iClear "IH". iMod (Hmerge with "LFT HE HL [Hty Htyl]") as "($ & ?)"; *)
(*                    last by rewrite tctx_interp_singleton. *)
(*     rewrite tctx_interp_singleton tctx_interp_cons tctx_interp_singleton. iFrame. *)
(*     iExists #l. iSplit; done. *)
(*   Qed. *)

(*   (** Owned pointers *) *)
(*   Lemma tctx_split_own_prod2 E L p n ty1 ty2 : *)
(*     tctx_incl E L [p ◁ own_ptr n $ product2 ty1 ty2] *)
(*                   [p ◁ own_ptr n ty1; p +ₗ #ty1.(ty_size) ◁ own_ptr n ty2]. *)
(*   Proof. *)
(*     iIntros (tid q) "#LFT _ $ H". *)
(*     rewrite tctx_interp_singleton tctx_interp_cons tctx_interp_singleton. *)
(*     iDestruct "H" as ([[]|]) "[#Hp H]"; try done. *)
(*     iDestruct "H" as "[H >H†]". iDestruct "H" as (vl) "[>H↦ H]". *)
(*     iDestruct "H" as (vl1 vl2) "(>% & H1 & H2)". subst. *)
(*     rewrite heap_mapsto_vec_app -freeable_sz_split. *)
(*     iDestruct "H†" as "[H†1 H†2]". iDestruct "H↦" as "[H↦1 H↦2]". *)
(*     iDestruct (ty_size_eq with "H1") as "#>EQ". *)
(*     iDestruct "EQ" as %->. iSplitL "H↦1 H†1 H1". *)
(*     + iExists _. iFrame "#∗". iExists _. by iFrame. *)
(*     + iExists _. iSplitR; first (by simpl; iDestruct "Hp" as %->). *)
(*       iFrame. iExists _. by iFrame. *)
(*   Qed. *)

(*   Lemma tctx_merge_own_prod2 E L p n ty1 ty2 : *)
(*     tctx_incl E L [p ◁ own_ptr n ty1; p +ₗ #ty1.(ty_size) ◁ own_ptr n ty2] *)
(*                   [p ◁ own_ptr n $ product2 ty1 ty2]. *)
(*   Proof. *)
(*     iIntros (tid q) "#LFT _ $ H". *)
(*     rewrite tctx_interp_singleton tctx_interp_cons tctx_interp_singleton. *)
(*     iDestruct "H" as "[H1 H2]". iDestruct "H1" as ([[]|]) "(Hp1 & H1)"; try done. *)
(*     iDestruct "H1" as "(H↦1 & H†1)". *)
(*     iDestruct "H2" as (v2) "(Hp2 & H2)". simpl. iDestruct "Hp1" as %Hρ1. *)
(*     rewrite Hρ1. iDestruct "Hp2" as %[=<-]. iDestruct "H2" as "[H↦2 H†2]". *)
(*     iExists #l. iSplitR; first done. rewrite /= -freeable_sz_split. iFrame. *)
(*     iDestruct "H↦1" as (vl1) "[H↦1 H1]". iDestruct "H↦2" as (vl2) "[H↦2 H2]". *)
(*     iExists (vl1 ++ vl2). rewrite heap_mapsto_vec_app. iFrame. *)
(*     iDestruct (ty_size_eq with "H1") as "#>EQ". iDestruct "EQ" as %->. *)
(*     rewrite {3}/ty_own /=. auto 10 with iFrame. *)
(*   Qed. *)

(*   Lemma tctx_split_own_prod E L n tyl p : *)
(*     tctx_incl E L [p ◁ own_ptr n $ product tyl] (hasty_ptr_offsets p (own_ptr n) tyl 0). *)
(*   Proof. *)
(*     apply tctx_split_ptr_prod. *)
(*     - intros. apply tctx_split_own_prod2. *)
(*     - iIntros (??[|[[]|][]]) "?"; eauto. *)
(*   Qed. *)

(*   Lemma tctx_merge_own_prod E L n tyl : *)
(*     tyl ≠ [] → *)
(*     ∀ p, tctx_incl E L (hasty_ptr_offsets p (own_ptr n) tyl 0) *)
(*                    [p ◁ own_ptr n $ product tyl]. *)
(*   Proof. *)
(*     intros. apply tctx_merge_ptr_prod; try done. *)
(*     - apply _. *)
(*     - intros. apply tctx_merge_own_prod2. *)
(*     - iIntros (??[|[[]|][]]) "?"; eauto. *)
(*   Qed. *)

(*   (** Unique borrows *) *)
(*   Lemma tctx_split_uniq_prod2 E L p κ ty1 ty2 : *)
(*     tctx_incl E L [p ◁ &uniq{κ}(product2 ty1 ty2)] *)
(*                   [p ◁ &uniq{κ} ty1; p +ₗ #ty1.(ty_size) ◁ &uniq{κ} ty2]. *)
(*   Proof. *)
(*     iIntros (tid q) "#LFT _ $ H". *)
(*     rewrite tctx_interp_singleton tctx_interp_cons tctx_interp_singleton. *)
(*     iDestruct "H" as ([[]|]) "[Hp H]"; try done. iDestruct "Hp" as %Hp. *)
(*     rewrite /= split_prod_mt. iMod (bor_sep with "LFT H") as "[H1 H2]"; first solve_ndisj. *)
(*     rewrite /tctx_elt_interp /=. *)
(*     iSplitL "H1"; iExists _; (iSplitR; first by rewrite Hp); auto. *)
(*   Qed. *)

(*   Lemma tctx_merge_uniq_prod2 E L p κ ty1 ty2 : *)
(*     tctx_incl E L [p ◁ &uniq{κ} ty1; p +ₗ #ty1.(ty_size) ◁ &uniq{κ} ty2] *)
(*                   [p ◁ &uniq{κ}(product2 ty1 ty2)]. *)
(*   Proof. *)
(*     iIntros (tid q) "#LFT _ $ H". *)
(*     rewrite tctx_interp_singleton tctx_interp_cons tctx_interp_singleton. *)
(*     iDestruct "H" as "[H1 H2]". iDestruct "H1" as ([[]|]) "[Hp1 H1]"; try done. *)
(*     iDestruct "Hp1" as %Hp1. iDestruct "H2" as (v2) "(Hp2 & H2)". rewrite /= Hp1. *)
(*     iDestruct "Hp2" as %[=<-]. iExists #l. iFrame "%". *)
(*     iMod (bor_combine with "LFT H1 H2") as "H"; first solve_ndisj. by rewrite /= split_prod_mt. *)
(*   Qed. *)

(*   Lemma uniq_is_ptr κ ty tid (vl : list val) : *)
(*     ty_own (&uniq{κ}ty) tid vl -∗ ⌜∃ l : loc, vl = [(#l) : val]⌝. *)
(*   Proof. iIntros "H". destruct vl as [|[[]|][]]; eauto. Qed. *)

(*   Lemma tctx_split_uniq_prod E L κ tyl p : *)
(*     tctx_incl E L [p ◁ &uniq{κ}(product tyl)] *)
(*                   (hasty_ptr_offsets p (uniq_bor κ) tyl 0). *)
(*   Proof. *)
(*     apply tctx_split_ptr_prod. *)
(*     - intros. apply tctx_split_uniq_prod2. *)
(*     - intros. apply uniq_is_ptr. *)
(*   Qed. *)

(*   Lemma tctx_merge_uniq_prod E L κ tyl : *)
(*     tyl ≠ [] → *)
(*     ∀ p, tctx_incl E L (hasty_ptr_offsets p (uniq_bor κ) tyl 0) *)
(*                    [p ◁ &uniq{κ}(product tyl)]. *)
(*   Proof. *)
(*     intros. apply tctx_merge_ptr_prod; try done. *)
(*     - apply _. *)
(*     - intros. apply tctx_merge_uniq_prod2. *)
(*     - intros. apply uniq_is_ptr. *)
(*   Qed. *)

(*   (** Shared borrows *) *)
(*   Lemma tctx_split_shr_prod2 E L p κ ty1 ty2 : *)
(*     tctx_incl E L [p ◁ &shr{κ}(product2 ty1 ty2)] *)
(*                   [p ◁ &shr{κ} ty1; p +ₗ #ty1.(ty_size) ◁ &shr{κ} ty2]. *)
(*   Proof. *)
(*     iIntros (tid q) "#LFT _ $ H". *)
(*     rewrite tctx_interp_singleton tctx_interp_cons tctx_interp_singleton. *)
(*     iDestruct "H" as ([[]|]) "[Hp H]"; try iDestruct "H" as "[]". *)
(*     iDestruct "H" as "[H1 H2]". iDestruct "Hp" as %Hp. *)
(*     by iSplitL "H1"; iExists _; (iSplitR; first by rewrite /= Hp). *)
(*   Qed. *)

(*   Lemma tctx_merge_shr_prod2 E L p κ ty1 ty2 : *)
(*     tctx_incl E L [p ◁ &shr{κ} ty1; p +ₗ #ty1.(ty_size) ◁ &shr{κ} ty2] *)
(*                   [p ◁ &shr{κ}(product2 ty1 ty2)]. *)
(*   Proof. *)
(*     iIntros (tid q) "#LFT _ $ H". *)
(*     rewrite tctx_interp_singleton tctx_interp_cons tctx_interp_singleton. *)
(*     iDestruct "H" as "[H1 H2]". iDestruct "H1" as ([[]|]) "[Hp1 Hown1]"; try done. *)
(*     iDestruct "Hp1" as %Hp1. iDestruct "H2" as ([[]|]) "[Hp2 Hown2]"; try done. *)
(*     rewrite /= Hp1. iDestruct "Hp2" as %[=<-]. iExists #l. by iFrame. *)
(*   Qed. *)

(*   Lemma shr_is_ptr κ ty tid (vl : list val) : *)
(*     ty_own (&shr{κ} ty) tid vl -∗ ⌜∃ l : loc, vl = [(#l) : val]⌝. *)
(*   Proof. iIntros "H". destruct vl as [|[[]|][]]; eauto. Qed. *)

(*   Lemma tctx_split_shr_prod E L κ tyl p : *)
(*     tctx_incl E L [p ◁ &shr{κ}(product tyl)] *)
(*                   (hasty_ptr_offsets p (shr_bor κ) tyl 0). *)
(*   Proof. *)
(*     apply tctx_split_ptr_prod. *)
(*     - intros. apply tctx_split_shr_prod2. *)
(*     - intros. apply shr_is_ptr. *)
(*   Qed. *)

(*   Lemma tctx_merge_shr_prod E L κ tyl : *)
(*     tyl ≠ [] → *)
(*     ∀ p, tctx_incl E L (hasty_ptr_offsets p (shr_bor κ) tyl 0) *)
(*                    [p ◁ &shr{κ}(product tyl)]. *)
(*   Proof. *)
(*     intros. apply tctx_merge_ptr_prod; try done. *)
(*     - apply _. *)
(*     - intros. apply tctx_merge_shr_prod2. *)
(*     - intros. apply shr_is_ptr. *)
(*   Qed. *)

(*   (* Splitting with [tctx_extract]. *) *)

(*   (* We do not state the extraction lemmas directly, because we want the *)
(*      automation system to be able to perform e.g., borrowing or splitting after *)
(*      splitting. *) *)
(*   Lemma tctx_extract_split_own_prod E L p p' n ty tyl T T' : *)
(*     tctx_extract_hasty E L p' ty (hasty_ptr_offsets p (own_ptr n) tyl 0) T' → *)
(*     tctx_extract_hasty E L p' ty ((p ◁ own_ptr n $ Π tyl) :: T) (T' ++ T). *)
(*   Proof. *)
(*     intros. apply (tctx_incl_frame_r T [_] (_::_)). by rewrite tctx_split_own_prod. *)
(*   Qed. *)

(*   Lemma tctx_extract_split_uniq_prod E L p p' κ ty tyl T T' : *)
(*     tctx_extract_hasty E L p' ty (hasty_ptr_offsets p (uniq_bor κ) tyl 0) T' → *)
(*     tctx_extract_hasty E L p' ty ((p ◁ &uniq{κ}(Π tyl)) :: T) (T' ++ T). *)
(*   Proof. *)
(*     intros. apply (tctx_incl_frame_r T [_] (_::_)). by rewrite tctx_split_uniq_prod. *)
(*   Qed. *)

(*   Lemma tctx_extract_split_shr_prod E L p p' κ ty tyl T T' : *)
(*     tctx_extract_hasty E L p' ty (hasty_ptr_offsets p (shr_bor κ) tyl 0) T' → *)
(*     tctx_extract_hasty E L p' ty ((p ◁ &shr{κ}(Π tyl)) :: T) ((p ◁ &shr{κ}(Π tyl)) :: T). *)
(*   Proof. *)
(*     intros. apply (tctx_incl_frame_r _ [_] [_;_]). *)
(*     rewrite {1}copy_tctx_incl. apply (tctx_incl_frame_r _ [_] [_]). *)
(*     rewrite tctx_split_shr_prod -(contains_tctx_incl _ _ [p' ◁ ty]) //. *)
(*     apply submseteq_skip, submseteq_nil_l. *)
(*   Qed. *)

(*   (* Merging with [tctx_extract]. *) *)

(*   Fixpoint extract_tyl E L p (ptr: type → type) tyl (off : nat) T T' : Prop := *)
(*     match tyl with *)
(*     | [] => T = T' *)
(*     | ty :: tyl => ∃ T'', *)
(*         tctx_extract_hasty E L (p +ₗ #off) (ptr ty) T T'' ∧ *)
(*         extract_tyl E L p ptr tyl (off + ty.(ty_size)) T'' T' *)
(*     end. *)

(*   Lemma tctx_extract_merge_ptr_prod E L p ptr tyl T T' : *)
(*     tctx_incl E L (hasty_ptr_offsets p ptr tyl 0) [p ◁ ptr $ product tyl] → *)
(*     extract_tyl E L p ptr tyl 0 T T' → *)
(*     tctx_extract_hasty E L p (ptr (Π tyl)) T T'. *)
(*   Proof. *)
(*     rewrite /extract_tyl /tctx_extract_hasty=>Hi Htyl. *)
(*     etrans; last by eapply (tctx_incl_frame_r T' _ [_]). revert T Htyl. clear. *)
(*     generalize 0%nat. induction tyl=>[T n /= -> //|T n /= [T'' [-> Htyl]]]. f_equiv. auto. *)
(*   Qed. *)

(*   Lemma tctx_extract_merge_own_prod E L p n tyl T T' : *)
(*     tyl ≠ [] → *)
(*     extract_tyl E L p (own_ptr n) tyl 0 T T' → *)
(*     tctx_extract_hasty E L p (own_ptr n (Π tyl)) T T'. *)
(*   Proof. auto using tctx_extract_merge_ptr_prod, tctx_merge_own_prod. Qed. *)

(*   Lemma tctx_extract_merge_uniq_prod E L p κ tyl T T' : *)
(*     tyl ≠ [] → *)
(*     extract_tyl E L p (uniq_bor κ) tyl 0 T T' → *)
(*     tctx_extract_hasty E L p (&uniq{κ}(Π tyl)) T T'. *)
(*   Proof. auto using tctx_extract_merge_ptr_prod, tctx_merge_uniq_prod. Qed. *)

(*   Lemma tctx_extract_merge_shr_prod E L p κ tyl T T' : *)
(*     tyl ≠ [] → *)
(*     extract_tyl E L p (shr_bor κ) tyl 0 T T' → *)
(*     tctx_extract_hasty E L p (&shr{κ}(Π tyl)) T T'. *)
(*   Proof. auto using tctx_extract_merge_ptr_prod, tctx_merge_shr_prod. Qed. *)
End product_split.

(* (* We do not want unification to try to unify the definition of these *)
(*    types with anything in order to try splitting or merging. *) *)
(* Hint Opaque own_ptr uniq_bor shr_bor tctx_extract_hasty : lrust_typing lrust_typing_merge. *)

(* (* We make sure that splitting is tried before borrowing, so that not *)
(*    the entire product is borrowed when only a part is needed. *) *)
(* Hint Resolve tctx_extract_split_own_prod tctx_extract_split_uniq_prod tctx_extract_split_shr_prod *)
(*     | 5 : lrust_typing. *)

(* (* Merging is also tried after everything, except *)
(*    [tctx_extract_hasty_further]. Moreover, it is placed in a *)
(*    difference hint db. The reason is that it can make the proof search *)
(*    diverge if the type is an evar. *)

(*    Unfortunately, priorities are not taken into account accross hint *)
(*    databases with [typeclasses eauto], so this is useless, and some *)
(*    solve_typing get slow because of that. See: *)
(*      https://coq.inria.fr/bugs/show_bug.cgi?id=5304 *)
(* *) *)
(* Hint Resolve tctx_extract_merge_own_prod tctx_extract_merge_uniq_prod tctx_extract_merge_shr_prod *)
(*     | 40 : lrust_typing_merge. *)
(* Hint Unfold extract_tyl : lrust_typing. *)
