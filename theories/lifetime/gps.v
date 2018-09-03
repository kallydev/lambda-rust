From iris.proofmode Require Import tactics.
From lrust.lang Require Import notation.
From lrust.lifetime Require Import at_borrow.
From gpfsl.gps Require Import middleware.

Section gps_at_bor_SW.
Context `{!noprolG Σ, !gpsG Σ Prtcl, !lftG view_Lat (↑histN) Σ} (N: namespace).
Local Notation vProp := (vProp Σ).

Implicit Types (IP : interpC Σ Prtcl) (l : loc)
               (s : pr_stateT Prtcl) (t : time) (v : val) (E : coPset) (q: Qp)
               (κ : lft) (γ : gname).

Definition GPS_aSP_Reader IP IPC l κ t s v γ : vProp :=
  (GPS_SWReader l t s v γ ∗ &at{κ, N} (GPS_INV IP l IPC γ))%I.
Definition GPS_aSP_Writer IP IPC l κ t s v γ : vProp :=
  (GPS_SWWriter l t s v γ ∗ &at{κ, N} (GPS_INV IP l IPC γ))%I.
Definition GPS_aSP_SharedReader IP IPC l κ t s v q γ : vProp :=
  (GPS_SWSharedReader l t s v q γ ∗ &at{κ, N} (GPS_INV IP l IPC γ))%I.
Definition GPS_aSP_SharedWriter IP IPC l κ t s v γ : vProp :=
  (GPS_SWSharedWriter l t s v γ ∗ &at{κ, N} (GPS_INV IP l IPC γ))%I.

End gps_at_bor_SW.

Section gps_at_bor_PP.
Context `{!noprolG Σ, !gpsG Σ Prtcl, !gpsExAgG Σ, !lftG view_Lat (↑histN) Σ}
        (N: namespace).
Local Notation vProp := (vProp Σ).

Implicit Types (IP : interpC Σ Prtcl) (l : loc)
               (s : pr_stateT Prtcl) (t : time) (v : val) (E : coPset) (q: Qp)
               (κ : lft) (γ : gname).

Definition GPS_PP IP l κ t s v γ : vProp :=
  (GPS_PP_Local l t s v γ ∗ &at{κ, N} (GPS_PPInv IP l γ))%I.

Global Instance GPS_PP_ne l κ t s v γ: NonExpansive (λ IP, GPS_PP IP l κ t s v γ).
Proof. move => ????. apply bi.sep_ne; [done|]. by apply at_bor_ne, GPS_PPInv_ne. Qed.
Global Instance GPS_PP_ne_persistent: Persistent (GPS_PP IP l κ t s v γ) := _.

Lemma GPS_PP_lft_mono IP l κ κ' t s v γ :
  κ' ⊑ κ -∗ GPS_PP IP l κ t s v γ -∗ GPS_PP IP l κ' t s v γ.
Proof. iIntros "#Hincl". iDestruct 1 as "[$ Inv]". by iApply at_bor_shorten. Qed.

Lemma GPS_PP_Init IP l κ s q P E (DISJ: N ## lftN) (SUB: ↑lftN ⊆ E):
  ⎡ lft_ctx ⎤ -∗ (q).[κ] -∗ ▷ ⎡ hist_inv ⎤ -∗
  &{κ} (∃ v, l ↦ v ∗ ⌜P v⌝) -∗
  (∀ t γ v, ⌜P v⌝ -∗ ▷ IP true l γ t s v) -∗
  (□ ∀ t γ s v, ▷ IP true l γ t s v ={↑histN}=∗ ⌜P v⌝) ={E}=∗
  (q).[κ] ∗ ∃ γ t v, GPS_PP IP l κ t s v γ.
Proof.
  iIntros "#LFT Htok #HINV Hl HP #HP2".
  iMod (bor_acc_cons with "LFT Hl Htok") as "[Hl Hclose]"; first done.
  iDestruct "Hl" as (v) ">[Hl #P]".
  iMod (GPS_PPRaw_Init_vs IP l true with "Hl [HP]") as (γ t) "[PP Inv]".
  { iIntros (t γ). by iApply "HP". }
  iMod ("Hclose" with "[] Inv") as "[Hl Htok]".
  { iIntros "!> Inv".
    iMod (GPS_PPInv_dealloc IP l true with "HINV Inv")
      as (t' s' v') "[Hl IP]"; [done|].
    iMod ("HP2" with "IP") as "P'".
    iIntros "!> !>". iExists _. by iFrame. }
  iMod (bor_share N with "Hl") as "Hl"; [done|].
  iFrame "Htok". iExists γ, t, v. by iFrame "PP Hl".
Qed.


Lemma GPS_PP_Read IP l κ q R (o: memOrder) t s v γ tid E
  (DISJ: histN ## N) (SUB1: ↑lftN ⊆ E) (SUB2: ↑histN ⊆ E) (SUB3: ↑N ⊆ E):
  o = Relaxed ∨ o = AcqRel →
  {{{ ⎡ lft_ctx ⎤ ∗ (q).[κ] ∗ GPS_PP IP l κ t s v γ
      ∗ (▷ ∀ t' s' v', ⌜s ⊑ s' ∧ t ⊑ t'⌝ -∗
             <obj> ((IP false l γ t' s' v' ={E ∖ ↑N}=∗
                        IP false l γ t' s' v' ∗ R t' s' v') ∧
                    (IP true l γ t' s' v' ={E ∖ ↑N}=∗
                        IP true l γ t' s' v' ∗ R t' s' v'))) }}}
    Read o #l in tid @ E
  {{{ t' s' v', RET v'; ⌜s ⊑ s' ∧ t ⊑ t'⌝ ∗ GPS_PP IP l κ t' s' v' γ ∗ (q).[κ]
      ∗ if decide (AcqRel ⊑ o)%stdpp then R t' s' v' else ▽{tid} R t' s' v' }}}.
Proof.
  iIntros (RLX Φ) "(#LFT & Htok & #[Hlc Hshr] & VS) Post".
  iMod (at_bor_acc with "LFT Hshr Htok") as (Vb) "[Hproto Hclose1]"; [done..|].
  iApply (GPS_PPRaw_Local_Read IP l R o t s v γ tid Vb
          with "[$Hlc $Hproto $VS]"); [solve_ndisj|done|..].
  iNext. iIntros (t' s' v') "(Ext & Hlc' & Hproto & R)".
  iMod ("Hclose1" with "Hproto") as "Htok".
  iApply ("Post" $! t' s' v' with "[$Ext $Hlc' $Hshr $Htok $R]").
Qed.

Lemma GPS_PP_Write IP l κ q (o: memOrder) t v v' s s' γ tid E
  (FIN: model.final_st s')
  (DISJ: histN ## N) (SUB1: ↑lftN ⊆ E) (SUB2: ↑histN ⊆ E) (SUB3: ↑N ⊆ E):
  o = Relaxed ∨ o = AcqRel →
  let VS : vProp :=
    (∀ t' : time, ⌜(t < t')%positive⌝ -∗
          GPS_PP_Local l t' s' v' γ ={E ∖ ↑N}=∗ IP true l γ t' s' v')%I in
  {{{ ⎡ lft_ctx ⎤ ∗ (q).[κ] ∗ GPS_PP IP l κ t s v γ
      ∗ ▷ if decide (AcqRel ⊑ o)%stdpp then VS else △{tid} VS }}}
    Write o #l v' in tid @ E
  {{{ t', RET #☠; GPS_PP IP l κ t' s' v' γ ∗ (q).[κ] }}}.
Proof.
  iIntros (RLX VS Φ) "(#LFT & Htok & #[Hlc Hshr] & VS) Post".
  iMod (at_bor_acc with "LFT Hshr Htok") as (Vb) "[Hproto Hclose1]"; [done..|].
  iApply (GPS_PPRaw_Local_Write IP l o t v v' s s' γ Vb tid _ FIN
          with "[$Hlc $Hproto $VS]"); [solve_ndisj|done|..].
  iNext. iIntros (t') "[Hlc' Hproto]".
  iMod ("Hclose1" with "Hproto") as "Htok".
  iApply ("Post" $! t' with "[$Hlc' $Hshr $Htok]").
Qed.

Lemma GPS_PP_CAS_int_simple IP l κ q t s v (vr: Z) (vw: val) orf or ow γ
  P Q Q1 Q2 R tid E
  (DISJ: histN ## N) (SUB1: ↑lftN ⊆ E) (SUB2: ↑histN ⊆ E ∖ ↑N) (SUB3: ↑N ⊆ E)
  (ORF: orf = Relaxed ∨ orf = AcqRel)
  (OR: or = Relaxed ∨ or = AcqRel) (OW: ow = Relaxed ∨ ow = AcqRel):
  let VSC : vProp :=
    (<obj> ∀ t' s' v', ⌜s ⊑ s' ∧ t ⊑ t'⌝ -∗
                  (IP true l γ t' s' v' ∨ IP false l γ t' s' v') -∗
                  ⌜∃ vl, v' = #vl ∧ lit_comparable vr vl⌝)%I in
  let VS : vProp :=
    (∀ t' s', ⌜s ⊑ s' ∧ t ⊑ t'⌝ -∗
      ((<obj> (▷ IP true l γ t' s' #vr ={E ∖ ↑N}=∗ ▷ Q1 t' s' ∗ ▷ Q2 t' s')) ∗
       (P -∗ ▷ Q2 t' s' ={E ∖ ↑N}=∗ ∃ s'', ⌜s' ⊑ s''⌝ ∗
          (∀ t , ⌜(t' < t)%positive⌝ -∗ ▷ (GPS_PP_Local l t s'' vw γ) ={E ∖ ↑N}=∗
              (<obj> (▷ Q1 t' s' ={E ∖ ↑N}=∗ ▷ IP false l γ t' s' #vr)) ∗
              |={E ∖ ↑N}▷=> Q t s'' ∗ IP true l γ t s'' vw)) ) ∧
      (▷ ∀ (v: lit), ⌜lit_neq vr v⌝ -∗
          <obj> ((IP false l γ t' s' #v ={E ∖ ↑N}=∗
                    IP false l γ t' s' #v ∗ R t' s' v) ∧
                 (IP true l γ t' s' #v ={E ∖ ↑N}=∗
                    IP true l γ t' s' #v ∗ R t' s' v))))%I in
  {{{ ⎡ lft_ctx ⎤ ∗ (q).[κ] ∗ GPS_PP IP l κ t s v γ
      ∗ ▷ VSC
      ∗ (if decide (AcqRel ⊑ ow)%stdpp then VS else △{tid} VS)
      ∗ (if decide (AcqRel ⊑ ow)%stdpp then P  else △{tid} P ) }}}
    CAS #l #vr vw orf or ow in tid @ E
  {{{ (b: bool) t' s' (v': lit), RET #b;
        (q).[κ] ∗ ⌜s ⊑ s'⌝
        ∗ ( (⌜b = true  ∧ v' = LitInt vr ∧ (t < t')%positive⌝
              ∗ GPS_PP IP l κ t' s' vw γ
              ∗ if decide (AcqRel ⊑ or)%stdpp then Q t' s' else ▽{tid} Q t' s')
          ∨ (⌜b = false ∧ lit_neq vr v' ∧ (t ≤ t')%positive⌝
              ∗ GPS_PP IP l κ t' s' #v' γ
              ∗ (if decide (AcqRel ⊑ orf)%stdpp
                 then R t' s' v' else ▽{tid} (R t' s' v'))
              ∗ (if decide (AcqRel ⊑ ow)%stdpp
                 then P  else △{tid} P ))) }}}.
Proof.
  iIntros (VSC VS Φ) "(#LFT & Htok & #[Hlc Hshr] & VSC & VS & P) Post".
  iMod (at_bor_acc with "LFT Hshr Htok") as (Vb) "[Hproto Hclose1]"; [done..|].
  iApply (GPS_PPRaw_Local_CAS_int_simple IP l orf or ow v vr vw t s P Q Q1 Q2 R
            γ tid Vb with "[$Hlc $Hproto $VSC $VS $P]"); [done..|].
  iIntros "!>" (b t' s' v') "(Hproto & Ext & CASE)".
  iMod ("Hclose1" with "Hproto") as "Htok".
  iApply ("Post" $! b t' s' v' with "[$Htok $Ext CASE]").
  iDestruct "CASE" as "[?|?]"; [iLeft|iRight]; by iFrame "Hshr".
Qed.

End gps_at_bor_PP.
