From iris.proofmode Require Import tactics.
From lrust.lang Require Import notation.
From lrust.lifetime Require Import at_borrow.
From gpfsl.gps Require Import middleware.

Section gps_at_bor.
Context `{!noprolG Σ, !gpsG Σ Prtcl, !gpsExAgG Σ, !lftG view_Lat (↑histN) Σ}
        (N: namespace).
Local Notation vProp := (vProp Σ).

Implicit Types (IP : interpC Σ Prtcl) (l : loc)
               (s : pr_stateT Prtcl) (t : time) (v : val) (E : coPset) (q: Qp)
               (κ : lft) (γ : gname).

Definition GPS_PP IP l κ t s v γ : vProp :=
  (GPS_PPRaw l t s v γ ∗ &at{κ, N} (GPS_PPInv IP l γ))%I.

Global Instance GPS_PP_ne l κ t s v γ: NonExpansive (λ IP, GPS_PP IP l κ t s v γ).
Proof. move => ????. apply bi.sep_ne; [done|]. by apply at_bor_ne, GPS_PPInv_ne. Qed.
Global Instance GPS_PP_ne_persistent: Persistent (GPS_PP IP l κ t s v γ) := _.

Lemma GPS_PP_Init IP l κ s q E (DISJ: N ## lftN) (SUB: ↑lftN ⊆ E):
  ⎡ lft_ctx ⎤ -∗ (q).[κ] -∗
  &{κ} (⎡ hist_inv ⎤ ∗ ∃ v, l ↦ v) -∗ (∀ t γ v, IP true l γ t s v)
  ={E}=∗ (q).[κ] ∗ ∃ γ t v, GPS_PP IP l κ t s v γ.
Proof.
  iIntros "#LFT Htok Hl HP".
  iMod (bor_acc_cons with "LFT Hl Htok") as "[[#HINV Hl] Hclose]"; first done.
  iDestruct "Hl" as (v) ">Hl".
  iMod (GPS_PPRaw_Init_vs IP l true with "Hl [HP]") as (γ t) "[PP Inv]".
  { iIntros (t γ) "!>". by iApply "HP". }
  iMod ("Hclose" with "[] Inv") as "[Hl Htok]".
  { iIntros "!> Inv".
    iMod (GPS_PPInv_dealloc IP l true with "HINV Inv")
      as (t' s' v') "[Hl _]"; [done|].
    iFrame "HINV". iIntros "!> !>". by iExists _. }
  iMod (bor_share N with "Hl") as "Hl"; [done|].
  iFrame "Htok". iExists γ, t, v. by iFrame "PP Hl".
Qed.

Lemma GPS_PP_Write IP l κ q (o: memOrder) t v v' s s' γ tid E
  (FIN: model.final_st s')
  (DISJ: histN ## N) (SUB1: ↑lftN ⊆ E) (SUB2: ↑histN ⊆ E) (SUB3: ↑N ⊆ E):
  o = Relaxed ∨ o = AcqRel →
  let VS : vProp := (∀ t' : time, ⌜(t < t')%positive⌝ -∗
                      GPS_PP IP l κ t' s' v' γ ={E ∖ ↑N}=∗ IP true l γ t' s' v')%I in
  {{{ ⎡ lft_ctx ⎤ ∗ (q).[κ] ∗ GPS_PP IP l κ t s v γ
      ∗ ▷ if decide (AcqRel ⊑ o)%stdpp then VS else △{tid} VS }}}
    Write o #l v' in tid @ E
  {{{ t', RET #☠; GPS_PP IP l κ t' s' v' γ ∗ (q).[κ] }}}.
Proof.
  iIntros (RLX VS Φ) "(#LFT & Htok & #[Hlc Hshr] & VS) Post".
  iMod (at_bor_acc with "LFT Hshr Htok") as (Vb) "[Hproto Hclose1]"; [done..|].
  iApply (GPS_PPRaw_write IP l o t v v' s s' γ Vb tid _ FIN
          with "[$Hlc $Hproto VS]"); [solve_ndisj|done|..].
  { iNext. case_decide.
    - iIntros (t' Ext') "PP". iApply ("VS" $! t' Ext' with "[$PP $Hshr]").
Abort.

End gps_at_bor.
