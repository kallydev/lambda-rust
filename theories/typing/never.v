From iris.proofmode Require Import proofmode.
From lrust.typing Require Import lft_contexts mod_ty function programs.
From lrust.typing Require Export type.
Set Default Proof Using "Type".

Implicit Type (𝔄 𝔅: syn_type) (𝔄l 𝔅l: syn_typel).

Section never.
  Context `{!typeG Σ}.

  Program Definition never_ty : type (unitₛ) := {|
    pt_size := 0;
    pt_own vπ tid vl := False
  |}%I.
  Next Obligation. by iIntros. Qed.

End never.

Notation "!" := never_ty (at level 9) : lrust_type_scope.

Section typing.

  Context `{!typeG Σ}.

  Global Instance never_copy : Copy (!).
  Proof.
    split; [apply _|]. move => ????? F l ?? SubF.
    iIntros "#LFT (%i & Bor & ?) Na κ /=".
    replace (F ∖ ∅) with F by set_solver.
    iMod (frac_bor_acc with "LFT Bor κ") as (q) "[>? Toκ]"; [ solve_ndisj |].
    iExists q, i; iFrame.
    iIntros "!> $ ?".
    by iApply "Toκ".
  Qed.

  Global Instance never_send : Send (!).
  Proof. done. Qed.

  Global Instance never_sync : Sync (!).
  Proof. done. Qed.

  Definition from_never : val :=
    fn: ["n"] := #☠.

  Lemma from_never_type {𝔄} (ty: type 𝔄):
    typed_val from_never
      ((fn(∅; never_ty) → ty) (λ _ _ '-[_], True)) tt.
  Proof.
    eapply type_fn; [apply _|]=> α ??[x[]]. simpl_subst.
    iIntros (?[vπ[]]?) "LFT #TIME #PROPH UNIQ E Na L C /=[x _] #Obs".
    rewrite tctx_hasty_val. iDestruct "x" as ([|]) "[⧖ box]"=>//.
    case x as [[|x|]|]=>//=.
    by iDestruct "box" as "[(% & _ & % & _ & >%) _]".
  Qed.

  Lemma never_resolve {𝔄 𝔄l} E L :
    resolve E L (!) (λ s, const False).
  Proof.
    by iIntros (???????) "_ _ _ _ (% & _ & %)".
  Qed.

  (* TODO: [VL] subtype *)

  (* TODO: [JHJ] Est-ce que Never peut avoir des règles de typage *)

End typing.
