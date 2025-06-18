From iris.proofmode Require Import proofmode.
From lrust.typing Require Import lft_contexts mod_ty function programs.
From lrust.typing Require Export type.
Set Default Proof Using "Type".

Implicit Type 𝔄 𝔅: syn_type.

(* [never] is also used for the base case of the fixpoint type. *)

Section never.
  Context `{!typeG Σ}.

  Program Definition never_ty {𝔄} : type 𝔄 := {|
    pt_size := 0;
    pt_own vπ tid vl := False
  |}%I.
  Next Obligation. by iIntros. Qed.

End never.

Notation "!" := never_ty (at level 9) : lrust_type_scope.

Section typing.

  Context `{!typeG Σ}.

  Global Instance never_copy {𝔄} : Copy (@never_ty _ _ 𝔄).
  Proof.
    split; [apply _|]. move => ????? F l ?? SubF.
    iIntros "#LFT (%i & Bor & ?) Na κ /=".
    replace (F ∖ ∅) with F by set_solver.
    iMod (frac_bor_acc with "LFT Bor κ") as (q) "[>? Toκ]"; [ solve_ndisj |].
    iExists q, i; iFrame.
    iIntros "!> $ ?".
    by iApply "Toκ".
  Qed.

  Global Instance never_send {𝔄} : Send (@never_ty _ _ 𝔄).
  Proof. done. Qed.

  Global Instance never_sync {𝔄} : Sync (@never_ty _ _ 𝔄).
  Proof. done. Qed.

  Definition from_never : val :=
    fn: ["n"] := #☠.

  Lemma from_never_type {𝔄} (ty: type 𝔄):
    typed_val from_never
      ((fn(∅; @never_ty _ _ 𝔄) → ty) (λ _ _ '-[_], True)) tt.
  Proof.
    eapply type_fn; [apply _|]=> α ??[x[]]. simpl_subst.
    iIntros (?[vπ[]]?) "LFT #TIME #PROPH UNIQ E Na L C /=[x _] #Obs".
    rewrite tctx_hasty_val. iDestruct "x" as ([|]) "[⧖ box]"=>//.
    case x as [[|x|]|]=>//=.
    by iDestruct "box" as "[(% & _ & % & _ & >%) _]".
  Qed.

  Lemma never_resolve {𝔄} E L Φ :
    resolve E L (@never_ty _ _ 𝔄) Φ.
  Proof. by iIntros "* _ _ _ _ (% & _ & %)". Qed.

  Lemma never_subtype {𝔄 𝔅} (f: 𝔄 → 𝔅) E L : subtype E L (!)%T (!)%T f.
  Proof.
    apply subtype_plain_type. iIntros "*_!>_/=". iSplit; [done|].
    iSplit; [iApply lft_incl_refl|by iIntros].
  Qed.

  Lemma never_eqtype {𝔄 𝔅} (f: 𝔄 → 𝔅) g E L : eqtype E L (!)%T (!)%T f g.
  Proof. split; apply never_subtype. Qed.

End typing.

Global Hint Resolve never_resolve never_subtype never_eqtype : lrust_typing.
