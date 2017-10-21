From Coq.QArith Require Import Qcanon.
From iris.algebra Require Import big_op gmap frac.
From iris.algebra Require Import excl auth agree cmra_big_op.
From iris.base_logic Require Export big_op lib.own.
From iris.proofmode Require Export tactics.
From stdpp Require Import fin_maps coPset collections.

From lrust.lang Require Export lang.
From lrust.lang.lib.btree Require Export base.
Set Default Proof Using "Type".
Import uPred.

(** CMRAs for logical states *)

Section agree.

(** Extension and Join instances for agreement *)

Global Instance agree_Extension `{A: ofeT} : Extension (agree A) :=
 included. 

Global Instance agree_Join `{A: ofeT} : Join (agree A) :=
  op.

(*Instance join_right_None `{!Join (agree T)} : RightId eq [] join.
Proof. by move => [?|]. Qed.

Instance join_left_None `{Join T} : LeftId eq None join.
Proof. by move => [?|]. Qed.*)

Global Instance agree_PreOrder `{A: ofeT} : @PreOrder (agree A) (⊑) := _.
(* Proof.
  econstructor.
  - by intros [x].
  - intros [x] [y] [z] [?[??]] [?[??]].
    repeat (split; first done).
    by transitivity y. *)
(* Proof.
  econstructor.
  - move => ? . by rewrite /extension /agree_Extension agree_included agree_idemp.
  - move => ? ? ? .
    rewrite /extension /agree_Extension !agree_included.
    intros ??.
    by rewrite H0 {1}H agree_assoc. *)

Global Instance agree_JSL `{A: ofeT} : JoinSemiLattice (agree A).
Proof.
  econstructor.
  - exact: agree_PreOrder.
  - move => ? ?. by rewrite !/extension !/agree_Extension agree_included /join /agree_Join agree_assoc agree_idemp. 
  - move => ? ?. by rewrite !/extension !/agree_Extension agree_included /join /agree_Join agree_comm -agree_assoc agree_idemp.
  - move => ? ? ?. rewrite !/extension !/agree_Extension !agree_included !/join !/agree_Join.
    intros.
    by rewrite {1}H {1}H0 agree_assoc.
Qed.

(* Instance option_StrictExtension `{StrictExtension T} : StrictExtension (option T) :=
  λ o1 o2, match o1 with
           | None => match o2 with
                     | None => False
                     | Some t2 => True
                     end
           | Some t1 => match o2 with
                        | None => False
                        | Some t2 => t1 ⊏ t2
                        end
           end.

Instance option_TightExtensions `{TightExtensions T} : TightExtensions (option T).
Proof.
  constructor; intros ? ?; split; cbv;
    repeat case_match; simplify_option_eq => //; try auto.
  - move/tight_extension => [->|]; by auto.
  - move => [[?]|?].
    + apply/tight_extension; by auto.
    + apply/tight_extension; by auto.
  - by intuition.
Qed.

Instance option_CompatibleExtensions `{CompatibleExtensions T}
  : CompatibleExtensions (option T).
Proof.
  econstructor; intros ? ? ?; cbv; repeat case_match;
    simplify_option_eq => //.
  - exact: compat_ext_l.
  - exact: compat_ext_r.
Qed.

Instance option_strict_subrel
  `{StrictExtension T} `{Extension T} 
  `{subrelation _ ((⊏) : relation T) ((⊑) : relation T)} 
  : subrelation ((⊏) : relation (option T)) ((⊑) : relation (option T)).
Proof. move => [?|] [?|] //=. cbn. eauto with typeclass_instances. Qed.

Instance option_StrictOrder `{StrictExtension T} `{StrictOrder T (⊏)}
  : @StrictOrder (option T) (⊏).
Proof.
  econstructor.
  - move => ?. cbv; repeat case_match; last auto.
    by apply: StrictOrder_Irreflexive.
  - move => ? ? ?. cbv; repeat case_match => //.
    by apply: StrictOrder_Transitive.
Qed. *)


(* Instance agree_equiv_reflexive `{A: ofeT} `{Equiv A} `{Reflexive A equiv} :
  @Reflexive (agree A) equiv.
Proof. apply _. intros [|]; by constructor. Qed. *)

Global Instance agree_equiv_ext_subrel `{A: ofeT}
  : @subrelation (agree A) (≡) (⊑).
Proof.
  intros ???.
  by setoid_rewrite H.
Qed.

Global Instance agree_equiv_AntiSymm `{A: ofeT}
  : AntiSymm (≡) ((⊑) : relation (agree A)).
Proof.
  move => ??. rewrite !/extension !/agree_Extension !agree_included !/join !/agree_Join.
  intros ??. by rewrite H {1}H0 agree_comm.
Qed.
End agree.

Section mono.

  Context (A: cmraT).

  Class MonoJoinOp `{!@JoinSemiLattice A E J, !@AntiSymm A (≡) E, !@subrelation A (≡) E} :=
    mono_join_op: ∀ (V1 V2: A), V1 ⊔ V2 ≡ V1 ⋅ V2.


  (* Instance ucmra_join_included `{A: ucmraT, MonoJoinOp (ucmra_cmraR A)} : MonoJoinOp A.
  Proof. apply _. Qed. *)

  Lemma mono_ext_included `{MonoJoinOp} (V1 V2: A) : V2 ⊑ V1 ↔ V2 ≼ V1.
  Proof.
    split => [Le|Ext].
    - exists V1. rewrite -mono_join_op. apply (anti_symm (⊑)); [by apply (@join_ext_r _ _ _)|by apply (@join_least )].
    - move : Ext => [V3].
      rewrite -mono_join_op /op => //. move ->. solve_jsl.
  Qed.
  
End mono.

Arguments mono_join_op: default implicits.
Arguments mono_ext_included : default implicits.

Section mono_auth.
  Context `{A: ucmraT, MJ: MonoJoinOp A, Discrete: CMRADiscrete A}.
  Context `{inG Σ (authR A)}.

  Lemma mono_auth_max γ (V1 V2: A) :
    own γ (● V1) ∗ own γ (◯ V2)
    ⊢ ⌜V2 ⊑ V1 ∧ ✓ V1⌝.
  Proof using Discrete MJ.
    rewrite -own_op own_valid uPred.discrete_valid.
    iIntros "H".
    by rewrite auth_valid_discrete_2 mono_ext_included.
  Qed.

  Lemma own_mono_downclosed γ (V1 V2: A) (Le : V2 ⊑ V1) :
    own γ (◯ V1) ⊢ own γ (◯ V2).
  Proof using MJ.
    apply own_mono, auth_frag_mono. by setoid_rewrite <- mono_ext_included.
  Qed.

  Lemma own_mono_update γ (V V': A) (Ext: V ⊑ V') (Hvalid: ✓ V'):
    own γ (● V) ==∗ own γ (● V') ∗ own γ (◯ V').
  Proof using MJ Discrete.
    rewrite -own_op (auth_both_op V ε).
    apply own_update, auth_update.
    apply local_update_total_valid => ?.
    intros ??.
    apply local_update_unital_discrete => Z Hx Hy.
    rewrite -mono_join_op.
    split; first done.
    - apply (@anti_symm _ (≡) (⊑)); [apply _|apply join_ext_l|apply join_least]=>//.
      setoid_rewrite (@left_id _ (≡)) in Hy; last by apply _.
      by rewrite -Hy.
    (*- apply (cmra_valid_op_l V' V).
      pose proof (@join_ext_l mono extension mono_join mono_JSL V' V).
      setoid_rewrite (@comm mono mono _ _ mono_car_comm) in H6.
      pose proof (@join_least mono extension mono_join mono_JSL V V' V' Ext (PreOrder_Reflexive V')).
      pose proof (@anti_symm mono (≡) (⊑) _ (V ⊔ V') V' H7 H6).
      setoid_rewrite (cmra_discrete_valid_iff 0) in Hvalid.
      setoid_rewrite <- H8 in Hvalid.
      setoid_rewrite <- (cmra_discrete_valid_iff) in Hvalid.
      setoid_rewrite <- (@comm mono mono _ _ mono_car_comm) in Hvalid.
      rewrite /join /mono_join in Hvalid.
      cbv in Hvalid.
      cbv.
      apply Hvalid. *)
  Qed.

  Lemma own_mono_auth_fork γ (V: A):
    own γ (● V) ==∗ own γ (● V) ∗ own γ (◯ V).
  Proof using MJ Discrete.
    iIntros.
    iDestruct (own_valid with "~") as %OwnValid.
    apply auth_valid_discrete in OwnValid.
    simpl in OwnValid.
    destruct OwnValid as [Hl Hr].
    iRevert "~".
    by iApply own_mono_update.
  Qed.

  Lemma own_mono_update_join γ (V1 V2: A) (Hvalid: ✓ (V1 ⊔ V2)) :
     own γ (● V1) ==∗ own γ (● (V1 ⊔ V2)) ∗ own γ (◯ (V1 ⊔ V2)).
  Proof using MJ Discrete.
    iIntros.
    iDestruct (own_valid with "~") as %OwnValid.
    apply auth_valid_discrete in OwnValid.
    simpl in OwnValid.
    destruct OwnValid as [Hl Hr].
    iRevert "~".
    iApply own_mono_update; last done.
    apply join_ext_l.
  Qed.

End mono_auth.

Instance leftid : LeftId (≡) ε (gmap_Join (K := loc) (A := agree natC)) := _.

Instance option_mono_join_op `{MonoJoinOp A} : MonoJoinOp (optionR A).
Proof.
  intros ??.
  destruct V1, V2; try done.
  rewrite /op /cmra_op /join /option_Join /=.
  by f_equiv.
Qed.

Instance agree_mono_join_included `{A: ofeT} : MonoJoinOp (agreeR A).
Proof. by intros ??. Qed.

Instance prod_join_included `{MonoJoinOp A, MonoJoinOp B} :
  MonoJoinOp (prodR A B).
Proof.
  intros ??.
  destruct V1, V2.
  rewrite /op /cmra_op /join /prod_Join /= /prod_op /=.
  by f_equiv.
Qed.

Instance gmap_join_included `{Countable K} `{MonoJoinOp A} :
  MonoJoinOp (gmapR K A).
Proof.
  intros ??.
  rewrite /op /cmra_op /join /gmap_Join /= /gmap_op /=.
  rewrite /union_with /map_union_with /= /op /cmra_op /= /option_op.
  apply merge_ext=>//.
  intros x y Heqxy a b Heqab.
  rewrite /union_with /option_union_with.
  destruct x, a, y, b; inversion Heqxy; inversion Heqab; subst; try f_equiv; try done.
  setoid_rewrite <- H6. by setoid_rewrite <- H9.
Qed.

Instance unit_join_included: MonoJoinOp unitR.
Proof. done. Qed.

(*
Section mono.
  Context (A: cmraT)
          `{JSL: JoinSemiLattice A,
            (* Equiv A, *)
            SubRel: @subrelation A (≡) extension,
            AS: @AntiSymm A (≡) extension(*,*)
            (*O: !(@CMRAMixin A ODist _ Some OJoin ValidA ValidNA),*)
            (*!Equivalence (≡)(*,*)*)
            (*CDiscrete: !(@CMRADiscrete (CMRAT' A (discrete_ofe_mixin _) O A)*)
 }.

  Definition mono := A.
  Hint Unfold mono.
  (* Instance mono_join : Join (mono) := (λ a b, Mono (join (@mono_car a) (@mono_car b))).
  Instance mono_extension : Extension (mono) := (λ a b, extension (@mono_car a) (@mono_car b)).
  Instance mono_PreOrder : PreOrder (@extension mono _).
  Proof using All.
    constructor.
    - intros [?]. by rewrite /extension /mono_extension.
    - intros [?][?][?]. rewrite /extension /mono_extension. by etransitivity.
  Qed.
  Global Instance mono_JSL : JoinSemiLattice (mono).
  Proof using All.
    constructor; repeat (intros [?]); rewrite !/extension !/mono_extension !/join !/mono_join.
    - apply _.
    - apply join_ext_l.
    - apply join_ext_r.
    - apply join_least.
  Qed.

  Global Instance mono_equiv : Equiv (mono) := (λ a b, equiv (@mono_car a) (@mono_car b)).
  Global Instance mono_subrelation : @subrelation mono (≡) extension.
  Proof using All.
    repeat (intros [?]); rewrite !/extension !/mono_extension !/join !/mono_join /=.
    apply subrelation0.
  Qed.
  Global Instance mono_antisymm : AntiSymm (@equiv mono H2) (@extension mono H).
  Proof using All.
    repeat (intros [?]); rewrite !/extension !/mono_extension !/join !/mono_join /=.
    apply AntiSymm0.
  Qed.

  Global Instance mono_equiv_Equiv : Equivalence (≡).
  Proof using All.
    constructor;
    repeat (intros [?]); rewrite !/extension !/mono_extension !/join !/mono_join /=.
    - apply (@Equivalence_Reflexive _ _ Equivalence0 _).
    - apply (@Equivalence_Symmetric _ _ Equivalence0 _).
    - apply (@Equivalence_Transitive _ _ Equivalence0 _).
  Qed. *)

  Global Instance mono_PartialOrder : PartialOrder (@extension mono _) := {| partial_order_pre := _; |}.

  Instance mono_dist : Dist (mono) := dist. (*(λ n a, dist n (@mono_car a)).*)
  Instance mono_op : Op (mono) := join.
  (* Instance mono_unit `{Empty A} : Unit mono := (∅: A). (*(Mono (∅: A)).*) *)
  Instance mono_core : PCore (mono) := Some.
  Instance mono_valid : Valid (mono) := valid. (*(λ a, valid (@mono_car a))*)
  Instance mono_validN : ValidN (mono) := validN. (*(λ n a, validN n (@mono_car a)).*)

  Global Instance mono_proper_equiv_impl : (∀ x: mono, Proper ((@equiv mono _) ==> impl) (@extension mono _ x)).
    Proof using All.
    intros ?????.
    (* clear -subrelation0 H1 H3 H4. *)
    (*by setoid_rewrite H3 in H4.*)
    by setoid_rewrite H1 in H2.
  Qed.

  (* Global Instance foo'''' (x : mono) (n : nat)
       : Proper (discrete_dist n ==> discrete_dist n) (join x).
  Proof using All.
    rewrite /discrete_dist.
    intros ???.
    apply : anti_symm.
    - by setoid_rewrite H3.
    - by setoid_rewrite <- H3.
  Qed. *)

  Global Instance mono_car_assoc : (@Assoc A equiv join).
  Proof using All.
    (* clear -H1 AntiSymm0. *)
    clear -JSL AS.
    move => ???.
    apply : anti_symm; repeat apply: join_least; eauto using (PreOrder_Transitive) with jsl.
  Qed.

  Global Instance mono_car_comm : (@Comm A A equiv join).
  Proof using All.
    (* clear -H1 AntiSymm0. *)
    clear -JSL AS.
    move => ??. auto with jsl.
  Qed.

  (* Record mono_cmra_mixin `{ODist: Dist A, OJoin: Join A, OValid: Valid A, OValidN: ValidN A} := {
    mono_cmra_mixin_validN_op_l: (∀ (n : nat) (x y : mono), ✓{n} (x ⋅ y) → ✓{n} x);
    mono_cmra_miin: @CMRAMixin A ODist (≡) Some OJoin OValid OValidN;
  }.
  Set Printing All. Print mnatR. *)

  Context (op_ne: ∀ x : A, NonExpansive ((⊔) x)).
  Context (validN_op_l : (∀ (n : nat) (x y : A), ✓{n} (x ⊔ y) → ✓{n} x)).
  Context (extend : ∀ n (x y1 y2 : A),
  ✓{n} x → x ≡{n}≡ y1 ⊔ y2 →
  ∃ z1 z2, x ≡ z1  ⊔  z2 ∧ z1 ≡{n}≡ y1 ∧ z2 ≡{n}≡ y2).

  (* Definition mono_ofe_mixin :
    OfeMixin (mono). *)

  Definition mono_cmra_mixin :
    CMRAMixin (mono).
  Proof using All.
    apply cmra_total_mixin; eauto with typeclass_instances. (*
    - intros [?] ? [?] [?] ?. by apply op_ne.
    - intros ?[?][?]. by apply (@mixin_cmra_validN_ne _ _ _ _ _ _ _ (cmra_mixin A)). *)
    - by apply cmra_valid_validN. (*intros [?]. by apply (@mixin_cmra_valid_validN _ _ _ _ _ _ _ (cmra_mixin A)). *)
    - by apply cmra_validN_S. (*intros ?[?]. by apply (@mixin_cmra_validN_S _ _ _ _ _ _ _ (cmra_mixin A)).*)(*
    - move => [?][?][?]. apply mono_car_assoc.
    - move => [?][?]. apply mono_car_comm. *)
    - (*intros [?].*) intros ?. symmetry. apply : join_idempotent. (*
    - rewrite /op /mono_op. intros ? [?][?] Hext. eapply validN_op_l. by apply Hext.
    - intros ? [x][y][z] ? Hext.
      assert (Hext': ∃ z1 z2: A, x ≡ z1  ⊔  z2 ∧ z1 ≡{n}≡ y ∧ z2 ≡{n}≡ z) by auto.
      destruct Hext' as [z1 [z2 Hext']].
      by exists (Mono z1), (Mono z2). *)
   Qed.
   (* - intros ? [?] [?]. by apply (@mixin_cmra_validN_op_l A _ _ _ _ _ _ O).
    econstructor; eauto with typeclass_instances.
    (* - rewrite /op /mono_op. apply H4. done.by move => ???? ->. *)
    - move => ? ? ? ? ? [<-]. by eauto.
    - intros ?[?][?]. by apply (@mixin_cmra_validN_ne _ _ _ _ _ _ _ O).
    - intros [?]. by apply (@mixin_cmra_valid_validN _ _ _ _ _ _ _ O).
    - intros ?[?]. by apply (@mixin_cmra_validN_S _ _ _ _ _ _ _ O).
    - (* move => [?][?][?]. rewrite !/equiv !/mono_equiv /=. *)

      move => [?][?][?]. apply mono_car_assoc.
    - move => [?][?]. apply mono_car_comm.
    - move => ? ? [<-]. symmetry. apply : join_idempotent.
    - move => ? ? ??[<-]. by eauto.
    - intros ? [?] [?]. by apply (@mixin_cmra_validN_op_l A _ _ _ _ _ _ O).
  Qed.*)

  Canonical Structure monoR
    := CMRAT' mono (cmra_ofe_mixin _) (mono_cmra_mixin) mono.

  Global Instance mono_discrete : CMRADiscrete A → CMRADiscrete monoR.
  Proof.
    intros D; constructor.
    - by apply (@cmra_discrete A).
    - by apply (@cmra_discrete_valid A).
  Qed.

  (* Global Instance mono_discrete : CMRADiscrete monoR.
  Proof.
    econstructor; eauto with typeclass_instances. by move => ? [?].
    move => [?]. apply (@cmra_discrete_valid _ CDiscrete).
  Qed. *)
  
  Lemma mono_ext_included (V1 V2: mono) :
    V2 ⊑ V1 ↔ V2 ≼ V1.
  Proof using All. split => [Le|Ext].
    - exists V1. apply (anti_symm (⊑)); [apply join_ext_r|by apply join_least].
    - move : Ext => [V3].
      rewrite /op /mono_op => ->. solve_jsl.
  Qed.

  Context `{E: Unit A}.

  (* Instance mono_unit : Unit (mono) := _. *) (*(λ n a, dist n (@mono_car a)).*)
  Context (unit_left_id: LeftId (≡) ε join).
  Context (unit_valid : ✓ (ε : mono)).

  Definition mono_ucmra_mixin(*`{!LeftId (≡) ε join}*)(*(*`{E: !Empty A} *)`{!@UCMRAMixin A _ _ _ OJoin _ E}*) : UCMRAMixin monoR.
  (* Proof using U. by apply U. Qed. *)
  Proof using E unit_left_id unit_valid.
    split; eauto with typeclass_instances.
    (* - by apply (mixin_ucmra_unit_valid A).
    (* - by apply (@mixin_ucmra_unit_valid _ _ _ _ _ _ _ (*H3*)H1).
    - (*intros [?].*) intros ?. apply (@mixin_ucmra_unit_left_id _ _ _ _ _ _ _ (*H3*)H1). *)
    - by constructor. *)
  Qed.

  (* Definition mono_ucmra_mixin `{E: !Empty A} `{!@UCMRAMixin A discrete_dist _ Some OJoin _ E} : UCMRAMixin monoR.
  Proof.
    split.
    - by apply (@mixin_ucmra_unit_valid _ _ _ _ _ _ _ H3).
    - intros [?]. apply (@mixin_ucmra_unit_left_id _ _ _ _ _ _ _ H3).
    - by constructor.
  Qed. *)

  Canonical Structure monoUR := UCMRAT' mono (ofe_mixin _) mono_cmra_mixin mono_ucmra_mixin mono.
  (* Canonical Structure monoUR `{E: Empty A} `{H: !UCMRAMixin A} := UCMRAT' mono (discrete_ofe_mixin _) mono_cmra_mixin (@mono_ucmra_mixin E H) mono. *)


  (* Context `{E: !Empty A} `{U: !@UCMRAMixin A discrete_dist _ FracPCore join _ E} `{inG Σ (authR (@monoUR _ U))}. *)
  Context `{inG Σ (authR monoUR), Discrete: CMRADiscrete A}.

  Lemma mono_auth_max γ (V1 V2: A) :
    own γ (● V1) ∗ own γ (◯ V2)
    ⊢ ⌜V2 ⊑ V1⌝.
  Proof using Discrete.
    rewrite -own_op own_valid uPred.discrete_valid.
    iIntros "H". iDestruct "H" as %[? _]%auth_valid_discrete_2.
    by rewrite mono_ext_included.
  Qed.

  Lemma own_mono_downclosed γ (V1 V2: monoUR) (Le : V2 ⊑ V1) :
    own γ (◯ V1) ⊢ own γ (◯ V2).
  Proof. by apply own_mono, auth_frag_mono, mono_ext_included. Qed.

  Lemma own_mono_update γ (V V': monoUR) (Ext: V ⊑ V') (Hvalid: ✓ V'):
    own γ (● V) ==∗ own γ (● V') ∗ own γ (◯ V').
  Proof using Discrete.
    rewrite -own_op (auth_both_op (A := monoUR) V ∅).
    apply own_update, auth_update.
    apply local_update_unital_discrete => Z.
    intros ?.
    split; first done.
    - apply (@anti_symm mono (≡) (⊑) ); [apply _|apply (@join_ext_l mono extension join _)|apply join_least]=>//.
      setoid_rewrite (@left_id _ (≡)) in H3; last by apply _.
      by rewrite -H3.
    (*- apply (cmra_valid_op_l V' V).
      pose proof (@join_ext_l mono extension mono_join mono_JSL V' V).
      setoid_rewrite (@comm mono mono _ _ mono_car_comm) in H6.
      pose proof (@join_least mono extension mono_join mono_JSL V V' V' Ext (PreOrder_Reflexive V')).
      pose proof (@anti_symm mono (≡) (⊑) _ (V ⊔ V') V' H7 H6).
      setoid_rewrite (cmra_discrete_valid_iff 0) in Hvalid.
      setoid_rewrite <- H8 in Hvalid.
      setoid_rewrite <- (cmra_discrete_valid_iff) in Hvalid.
      setoid_rewrite <- (@comm mono mono _ _ mono_car_comm) in Hvalid.
      rewrite /join /mono_join in Hvalid.
      cbv in Hvalid.
      cbv.
      apply Hvalid. *)
  Qed.

  Lemma own_mono_auth_fork γ (V: monoUR):
    own γ (● V) ==∗ own γ (● V) ∗ own γ (◯ V).
  Proof using Discrete.
    iIntros.
    iDestruct (own_valid with "~") as %OwnValid.
    apply auth_valid_discrete in OwnValid.
    simpl in OwnValid.
    destruct OwnValid as [Hl Hr].
    iRevert "~".
    by iApply own_mono_update.
  Qed.

  Lemma own_mono_update_join γ (V1 V2: monoUR) (Hvalid: ✓ (V1 ⊔ V2)) :
     own γ (● V1) ==∗ own γ (● (V1 ⊔ V2)) ∗ own γ (◯ (V1 ⊔ V2)).
  Proof using Discrete.
    iIntros.
    iDestruct (own_valid with "~") as %OwnValid.
    apply auth_valid_discrete in OwnValid.
    simpl in OwnValid.
    destruct OwnValid as [Hl Hr].
    iRevert "~".
    iApply own_mono_update; last done.
    apply join_ext_l.
  Qed.

End mono.

(* Instance join_agree : JoinSemiLattice (agreeR (leibnizC loc)) := _.
(* Instance join_empty : Empty (agreeC (leibnizC loc)) := _. *)
Definition foo: Equivalence (≡) := _.
Instance join_ext : Extension (agreeR (leibnizC loc)) := _.
Definition foo': Equiv (agreeR (leibnizC loc)) := _. *)
(* Instance bar' : AntiSymm equiv (included (A := (agreeR (leibnizC loc))) (H0 := agree_op)).
Proof.
  try pose (monoR (agreeR (leibnizC loc))).
  apply agree_equiv_AntiSymm.
(*  apply agree_included.
  rewrite /anti_symm.
  rewrite /included.
  econstructor.
  - intros.
    exists a.
    apply 
    exists a. first_order
Print bar'.*)
Qed. *)

(* Print Instances Equiv. (gmap loc Qp). *)

  (* Typeclasses eauto := debug. *)
(* Instance foo''' `{Countable A, Equiv A} : subrelation equiv gmap_Extension.
Proof.
  apply gmap_equiv_ext_subrel.
  intros ???.
  rewrite /gmap_Extension.
  done.
  
  rewrite H0. *)


(*Instance foo'''''' : subrelation (≡) gmap_Extension.
Proof.
  Set Printing All.
  apply gmap_equiv_ext_subrel.
`*)

(* Canonical Structure bar := (CMRAT' Qp (discrete_ofe_mixin _) (discrete_cmra_mixin _ frac_ra_mixin) Qp).

(* Section gmap.

  Context `{K, A: Extension} `{Countable K}.
  Instance gmap_unit : Unit (gmap K A) := (∅ : gmap K A).
  Instance gmap_op' : Op (gmap K A) := merge A.
  Instance gmap_pcore : PCore (gmap K A) := λ m, Some (omap pcore m).
  Instance gmap_valid : Valid (gmap K A) := λ m, ∀ i, ✓ (m !! i).
  Instance gmap_validN : ValidN (gmap K A) := λ n m, ∀ i, ✓{n} (m !! i).

 Definition gmap_cmra_mixin_decidable {K A} `{Countable K} : CMRAMixin (gmap K A).

Qed. *)
Print Instances Valid. *)

Section Qp.
  Instance Qp_valid : Valid Qp := λ x, True.
  Instance Qp_validN : ValidN Qp := λ n x, True.
  Instance Qp_pcore : PCore Qp := Some.
  Instance Qp_op : Op Qp := join.
  Lemma Qp_included (x y : Qp) : x ≼ y ↔ x ⊑ y.
  Proof.
    rewrite /included /op /Qp_op.
    split.
    - intros [z H]. rewrite H. by apply join_ext_l.
    - intros H. exists y. by rewrite join_ext_eq_r.
  Qed.

  Lemma Qp_ra_mixin : RAMixin Qp.
  Proof.
    apply ra_total_mixin; try by eauto with typeclass_instances.
    - intros ?. rewrite /core /op /Qp_op /=. by rewrite <- join_idempotent.
  Qed.
  Canonical Structure mQpR : cmraT := discreteR Qp Qp_ra_mixin.
End Qp.

Lemma monoQpR : cmraT.
Proof. eapply (monoR mQpR _); by eauto. Qed.

Section mnat.
  Instance mnat_unit : Unit mnat := mnat_unit.
  Definition monoNatR : cmraT.
  Definition monoNatUR : ucmraT.
  Proof.
    eapply monoUR
    apply (monoUR mnatUR _ (E := 0%nat)); auto.
    - by firstorder.
    - by eauto.
    - by apply (@ucmra_unit_left_id mnatUR).
    - done.
  Qed.

Definition bar' := @monoUR Qp Qp_Extension _ Qp_JSL _ _ _ _ _ _ (discrete_cmra_mixin _ frac_ra_mixin).
Definition foo := @monoUR (gmap loc (@monoUR Qp)).

Definition foo := (@monoUR (gmap loc Qp) _ _ _ _ _ _ _ _ (@gmap_cmra_mixin loc _ _ bar)).
Definition timeMapUR := monoUR (gmap loc Qp).

Definition timeMapUR'' := monoUR (gmap loc (agree nat)).

Instance uu_antisymm :AntiSymm (=) ((⊑) : relation (unit * unit)) := _.
Definition monoSetUR''' := @monoUR (gmap loc (unit * unit)) _ _ _ _ _.
Print monoSetUR'''.

(* Definition timeMapUR'''' (T: ofeT) := monoUR ((option (agree T))). *)


Definition timeMapUR' := @monoUR (option (agree Qp)) _ _ _ _ _ _ _.
(* (leibnizC_leibniz _). *)

(* Instance foo''' : @subrelation (agree Qp) (≡)  (extension).
Proof.
  rewrite /subrelation /gmap_Extension.
  intros.
  
  /ofe_equiv /gmap_Extension.
  intros.
  setoid_rewrite H.
Qed.
Print Instances subrelation.*)


Definition timeMapUR''' := monoUR (gmap loc (agree Qp)).

Definition monoSetUR := monoUR (gset nat).

(* Notation cell := (cell (VAL:= base_lit)).
Notation baseMessage := (baseMessage (VAL:= base_lit)).

Definition histUR : ucmraT := gmapUR loc (exclR (optionC (leibnizC cell))).

Definition hist_freeableUR : ucmraT :=
  gmapUR block (prodR fracR (gmapR Z (exclR unitC))).

Definition sc_timeMapUR : ucmraT := optionUR (exclR (leibnizC timeMap)).

Class histG Σ := HistG {
  hist_inG :> inG Σ (authR histUR);
  hist_freeable_inG :> inG Σ (authR hist_freeableUR);
  hist_sc_inG :> inG Σ (authR sc_timeMapUR);
  hist_gtime_inG :> inG Σ (authR timeMapUR);
  hist_name : gname;
  hist_freeable_name : gname;
  hist_sc_name : gname;
  hist_gtime_name : gname;
}.

(** From base structure to CMRA *)
Definition to_hist : memory → histUR :=
  fmap (λ C : cell, Excl (if (decide (cell_deallocated C)) then None else Some C)).

Lemma to_hist_insert_alloc (M: memory) (l: loc) (C : cell) 
  (ALLOC: ¬ cell_deallocated C) :
  to_hist (<[l:=C]> M) = <[l:= Excl $ Some C]> (to_hist M).
Proof. by rewrite /to_hist fmap_insert decide_False. Qed.

Lemma to_hist_insert_dealloc (M: memory) (l: loc) (C : cell)
  (DEALLOC: cell_deallocated C) :
  to_hist (<[l:=C]> M) = <[l:= Excl None]> (to_hist M).
Proof. by rewrite /to_hist fmap_insert decide_True. Qed.

Lemma to_hist_lookup_None M l:
  M !! l = None → (to_hist M) !! l = None.
Proof. by rewrite /to_hist lookup_fmap=> ->. Qed.

Lemma to_hist_lookup_Some M C l:
  (to_hist M) !! l = Some (Excl $ Some C) → M !! l = Some C ∧ ¬ cell_deallocated C.
Proof.
  rewrite /to_hist lookup_fmap /=.
  case (M !! l) eqn:HN; rewrite HN /=; last done.
  case_match; [done|]. inversion 1. by subst.
Qed.


(** Local view predicates *)
Definition seen_local l t 𝓥 := Some t ⊑ 𝓥.(cur).(pln) !! l.

Definition init_local (l: loc) (C: cell) 𝓥 :=
  ∃ t m, C !! t = Some m ∧ isval m.(mval) ∧ seen_local l t 𝓥.

Definition alloc_local (l: loc) (C: cell) 𝓥 :=
  ∃ t m, C !! t = Some m ∧ m.(mval) ≠ DVal ∧ seen_local l t 𝓥.

Definition uninit (C: cell) :=
  ∃ t m, C = {[ t := m ]} ∧ m.(mval) = AVal.

Lemma alloc_init_local l C 𝓥 :
  init_local l C 𝓥 → alloc_local l C 𝓥.
Proof.
  destruct 1 as [t [m [Eqm [VAL SEEN]]]].
  exists t, m. repeat split; auto. by inversion VAL.
Qed.

Lemma alloc_init_local_singleton l t m 𝓥 (ISVAL: isval m.(mval)):
  alloc_local l {[t := m]} 𝓥 → init_local l {[t := m]} 𝓥.
Proof.
  move => [t' [m' [/lookup_singleton_Some [<- <-] [_ ?]]]].
  exists t, m. by rewrite lookup_insert.
Qed.

Lemma seen_local_mono l t 𝓥 𝓥' (Ext: 𝓥 ⊑ 𝓥'):
  seen_local l t 𝓥 → seen_local l t 𝓥'.
Proof. rewrite /seen_local => seen. etrans; [apply seen|apply Ext]. Qed.

Lemma alloc_local_mono l C 𝓥 𝓥' (Ext: 𝓥 ⊑ 𝓥'):
  alloc_local l C 𝓥 → alloc_local l C 𝓥'.
Proof.
  move => [t' [m' [? [? ?]]]].
  exists t', m'. repeat split; [done|done|by eapply seen_local_mono].
Qed.

(** Some invariants for logical states *)
Definition hist_freeable_rel (M : memory) (hF : hist_freeableUR) : Prop :=
  ∀ blk qs, hF !! blk = Some qs →
    qs.2 ≠ ∅ ∧ ∀ i, is_Some (M !! (blk, i)) ↔ is_Some (qs.2 !! i).

Definition hist_nonemp (M: memory) 𝓝 :=
  ∀ C l, mem_cut M 𝓝 !! l = Some C → C ≠ ∅.

Section definitions.
  Context `{histG Σ}.

  Definition hist_mapsto_def (l : loc) (C : cell) : iProp Σ
    := own hist_name (◯ {[ l := Excl $ Some C ]}).

  Definition hist_mapsto_aux : seal (@hist_mapsto_def). by eexists. Qed.
  Definition hist := unseal hist_mapsto_aux.
  Definition hist_mapsto_eq : @hist = @hist_mapsto_def :=
    seal_eq hist_mapsto_aux.

  Definition hists (l : loc) (Cl : list cell) : iProp Σ :=
    ([∗ list] i ↦ C ∈ Cl, hist (l >> i) C)%I.

  Fixpoint inter (i0 : Z) (n : nat) : gmapR Z (exclR unitC) :=
    match n with O => ∅ | S n => <[i0 := Excl ()]>(inter (i0+1) n) end.

  Definition hist_freeable_def (l : loc) (q : Qp) (n: nat) : iProp Σ :=
    own hist_freeable_name (◯ {[ l.1 := (q, inter (l.2) n) ]}).
  Definition hist_freeable_aux : seal (@hist_freeable_def). by eexists. Qed.
  Definition hist_freeable := unseal hist_freeable_aux.
  Definition hist_freeable_eq : @hist_freeable = @hist_freeable_def :=
    seal_eq hist_freeable_aux.

  (** Logical state invariant *)
  Definition hist_ctx (σ:state) : iProp Σ :=
    (∃ hF V, own hist_name (● to_hist (mem_cut σ.(mem) σ.(na)))
          ∗ own hist_freeable_name (● hF)
          ∗ own hist_sc_name (● (Excl' σ.(sc): sc_timeMapUR))
          ∗ own hist_gtime_name (● (V: timeMapUR))
          ∗ ⌜wf σ
             ∧ hist_nonemp σ.(mem) σ.(na)
             ∧ hist_freeable_rel σ.(mem) hF
             ∧ V ∈ σ.(mem)⌝)%I.

  (** Local thread view *)
  Definition seen_def 𝓥 : iProp Σ :=
    (⌜wf 𝓥⌝ ∗ own hist_gtime_name (◯ (𝓥.(acq).(rlx): timeMapUR)))%I.
  Definition seen_aux : seal (@seen_def). by eexists. Qed.
  Definition seen := unseal seen_aux.
  Definition seen_eq : @seen = @seen_def := seal_eq seen_aux.

  (** Exclusive SC view *)
  Definition sc_view_def (V: timeMap) :=
     own hist_sc_name (◯ (Excl' V: sc_timeMapUR)).
  Definition sc_view_aux : seal (@sc_view_def). by eexists. Qed.
  Definition sc_view := unseal sc_view_aux.
  Definition sc_view_eq : @sc_view = @sc_view_def := seal_eq sc_view_aux.

  (** Non-atomics *)
  (* TODO?: seal these *)
  Definition own_loc_prim l C 𝓥: iProp Σ
    := (⌜alloc_local l C 𝓥⌝ ∗ hist l C)%I.

  Definition own_loc_na l v 𝓥: iProp Σ
    := (∃ t m, own_loc_prim l {[t := m]} 𝓥 ∗ ⌜m.(mval) = v⌝)%I.

  Definition own_loc l 𝓥: iProp Σ
    := (∃ C, own_loc_prim l C 𝓥)%I.

End definitions.

Typeclasses Opaque hist hist_freeable hists seen sc_view.

Notation "†{ q } l … n" := (hist_freeable l q n)
  (at level 20, q at level 50, format "†{ q } l … n") : uPred_scope.
Notation "† l … n" := (hist_freeable l 1 n) (at level 20) : uPred_scope.

Notation "l ↦ 'A'" := (own_loc_na l AVal) (at level 20, format "l  ↦  A").
Notation "l ↦ v" := (own_loc_na l (VVal v)) (at level 20, format "l  ↦  v").
Notation "l ↦ ?" := (own_loc l) (at level 20, format "l  ↦  ?").

Section mem_cut.
  Implicit Types M : memory.

  Lemma mem_cut_valid M V : ✓ to_hist (mem_cut M V).
  Proof.
    intros l. rewrite lookup_fmap. case (mem_cut M V !! l) => //.
  Qed.

  Lemma mem_cut_mem_list_addins_nonempty  M1 M2 𝓝 𝑚s
    (NONEMP: hist_nonemp M1 𝓝)
    (ADD: mem_list_addins 𝑚s M1 M2) :
    ∀ C l, alloc_new_mem (mem_cut M1 𝓝) 𝑚s !! l = Some C → C ≠ ∅.
  Proof.
    move => C l'. revert M2 ADD.
    induction 𝑚s as [|𝑚 𝑚s IH] => M2 ADD; simpl; first by apply NONEMP.
    inversion_clear ADD.
    case (decide (l' = 𝑚.(mloc))) => [->|?].
    - rewrite lookup_insert => [[<-]]. apply (insert_non_empty (M:=gmap time)).
    - rewrite lookup_insert_ne; last done. by apply (IH M3).
  Qed.

  Lemma mem_cut_alloc_nonempty n l M1 M2 𝓥1 𝓥2 𝓝 𝑚s
    (NONEMP: hist_nonemp M1 𝓝)
    (ALLOC: alloc_step 𝓥1 M1 l n 𝑚s 𝓥2 M2) :
    hist_nonemp M2 (alloc_new_na 𝓝 𝑚s).
  Proof.
    move => C l'. erewrite alloc_step_mem_cut; last by eauto.
    inversion ALLOC. inversion_clear MEMALL.
    by eapply mem_cut_mem_list_addins_nonempty.
  Qed.

  Lemma mem_cut_dealloc_nonempty n l M1 M2 𝓥1 𝓥2 𝓝 𝑚s
    (NONEMP: hist_nonemp M1 𝓝)
    (DEALLOC: dealloc_step 𝓥1 M1 l n 𝑚s 𝓥2 M2) :
    hist_nonemp M2 (alloc_new_na 𝓝 𝑚s).
  Proof.
    move => C l'. erewrite dealloc_step_mem_cut; last by eauto.
    inversion DEALLOC. inversion_clear MEMALL.
    by eapply mem_cut_mem_list_addins_nonempty.
  Qed.

  Lemma mem_cut_write l 𝑚 k o M1 M2 𝓝1 𝓝2 𝓥 t1 Cf1 C
    (WRITE : memory_addins 𝑚 k M1 M2)
    (DRF : drf_write 𝑚 o 𝓝1 𝓥 M1 𝓝2)
    (HL: M1 !! l = Some Cf1 ∧ 𝓝1 !! l = Some t1 ∧ C = cell_cut t1 Cf1) 
    (NEWT: t1 ⊏ 𝑚.(mto))
    (EQLOC: l = 𝑚.(mloc)) :
    let C' : cell :=  <[𝑚.(mto) := 𝑚.(mbase)]> (if (decide (Relaxed ⊑ o)) then C else ∅) in
    ∃ t2 Cf2, M2 = <[l:=Cf2]> M1 ∧ 𝓝2 = <[l:=t2]> 𝓝1 ∧ C' = cell_cut t2 Cf2.
  Proof.
    assert (∃ t2, 𝓝2 = <[l:=t2]> 𝓝1) as [t2 Eqt2].
    { inversion DRF. subst. destruct (decide (Relaxed ⊑ o)); simpl.
      - subst. eexists. rewrite insert_id; [done|apply HL].
      - destruct MAX as [_ Eq2]. by eexists. }
    have EqCf2 := memory_addins_eq _ _ _ _ WRITE.
    destruct HL as [EqCf1 [HL1 HL2]]. rewrite -EQLOC EqCf1 /= in EqCf2.
    exists t2, (<[mto 𝑚:=mbase 𝑚]> Cf1).
    repeat split; [done|done|].
    destruct (decide (Relaxed ⊑ o)); simpl.
    - have Eqt1: t2 = t1.
      { inversion DRF. rewrite decide_True in MAX; last done. subst.
        rewrite -MAX lookup_insert in HL1. by inversion HL1. }
      subst t2. rewrite cell_cut_insert; last by apply Qcanon.Qclt_le_weak.
      by subst C.
    - inversion DRF. rewrite decide_False in MAX; last done. subst.
      destruct MAX as [MAX EQM].
      have Eqt2: t2 = 𝑚.(mto).
      { move: EQM. rewrite -leibniz_equiv_iff => /(_ (mloc 𝑚)).
        by rewrite 2!lookup_insert leibniz_equiv_iff => [[]]. }
      subst t2. symmetry. rewrite cell_cut_insert; last done.
      f_equal. apply cell_cut_empty.
      move => t' [m' Eqt'].
      apply (MAX (mkMsg 𝑚.(mloc) t' m')); last done.
      apply memory_lookup_middle. by eexists.
  Qed.

End mem_cut.

Section hist.
  Context `{histG Σ}.
  Implicit Types P Q : iProp Σ.
  Implicit Types σ : state.
  Implicit Types E : coPset.

  (** General properties of hist *)

  Global Instance hist_timeless l C : TimelessP (hist l C).
  Proof. rewrite hist_mapsto_eq /hist_mapsto_def. apply _. Qed.

  Global Instance hists_timeless l Cl : TimelessP (hists l Cl).
  Proof. rewrite /hists. apply _. Qed.

  Global Instance hist_freeable_timeless q l n : TimelessP (†{q}l…n).
  Proof. rewrite hist_freeable_eq /hist_freeable_def. apply _. Qed.

  Lemma hist_exclusive l C1 C2 : hist l C1 ∗ hist l C2 ⊢ False.
  Proof.
    rewrite hist_mapsto_eq -own_op -auth_frag_op own_valid uPred.discrete_valid.
    eapply pure_elim; [done|]=> /auth_own_valid /=.
    by rewrite op_singleton singleton_valid.
  Qed.

  Lemma hists_nil l : hists l nil ⊣⊢ True.
  Proof. by rewrite /hists. Qed.

  Lemma hists_app l Cl1 Cl2 :
    hists l (Cl1 ++ Cl2) ⊣⊢ hists l Cl1 ∗ hists (l >> length Cl1) Cl2.
  Proof.
    rewrite /hists big_sepL_app.
    do 2 f_equiv. intros k v. by rewrite shift_nat_assoc.
  Qed.

  Lemma hists_singleton l C : hists l [C] ⊣⊢ hist l C.
  Proof. by rewrite /hists big_opL_singleton shift_0. Qed.

  Lemma hists_cons l C Cl:
    hists l (C :: Cl) ⊣⊢ hist l C ∗ hists (l >> 1) Cl.
  Proof. by rewrite (hists_app l [C] Cl) hists_singleton. Qed.

  Lemma hists_combine l Cl (NE: Cl ≠ []) :
    hists l Cl ⊣⊢ own hist_name (◯ [^op list] i ↦ C ∈ Cl, {[l >> i := Excl $ Some C]}).
  Proof.
    rewrite /hists hist_mapsto_eq /hist_mapsto_def.
    rewrite (big_opL_commute (Auth None)) (big_opL_commute1 (own _)) //.
  Qed.

  (** Properties about hist_freeable_rel and hist_freeable *)

  Lemma inter_lookup_Some i j (n : nat):
    i ≤ j < i+n → inter i n !! j = Excl' ().
  Proof.
    revert i. induction n as [|n IH]=>/= i; first lia.
    rewrite lookup_insert_Some. destruct (decide (i = j)); naive_solver lia.
  Qed.
  Lemma inter_lookup_None i j (n : nat):
    j < i ∨ i+n ≤ j → inter i n !! j = None.
  Proof.
    revert i. induction n as [|n IH]=>/= i; first by rewrite lookup_empty.
    rewrite lookup_insert_None. naive_solver lia.
  Qed.
  Lemma inter_op i n n' : inter i n ⋅ inter (i+n) n' ≡ inter i (n+n').
  Proof.
    intros j. rewrite lookup_op.
    destruct (decide (i ≤ j < i+n)); last destruct (decide (i+n ≤ j < i+n+n')).
    - by rewrite (inter_lookup_None (i+n) j n') ?inter_lookup_Some; try lia.
    - by rewrite (inter_lookup_None i j n) ?inter_lookup_Some; try lia.
    - by rewrite !inter_lookup_None; try lia.
  Qed.
  Lemma inter_valid i n : ✓ inter i n.
  Proof. revert i. induction n as [|n IH]=>i. done. by apply insert_valid. Qed.

  Lemma hist_freeable_op_eq l q1 q2 n n' :
    †{q1}l…n ∗ †{q2}l>>n … n' ⊣⊢ †{q1+q2}l…(n+n').
  Proof.
    by rewrite hist_freeable_eq /hist_freeable_def -own_op -auth_frag_op
      op_singleton pair_op inter_op.
  Qed.

  Lemma hist_freeable_rel_None M l hF :
    (∀ m : Z, M !! (l >> m) = None) → hist_freeable_rel M hF →
    hF !! l.1 = None.
  Proof.
    intros FRESH REL. apply eq_None_not_Some. intros [[q s] [Hsne REL']%REL].
    destruct (map_choose s) as [i []%REL'%not_eq_None_Some]; first done.
    move: (FRESH (i - l.2)). by rewrite /shift /lblock_shift Zplus_minus.
  Qed.

  Lemma hist_freeable_is_Some M hF l n i :
    hist_freeable_rel M hF →
    hF !! l.1 = Some (1%Qp, inter (l.2) n) →
    is_Some (M !! (l >> i)) ↔ 0 ≤ i ∧ i < n.
  Proof.
    destruct l as [b j]; rewrite /shift_lblock /=. intros REL Hl.
    destruct (REL b (1%Qp, inter j n)) as [_ ->]; simpl in *; auto.
    destruct (decide (0 ≤ i ∧ i < n)).
    - rewrite is_Some_alt inter_lookup_Some; lia.
    - rewrite is_Some_alt inter_lookup_None; lia.
  Qed.

  Lemma hist_freeable_rel_stable M h l C :
    hist_freeable_rel M h → is_Some (M !! l) →
    hist_freeable_rel (<[l := C]>M) h.
  Proof.
    intros REL HM blk qs Hqs. destruct (REL blk qs) as [? REL']; first done.
    split; [done|]=> i. rewrite -REL' lookup_insert_is_Some.
    destruct (decide (l = (blk, i))); naive_solver.
  Qed.

  Lemma hist_freeable_rel_alloc l n h (M1 M2: memory) 𝓥1 𝓥2 𝑚s
    (ALLOC: alloc_step 𝓥1 M1 l (Pos.to_nat n) 𝑚s 𝓥2 M2)
    (FRESH: ∀ m , M1 !! (l >> m) = None):
    hist_freeable_rel M1 h →
    hist_freeable_rel M2
                      (<[l.1 := (1%Qp, inter (l.2) (Pos.to_nat n))]> h).
  Proof.
    move=> REL blk qs /lookup_insert_Some [[<- <-]|[??]]; first split.
    - destruct (Pos.to_nat n) eqn:Hn; first lia. apply: insert_non_empty.
    - intros i.
      replace (l.1,i) with (l >> (i - l.2)) by (rewrite /shift /=; f_equal; lia).
      destruct (decide (l.2 ≤ i ∧ i < l.2 + (Pos.to_nat n))).
      + rewrite inter_lookup_Some //.
        have Inl: l >> (i - l.2) ∈ dom (gset _) M2 ∖ dom (gset _) M1.
        { rewrite -(Z2Nat.id (i - l.2)); last omega.
          eapply alloc_step_mem_fresh; first by eauto.
          apply Nat2Z.inj_lt. rewrite Z2Nat.id; omega. }
        move : Inl => /elem_of_difference [/(elem_of_dom (M:=gmap loc)) Inl _].
        naive_solver.
      + rewrite inter_lookup_None; last lia.
        erewrite alloc_step_mem_old; eauto; last by lia.
        by rewrite FRESH !is_Some_alt.
    - destruct (REL blk qs) as [? Hs]; auto.
      split; [done|]=> i. rewrite -Hs. erewrite alloc_step_mem_old_2; eauto.
  Qed.

  Lemma hist_freeable_rel_stable_list_addins (𝑚s: list message) (M1 M2: memory) h
    (ADD : mem_list_addins 𝑚s M1 M2)
    (IND : ∀ 𝑚 , 𝑚 ∈ 𝑚s → 𝑚.(mloc) ∈ dom (gset _) M1) :
    hist_freeable_rel M1 h →
    hist_freeable_rel M2 h.
  Proof.
    move => HF. revert M2 ADD.
    induction 𝑚s as [|𝑚 𝑚s IH] => M3 ADD; inversion ADD; subst; first done.
    rewrite (memory_addins_eq _ _ _ _ ADD0).
    apply hist_freeable_rel_stable.
    - apply IH; last done. move => ??. apply IND. by right.
    - apply (elem_of_dom (D:=gset loc) (M:=gmap loc)),
            (mem_list_addins_dom_mono _ _ _  NEXT), IND.
      by left.
  Qed.

  Lemma hist_freeable_rel_dealloc l n h (M1 M2: memory) 𝓥1 𝓥2 𝑚s
    (DEALLOC: dealloc_step 𝓥1 M1 l (Pos.to_nat n) 𝑚s 𝓥2 M2) :
    hist_freeable_rel M1 h →
    hist_freeable_rel M2 h.
  Proof.
    have IND: ∀ n' : nat, (n' < Pos.to_nat n)%nat → l >> n' ∈ dom (gset _) M1.
    { move => n' /(dealloc_step_remove _ _ _ _ _ _ _ DEALLOC).
      by rewrite elem_of_intersection elem_of_difference => [[[? ?] ?]]. }
    have EQL:= dealloc_step_loc_eq _ _ _ _ _ _ _ DEALLOC.
    have INDM: ∀ 𝑚, 𝑚 ∈ 𝑚s → 𝑚.(mloc) ∈ dom (gset _) M1.
    { move => 𝑚 /elem_of_list_lookup [n' Eqn'].
      specialize (EQL _ _ Eqn'). rewrite EQL.
      apply IND. apply lookup_lt_Some in Eqn'.
      by rewrite -(dealloc_step_length _ _ _ _ _ _ _ DEALLOC). }
    inversion_clear DEALLOC. inversion_clear MEMALL.
    by eapply hist_freeable_rel_stable_list_addins.
  Qed.

  Lemma hist_ctx_hist_freeable_agree l n hF :
    own hist_freeable_name (● hF) ∗ †l…n
    ⊢ ⌜hF !! l.1 = Some (1%Qp, inter (l.2) n)⌝.
  Proof.
    rewrite hist_freeable_eq /hist_freeable_def -own_op.
    iIntros "own".
    iDestruct (own_valid with "own")
      as %[[[??] [Eq INCL]]%singleton_included ?]%auth_valid_discrete_2.
    apply Some_included_exclusive in INCL;
      [|eauto with typeclass_instances|by apply (lookup_valid_Some hF (l.1))].
    inversion INCL as [Eq1 Eq2]. simpl in Eq1, Eq2.
    iPureIntro. move : Eq. by rewrite -Eq1 -Eq2 leibniz_equiv_iff.
  Qed.

  Lemma hist_ctx_hist_freeable_blk l n σ:
   hist_ctx σ -∗ †l…n -∗ ⌜∀ n' : nat, l >> n' ∈ dom (gset _) σ.(mem) ↔ (n' < n)%nat⌝.
  Proof.
    iDestruct 1 as (??) "(_ & oHF & _ & _ & WF)".
    iDestruct "WF" as %(_ & _ & REL & _). iIntros "hf".
    iDestruct (hist_ctx_hist_freeable_agree with "[$oHF $hf]") as %Eq.
    iPureIntro. move : Eq => /(hist_freeable_is_Some _ _ _ _ _ REL) EQDOM ?.
    rewrite (elem_of_dom (M:=gmap loc)) EQDOM. omega.
  Qed.

  (** Non-atomics *)
  Lemma na_excl_val l v w 𝓥 : (l ↦ v) 𝓥 -∗ (l ↦ w) 𝓥 -∗ False.
  Proof.
    iDestruct 1 as (??) "((_ & Hv) & _)". iDestruct 1 as (??) "((_ & Hw) & _)".
    iApply (hist_exclusive with "[$Hv $Hw]").
  Qed.

  Lemma na_excl l 𝓥: (l ↦ ?) 𝓥 -∗ (l ↦ ?) 𝓥 -∗ False.
  Proof.
    iDestruct 1 as (?) "(_ & H1)". iDestruct 1 as (?) "(_ & H2)".
    iApply (hist_exclusive with "[$H1 $H2]").
  Qed.

  (** Properties of sc_view *)
  Lemma sc_view_agree V1 V2:
    own hist_sc_name (● (Excl' V1: sc_timeMapUR)) ∗ sc_view V2 ⊢ ⌜V1 = V2⌝.
  Proof.
    rewrite sc_view_eq -own_op. iIntros "own".
    iDestruct (own_valid with "own") as %[VALID _]%auth_valid_discrete_2.
    iPureIntro. by move : VALID => /Excl_included.
  Qed.

  Lemma sc_view_update V1 V2 V3:
    own hist_sc_name (● (Excl' V1: sc_timeMapUR)) ∗ sc_view V2
    ==∗ own hist_sc_name (● (Excl' V3: sc_timeMapUR)) ∗ sc_view V3.
  Proof.
    iIntros "own". iDestruct (sc_view_agree with "own") as %?. subst V2.
    rewrite sc_view_eq -2!own_op.
    iApply (own_update with "own").
    by apply auth_update, (option_local_update (A:=exclR (leibnizC _))),
             exclusive_local_update.
  Qed.

  Lemma hist_ctx_sc_view_agree σ 𝓢:
    hist_ctx σ -∗ sc_view 𝓢 -∗ ⌜𝓢 = σ.(sc)⌝.
  Proof.
    iDestruct 1 as (hF V) "(_ & _ & HSC & _)".
    iIntros "SC". iDestruct (sc_view_agree with "[$HSC $SC]") as %?. by subst 𝓢.
  Qed.

  Lemma sc_view_excl 𝓢1 𝓢2: sc_view 𝓢1 ∗ sc_view 𝓢2 -∗ False.
  Proof.
    rewrite sc_view_eq /sc_view_def -own_op -auth_frag_op own_valid uPred.discrete_valid.
    eapply pure_elim; [done|]=> /auth_own_valid /= /exclusive_l. done.
  Qed.

  Global Instance sc_view_timeless 𝓢: TimelessP (sc_view 𝓢).
  Proof. rewrite sc_view_eq. apply _. Qed.

  (** Properties of seen *)

  Lemma timemap_ext_included (V1 V2: timeMap) :
    V2 ⊑ V1 ↔ V2 ≼ V1.
  Proof. split => [Le|Ext].
    - exists V1. apply (anti_symm (⊑)); [apply join_ext_r|by apply join_least].
    - move : Ext => [V3]. rewrite /op /timeMap_Op => ->. solve_jsl.
  Qed.

  Lemma own_timemap_update γ (V V': timeMap) (Ext: V ⊑ V'):
    own γ (● V) ==∗ own γ (● V') ∗ own γ (◯ V').
  Proof.
    rewrite -own_op (auth_both_op V ∅).
    apply own_update, auth_update.
    apply local_update_unital_discrete => Z ?. rewrite left_id_L => <-.
    split; first done. apply (anti_symm (⊑)); [apply join_ext_l|by apply join_least].
  Qed.

  Lemma own_timemap_auth_fork γ (V: timeMap):
    own γ (● V) ==∗ own γ (● V) ∗ own γ (◯ V).
  Proof. by apply own_timemap_update. Qed.

  Lemma own_timemap_update_join γ (V1 V2: timeMap):
     own γ (● V1) ==∗ own γ (● (V1 ⊔ V2)) ∗ own γ (◯ (V1 ⊔ V2)).
  Proof. apply own_timemap_update, join_ext_l. Qed.

  Lemma own_timemap_downclosed (V1 V2: timeMap) (Le : V2 ⊑ V1) :
    own hist_gtime_name (◯ V1) ⊢ own hist_gtime_name (◯ V2).
  Proof. by apply own_mono, auth_frag_mono, timemap_ext_included. Qed.

  Lemma timemap_auth_max (V1 V2: timeMap) :
    own hist_gtime_name (● V1) ∗ own hist_gtime_name (◯ V2)
    ⊢ ⌜V2 ⊑ V1⌝.
  Proof.
    rewrite -own_op own_valid uPred.discrete_valid.
    iIntros "H". iDestruct "H" as %[? _]%auth_valid_discrete_2.
    by rewrite timemap_ext_included.
  Qed.

  Global Instance seen_timeless 𝓥: TimelessP (seen 𝓥).
  Proof. rewrite seen_eq. apply _. Qed.

  Global Instance seen_persistent 𝓥: PersistentP (seen 𝓥).
  Proof.
    rewrite seen_eq. apply sep_persistent; first apply _.
    apply own_core_persistent. by rewrite /Persistent.
  Qed.

  Lemma seen_wf_tview 𝓥 :
    seen 𝓥 -∗ ⌜wf 𝓥⌝.
  Proof. rewrite seen_eq. by iDestruct 1 as "[??]". Qed.

  (** Wellformedness *)
  Lemma hist_ctx_seen_closed σ 𝓥:
    hist_ctx σ -∗ seen 𝓥 -∗ ⌜𝓥 ∈ σ.(mem)⌝.
  Proof.
    iDestruct 1 as (hF V) "(_ & _ & _ & oA & wf)".
    iDestruct "wf" as %(_ & _ & _ & ?).
    rewrite seen_eq. iDestruct 1 as "[wf oV]".
    iDestruct "wf" as %WF𝓥.
    iCombine "oA" "oV" as "oA".
    iDestruct (own_valid with "oA")
      as %[Le%timemap_ext_included _]%auth.auth_valid_discrete_2.
    iPureIntro.
    apply closed_timemap_wf_tview; [done|by rewrite Le].
  Qed.

  Lemma hist_ctx_wf_state σ :
    hist_ctx σ -∗ ⌜wf σ⌝.
  Proof. by iDestruct 1 as (??) "(_ & _ & _ & _ & ? & _)". Qed.

  Lemma hist_ctx_seen_wf σ 𝓥 :
    hist_ctx σ -∗ seen 𝓥 -∗ ⌜wf σ ∧ wf 𝓥 ∧ 𝓥 ∈ σ.(mem)⌝.
  Proof.
    iIntros "Hσ H𝓥".
    iDestruct (hist_ctx_wf_state with "Hσ") as %?.
    iDestruct (seen_wf_tview with "H𝓥") as %?.
    iDestruct (hist_ctx_seen_closed with "Hσ H𝓥") as %?.
    done.
  Qed.

  (** Properties of hist *)
  Lemma hist_own_to_hist_lookup l C M:
    own hist_name (● (to_hist M)) ∗ hist l C
    ⊢ ⌜to_hist M !! l = Excl' (Some C)⌝.
  Proof.
    rewrite hist_mapsto_eq /hist_mapsto_def -own_op.
    iIntros "own".
    iDestruct (own_valid with "own") as %[LE VALID]%auth_valid_discrete_2.
    iPureIntro.
    move : LE => /(singleton_included (A:=(exclR (optionC (leibnizC _)))))
                 [y [HL /Some_included]].
    have VALy := lookup_valid_Some _ _ _ VALID HL.
    destruct y as [y|]; last done.
    move => [|].
    - inversion 1 as [? ? Eq|].
      move : HL. by rewrite -Eq leibniz_equiv_iff.
    - inversion 1 as [? Eq]. inversion Eq.
  Qed.

  Lemma hist_own_lookup l (C: cell) (M : memory):
    own hist_name (● (to_hist M)) ∗ hist l C ⊢ ⌜M !! l = Some C⌝.
  Proof.
    iIntros "own". iDestruct (hist_own_to_hist_lookup with "own") as %HL.
    iPureIntro. by apply to_hist_lookup_Some.
  Qed.

  Lemma hist_ctx_hist_cut σ l C :
    hist_ctx σ -∗ hist l C -∗
    ⌜∃ t Cf, σ.(mem) !! l = Some Cf ∧ σ.(na) !! l = Some t
        ∧ C = cell_cut t Cf ∧ ¬ cell_deallocated C ∧ ¬ cell_deallocated Cf
        ∧ C ≠ ∅ ∧ Cf ≠ ∅⌝.
  Proof.
    iIntros "Ctx hist".
    iDestruct "Ctx" as (hF V) "(HA & _ & _ & _ & WF)".
    iDestruct "WF" as %(WF & NEMP & _).
    rewrite hist_mapsto_eq /hist_mapsto_def.
    iCombine "HA" "hist" as "HA".
    rewrite own_valid uPred.discrete_valid.
    iDestruct "HA" as %[INCL VALID]%auth_valid_discrete_2. iPureIntro.
    move : INCL. rewrite lookup_included => /(_ l). rewrite lookup_insert.
    rewrite lookup_fmap.
    destruct (mem_cut (mem σ) (na σ) !! l) as [Cc|] eqn:Eq; rewrite Eq;
      last move => /option_included  [//|[? [? [_ [//]]]]].
    move => /Excl_included Eq0.
    inversion Eq0 as [? ? Eq1 Eq2 Eq3|].
    destruct (decide (cell_deallocated Cc)) as [|ALLOC]; first done.
    subst. inversion Eq1. inversion Eq3. subst.
    destruct (lookup_mem_cut_Some_inv _ _ _ _ Eq) as [t [Cf [EqCf [Eqna EqC]]]].
    exists t, Cf. move : Eq => /NEMP Eq.
    repeat split; auto;
      last by (move => EMP; rewrite EMP cell_cut_empty_2 in EqC).
    move => /cell_deallocated_correct1 [tm [mm [Eqmm [Vmm MAX]]]].
    apply ALLOC.
    have NE: dom (gset time) Cc ≠ ∅.
    { move => ?. by apply Eq, (dom_empty_inv_L (D:=gset time) (M:=gmap time)). }
    apply collection_choose_L in NE as [te Eqe].
    move : Eqe => /(elem_of_dom (M:=gmap time)) [me Eqe].
    have EqmmCc: Cc !! tm = Some mm.
    { rewrite EqC. apply cell_cut_lookup_Some. split; first done.
      rewrite EqC in Eqe. apply cell_cut_lookup_Some in Eqe as [Eqe Le].
      etrans; first exact Le. apply MAX, (elem_of_dom (M:=gmap time)). by eexists. }
    have MAX2: ∀ t' : time, t' ∈ dom (gset time) Cc → (t' ≤ tm)%Qc.
    { move => ??. apply MAX, (cell_cut_dom t Cf). by rewrite -EqC. }
    have MAXCc : cell_max Cc = Some (tm, mm)
      by apply (cell_head_inv _ _ _ _ EqmmCc MAX2).
    apply cell_deallocated_correct2. by do 2 eexists.
  Qed.

  Lemma hist_ctx_hist_nonempty σ l C:
    hist_ctx σ -∗ hist l C -∗ ⌜C ≠ ∅⌝.
  Proof.
    iIntros "ctx hist".
    by iDestruct (hist_ctx_hist_cut with "ctx hist") as %[?[?[_[_[_[_[_[? _]]]]]]]].
  Qed.

  Lemma hist_ctx_hist_nonempty_2 σ l C:
    hist_ctx σ -∗ hist l C -∗ ⌜∀ C', σ.(mem) !! l = Some C' → C' ≠ ∅⌝.
  Proof.
    iIntros "ctx hist".
    iDestruct (hist_ctx_hist_cut with "ctx hist") as %[?[?[EqCf[_[_[_[_[_?]]]]]]]].
    iIntros (C' Eq). rewrite EqCf in Eq. inversion Eq. by subst C'.
  Qed.

  Lemma hist_ctx_hist_allocated σ l C:
    hist_ctx σ -∗ hist l C -∗ ⌜allocated l σ.(mem)⌝.
  Proof.
    iIntros "ctx hist".
    iDestruct (hist_ctx_hist_cut with "ctx hist")
      as %[ta [Cf [EqCf [_ [_ [_ [ALLOC _]]]]]]].
    iDestruct (hist_ctx_wf_state with "ctx") as %WF. iPureIntro.
    apply (allocated_cell_deallocated _ _ _ EqCf ALLOC), WF.
  Qed.

  Lemma alloc_local_cut l ta Cf 𝓥
    (ALLOC : alloc_local l (cell_cut ta Cf) 𝓥) :
    Some ta ⊑ pln (cur 𝓥) !! l.
  Proof.
    destruct ALLOC as [t' [m' [[Eqm' Le']%cell_cut_lookup_Some [_ SEEN]]]].
    etrans; last apply SEEN. done.
  Qed.

  Lemma hist_ctx_alloc_local_drf σ 𝓥  l C 
    (ALLOC: alloc_local l C 𝓥):
    hist_ctx σ -∗ hist l C -∗ ⌜σ.(na) !! l ⊑ 𝓥.(cur).(pln) !! l⌝.
  Proof.
    iIntros "ctx hist".
    iDestruct (hist_ctx_hist_cut with "ctx hist") as %[t [Cf [EqCf [Eqt [CUT _]]]]].
    rewrite Eqt. iPureIntro. subst C. by eapply alloc_local_cut.
  Qed.

  Lemma hist_ctx_hists σ l (n:Z) 𝓥:
    hist_ctx σ -∗
    ([∗ list] i ∈ seq 0 (Z.to_nat n),
        ∃ C, hist (l >> Z.of_nat i) C ∗ ⌜alloc_local (l >> i) C 𝓥⌝)
    -∗ ⌜∀ (n' : nat), (n' < Z.to_nat n)%nat
        → (∀ C, σ.(mem) !! (l >> n') = Some C → C ≠ ∅)
          ∧ σ.(na) !! (l >> n') ⊑ 𝓥.(cur).(pln) !! (l >> n')
          ∧ (∃ C, σ.(mem) !! (l >> n') = Some C ∧ ¬ cell_deallocated C)⌝.
  Proof.
    iIntros "ctx hists".
    iAssert (∀ n', ⌜(n' < Z.to_nat n)%nat⌝
              -∗ ∃ C, hist (l >> Z.of_nat n') C ∗ ⌜alloc_local (l >> n') C 𝓥⌝)%I
      with "[hists]" as "hists".
    { iIntros (n' Le). iApply (big_sepL_elem_of with "hists").
      apply elem_of_list_lookup. exists n'. by rewrite lookup_seq. }
    iIntros (n' Le).
    iDestruct ("hists" $! n' with "[]") as (C') "[hist %]"; first done.
    iDestruct (hist_ctx_alloc_local_drf with "ctx hist") as %DRF; first done.
    iDestruct (hist_ctx_hist_nonempty_2 with "ctx hist") as %NEMP.
    iDestruct (hist_ctx_hist_cut with "ctx hist") as %CUT.
    iPureIntro. repeat split; [done|done|].
    destruct CUT as [? [? [? [_ [_ [_ [? _]]]]]]]. by eexists.
  Qed.


  (** Weakest pre *)

  (* alloc *)
  Lemma hist_ctx_alloc_vs σ σ' L L' l n b
    (STEP: program_step b (mkCFG L σ) (event.Alloc l n) (mkCFG L' σ')) :
    own hist_name (● to_hist (mem_cut σ.(mem) σ.(na)))
    ==∗ own hist_name (● to_hist (mem_cut σ'.(mem) σ'.(na)))
       ∗ own hist_name (◯ [^op list] i ↦ C ∈ (cell_list l (Pos.to_nat n) σ'.(mem)),
                          {[l >> i := Excl $ Some C]}).
  Proof.
    rewrite -own_op. apply own_update, auth_update_alloc.
    inversion STEP. clear STEP. subst. simpl in *.
    have FRESH := alloc_step_mem_fresh _ _ _ _ _ _ _ ALLOC.
    rewrite -(alloc_step_length _ _ _ _ _ _ _ ALLOC) in FRESH.
    have DISJ := alloc_step_disjoint  _ _ _ _ _ _ _ ALLOC.
    rewrite (alloc_step_cell_list_map _ _ _ _ _ _ _ ALLOC).
    inversion_clear ALLOC. inversion_clear MEMALL. clear ALLOC LEN VALL n.
    revert l M2 AMES ADD FRESH.
    induction 𝑚s as [|𝑚 𝑚s IH] => l M3 AMES ADD FRESH; first by inversion ADD.
    rewrite fmap_cons big_opL_cons.
    have Eq𝑚: 𝑚.(mloc) = l >> 0%nat by apply AMES.
    have NEqL := mem_list_disj_cons_rest _ _ DISJ.
    inversion_clear ADD.
    assert (HN: M2 !! mloc 𝑚 = None).
    { rewrite -(mem_list_addins_old _ _ _ _ NEXT) /=; last done.
      apply (not_elem_of_dom (D:=gset loc) (M:=gmap loc)).
      rewrite Eq𝑚. move : (FRESH 0%nat). rewrite elem_of_difference => HL.
      apply HL. simpl. by omega. }
    specialize (IH (mem_list_disj_cons _ _ DISJ) (l >> 1%nat)).
    etrans; first apply IH; [ |done|..]; clear IH.
    - intros. rewrite shift_nat_assoc. by apply AMES.
    - move => n' Lt. rewrite shift_nat_assoc elem_of_difference. split.
      + assert (is_Some ((𝑚 :: 𝑚s) !! (1 + n')%nat)) as [𝑚' Eq𝑚'].
        { apply lookup_lt_is_Some. simpl. by omega. }
        move : (AMES (1+n')%nat 𝑚' Eq𝑚') => [<- _].
        apply (mem_list_addins_dom _ _ _ NEXT), elem_of_list_lookup. by exists n'.
      + assert (l >> (1 + n')%nat ∈ dom (gset _) M3 ∖ dom (gset _) σ.(mem))
          as [_ ?]%elem_of_difference; last done.
        apply FRESH. simpl. omega.
    - rewrite (mem_cut_addins_na _ _ _ _ _ ADD0) HN.
      rewrite (_:
        (  [^op list] k0↦y ∈ _, {[(l.1, l.2 + Z.pos (Pos.of_succ_nat k0)) := Excl $ Some y]})
        ≡ [^op list] i↦C ∈ _, {[(l.1, l.2 + 1 + i) := Excl $ Some C]}); last first.
      { apply big_opL_proper => k' y _.
        rewrite (_:  l.2 + Z.pos (Pos.of_succ_nat k') = l.2 + 1 + k');
          [done|lia]. }
      rewrite cell_cut_empty_2 /= to_hist_insert_alloc; last first.
      { rewrite /cell_deallocated /cell_max cell_head_singleton.
        destruct (AMES 0%nat 𝑚) as [_ [EqA _]]; first done. by rewrite EqA. }
      rewrite -insert_singleton_op; last first.
      { rewrite -equiv_None
                (big_opL_commute (lookup (A:=exclR $ optionC (leibnizC _)) _))
                equiv_None big_opL_None => l' v' ?.
        rewrite lookup_singleton_None => Eq1. inversion Eq1. clear -H1. lia. }
      rewrite -(_ : mloc 𝑚 = (l.1, l.2 + 0)); last done.
      apply (alloc_local_update (to_hist (mem_cut _ _))); last done.
      by apply to_hist_lookup_None, lookup_mem_cut_None.
  Qed.

  Lemma seen_own_join V (𝓥: threadView) (WF: wf 𝓥):
    own hist_gtime_name (◯ (V ⊔ 𝓥.(acq).(rlx))) -∗ seen 𝓥.
  Proof.
    iIntros "HV". rewrite seen_eq.
    iDestruct (own_timemap_downclosed _ 𝓥.(acq).(rlx) with "HV")
      as "$"; first by apply join_ext_r. by iFrame (WF).
  Qed.

  Lemma hist_ctx_alloc σ σ' (L L': local) l n b
    (STEP: program_step b (mkCFG L σ) (event.Alloc l n) (mkCFG L' σ'))
    (WFV: wf L.(tv)) (CLOSED: L.(tv) ∈ σ.(mem))
    (AINV: alloc_inv σ.(mem)):
    hist_ctx σ ==∗
      hist_ctx σ' ∗ †l…(Pos.to_nat n)
      ∗ hists l (cell_list l (Pos.to_nat n) σ'.(mem))
      ∗ seen L'.(tv) ∗ ⌜L.(tv) ⊑ L'.(tv)⌝.
  Proof.
    iDestruct 1 as (hF V) "(Hhσ & HhF & HSC & HV & HF)".
    iDestruct "HF" as %(WF & NEMP & HhF & HC).
    have FRESH: ∀ m, σ.(mem) !! (l >> m) = None.
    { move => ?. apply (not_elem_of_dom (D:=gset loc) (M:= gmap loc)).
      inversion STEP. inversion ALLOC. apply MEMALL. }
    iMod (hist_ctx_alloc_vs _ _ _ _ _ _ _ STEP with "Hhσ") as "[Hhσ' Hh]".
    iMod (own_update _ (● hF) with "HhF") as "[HhF Hfreeable]".
    { apply auth_update_alloc,
        (alloc_singleton_local_update _ (l.1) (1%Qp, inter (l.2) (Pos.to_nat n))).
      - by eapply hist_freeable_rel_None.
      - split; [done|apply inter_valid]. }
    iMod (own_timemap_update_join _ _ L'.(tv).(acq).(rlx) with "HV")
      as "[HV' HV]".
    iModIntro. iSplitL "HSC HV' Hhσ' HhF".
    - iExists _, _. iFrame. iSplitL "HSC"; [by inversion STEP|iPureIntro].
      split; last split; last split.
      + split.
        * eapply (program_step_mem_wf _ _ _ _ STEP). apply WF.
        * inversion STEP. by eapply alloc_step_alloc_inv.
        * eapply (program_step_dealloc_na _ _ _ _ STEP); eauto; apply WF.
        * eapply (program_step_closed_timemap _ _ _ _ _ STEP); eauto; last apply WF.
          inversion STEP. apply WF.
        * eapply (program_step_closed_na _ _ _ _ STEP); apply WF.
      + inversion STEP. eapply mem_cut_alloc_nonempty; eauto.
      + inversion STEP. eapply hist_freeable_rel_alloc; eauto.
      + apply join_closed_timemap.
        * eapply (program_step_closed_timemap _ _ _ _ _ STEP); eauto. apply WF.
        * inversion STEP. eapply alloc_step_closed_tview; eauto. apply WF.
    - iDestruct (seen_own_join _ _
                  (program_step_tview_wf _ _ _ _ STEP WFV (global_wf_mem _ WF))
                 with "HV") as "$".
      rewrite hist_freeable_eq /hist_freeable_def. iFrame "Hfreeable".
      rewrite hists_combine; first iFrame.
      + iPureIntro. by apply (program_step_tview_ext _ _ _ _ STEP).
      + move => /length_zero_iff_nil.
        rewrite cell_list'_length_exact; first simpl.
        * rewrite -plus_n_O. lia.
        * inversion STEP. by eapply alloc_step_mem_is_Some.
  Qed.

  (* dealloc *)
  Lemma hist_ctx_dealloc_vs σ σ' L L' l n b
    (STEP: program_step b (mkCFG L σ) (event.Dealloc l n) (mkCFG L' σ')) :
    own hist_name (● to_hist (mem_cut σ.(mem) σ.(na)))
    ∗ ([∗ list] i ∈ seq 0 (Pos.to_nat n), ∃ C, hist (l >> Z.of_nat i) C)
    ==∗ own hist_name (● to_hist (mem_cut σ'.(mem) σ'.(na)))
       ∗ ([∗ list] i ∈ seq 0 (Pos.to_nat n),own hist_name (◯ {[l >> Z.of_nat i := Excl None]})).
  Proof.
    inversion STEP. clear STEP. subst. simpl in *.
    have DISJ := dealloc_step_disjoint  _ _ _ _ _ _ _ DEALLOC.
    inversion_clear DEALLOC. inversion_clear MEMALL.
    rewrite -LEN. clear DEALLOC LEN VALL DRF n.
    revert l M2 DMES ADD.
    induction 𝑚s as [|𝑚 𝑚s IH] => l M3 DMES ADD;
      first (inversion ADD; subst; simpl; by iIntros "?").
    iIntros "[own1 ownl]".
    iAssert ((∃ C, hist (l >> 0) C)
              ∗ [∗ list] i ∈ seq 0 (length 𝑚s),
                  ∃ C, hist ((l >> 1) >> Z.of_nat i) C)%I
      with "[ownl]" as "[hist ownl]".
    { rewrite (_: seq 0 (length (𝑚 :: 𝑚s)) = 0%nat :: seq (S 0) (length 𝑚s));
        last done.
      rewrite -fmap_seq big_sepL_cons. iDestruct "ownl" as "[$ ownl]".
      rewrite big_sepL_fmap. iApply (big_sepL_mono with "ownl").
      move => k n Eqn /=. iDestruct 1 as (C) "hist". iExists C.
      rewrite (_: l.2 + Z.pos (Pos.of_succ_nat n) = l.2 + 1 + n); [done|lia]. }
    inversion_clear ADD.
    specialize (IH (mem_list_disj_cons _ _ DISJ) (l >> 1%nat) M2).
    iMod (IH with "[$own1 $ownl]") as "[own1 ownl]"; [|exact NEXT|..].
    { move => n' 𝑚' Eq'.
      rewrite (_: l >> 1%nat >> n' = l >> (1+n')%nat);
        [by apply DMES|by (simpl; f_equal; lia)]. }
    clear IH.
    rewrite (_: seq 0 (length (𝑚 :: 𝑚s)) = 0%nat :: seq (S 0) (length 𝑚s));
        last done.
    rewrite -fmap_seq big_sepL_cons.
    iAssert ([∗ list] i ∈ (S <$> seq 0 (length 𝑚s)),
                  own hist_name (◯ {[l >> Z.of_nat i := Excl None]}))%I
      with "[ownl]" as "$".
    { rewrite big_sepL_fmap. iApply (big_sepL_mono with "ownl").
      move => i n Eqn /=.
      rewrite (_: l.2 + Z.pos (Pos.of_succ_nat n) = l.2 + 1 + n); [done|lia]. }
    rewrite (_: (l.1, l.2 + 0%nat) = l >> 0); last done.
    iDestruct "hist" as (C) "hist".
    iDestruct (hist_own_to_hist_lookup with "[$own1 $hist]") as %HL.
    rewrite hist_mapsto_eq /hist_mapsto_def.
    iCombine "own1" "hist" as "own".
    rewrite -own_op.
    iApply (own_update with "own"). apply auth_update.
    rewrite (mem_cut_addins_na _ _ _ _ _ ADD0).
    have EQL: mloc 𝑚 = l >> 0%nat by apply DMES.
    rewrite EQL.
    rewrite to_hist_insert_dealloc; last first.
    { rewrite -(mem_list_addins_old _ _ _ _ NEXT);
        last by (rewrite -EQL; apply mem_list_disj_cons_rest).
      rewrite cell_cut_empty;
        first by apply cell_deallocated_singleton, (DMES 0%nat).
      destruct (σ.(mem) !! (l >> 0%nat)) as [C'|] eqn:EqC';
        last by move => t' /(lookup_empty_is_Some t').
      move => t' /= [m' Eqm'].
      destruct (DMES 0%nat 𝑚) as (_ & _ & _ & MAX &_); first done.
      apply (MAX _ m'). rewrite EQL. apply memory_lookup_middle. by eexists. }
    apply (singleton_local_update (to_hist (mem_cut _ _)) _ _ _ _ _ HL).
    by apply exclusive_local_update.
  Qed.

  Lemma hist_ctx_dealloc σ σ' (L L': local) l n b
    (STEP: program_step b (mkCFG L σ) (event.Dealloc l (Z.to_pos n)) (mkCFG L' σ'))
    (WFV: wf L.(tv)) (CLOSED: L.(tv) ∈ σ.(mem))
    (AINV: alloc_inv σ.(mem)) (Lt: 0 < n):
    hist_ctx σ ∗ †l…(Z.to_nat n) ∗ 
      ([∗ list] i ∈ seq 0 (Z.to_nat n), ∃ C, hist (l >> Z.of_nat i) C) ==∗
      hist_ctx σ' ∗ seen L'.(tv) ∗ ⌜L.(tv) ⊑ L'.(tv)⌝.
  Proof.
    iIntros "(ctx & hf & hists)".
    iDestruct "ctx" as (hF V) "(Hhσ & HhF & HSC & HV & HF)".
    iDestruct "HF" as %(WF & NEMP & HhF & HC).
    have Eqn: Pos.to_nat (Z.to_pos n) = Z.to_nat n
      by rewrite -Z2Nat.inj_pos Z2Pos.id.
    rewrite -Eqn.
    iMod (hist_ctx_dealloc_vs _ _ _ _ _ _ _ STEP with "[$Hhσ $hists]")
      as "[Hhσ' Hh]".
    iMod (own_timemap_update_join _ _ L'.(tv).(acq).(rlx) with "HV")
      as "[HV' HV]".
    iModIntro. iSplitL "HSC HV' Hhσ' HhF".
    - iExists _, _. iFrame. iSplitL "HSC"; [by inversion STEP|iPureIntro].
      split; last split; last split.
      + split.
        * eapply (program_step_mem_wf _ _ _ _ STEP). apply WF.
        * inversion STEP. eapply dealloc_step_alloc_inv; eauto. apply WF.
        * eapply (program_step_dealloc_na _ _ _ _ STEP); eauto; apply WF.
        * eapply (program_step_closed_timemap _ _ _ _ _ STEP); eauto; last apply WF.
          inversion STEP. apply WF.
        * eapply (program_step_closed_na _ _ _ _ STEP); apply WF.
      + inversion STEP. eapply mem_cut_dealloc_nonempty; eauto.
      + inversion STEP. eapply hist_freeable_rel_dealloc; eauto.
      + apply join_closed_timemap.
        * eapply (program_step_closed_timemap _ _ _ _ _ STEP); eauto. apply WF.
        * inversion STEP. eapply dealloc_step_closed_tview; eauto. apply WF.
    - iDestruct (seen_own_join _ _
                  (program_step_tview_wf _ _ _ _ STEP WFV (global_wf_mem _ WF))
                 with "HV") as "$".
      iPureIntro. by apply (program_step_tview_ext _ _ _ _ STEP).
  Qed.

  (* read *)
  Lemma hist_ctx_read_msg σ (L L': local) 𝑚 o C
    (STEP: read_step L σ.(mem) 𝑚 o L')
    (DRF: drf_read 𝑚 o σ.(na) L.(tv) σ.(mem))
    (WFV: wf L.(tv)) (CLOSED: L.(tv) ∈ σ.(mem)) :
    hist_ctx σ ∗ hist 𝑚.(mloc) C ==∗
      hist_ctx σ ∗ hist 𝑚.(mloc) C ∗ seen L'.(tv)
      ∗ ⌜L.(tv) ⊑ L'.(tv)
        ∧ C !! 𝑚.(mto) = Some 𝑚.(mbase)
        ∧ read_helper L.(tv) o 𝑚.(mloc) 𝑚.(mto) (from_option id ∅ 𝑚.(mbase).(mrel)) L'.(tv)⌝.
  Proof.
    iDestruct 1 as "[ctx hist]".
    iDestruct (hist_ctx_hist_cut with "ctx hist") as %[t [Cf [EqCf [Eqtc [EqC _]]]]].
    iDestruct "ctx" as (hF V) "(Hhσ & HhF & HSC & HV & HF)".
    iDestruct "HF" as %(WF & NEMP & HhF & HC).
    have EXT: L.(tv) ⊑ L'.(tv).
    { inversion STEP. eapply read_helper_tview_ext. by eauto. }
    iMod (own_timemap_update_join _ _ L'.(tv).(acq).(rlx) with "HV")
      as "[HV' HV]".
    iModIntro. iFrame "hist". iSplitR "HV".
    - iExists _, _. iFrame "Hhσ HhF HSC HV'".
      iPureIntro. split; [by destruct σ|split; [done|split; first done]].
      apply join_closed_timemap; first done.
      apply (read_step_closed_tview _ _ _ _ _ STEP); [done|apply WF].
    - iDestruct (seen_own_join _ _
                 (read_step_tview_wf _ _ _ _ _ STEP WFV (global_wf_mem _ WF))
                with "HV") as "$".
      iPureIntro. split; first done.
      inversion STEP. simpl in *. split; last done.
      rewrite EqC. apply cell_cut_lookup_Some.
      split; first by rewrite -(memory_lookup_cell _ _ _ _ EqCf).
      change (Some t ⊑ Some 𝑚.(mto)).
      etrans; last (inversion READ; apply PLN).
      rewrite -Eqtc. inversion_clear DRF. inversion_clear LOCAL. by rewrite OTL.
  Qed.

  Lemma hist_ctx_read σ σ' (L L': local) l v o b C
    (STEP: program_step b (mkCFG L σ) (event.Read l v o) (mkCFG L' σ'))
    (WFV: wf L.(tv)) (CLOSED: L.(tv) ∈ σ.(mem)) :
    hist_ctx σ ∗ hist l C ==∗
      hist_ctx σ' ∗ hist l C ∗ seen L'.(tv) 
      ∗ ⌜L.(tv) ⊑ L'.(tv)
          ∧ ∃ t m, C !! t = Some m ∧ m.(mval) = VVal v
          ∧ read_helper L.(tv) o l t (from_option id ∅ m.(mrel)) L'.(tv)⌝.
  Proof.
    inversion STEP. simpl in *. subst.
    iIntros "own".
    iMod (hist_ctx_read_msg  _ _ _ _ _ _ READ DRF with "own")
      as "(own & $ & $ & Ext)"; [done|done|].
    iModIntro. iSplitL "own"; first by destruct σ.
    iDestruct "Ext" as %(Ext & EqC & RH).
    iPureIntro. split; first done. by do 2 eexists.
  Qed.

  (* write *)
  Lemma hist_ctx_write_vs l o t (C Cf: cell) 𝑚 (M1 M2: memory) L1 L2 𝓝1 𝓝2
    (WRITE: write_step L1 M1 𝑚 o true L2 M2)
    (DRF: drf_write 𝑚 o 𝓝1 L1.(tv) M1 𝓝2)
    (HL1: M1 !! l = Some Cf ∧ 𝓝1 !! l = Some t
          ∧ C = cell_cut t Cf ∧ ¬ cell_deallocated C ∧ ¬ cell_deallocated Cf)
    (ISVAL: isval 𝑚.(mbase).(mval))
    (EQLOC: 𝑚.(mloc) = l) (WF: wf L1.(tv)) :
    let C' : cell :=  <[𝑚.(mto) := 𝑚.(mbase)]> (if (decide (Relaxed ⊑ o)) then C else ∅) in
    own hist_name (● to_hist (mem_cut M1 𝓝1)) ∗ hist l C
    ==∗ ⌜mem_cut M2 𝓝2 = <[l:= C']> (mem_cut M1 𝓝1)⌝
        ∗ own hist_name (● to_hist (mem_cut M2 𝓝2)) ∗ hist l C'.
  Proof.
    intros C'. iIntros "oA".
    iDestruct (hist_own_to_hist_lookup with "oA") as %HL.
    rewrite hist_mapsto_eq /hist_mapsto_def -2!own_op.
    have EQMEM: mem_cut M2 𝓝2 = <[l:=C']> (mem_cut M1 𝓝1).
    { inversion_clear WRITE. inversion_clear WRITE0. inversion_clear PROMISE. subst.
      destruct (mem_cut_write (mloc 𝑚) _ _ _ _ _ _ _ _ t Cf C MEM DRF)
        as [t2 [Cf2 [Eq2 [Eq3 Eq4]]]]; [by destruct HL1 as (?&?&?&_)| |done|].
      - change (Some t ⊏ Some (mto 𝑚)). inversion_clear WVIEW.
        eapply compat_ext_r; last apply RLX.
        etrans; last apply WF. inversion_clear DRF. inversion_clear LOCAL.
        destruct HL1 as (_ & HL1 & _). rewrite HL1 in LAST. by rewrite OTL.
      - by rewrite /C' Eq4 mem_cut_insert -Eq2 -Eq3. }
    iFrame (EQMEM).
    iApply (own_update with "oA"). apply auth_update.
    have ALLOC2: ¬ cell_deallocated C'.
    { rewrite /C'. inversion ISVAL as [? EqV].
      case_match; [apply cell_deallocated_neg_insert;
                    [apply HL1|by rewrite -EqV]
                  |apply cell_deallocated_neg_singleton; by rewrite -EqV]. }
    rewrite (_ : to_hist (mem_cut M2 𝓝2) =
                  <[l := Excl (Some C')]> (to_hist (mem_cut M1 𝓝1)));
      last first.
    { rewrite -to_hist_insert_alloc; last done. by f_equal. }
    apply (singleton_local_update (A:=(exclR (optionC (leibnizC _)))) _ _ _ _ _ _ HL).
    by apply exclusive_local_update.
  Qed.

  Lemma hist_ctx_write_msg v o C 𝑚 σ σ' (L L': local)
    (WRITE: write_step L σ.(mem) 𝑚 o true L' σ'.(mem))
    (DRF: drf_write 𝑚 o σ.(na) L.(tv) σ.(mem) σ'.(na))
    (WFV: wf L.(tv)) (CLOSED: L.(tv) ∈ σ.(mem))
    (EQV: 𝑚.(mbase).(mval) = VVal v) (EQSC: σ'.(sc) = σ.(sc)) :
    hist_ctx σ ∗ hist 𝑚.(mloc) C ==∗
      ∃ C', hist_ctx σ' ∗ hist 𝑚.(mloc) C' ∗ seen L'.(tv)
      ∗ ⌜L.(tv) ⊑ L'.(tv) 
        ∧ C' = <[𝑚.(mto):= 𝑚.(mbase)]> (if (decide (Relaxed ⊑ o)) then C else ∅)
        ∧ C !! 𝑚.(mto) = None
        ∧ write_helper L.(tv) o 𝑚.(mloc) 𝑚.(mto) ∅ 𝑚.(mbase).(mrel) L'.(tv)⌝.
  Proof.
    iDestruct 1 as "[ctx hist]".
    iDestruct (hist_ctx_hist_cut with "ctx hist") as %[t [Cf HL]].
    iDestruct "ctx" as (hF V) "(Hhσ & HhF & HSC & HV & HF)".
    iDestruct "HF" as %(WF & NEMP & HhF & HC).
    have EXT : L.(tv) ⊑ L'.(tv).
    { inversion WRITE. eapply write_helper_tview_ext. by eauto. }
    iMod (own_timemap_update_join _ _ L'.(tv).(acq).(rlx) with "HV")
      as "[HV' HV]".
    iMod (hist_ctx_write_vs _ _ _ _ _ _ _ _ _ _ _ _ WRITE DRF
          with "[$Hhσ $hist]") as "(EQM & Hσ' & hist')";
         [naive_solver|by rewrite EQV|done|done|].
    iDestruct "EQM" as %EQM.
    iModIntro. iExists _. iFrame "hist'". iSplitR "HV".
    - iExists _, _. rewrite EQSC. iFrame.
      iPureIntro. split; last (split; [|split]).
      + constructor.
        * inversion WRITE. eapply memory_write_wf; eauto. apply WF.
        * eapply write_step_alloc_inv; eauto; apply WF.
        * inversion WRITE. eapply memory_write_dealloc_na; eauto; apply WF.
        * rewrite EQSC.
          eapply write_step_closed_timemap; [by eauto|apply WF|apply WF].
        * inversion WRITE. eapply memory_write_closed_na_timemap; eauto; apply WF.
      + move => C1 l1. rewrite EQM.
        case (decide (l1 = 𝑚.(mloc))) => [->|?];
          [rewrite lookup_insert|rewrite lookup_insert_ne; [apply NEMP|done]].
        move => [<-]. apply (insert_non_empty (M:=gmap time)).
      + rewrite (write_step_addins_eq _ _ _ _ _ _ WRITE).
        apply hist_freeable_rel_stable; [done|by eexists; apply HL].
      + apply join_closed_timemap.
        * eapply write_step_closed_timemap; eauto. apply WF.
        * apply (write_step_closed_tview _ _ _ _ _ _ _ WRITE CLOSED), WF.
    - have WF': wf L'.(tv).
      { inversion WRITE. eapply write_helper_tview_wf; eauto. }
      iDestruct (seen_own_join _ _ WF' with "HV") as "$".
      iPureIntro. split; first done.
      split; [done|split; last by inversion WRITE].
      destruct HL as (HL1 & _ & HL2 & _).
      rewrite HL2 cell_cut_lookup_None. left.
      rewrite -(memory_lookup_cell _ _ _ _ HL1).
      apply (write_step_addins_fresh _ _ _ _ _ _ WRITE). apply WF.
  Qed.

  Lemma hist_ctx_write l v o C σ σ' (L L': local)
    (STEP: program_step true (mkCFG L σ) (event.Write l v o) (mkCFG L' σ'))
    (WFV: wf L.(tv)) (CLOSED: L.(tv) ∈ σ.(mem)) :
    hist_ctx σ ∗ hist l C ==∗
      ∃ C', hist_ctx σ' ∗ hist l C' ∗ seen L'.(tv)
      ∗ ⌜L.(tv) ⊑ L'.(tv) 
        ∧ ∃ t m, C' = <[t:= m]> (if (decide (Relaxed ⊑ o)) then C else ∅)
        ∧ C !! t = None ∧ m.(mval) = VVal v
        ∧ write_helper L.(tv) o l t ∅ m.(mrel) L'.(tv)⌝.
  Proof.
    inversion STEP. subst. simpl in *.
    iIntros "own".
    iMod (hist_ctx_write_msg  _ _ _ _ _ (mkGB σ.(sc) 𝓝2 M2) _ _ WRITE DRF with "own")
      as (C') "(ctx & hist' & seen' & Ext)"; [done|done|done|done|].
    iModIntro. iExists _. iFrame.
    iDestruct "Ext" as %(Ext & EqC' & Eqm & RH).
    iPureIntro. split; first done. by exists 𝑚.(mto), 𝑚.(mbase).
  Qed.

  (* fences *)
  Lemma hist_ctx_acq_fence σ σ' (L L': local) b
    (STEP: program_step b (mkCFG L σ) (event.Fence AcqRel Relaxed) (mkCFG L' σ'))
    (WFV: wf L.(tv)) (CLOSED: L.(tv) ∈ σ.(mem)) :
    hist_ctx σ ==∗
      hist_ctx σ' ∗ seen L'.(tv)
      ∗ ⌜L.(tv) ⊑ L'.(tv) ∧ L'.(tv).(cur) = L'.(tv).(acq)⌝.
  Proof.
    iDestruct 1 as (hF V) "(Hhσ & HhF & HSC & HV & HF)".
    iDestruct "HF" as %(WF & NEMP & HhF & HC).
    inversion STEP. subst. simpl in *.
    have EXT := program_step_tview_ext _ _ _ _ STEP WFV.
    iMod (own_timemap_update_join _ _ 𝓥'.(acq).(rlx) with "HV") as "[HV' HV]".
    iModIntro. iSplitR "HV".
    - iExists _, _. iFrame.
      iPureIntro. split; [by destruct σ|split; [done|split; first done]].
      apply join_closed_timemap; first done.
      by apply (acq_fence_step_closed_tview _ _ _ FACQ).
    - iDestruct (seen_own_join _ _
                   (program_step_tview_wf _ _ _ _ STEP WFV (global_wf_mem _ WF))
                 with "HV") as "$".
      iPureIntro. split; [done|by inversion FACQ].
  Qed.

  Lemma hist_ctx_rel_fence σ σ' (L L': local) b
    (STEP: program_step b (mkCFG L σ) (event.Fence Relaxed AcqRel) (mkCFG L' σ'))
    (WFV: wf L.(tv)) (CLOSED: L.(tv) ∈ σ.(mem)) :
    hist_ctx σ ==∗
      hist_ctx σ' ∗ seen L'.(tv)
      ∗ ⌜L.(tv) ⊑ L'.(tv) ∧
        ∀ l, l ∈ dom (gset loc) L'.(tv).(cur).(rlx)
          → L'.(tv).(rel) !! l = Some L'.(tv).(cur)⌝.
  Proof.
    iDestruct 1 as (hF V) "(Hhσ & HhF & HSC & HV & HF)".
    iDestruct "HF" as %(WF & NEMP & HhF & HC).
    inversion STEP. subst. simpl in *.
    have EXT := program_step_tview_ext _ _ _ _ STEP WFV.
    iMod (own_timemap_update_join _ _ L'.(tv).(acq).(rlx) with "HV")
      as "[HV' HV]".
    iModIntro. iSplitR "HV".
    - iExists _, _. iFrame.
      iPureIntro. split; [by destruct σ|split; [done|split; first done]].
      apply join_closed_timemap; first done.
      by apply (rel_fence_step_closed_tview _ _ _ FREL).
    - iDestruct (seen_own_join _ _
                   (program_step_tview_wf _ _ _ _ STEP WFV (global_wf_mem _ WF))
                 with "HV") as "$".
      iPureIntro. split; [done|].
      inversion FREL. move => ?? /=. by apply lookup_to_gmap_Some.
  Qed.

  Lemma hist_ctx_sc_fence σ σ' (L L': local) 𝓢 b
    (STEP: program_step b (mkCFG L σ) (event.Fence SeqCst SeqCst) (mkCFG L' σ'))
    (WFV: wf L.(tv)) (CLOSED: L.(tv) ∈ σ.(mem)) :
    hist_ctx σ ∗ sc_view 𝓢 ==∗
      hist_ctx σ' ∗ sc_view (σ'.(sc)) ∗ seen L'.(tv)
      ∗ ⌜L.(tv) ⊑ L'.(tv)⌝.
  Proof.
    iDestruct 1 as "[Hσ SC]".
    iDestruct "Hσ" as (hF V) "(Hhσ & HhF & HSC & HV & HF)".
    iDestruct "HF" as %(WF & NEMP & HhF & HC).
    iDestruct (sc_view_agree with "[$HSC $SC]") as %?. subst 𝓢.
    inversion STEP. subst. simpl in *.
    iMod (sc_view_update _ _ 𝓢2 with "[$HSC $SC]") as "[HSC SC]".
    have EXT := program_step_tview_ext _ _ _ _ STEP WFV.
    iMod (own_timemap_update_join _ _ L'.(tv).(acq).(rlx) with "HV")
      as "[HV' HV]".
    iModIntro. iSplitR "HV SC".
    - iExists _, _. iFrame.
      iPureIntro. split; last (split; [done|split; first done]).
      + constructor; [apply WF|apply WF|apply WF| |apply WF].
        inversion FSC. eapply sc_fence_helper_closed_sc; eauto. apply WF.
      + apply join_closed_timemap; first done.
        inversion FSC. eapply sc_fence_helper_closed_tview; eauto. apply WF.
    - iFrame (EXT) "SC".
      iDestruct (seen_own_join _ _
                   (program_step_tview_wf _ _ _ _ STEP WFV (global_wf_mem _ WF))
                 with "HV") as "$".
  Qed.

End hist. *) *)