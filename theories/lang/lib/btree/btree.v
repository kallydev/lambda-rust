From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Export tactics.
(*From lrust.lang Require Import lang proofmode notation lifting.*)
From iris.base_logic.lib Require Export invariants fractional gen_heap.
From iris.algebra Require Export agree auth csum frac gmap.
From lrust.lang.lib Require Import atomic.
From stdpp Require Import decidable fin_map_dom fin_maps set gmap mapset.

Import uPred.
Set Default Proof Using "Type".

(*Lemma decidable_pair_val : EqDecision (val * val).
Proof. solve_decision. Defined.*)

(* Print Instances CollectionMonad.
Print CollectionMonad.
Print MRet.
Print MJoin.
Print FMap.
Print Instances MRet.
Print Instances Lookup.
Print Instances Difference.
Print Instances Collection.
Print Instances FMap.
Print FMap.

Print Instances Monoid.
Print Instances Dom. *)

(* ∖ 
  domain_difference: Difference Domain;
  range_difference: Difference Range;
 *)

Section func.

Context {Domain Range : Type}.

Structure func_call `{!irisG Λ Σ} := FuncCall {
  (* Implementation-specific information about the function call *)
  func_name: Type;
  (* Abstract predicate linking abstract function arguments to
     language expressions (precondition for function call) *)
  call_expr (γ: func_name) (E: coPset) (arg: Domain) (e: expr Λ): iProp Σ;
  (* Abstract predicate linking language values to abstract return values
     (postcondition for function call) *)
  val_ret (γ: func_name) (E: coPset) (v: val Λ) (ret: Range): iProp Σ;
}.

End func.

Arguments func_name: default implicits.
Arguments call_expr: default implicits.
Arguments val_ret: default implicits.

(* Print func_name.
Print func_call. *)

Section concurrent.

Context `{!irisG Λ Σ}.

(*Structure func_call {Domain Range} := FuncCall {
  (* Implementation-specific information about the function call *)
  func_name: Type;
  (* Abstract predicate linking abstract function arguments to
     language expressions (precondition for function call) *)
  call_expr (γ: func_name) (arg: Domain) (e: expr Λ): iProp Σ;
  (* Abstract predicate linking language values to abstract return values
     (postcondition for function call) *)
  val_ret (γ: func_name) (v: val Λ) (ret: Range): iProp Σ;
  (*(* For sanity, call_expr should be injective and val_ret should be
     a partial function.  That is, different domain values (arguments)
     should always map to different language expressions, and
     different range values (return values) should always be mapped to from
     different language values. *)
  call_expr_inj γ:
    ∀ x y e, call_expr γ x e ∧ call_expr γ y e → x = y;
  val_ret_partial γ:
    ∀ x y v, val_ret γ v x ∧ val_ret γ v y → x = y;*)
}.*)

(*Class concurrent_map := ConcurrentMap {
  (* Abstract types *)
  (* Implementation-specific information about the map instance *)
  name: Type;
  (* Type and properties of the abstract domain of the map (the keys) *)
  Domain: Type;
  domain_decidable: EqDecision Domain;
  domain_countable: Countable Domain;
  (* Type and properties of the range of the map (the values *)
  Range: Type;
  (* --- predicates --- *)
  (* Abstract map predicate linking:
     - γ, the name of the ghost state for the map instance.
     - x, the name of the physical state for the map instance.
     - m, the abstract state for the map instance (used by the spec). *)
  is_map (γ: name) (x: val Λ) (m: gmap Domain Range): iProp Σ;
  (* Abstract domain predicate linking physical keys to abstract keys. *)
  domain_to_val (γ: name) (k: Domain) (k': val Λ): iProp Σ;
  (* Abstract range predicate linking physical values to abstract values. *)
  range_to_val (γ: name) (v: Range) (v': val Λ): iProp Σ;
  (* --- general properties --- *)
  (* For sanity, the value to domain / range relation should be a partial
     function. *)
  val_to_domain_partial γ:
    ∀ x y z, domain_to_val γ z x ∧ domain_to_val γ z y → x = y;
  val_to_range_partial γ:
    ∀ x y z, range_to_val γ z x ∧ range_to_val γ z y → x = y;
  (* (* Abstract domain is nullable.
     NOTE: For the current spec, why should this be necessary?  The _to_val
           predicates can already rule out keys that are undesirable for
           the purposes of the implementation... *)
  domain_empty: Empty Domain;*)
  (* (* Abstract range is nullable. *)
  range_empty: Empty Range; *)
  (* (* Abstract maps can't have ∅ keys or values
     NOTE: Should this be optional?  It's a bad idea, but why outlaw it?
           Also see previous comment with regard to nullability of keys. *)
  (*is_map_key_not_null γ x m k: is_map γ x m → k ∈ (gset_dom m) → k ≠ ∅;*)
  is_map_value_not_null γ x m v: is_map γ x m → ∀ k, m !! k = Some v → v ≠ ∅; *)
(* --- operations --- *)
  (*make_map: expr Λ;*)
  get: func_call;
  put: func_call;
  (*put (x k v: val Λ): expr Λ;*)
  remove: func_call;
  (* --- operation specs --- *)
  (* make_map_spec E:
    ↑N ⊆ E →
    {{{ True }}}
      make_map @ E
    {{{ γ x, RET x; is_map γ x ∅ }}}; *)
  get_spec Eo Ei γ x k e:
    ↑N ⊆ Eo → Eo ⊆ Ei →
    (atomic_wp (λ m, is_map γ x m ∗ ∃ γ', call_expr get γ' (x, k) e
                     (* ∗ domain_to_val γ k k' ∗ ⌜k ≠ ∅⌝*))
               (λ m ret, is_map γ x m ∗ ∃ γ', val_ret get γ' ret (m !! k))
               Ei Eo e)%I;
  (* NOTE: Is there any actual reason to ban sending a ∅ value here?
           Again, it's a bad idea, but if the implementation can support it
           why outlaw it? *)
  put_spec Eo Ei γ x k v e:
    ↑N ⊆ Eo → Eo ⊆ Ei →
    (atomic_wp (λ m, is_map γ x m ∗ ∃ γ', call_expr put γ' (x, k, v) e
                     (* ∗ domain_to_val γ k k' ∗ range_to_val γ v v' ∗
                     ⌜(*k ≠ ∅ ∧ *)v ≠ ∅⌝*))
               (λ m ret, is_map γ x (<[k:=v]> m) ∗
                         ∃ γ', val_ret put γ' ret (m !! k)
                         (*range_to_val γ (from_option id ∅ (m !! k)) ret*))
               Ei Eo e)%I;
  remove_spec Eo Ei γ x k e:
    ↑N ⊆ Eo → Eo ⊆ Ei →
    (atomic_wp (λ m, is_map γ x m ∗ ∃ γ', call_expr remove γ' (x, k) e
                     (* ∗ domain_to_val γ k k'(* ∗ ⌜k ≠ ∅⌝*) *))
               (λ m ret, is_map γ x (delete k m) ∗
                         ∃ γ', val_ret remove γ' ret (m !! k)
                         (*range_to_val γ (from_option id ∅ (m !! k)) ret*))
               Ei Eo e)%I;
}.*)
  
Class concurrent_map := ConcurrentMap {
  (* Abstract types *)
  (* Implementation-specific information about the map instance *)
  map_name: Type;
  (* Types of the map keys and values *)
  Domain: Type;
  Range: Type;
  (* --- general properties --- *)
  domain_decidable :> EqDecision Domain;
  domain_countable :> Countable Domain;
  (* --- predicates --- *)
  (* Abstract map predicate linking:
     - γ, the name of the ghost state for the map instance.
     - x, the name of the physical state for the map instance.
     - m, the abstract state for the map instance (used by the spec). *)
  is_map (γ: map_name) (E: coPset) (x: val Λ) (m: gmap Domain Range) : iProp Σ;
  (* --- operations --- *)
  make_map: func_call (Range := gmap Domain Range);
  get: func_call;
  put: func_call;
  remove: func_call;
  (* --- operation specs --- *)
  make_map_spec γ' E e:
    {{{ call_expr make_map γ' E () e }}}
      e @ E
    {{{ γ x, RET x; is_map γ E x ∅ ∗ val_ret make_map γ' E x ∅ }}};
  get_spec γ Eo Ei x k e:
    (atomic_wp (λ mγ', is_map γ Ei x (mγ'.1) ∗
                       call_expr get (mγ'.2) Ei (x, k) e)
               (λ mγ' ret, is_map γ Ei x (mγ'.1) ∗
                           val_ret get (mγ'.2) Ei ret (mγ'.1 !! k))
               Ei Eo e)%I;
  put_spec γ Eo Ei x k v e:
    (atomic_wp (λ mγ', is_map γ Ei x (mγ'.1) ∗
                       call_expr put (mγ'.2) Ei (x, k, v) e)
               (λ mγ' ret, is_map γ Ei x (<[k:=v]> (mγ'.1)) ∗
                           val_ret put (mγ'.2) Ei ret (mγ'.1 !! k))
               Ei Eo e)%I;
  remove_spec γ Eo Ei x k e:
    (atomic_wp (λ mγ', is_map γ Ei x (mγ'.1) ∗
                       call_expr remove (mγ'.2) Ei (x, k) e)
               (λ mγ' ret, is_map γ Ei x (delete k (mγ'.1)) ∗
                           val_ret remove (mγ'.2) Ei ret (mγ'.1 !! k))
               Ei Eo e)%I;
}.

Class concurrent_set := ConcurrentSet {
  (* Abstract types *)
  (* Implementation-specific information about the set instance *)
  set_name: Type;
  (* Types of the set elements *)
  Elem: Type;
  (* --- general properties --- *)
  elem_decidable: EqDecision Elem;
  elem_countable: Countable Elem;
  (* --- predicates --- *)
  (* Abstract set predicate linking:
     - γ, the name of the ghost state for the set instance.
     - x, the name of the physical state for the set instance.
     - s, the abstract state for the set instance (used by the spec). *)
  is_set (γ: set_name) (E: coPset) (x: val Λ) (s: gset Elem) : iProp Σ;
  (* --- operations --- *)
  set_put: func_call;
  set_remove: func_call;
  (* --- operation specs --- *)
  set_put_spec γ Eo Ei x v e:
    (atomic_wp (λ mγ', is_set γ Ei x (mγ'.1) ∗
                       call_expr set_put (mγ'.2) Ei (x, v) e)
               (λ mγ' ret, is_set γ Ei x ({[ v ]} ∪ mγ'.1) ∗
                           val_ret set_put (mγ'.2) Ei ret (bool_decide (v ∉ mγ'.1)))
               Ei Eo e)%I;
  set_remove_spec γ Eo Ei x v e:
    (atomic_wp (λ mγ', is_set γ Ei x (mγ'.1) ∗
                       call_expr set_remove (mγ'.2) Ei (x, v) e)
               (λ mγ' ret, is_set γ Ei x (mγ'.1 ∖ {[ v ]}) ∗
                           val_ret set_remove (mγ'.2) Ei ret (bool_decide (v ∈ mγ'.1)))
               Ei Eo e)%I;
}.

Section map_to_set.

Context (map: concurrent_map)
        (HR: (():Type) = Range).

Definition is_set' γ E x s := is_map γ E x (to_gmap (eq_rect _ id () _ HR) s).

Definition set_put' := {|
  call_expr γ E arg e := call_expr put γ E (arg, eq_rect _ id (():unit) _ HR) e;
  val_ret γ E v ret := val_ret put γ E v (if (ret: bool) then None else Some (eq_rect _ id () _ HR));
|}.

Definition set_remove' := {|
  call_expr γ E arg e := call_expr remove γ E arg e;
  val_ret γ E v ret := val_ret remove γ E v (if (ret: bool) then Some (eq_rect _ id () _ HR) else None);
|}.

Lemma set_put_spec' γ Eo Ei x v e:
    (atomic_wp (λ mγ', is_set' γ Ei x (mγ'.1) ∗
                       call_expr set_put' (mγ'.2) Ei (x, v) e)
               (λ mγ' ret, is_set' γ Ei x ({[ v ]} ∪ mγ'.1) ∗
                           val_ret set_put' (mγ'.2) Ei ret (bool_decide (v ∉ mγ'.1)))
               Ei Eo e)%I.
Proof.
  iIntros (Φ) "Hvss".
  iApply (put_spec γ Eo Ei x v (eq_rect _ id (():unit) _ HR) e $! Φ).
  iApply (atomic_shift_unfold_coind with "Hvss").
  iIntros "Hvss".
  rewrite {1}atomic_shift_unfold.
  iMod "Hvss" as ((s, γ')) "[? Hclose]".
  iModIntro.
  iExists (to_gmap (eq_rect _ id () _ HR) s, γ').
  iFrame.
  iSplit.
  - iIntros "HΦ".
    iDestruct "Hclose" as "[Hclose _]".
    by iMod ("Hclose" with "HΦ").
  - iIntros (res) "[Hmap Hput]".
    iDestruct "Hclose" as "[_ Hclose]".
    iApply "Hclose".
    iSplitL "Hmap".
    + by rewrite -to_gmap_union_singleton.
    + rewrite (lookup_to_gmap (eq_rect _ id () _ HR) s v).
      destruct (decide (v ∉ s)).
      * rewrite (option_guard_False)=>//.
        by rewrite (bool_decide_true)=>//.
      * rewrite (option_guard_True)=>//.
        rewrite (bool_decide_false)=>//.
        by apply dec_stable.
Qed.

Lemma set_remove_spec' γ Eo Ei x v e:
    (atomic_wp (λ mγ', is_set' γ Ei x (mγ'.1) ∗
                       call_expr set_remove' (mγ'.2) Ei (x, v) e)
               (λ mγ' ret, is_set' γ Ei x (mγ'.1 ∖ {[ v ]}) ∗
                           val_ret set_remove' (mγ'.2) Ei ret (bool_decide (v ∈ mγ'.1)))
               Ei Eo e)%I.
Proof.
  iIntros (Φ) "Hvss".
  iApply (remove_spec γ Eo Ei x v e $! Φ).
  iApply (atomic_shift_unfold_coind with "Hvss").
  iIntros "Hvss".
  rewrite {1}atomic_shift_unfold.
  iMod "Hvss" as ((s, γ')) "[? Hclose]".
  iModIntro.
  iExists (to_gmap (eq_rect _ id () _ HR) s, γ').
  iFrame.
  iSplit.
  - iIntros "HΦ".
    iDestruct "Hclose" as "[Hclose _]".
    by iMod ("Hclose" with "HΦ").
  - iIntros (res) "[Hmap Hput]".
    iDestruct "Hclose" as "[_ Hclose]".
    iApply "Hclose".
    iSplitL "Hmap".
    + rewrite /is_set' /=.
      assert (dom (gset Domain) (delete v (to_gmap (eq_rect _ id () Range HR) s)) = dom _ (to_gmap (eq_rect _ id () Range HR) s) ∖ {[ v ]}) as H by apply dom_delete_L.
      assert (∀ s: gset Domain, dom _ (to_gmap (eq_rect _ id () Range HR) s) = s) as H0.
      {
        intros.
        unfold_leibniz.
        apply elem_of_equiv.
        intros j.
        rewrite !elem_of_dom /is_Some.
        setoid_rewrite lookup_to_gmap_Some.
        set_solver+.
      }
      rewrite H0 in H.
      rewrite -H.
      assert (∀ s: gmap Domain _, s = to_gmap (eq_rect _ id () _ HR) (dom _ s)) as H1.
      {
        clear. intros.
        rewrite to_gmap_dom.
        apply map_eq.
        intros j.
        rewrite !lookup_fmap.
        destruct (s !! j) eqn:Heq=>//.
        by destruct HR, i.
      }
      by rewrite /is_set' /= -H1.
    + rewrite (lookup_to_gmap _ s v) //=.
      destruct (decide (v ∈ s)).
      * rewrite //= (option_guard_True)=>//.
        rewrite (bool_decide_true)=>//.
      * rewrite (option_guard_False)=>//.
        rewrite (bool_decide_false)=>//.
Qed.

Definition concurrent_map_to_set : concurrent_set := {|
    is_set := is_set';
    set_put := set_put';
    set_remove := set_remove';
    set_put_spec := set_put_spec';
    set_remove_spec := set_remove_spec';
|}.

End map_to_set.

End concurrent.

(*Set Printing All.
Print concurrent_set. *)
(*if k ∈ m then m k else ∅
  Range: Type;
  M : mapsto 
  is_map (γ : name) (x : loc) : mapsto Key Range
  make_map : val;
  make_spec :
    atomic_wp True%I
              (λ (s: T), map)
              ∅ ⊤ (make_map #()) %I;
}.

Class btree Σ `{!lrustG Σ} := BTree {
  (* -- heap (atomic operations) -- *)
  lock : val;
  unlock : val;
  new : val;
  get : val;
  put : val;
  get_prime_block : val;
  put_prime_block : val;
  (* -- store (nonatomic operations) -- *)
  low_value : val;
  high_value : val;
  next : val;
  lookup : val;
  add_pair : val;
  remove_pair : val;
  rearrange : val;
  root : val;
  new_root : val;
  add_root : val;
  get_node_level : val;
  is_safe : val;
  is_in : val;
  is_leaf : val;
  is_root : val;
  new_stack : val;
  push : val;
  pop : val;
  is_empty : val;
  (* -- base predicates -- *)
  (* name is used to denote membership in a specific btree *)
  name : Type;
  (* nil is the nil pointer (I guess? *)
  nil : loc;
  (* 2K is the maximum number of key-value pairs per page. *)
  K : positive;
  inner (γ : name) (n : loc) (l : bool) (k0 : val) (p : loc) (D : list (val * val)) (k' : val) (p' : loc) : iProp Σ;
  leaf (γ : name) (n : loc) (l : bool) (k0 : val) (D : list (val * val)) (k' : val) (p' : loc) : iProp Σ;
  node γ n l k0 p D k' p' : iProp Σ := (inner γ n l k0 p D k' p' ∨ leaf γ n l k0 D k' p')%I;
  stack (γ : name) (h : loc) (xs : list val) : iProp Σ;
  (* -- abstract predicates -- *)
  is_node γ (n : loc) (l : bool):= (∃ k0 p D k' p', node γ n l k0 p D k' p')%I;
  locked γ n := is_node γ n true;
  unlocked γ n := is_node γ n false;
  child γ n :=
    (∃ l, is_node γ n l ∧
     ∃ (p : loc),
             (⌜n = p⌝ ∨
              (∃ l k0 p' D k', node γ p l k0 p' D k' n) ∨
              (∃ y k0 v0 D k l k' v0',
                 inner γ y l k0 v0 D k' v0' ∧
                 ⌜In (k, #n) ((k0,#v0)::D)⌝ )))%I;
  orphan γ n := ~(child γ n);
  dual_root γ n m :=
    (∃ p D k p' D',
        node γ n true #0 p D k m (* #0 = -infinity? *)
      ∗ node γ m true k p' D' #1 nil (* #1 = infinity? *)
    )%I;
  (* -- general properties -- *)
  (* requirement for nil is just that for all nodes at a location, x <> nil) *)
  node_not_nil γ l k0 p D k' p': ¬(node γ nil l k0 p D k' p')%I;
  (* leaf nodes are not inner nodes (that is, node's ∨ is actually exclusive) *)
  (* nodes cannot be simultaneously locked and unlocked *)
  locked_xor_unlocked γ n : locked γ n -∗ unlocked γ n -∗ False;
  (* -- interference environment -- *)
  
  (* -- heap (atomic operation) specs -- *)
  lock_spec γ x k0 p D k' p' :
    {{{ node γ x false k0 p D k' p' }}}
      lock [ #x ]
    {{{ RET #(); node γ x true k0 p D k' p' }}};
  unlock_spec γ x k0 p D k' p' :
    {{{ node γ x true k0 p D k' p' }}}
      unlock [ #x ]
    {{{ RET #(); node γ x false k0 p D k' p' }}};
  new_spec γ :
    {{{ True }}}
      new [ #() ]
    {{{ x, RET #x; node γ x false #0 nil [] #0 nil }}};
  get_spec γ x l k0 p D k' p' :
    {{{ node γ x l k0 p D k' p' }}}
      get [ #x ]
    {{{ y, RET #y; node γ x l k0 p D k' p' ∗ node γ y l k0 p D k' p'}}};
  put_spec γ n x l k0 p D k' p' :
    {{{ (∃ l k0 p D k' p', node γ x l k0 p D k' p') ∗ node γ n l k0 p D k' p'}}}
      put [ #n; #x ]
    {{{ RET #(); node γ x l k0 p D k' p' ∗ node γ n l k0 p D k' p'}}};
  get_prime_block_spec γ h xs :
    {{{ stack γ h xs }}}
      get_prime_block [ #h ]
    {{{ pb, RET #pb; stack γ h xs ∗ stack γ pb xs }}};
  put_prime_block_spec γ pb h xs :
    {{{ (∃ h xs, stack γ h xs) ∗ stack γ pb xs }}}
      put_prime_block [ #h; #pb ]
    {{{ RET #(); stack γ h xs ∗ stack γ pb xs }}};
  (* -- store (nonatomic operation) specs -- *)
  low_value_spec γ n l k0 p D k' p' :
    {{{ node γ n l k0 p D k' p' }}}
      low_value [ #n ]
    {{{ RET k0; node γ n l k0 p D k' p' }}}; 
  high_value_spec γ n l k0 p D k' p' :
    {{{ node γ n l k0 p D k' p' }}}
      high_value [ #n ]
    {{{ RET k'; node γ n l k0 p D k' p' }}};
  next_in_spec γ n l k0 p D k' p' i k :
    {{{ node γ n l k0 p D k' p' ∧
        ⌜∃ p p' (k_i k_i' : Z),
          nth_error D i = Some p ∧ nth_error D (i + 1) = Some p' ∧
          #k_i = fst p ∧ #k_i' = fst p' ∧
         k_i < k ∧ k <= k_i'⌝ }}}
       next [ #n; #k ]
     {{{ RET (snd (nth i D (#(), #()))); node γ n l k0 p D k' p' }}}; 
  next_out_spec γ n l k0 p D k' p' k :
    {{{ node γ n l k0 p D k' p' ∧ ⌜∃ (v : Z), k' = #v ∧ v < k⌝ }}}
       next [ #n; #k ]
     {{{ RET #p'; node γ n l k0 p D k' p' }}};
  lookup_spec γ n l k0 D k' p' k v :
    {{{ leaf γ n l k0 D k' p' ∧ ⌜In (k, v) D⌝ }}}
      lookup [ #n; k ]
    {{{ RET v; leaf γ n l k0 D k' p' }}};
  add_pair_spec γ n l k0 p D k' p' k v :
    {{{ node γ n l k0 p D k' p' ∧
        ⌜(length D) < Pos.to_nat (xI K) ∧ ¬Exists (fun p => fst p = k) D⌝ }}}
      add_pair [ #n; k; v ]
    {{{ D', RET #(); node γ n l k0 p D' k' p' ∧ ⌜Add (k, v) D D'⌝ }}};
  remove_pair_spec γ n l k0 p D k' p' k v :
    {{{ node γ n l k0 p D k' p' ∧
        ⌜(length D) < Pos.to_nat (xI K) ∧ In (k,v) D⌝ }}}
      remove_pair [ #n; k ]
    {{{ D', RET #();
        node γ n l k0 p D' k' p' ∧
        ⌜D' = remove decidable_pair_val (k, v) D⌝ }}};
  rearrange_leaf_spec γ n l k0 D k' p' k v x :
    {{{ leaf γ n l k0 D k' p' ∧
        ⌜∃ v v0 v': Z, k = #v ∧ k0 = #v0 ∧ k' = #v' ∧
          v0 < v ∧ v <= v' ∧ length D = Pos.to_nat (xI K)⌝ }}}
      rearrange [ #n; k; v; #x ]
    {{{ m D1 k'' D2 D', RET #m;
        leaf γ n l k0 D1 k'' x ∗ leaf γ m false k'' D2 k' p' ∧
        ⌜D1 ++ D2 = D' ∧ Add (k,v) D D'⌝ }}};
  rearrange_inner_spec γ n l k0 p D k' p' k v x :
    {{{ inner γ n l k0 p D k' p' ∧
        ⌜∃ v v0 v': Z, k = #v ∧ k0 = #v0 ∧ k' = #v' ∧
          v0 < v ∧ v < v' ∧ length D = Pos.to_nat (xI K)⌝ }}}
      rearrange [ #n; k; v; #x ]
    {{{ m D1 k'' p'' D2 D', RET #m;
        inner γ n l k0 p D1 k'' x ∗ inner γ m false k'' p'' D2 k' p' ∧
        ⌜D1 ++ D2 = D' ∧ Add (k,v) D D'⌝ }}};
  root_spec γ pb p ps :
    {{{ stack γ pb (p::ps) }}}
      root [ #pb ]
    {{{ RET p; stack γ pb (p::ps) }}};
  new_root_spec k' p k v k'' :
    {{{ True }}}
      new_root [ k'; #p; k; v; k'' ]
    {{{ γ n, RET #n; inner γ n false k' p [(k,v)] k'' nil }}};
  add_root_spec γ pb x xs :
    {{{ stack γ pb xs }}}
      root [ #pb; x ]
    {{{ RET #(); stack γ pb (x::xs) }}};
  get_node_level_spec γ pb (i : nat) xs :
    {{{ stack γ pb xs ∧ ⌜1 <= i ∧ i <= length xs⌝ }}}
      get_node_level [ #pb; #i ]
    {{{ x_i, RET x_i; stack γ pb xs ∧ ⌜Some x_i = nth_error xs (i - 1)⌝ }}};
  is_safe_not_full_spec γ n l k0 p D k' p' :
    {{{ node γ n l k0 p D k' p' ∧ ⌜length D < Pos.to_nat (xI K)⌝ }}}
      is_safe [ #n ]
    {{{ RET #true; node γ n l k0 p D k' p' }}};
  is_safe_full_spec γ n l k0 p D k' p' :
    {{{ node γ n l k0 p D k' p' ∧ ⌜length D = Pos.to_nat (xI K)⌝ }}}
      is_safe [ #n ]
    {{{ RET #false; node γ n l k0 p D k' p' }}};
  is_in_suc_spec γ n l k0 p D k' p' k :
    {{{ node γ n l k0 p D k' p' ∧ ⌜∃ v, In (k, v) D⌝ }}}
      is_in [ #n; k ]
    {{{ RET #true; node γ n l k0 p D k' p' }}};
  is_in_fail_spec γ n l k0 p D k' p' k :
    {{{ node γ n l k0 p D k' p' ∧ ⌜¬(∃ v, In (k, v) D)⌝ }}}
      is_in [ #n; k ]
    {{{ RET #false; node γ n l k0 p D k' p' }}};
  is_leaf_suc_spec γ n l k0 D k' p' :
    {{{ leaf γ n l k0 D k' p' }}}
      is_leaf [ #n ]
    {{{ RET #true; leaf γ n l k0 D k' p' }}};
  is_leaf_fail_spec γ n l k0 p D k' p' :
    {{{ inner γ n l k0 p D k' p' }}}
      is_leaf [ #n ]
    {{{ RET #false; inner γ n l k0 p D k' p' }}};
  is_root_suc_spec γ pb x xs :
    {{{ stack γ pb (x::xs) }}}
      is_root [ #pb; x ]
    {{{ RET #true; stack γ pb (x::xs) }}};
  is_root_fail_spec γ pb x y ys :
    {{{ stack γ pb (y::ys) ∧ ⌜¬(x = y)⌝ }}}
      is_root [ #pb; x ]
    {{{ RET #false; stack γ pb (y::ys) }}};
  (* Stack *)
  new_stack_spec γ :
    {{{ True }}}
      new_stack []
    {{{ st, RET #st; stack γ st [] }}};
  push_stack_spec γ st x xs :
    {{{ stack γ st xs }}}
      push [ #st; x ]
    {{{ RET #(); stack γ st (x::xs) }}};
  pop_stack_spec γ st y ys :
    {{{ stack γ st (y::ys) }}}
      pop [ #st ]
    {{{ RET y; stack γ st ys }}};
  is_empty_suc_spec γ st :
    {{{ stack γ st [] }}}
      is_empty [ #st ]
    {{{ RET #true; stack γ st [] }}};
  is_empty_fail_spec γ st x xs :
    {{{ stack γ st (x::xs) }}}
      is_empty [ #st ]
    {{{ RET #false; stack γ st (x::xs) }}};
  (* Not yet implemented *)
  (*(* -- operations -- *)
  acquire : val;
  release : val;
  (* -- predicates -- *)
  (* name is used to associate locked with is_lock *)
  name : Type;
  is_lock (N: namespace) (γ: name) (q : frac) (lock: val) (R: iProp Σ) : iProp Σ;
  locked (γ: name) : iProp Σ;
  (* -- general properties -- *)
  is_lock_ne N γ q lk : NonExpansive (is_lock N γ q lk);
  is_lock_frac N γ lk R : Fractional (fun q => is_lock N γ q lk R);
  locked_timeless γ : TimelessP (locked γ);
  locked_exclusive γ : locked γ -∗ locked γ -∗ False;
  (* -- operation specs -- *)
  acquire_spec N E γ q lk R :
    ↑N ⊆ E →
    {{{ is_lock N γ q lk R }}} acquire lk @ E {{{ RET #(); is_lock N γ q lk R ∗ locked γ ∗ R}}};
  release_spec N E γ q lk R :
    ↑N ⊆ E →
    {{{ is_lock N γ q lk R ∗ locked γ ∗ R }}} release lk @ E {{{ RET #(); is_lock N γ q lk R }}}*)
}. *)

(*Arguments inner {_ _ _} _ _ _ _ _ _ _ _.
Arguments leaf {_ _ _} _ _ _ _ _ _ _.
Arguments nil {_ _ _}.*)

(*Section btree.
  (* Existing Class btree. *)
  Context `{!lrustG Σ, !btree Σ}.

  (** The CMRA we need. *)

  (* [LOCK]^r_g *)
  Definition btree_lockR :=
    exclR unitC.

  (* [SWAP]^r_g *)
  Definition btree_swapR :=
    exclR unitC.

  (* [REM(0,k)^r_(d,i) *)
  Definition btree_remR :=
    prodR positiveR fracR.
  
  Definition arc_stR :=
  prodUR (optionUR (csumR (prodR (prodR fracR positiveR) (optionR (exclR unitC)))
                          (exclR unitC))) natUR.
  Class arcG Σ :=
    RcG :> inG Σ (authR arc_stR).
  Definition arcΣ : gFunctors := #[GFunctor (authR arc_stR)].
  Instance subG_arcΣ {Σ} : subG arcΣ Σ → arcG Σ.
  Proof. solve_inG. Qed.

  (* Lemma inner_xor_leaf γ n :
      (∃ l k0 p D k' p', inner γ n l k0 p D k' p') -∗
      (∃ l k0 D k' p', leaf γ n l k0 D k' p') -∗
      (* Might be true if you revealed step-indexing for previous two
         arguments and did "▷^n"; otherwise, this is either false, or
         trivial (specifically: ∃ n, ▷^n → False is always true in Iris,
         by Löb induction.

         We could assume it as a spec, but JH pointed out that the spec
         might well be defined using ▷ or ◇, so it would be unnecessarily
         strong. *)
      False.
  Proof.
    iIntros "Hinner Hleaf".
    iDestruct "Hinner" as (l k0 p D k' p') "Hinner".
    iDestruct "Hleaf" as (l' k0' D' k'' p'') "Hleaf".
    iAssert ((∀ Φ, ▷ (leaf γ n l' k0' D' k'' p'' -∗ Φ #true) -∗ WP is_leaf [ #n ] {{ v, Φ v }})%I) with "[Hleaf]" as "Hleaf".
    { iIntros. iApply (is_leaf_suc_spec with "Hleaf"); done. }
    iPoseProof ("Hleaf" $! (fun v => ⌜v = #false⌝%I)) as "Hleaf".
    iAssert ((∀ Φ, ▷ (inner γ n l k0 p D k' p' -∗ Φ #false) -∗ WP is_leaf [ #n ] {{ v, Φ v }})%I) with "[Hinner]" as "Hinner".
    { iIntros. iApply (is_leaf_fail_spec with "Hinner"); done. }
    iPoseProof ("Hinner" $! (fun v => ⌜v = #false⌝%I)) as "Hinner".
    i
    iNext.
iAssert ((∀ Φ, ▷ ( γ n l' k0' D' k'' p'' -∗ Φ #false) -∗ WP is_leaf [ #n ] {{ v, Φ v }})%I) with "[Hleaf]" as "Hleaf'".
    { iIntros. iApply (is_leaf_suc_spec with "Hleaf"); done. }
    iAssert (is_leaf_suc_spec γ n l' k0' D' k'' p'' with "Hleaf") as "Hleaf". "Hleaf"). *)
  Lemma inner_xor_leaf γ n :
    {{{ (∃ l k0 p D k' p', inner γ n l k0 p D k' p') ∗
        (∃ l k0 D k' p', leaf γ n l k0 D k' p') }}}
      is_leaf [ #n ]
    {{{ b, RET b; False }}}.
  Proof.
    iIntros (Φ) "[Hinner Hleaf] HΦ".
    iDestruct "Hinner" as (l k0 p D k' p') "Hinner".
    iDestruct "Hleaf" as (l' k0' D' k'' p'') "Hleaf".
    iAssert ((∀ Φ0 : val → uPred (iResUR Σ),
              ▷ (leaf γ n l' k0' D' k'' p'' -∗ Φ0 #true) -∗
              WP is_leaf [ #n ] {{ v, Φ0 v }})%I) with "[Hleaf]" as "Hleaf".
    { iIntros. iApply (is_leaf_suc_spec with "Hleaf"); auto. }
    iAssert ((∀ Φ0 : val → uPred (iResUR Σ),
              ▷ (inner γ n l k0 p D k' p' -∗ Φ0 #false) -∗
              WP is_leaf [ #n ] {{ v, Φ0 v }})%I) with "[Hinner]" as "Hinner".
    { iIntros. iApply (is_leaf_fail_spec with "Hinner"); auto. }
    iApply ("Hleaf" $! Φ).
    (fun v => WP is_leaf [ #n ] {{ v, Φ v }})%I with "[]").
    iSpecialize ("Hinner" $! Φ).
    iNext.
    iSpecialize ("Hleaf" $! (fun v => WP is_leaf [ #n ] {{ v, Φ v }})%I ).
    iLöb.
    iApply ("Hleaf" $! Φ).
    iApply (wp_wand with "[Hleaf]").
    iApply "Hleaf".
    
    iAssert ({{{ leaf γ n l' k0' D' k'' p'' }}} is_leaf [ #n ] {{{ RET #true; leaf γ n l' k0' D' k'' p'' }}})%I with "[]" as "#Hleaf'".
    { iAlways.
      iIntros.
      iApply (wp_wand with "[~ ~1] []"); eauto.
      { iApply (is_leaf_suc_spec with "~"); eauto. }
    }
    iAssert ({{{ inner γ n l k0 p D k' p' }}} is_leaf [ #n ] {{{ RET #false; inner γ n l k0 p D k' p' }}})%I with "[]" as "#Hinner'".
    { iAlways.
      iIntros.
      iApply (wp_wand with "[~ ~1] []"); eauto.
      { iApply (is_leaf_fail_spec with "~"); eauto. }
    }
    (*iSpecialize ("Hinner'" $! Φ with "Hinner").
    iSpecialize ("Hleaf'" $! Φ with "Hleaf").*)
    iSpecialize ("Hinner'" $! (fun _ => WP is_leaf [ #n ] {{ v, Φ v }})%I with "[Hinner]"). auto.
    iApply ("Hleaf'" with "Hleaf").
    iSpecialize ("Hinner'" $! (fun _ => leaf γ n l' k0' D' k'' p'')%I with "[Hinner]"). auto.
    iApply ("Hleaf'" with "Hleaf").
    (fun v => ∀ Φ, WP is_leaf [ #n ] {{ v, Φ v }})%I with "[Hinner]". auto.
  with "iHΦ").
    iAssert ((▷ ((inner γ n l k0 p D k' p' -∗ Φ #false) ∨ (leaf γ n l' k0' D' k'' p'' -∗ Φ #true)) -∗ (WP is_leaf [ #n ] {{ v, Φ v }}))%I) with "[Hleaf' Hinner']" as "H2".
    { iIntros "H". iDestruct "H" as "[H | H]".
      - iApply "Hinner'". auto.
      - iApply "Hleaf'". auto. }
    iApply "H2".
    iNext.
    iAssert ((∃ b : bool, Φ #b)%I) with "[HΦ]" as "H". { iExists true. iApply "HΦ". } by (intros; exists true). destruct []).
    iApply (wp_mono _(*T*) _ Φ Φ with "[HΦ]").
    iApply wp_wand_l.
    iApply "Hinner'".
    iNext.
    iIntros "Hinner".
    iApply ("Hleaf'" with "Hleaf").
    iApply wp_bind_inv.
    iNext.
    iIntros "Hleaf".
    iApply wp_unfold.
    rewrite /wp_pre.
    rewrite wp_value_inv.
    iApply (wp_wand with "[Hleaf]").
    iNext.
    iIntros.
    iApply wp_value_inv.
    
     auto.iApply "Hleaf'".
    iMod ("Hleaf'" with "[Hinner] []'").
    iApply ("Hleaf" $! Φ).
    iApply wp_wand.
    
    admit.
    

      eauto.
      rewrite /wp.
      iAlways.
      rewrite /uPred_always.
      rewrite /persistent.
      iIntros (e) "%H".
      □
      eexists.
      iIntros.
      ewrite /wp.  iApply (is_leaf_suc_spec γ n l' k0' D' k'' p''). iIntros. iMod (is_leaf_suc_spec with "Hleaf"). iApply wp_mono. iApply (is_leaf_suc_spec with "Hleaf"). }
    iAssert ((∀ Φ, ▷ (leaf γ n l' k0' D' k'' p'' ∗ Φ #true) -∗ WP is_leaf [ #n ] {{ v, Φ v }})%I) with "[Hleaf]" as "Hleaf".
    { iIntros. iApply (is_leaf_suc_spec with "Hleaf"). iNext. iIntros. auto. iFrame.  }
    iAssert ((∀ Φ, ▷ (inner γ n l k0 p D k' p' ∗ Φ #false) -∗ WP is_leaf [ #n ] {{ v, Φ v }})%I) with "[Hinner]" as "Hinner".
    { iIntros. iApply (is_leaf_fail_spec with "Hinner"); done. }
    iPoseProof ("Hinner" with "[Hleaf]") as "Hinner".
    iPoseProof ("Hleaf" $! Φ).
    iPoseProof ("Hleaf" $! Φ) as "Hleaf".
    iPoseProof ("Hinner" with "[Hleaf]") as "Hinner".
    { wp_wand.
    
    iApply "Hinner".
    iNext.
    iIntros.
    iApply "HΦ".
    iPoseProof ("Hleaf" $! (fun v => ⌜v = #false⌝%I)) as "Hleaf".
    iPoseProof ("Hinner" with "Hleaf") as "Hinner'".
    iApply wp_bind_inv.
    iApply wp_unfold.
    iApply wp_framer.
    iApply (wp_mono _ _ Φ).
    iApply wp_wand.
    
    iPoseProof ("Hleaf" $! (fun v => ⌜v = #false⌝%I)) as "Hleaf".
    iPoseProof ("Hinner" $! (fun v => ⌜v = #false⌝%I)) as "Hinner".
    iApply wp_wand.
    
    iApply (is_leaf_suc_spec with "Hleaf").
    iNext.
    iIntros "Hleaf".
    iApply "HΦ".
    iIntros "!> Hleaf".
    
    iApply wp_wand. (wp_wand _ Φ).
    
    iApply (is_leaf_suc_spec with "Hleaf").
    iApply (is_leaf_fail_spec with "Hinner").
    iApply "HΦ".
    iApply (is_leaf_suc_spec with "Hleaf").
    iIntros "!> Hleaf".
    iApply (is_leaf_fail_spec with "Hleaf").
    iApply (is_)
    iMod (is_leaf_suc_spec with "Hleaf").
  Qed.
End btree.

Structure lock Σ `{!heapG Σ} := Lock {
  (* -- embedded lock -- *)
  embedded :> embedded_lock Σ;
  (* -- operations -- *)
  newlock : val;
  (* -- operation specs -- *)
  newlock_spec N E (R : iProp Σ) :
    ↑N ⊆ E →
    {{{ R }}} newlock #() @ E {{{ lk γ, RET lk; is_lock Σ embedded N γ 1 lk R }}};
}.

Definition x Σ `{!heapG Σ, l: !lock Σ} := is_lock Σ l.

Arguments newlock {_ _} _.
Arguments acquire {_ _} _.
Arguments release {_ _} _.
Arguments is_lock {_ _} _ _ _ _ _ _.
Arguments locked {_ _} _ _.

Existing Instances is_lock_ne is_lock_frac locked_timeless.

Instance is_lock_proper Σ `{!heapG Σ} (L: lock Σ) N γ q lk:
  Proper ((≡) ==> (≡)) (is_lock L N γ q lk) := ne_proper _.


Section btree.
  Context `{!lrustG Σ}.


  Lemma embedding_acquire_spec : ∀ e N E γ q lk R,
    ↑N ⊆ E →
    {{{ embedding_inv Σ e N γ q lk R }}} acquire e lk @ E {{{ RET #(); embedding_inv Σ e N γ q lk R ∗ locked e γ ∗ R }}}.
  Proof.
    iIntros (e N E γ lk q R HE Φ) "HP HQ".
    rewrite -wp_fupd.
    iMod (embedding_map Σ e N with "HP") as "HΦ"; first done.
    iApply (acquire_spec with "HΦ"); first done.
    iNext.
    iIntros "Hl".
    iApply "HQ".
    iDestruct "Hl" as "[Hl HΦ]".
    iMod (embedding_map_inverse Σ e N with "Hl") as "HQ"; first done.
    by iFrame.
  Qed.

  Lemma embedding_release_spec : ∀ e N E γ q lk R,
    ↑N ⊆ E →
    {{{ embedding_inv Σ e N γ q lk R ∗ locked e γ ∗ R }}} release e lk @ E {{{ RET #(); embedding_inv Σ e N γ q lk R }}}.
  Proof.
    iIntros (e N E γ lk q R HE Φ) "HP HQ".
    rewrite -wp_fupd.
    iDestruct "HP" as "[HP HΦ]".
    iMod (embedding_map Σ e N with "HP") as "Hl"; first done.
    iApply (release_spec with "[Hl HΦ]"); first done.
    { by iFrame. }
    iNext.
    iIntros "Hl".
    iApply "HQ".
    iMod (embedding_map_inverse Σ e N with "Hl") as "HΦ"; done.
  Qed.

  Definition embedding_is_embedded_lock (e : embedding Σ) : embedded_lock Σ := {|
    locked_exclusive := locked_exclusive Σ e;
    acquire_spec := embedding_acquire_spec e;
    release_spec := embedding_release_spec e;
  |}.

End embedding. *)