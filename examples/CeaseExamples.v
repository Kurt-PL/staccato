(** CeaseExamples.v -- where a binding ceases to be a holder (§8.1.2).  [Rule] ends it after the last statement of its list that mentions it, where that
    empties it on every path.  A block item is one statement of the list, a block where it takes several operations; so [Rule] says what the text says.
    Throughout: [let mut d = $mut x; let v = $mut *d;] and an [f] that takes [v] and whose routes are empty. *)
From Stdlib Require Import List Arith Bool.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace TraceSem Honest TraceTests Prefix TableSample.
Import ListNotations.
#[local] Existing Instance table0.
Definition xN := TRef KX sN.
Definition f_ : fn := mkFn 2 [(10, xN)] (Some xN) (Some []) [SDecl 11 (TRef KR sN); SRaw 11 sN; SDecl 12 xN; SMng 12 KX 11; SRet [12]].
Definition frame_ (l:list stmt) : prog := [mkFn 1 [] None (Some []) ([SObj 1 (TSt sN); SDecl 2 xN; SRef 2 KX (PObj 1 []); SDecl 3 xN; SRef 3 KX (PThru 2 [])] ++ l); f_].
Definition ok (o:option (nat*nat)) : bool := match o with None => true | Some _ => false end.
Definition judged (l:list stmt) : bool * bool * bool := (wf (frame_ l) 1, ok (check_module (frame_ l) no_dtor 1), ok (check_inline (frame_ l) no_dtor 1)).
(** [f(v)] into a new binding or temporary [t]; the store [d.0 = _] *)
Definition fv (t:nat) : list stmt := [SDecl t xN; SCall [t] 2 [3]].
Definition st_d : stmt := SSetk (PThru 2 [0]).

(** one item, as a block: [d.0 = f(v).0;], [d.0 = { f(v); 1 };], [d.0 = if _ { f(v); 1 } else { f(v); 1 };], [d = f(v);].  Refused, as the text says *)
Example one_item : map judged [[SBlk (fv 4 ++ [st_d])]; [SBlk [SBlk (fv 4); st_d]]; [SBlk [SIf (fv 4) (fv 5); st_d]]; [SBlk (fv 4 ++ [SCopy 2 4])]] = repeat (true, false, false) 4.
Proof. vm_compute. reflexivity. Qed.
(** two items: [let t = f(v); d.0 = _;], [{ f(v); } d.0 = _;], [if _ { f(v); } else { f(v); } d.0 = _;], [let t = f(v); d = t;] *)
Example two_items : map judged [fv 4 ++ [st_d]; [SBlk (fv 4); st_d]; [SIf (fv 4) (fv 5); st_d]; fv 4 ++ [SCopy 2 4]] = repeat (true, true, true) 4.
Proof. vm_compute. reflexivity. Qed.
(** the same operations one by one, as a text of operations would have them, are the second list: [Rule] accepts them, unfolded too *)

(** in an inner block nothing changes with the text of operations: [{ f(v); d.0 = _; }], and in either branch of an [if] *)
Example inner : map judged [[SBlk (fv 4 ++ [st_d])]; [SIf (fv 4) (fv 5 ++ [st_d])]; [SIf (fv 4 ++ [st_d]) (fv 5)]] = repeat (true, false, false) 3.
Proof. vm_compute. reflexivity. Qed.

(** WHY A CONDITION ON THE LAST OPERATION ALONE IS NOT ENOUGH.  [if _ { f(v); } d.0 = _;], [v] of a type whose destructor reads by its reference: every trace
    through [f(v)] leaves [v] uninitialized, and a trace that passes it by destroys [v] at the end.  [Rule] refuses it; the run is not safe *)
Definition passed_by : list stmt := [SIf (fv 4) []; st_d].
Definition with_dtor : prog := frame_ (passed_by ++ [SIf [SRead (PThru 3 [0])] []]).
Example passed_refused : map (fun P => ok (check_module P no_dtor 1)) [frame_ passed_by; with_dtor] = [false; false]. Proof. vm_compute. reflexivity. Qed.
Definition skip : list nat := [1; 0].
Example passed_unsafe : let t := tr_of with_dtor 1 40 skip in (honest_b with_dtor 1 40 skip, S2_b t (vuses t)) = (true, false).
Proof. vm_compute. reflexivity. Qed.

(** a loop that takes [v] and is left only after that, [a: loop { f(v); break a; } d.0 = _;], and one that can be left before.  A [loop] is left by its
    exits alone: behind it stands an exit of [never_lab], where control never comes *)
Definition looped (early:list stmt) : list stmt := [SLab 20 [SLoop (early ++ fv 4 ++ [SExit 20]); SExit never_lab]; st_d].
Example loops : map (fun e => judged (looped e)) [[]; [SIf [SExit 20] []]] = [(true, true, true); (true, false, false)].
Proof. vm_compute. reflexivity. Qed.

(** a call that receives into a binding that is defined already is two operations in one statement, the invocation and the store, and is no item of a text *)
Example joined : judged [SCall [2] 2 [3]] = (true, true, true). Proof. vm_compute. reflexivity. Qed.

(** [let r: $mut T;  let mut o = ...;  r = $mut o;] and a last item that empties [r]: [r] ceases to be a holder after it, and [o] is destroyed when the
    scope ends.  The end of the scope is an item of its own, an empty block; without it the two may be at one place, where the order of the
    declarations decides ([SKill], which is no item of a text).  An invocation, [sink(r);], has a place of its own behind it *)
Definition scope_end (l:list stmt) : prog := [mkFn 1 [] None (Some []) ([SDecl 3 (TRef KX sN); SObj 5 (TSt sN); SRef 3 KX (PObj 5 [])] ++ l);
  mkFn 2 [(1, TRef KX sN)] None (Some []) []].
Example ends_scope : map (fun l => (wf (scope_end l) 1, ok (check_module (scope_end l) no_dtor 1)))
  [[SCall [] 2 [3]; SBlk []]; [SCall [] 2 [3]]; [SKill 3; SBlk []]; [SKill 3]] = [(true, true); (true, true); (true, true); (true, false)].
Proof. vm_compute. reflexivity. Qed.

(** AN OBJECT THAT HOLDS A REFERENCE: [let s = S{ .0 = $mut x }; drop(s); x = _;].  The object of [s] ceases to be a holder behind [drop(s);], the last item
    that mentions it, which every trace leaves with [s] uninitialized; there the lowering writes [SKill s].  [SKill] of an object makes no event *)
Definition held (l l':list stmt) : prog := [mkFn 1 [] None (Some []) ([SObj 1 (TSt sN); SObj 2 (TSt 10)] ++ [SBlk [SDecl 3 xN; SRef 3 KX (PObj 1 []); SStore (PObj 2 [8]) 3]] ++ l ++ [SSetk (PObj 1 [0])] ++ l')].
Definition drop2 : stmt := SBlk [SDecl 4 xN; SLoad 4 (PObj 2 [8]); SAcc AV (PObj 2 [])].
Definition judged_ (P:prog) : bool * bool * bool := (wf P 1, ok (check_module P no_dtor 1), ok (check_inline P no_dtor 1)).
Example object_ceases : map judged_ [held [drop2; SKill 2] []; held [drop2] []; held [] []] = [(true,true,true); (true,false,false); (true,false,false)].
Proof. vm_compute. reflexivity. Qed.
(** the end is refused where a later item names the object, where it is no item of the scope of the object, and where a reference to the object is still used *)
Definition look (l:list stmt) : prog := held ([SDecl 5 (TRef KX 10); SRef 5 KX (PObj 2 [])] ++ l) [SAcc AR (PThru 5 [])].
Example object_kept : map judged_ [held [drop2; SKill 2] [SAcc AR (PObj 2 [])]; held [SBlk [drop2; SKill 2]] []; look [SKill 2]] = repeat (true,false,false) 3.
Proof. vm_compute. reflexivity. Qed.
(** in a loop, a new object in each lap *)
Example object_laps : judged_ [mkFn 1 [] None (Some []) [SObj 1 (TSt sN); SLab 20 [SLoop [SObj 2 (TSt 10); SBlk [SDecl 3 xN; SRef 3 KX (PObj 1 []); SStore (PObj 2 [8]) 3];
  drop2; SKill 2; SSetk (PObj 1 [0]); SIf [SExit 20] []]; SExit never_lab]]] = (true,true,true).
Proof. vm_compute. reflexivity. Qed.
