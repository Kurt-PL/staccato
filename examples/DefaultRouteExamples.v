(** DefaultRouteExamples.v -- what the default route refuses and what it takes to be accepted (§8.1.3, §8.1.4; [Rule.s12_routes]).  Depth is
    counted untyped, at most two behind (M.4.1.1): through a reference to a local, what is directly behind [p] can lie further behind the result.
    In [table0], code [wid KS sInt] is a struct of one field [&si4]: it stands for [struct shelf { val: &si4 }] too.  All by computation. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax Sem Lower Rule Check Wf CallContract TableSample.
Import ListNotations.
#[local] Existing Instance table0.

Definition iS := TRef KS sInt.                  (* &si4 *)
Definition box := wid KS sInt.                  (* holds a &si4 in field [ff] *)
Definition verdict (P:prog) := (wf P 1, check_module P no_dtor 1).
(** [routes(...p -> ...return)] for the parameter [p] *)
Definition wide (p:nat) : list (slot*slot) := [(SlP p 0, SlRet 0); (SlP p 0, SlRet 2)].
(** the root: [let x; let a = &x; let b = f(a); *b] *)
Definition root_ : fn := mkFn 1 [] None (Some [])
  [SObj 10 (TSt sInt); SBlk [SDecl 11 iS; SRef 11 KS (PObj 10 [])]; SBlk [SDecl 12 iS; SCall [12] 2 [11]]; SRead (PThru 12 [])].

(** [fn unwrap(p: &si4) -> &si4 { let v = &p; return *v; }]: [p] is taken by address, so it is an object *)
Definition through_v : list stmt :=
  [SObj 3 (TSt box); SBlk [SStore (PObj 3 [ff]) 2]; SDecl 4 (TRef KS box); SBlk [SRef 4 KS (PObj 3 [])];
   SDecl 5 iS; SBlk [SLoad 5 (PThru 4 [ff])]; SRet [5]].
Definition unwrap (ro:option (list (slot*slot))) (b:list stmt) : prog := [root_; mkFn 2 [(2,iS)] (Some iS) ro b].
Example unwrap_default_refused : verdict (unwrap None through_v) = (true, Some (2,3)). Proof. vm_compute. reflexivity. Qed.
Example unwrap_wide_accepted : verdict (unwrap (Some (wide 2)) through_v) = (true, None). Proof. vm_compute. reflexivity. Qed.
(** [return p;] *)
Example unwrap_direct_accepted : verdict (unwrap None [SRet [2]]) = (true, None). Proof. vm_compute. reflexivity. Qed.

(** [fn get(&self) -> &si4 routes( *self -> return) { return self.val; }] and [fn f(s: shelf) -> &si4 { return s.get(); }] *)
Definition get (ro:option (list (slot*slot))) : fn :=
  mkFn 3 [(6, TRef KS box)] (Some iS) ro [SDecl 7 iS; SBlk [SLoad 7 (PThru 6 [ff])]; SRet [7]].
Definition written : option (list (slot*slot)) := Some [(SlP 6 1, SlRet 0)].
Definition call_get : list stmt :=
  [SObj 3 (TSt box); SBlk [SStore (PObj 3 [ff]) 2]; SBlk [SDecl 4 (TRef KS box); SRef 4 KS (PObj 3 []); SDecl 5 iS; SCall [5] 3 [4]; SRet [5]]].
Definition f_get (ro g:option (list (slot*slot))) (b:list stmt) : prog := [root_; mkFn 2 [(2,iS)] (Some iS) ro b; get g].
Example get_default_refused : verdict (f_get None written call_get) = (true, Some (2,3)). Proof. vm_compute. reflexivity. Qed.
Example get_wide_accepted : verdict (f_get (Some (wide 2)) written call_get) = (true, None). Proof. vm_compute. reflexivity. Qed.
(** [return s.val;] *)
Example get_field_accepted : verdict (f_get None written [SRet [2]]) = (true, None).
Proof. vm_compute. reflexivity. Qed.
(** where [get] has no clause, its result may be [&self], a reference to the local [s] itself: refused by the signature, whatever [f] writes *)
Example get_unwritten_refused : verdict (f_get (Some (wide 2)) None call_get) = (true, Some (2,2)). Proof. vm_compute. reflexivity. Qed.
