(** Indirect.v -- calls through a subroutine pointer (or a protocol descriptor, which is a table of such pointers). *)

(* The lowering.  A call through a pointer of the type [t] is an [SCall] of a dispatcher of [t]: a subroutine with the signature and the routes of
    [t] whose body calls, by every choice, one of the subroutines that the pointer may hold, and returns what it returns.  So
    - the body that calls through the pointer is unchanged, and is judged by the signature of the pointer's type, as the rule says;
    - the subroutines that the pointer may hold are judged as they are;
    - what is added to what is judged is the dispatcher.  It contains no reference expression (the arguments are moved or copied, never decayed:
      the types are the same), so nothing in it can disturb or dangle; what its check asks is its route contract: each target makes no dependence
      that the routes of [t] do not have.  A target with fewer routes passes; one with more is refused.
    The theorems of [Statements] and [NoPercent] then speak of the lowered programme as of any other.

    Here the check of the lowered programme, dispatchers included, is a premise.  [Dispatcher.dispatcher_ok] proves that of a dispatcher whose
    targets match the type ([Dispatcher.target]), and [Dispatcher.indirect_soundness_own] asks acceptance of the programme's own bodies only.

    A subroutine without a body (declared elsewhere) is not a subroutine of the programme: a pointer to it is covered only as far as a body with its
    signature that the checker accepts is put in its place; the theorems hold for every such body.
    The targets must be subroutines of the programme: a recursive call through a pointer is a cycle through the dispatcher, and is covered.
    An empty list of targets (no run has such a pointer value) gives an empty body: it returns nothing, and a caller that reads a receiver stops. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Lower Rule Check Wf CallContract Trace TraceSem Honest Statements.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

(** a pointer type, with the subroutines that a pointer of it may hold.  The parameters are numbered 1, 2, ...; the routes speak of these numbers *)
Record ptype := mkPT { pname : nat; pargs : list ty; pret : option ty; proutes : option (list (slot*slot)); ptargets : list nat }.

(** the dispatcher's variables are numbered past the names of static cells (999 modulo 1000, [isstatn]): [pnum] is increasing and never one of
    them, so there is no bound on the number of parameters or results.  Parameter [i] (from 1) is the variable [pnum i], which is [i] below 999;
    a route of a pointer type names it so *)
Definition pnum (i:nat) : nat := i + i / 999.
Definition pparams (t:ptype) : list (nat*ty) := combine (map pnum (seq 1 (length (pargs t)))) (pargs t).
(** one target: a receiver for each reference constituent of the result, the call, the return.  The receivers come after the parameters, those of
    the [k]-th target (from 0) after those of the targets before it *)
Definition parm (t:ptype) (k h:nat) : list stmt :=
  let tys := ret_tys (pret t) in
  let rs := map pnum (seq (S (length (pargs t)) + k * length tys) (length tys)) in
  map (fun p => SDecl (fst p) (snd p)) (combine rs tys) ++ [SCall rs h (map fst (pparams t))] ++ match tys with [] => [] | _ => [SRet rs] end.
Fixpoint pchoice (t:ptype) (k:nat) (l:list nat) : list stmt :=
  match l with
  | [] => []
  | [h] => parm t k h
  | h :: r => [SIf (parm t k h) (pchoice t (S k) r)]
  end.
Definition dispatcher (t:ptype) : fn := mkFn (pname t) (pparams t) (pret t) (proutes t) (pchoice t 0 (ptargets t)).
(** the lowered programme: the subroutines as written (a call through a pointer of [t] is [SCall _ (pname t) _]) and the dispatchers.  The names of the
    pointer types are fresh: they are the names of no subroutine of [P] and differ from one another (of two subroutines of one name the first is meant) *)
Definition lower (P:prog) (D:list ptype) : prog := P ++ map dispatcher D.
End WithTable.

(* ====================== instances ====================== *)
From Staccato Require Import TableSample.
#[local] Existing Instance table0.
Definition mt := TRef KM sN.
Definition pick_type (targets:list nat) (r:option (list (slot*slot))) : ptype := mkPT 9 [mt; mt] (Some mt) r targets.
Definition first_ : fn := mkFn 2 [(1, mt); (2, mt)] (Some mt) None [SRet [1]].
Definition second_ : fn := mkFn 3 [(1, mt); (2, mt)] (Some mt) None [SRet [2]].
(** a subroutine that calls itself through the pointer *)
Definition again_ : fn := mkFn 4 [(1, mt); (2, mt)] (Some mt) None [SIf [SDecl 5 mt; SCall [5] 9 [2; 1]; SRet [5]] [SRet [1]]].
(** the caller: two objects, two references, and in a loop a call through the pointer and [body] *)
Definition caller (body:list stmt) : fn := mkFn 1 [] None (Some [])
  [SObj 1 (TSt sN); SObj 2 (TSt sN); SDecl 3 mt; SRef 3 KM (PObj 1 []); SDecl 4 mt; SRef 4 KM (PObj 2 []);
   SLoop ([SDecl 5 mt; SCall [5] 9 [3; 4]] ++ body)].
Definition P_ok : prog := [caller [SSetk (PThru 5 [0]); SRead (PThru 3 [0])]; first_; second_; again_].
Definition D_ok : list ptype := [pick_type [2; 3; 4] None].
Example ok_wf : wf (lower P_ok D_ok) 1 = true. Proof. vm_once. Qed.
Example ok_accepted : check_module (lower P_ok D_ok) no_dtor 1 = None. Proof. vm_once. Qed.
Example ok_runs : fst (run (lower P_ok D_ok) 1 40 [1; 0; 0; 0; 1; 1]) <> None. Proof. vm_compute. discriminate. Qed.
Theorem ok_safe : ~ Unsafe (lower P_ok D_ok) 1.
Proof. apply soundness; [exact ok_wf|exact ok_accepted]. Qed.
(** refused: an object of an inner block is one of the arguments, and the result of the pointer's type may be it *)
Definition P_bad : prog := [mkFn 1 [] None (Some [])
  [SObj 1 (TSt sN); SDecl 3 mt; SRef 3 KM (PObj 1 []); SDecl 5 mt; SBlk [SObj 2 (TSt sN); SDecl 4 mt; SRef 4 KM (PObj 2 []); SCall [5] 9 [3; 4]];
   SRead (PThru 5 [0])]; first_; second_; again_].
Example bad_refused : wf (lower P_bad D_ok) 1 = true /\ check_module (lower P_bad D_ok) no_dtor 1 <> None.
Proof. split; [vm_compute; reflexivity|vm_compute; discriminate]. Qed.
(** a type whose routes name the first argument only: the target that returns the second is refused, in the dispatcher *)
Definition D_narrow : list ptype := [pick_type [2; 3] (Some [(SlP 1 0, SlRet 0)])].
Example narrow_refused : check_module (lower [caller []; first_; second_] D_narrow) no_dtor 1 = Some (9, 3).
Proof. vm_compute. reflexivity. Qed.
(** no target: the dispatcher is accepted and returns nothing *)
Example none_accepted : wf (lower [caller []] [pick_type [] None]) 1 = true /\ check_module (lower [caller []] [pick_type [] None]) no_dtor 1 = None.
Proof. split; vm_compute; reflexivity. Qed.
