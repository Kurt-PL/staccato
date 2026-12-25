(** StaticExamples.v -- static objects whose type holds no reference, and three sentences of specification §8.1.1.
    A reference expression whose operand names such an object, or a part of one, is written [SRef] on the name, as any other; the rule gives the
    reference nothing behind it that the operand would hold ([Rule.plain_op]).  Its locus is that of any static object.  All by computation.  In
    [table0] the static object 4 ([stn 4] = 4999) is an int, the static object 2 (2999) is the struct [sSub] of two ints, the static object 0
    (999) has the reference-bearing type [sN]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Lower Rule Check Wf CallContract Trace TraceSem Honest RuleExamples Statements NoPercent TraceTests.
Import ListNotations.
From Staccato Require Import TableSample.
#[local] Existing Instance table0.

Definition iR := TRef KR sInt. Definition iS := TRef KS sInt. Definition iM := TRef KM sInt.
(** [&COUNT] ([k] = [KS]) or [&mut COUNT] ([k] = [KM]) into the variable [v]; [s] is the referent type *)
Definition static_ref (k:kd) (s v o:nat) (p:fpath) : list stmt := [SDecl v (TRef k s); SRef v k (PObj o p)].

Definition refused (P:prog) : Prop := wf P 1 = true /\ check_module P no_dtor 1 <> None.
(** accepted, the run goes to its end and is honest *)
Definition accepted_run (P:prog) : Prop := wf P 1 = true /\ check_module P no_dtor 1 = None /\ fst (run P 1 60 []) <> None /\ honest P 1 60 [].
Ltac ref_ := split; [vm_compute; reflexivity|vm_compute; discriminate].
Ltac acc_ := split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split; [vm_compute; discriminate|apply honest_ok; vm_compute; reflexivity]]].

(** the loads (false) and the writes of data (true) of the run in objects (not in variables), each with the place that it accesses *)
Definition touched (P:prog) : list (bool*Trace.place) :=
  let tr := tr_of P 1 60 [] in
  filter (fun a => Nat.even (fst (snd a)))
    (flat_map (fun i => match nth_error tr i with
                        | Some (ERead l) => [(false, plc (st tr i) l)]
                        | Some (ETouch l) => [(true, plc (st tr i) l)]
                        | _ => [] end) (seq 0 (length tr))).
(** the object of the static object [k], in the numbering of the trace *)
Definition sobj (k:nat) : Trace.place := (oobj (2 + k), []).

(* ====================== fn get() -> &si4 { return &COUNT; } ====================== *)
Definition get_as (b:list stmt) (ro:list (slot*slot)) : fn := mkFn 2 [] (Some iS) (Some ro) b.
Definition use_get : fn := main_ [SDecl 5 iS; SCall [5] 2 []; SSetk (PObj 4999 []); SRead (PThru 5 [])].
Definition get_body := static_ref KS sInt 7 4999 [] ++ [SRet [7]].
(** no route is needed, and the load through the result reads the object that the store by the name wrote *)
Theorem get_accepted : accepted_run [use_get; get_as get_body []]. Proof. acc_. Qed.
Example get_touched : touched [use_get; get_as get_body []] = [(true, sobj 4); (false, sobj 4)]. Proof. vm_compute. reflexivity. Qed.
(** the programme makes nothing from [%]: it is safe on every run, with no condition of honesty *)
Theorem get_safe : forall fuel chs,
  S2 (tr_of [use_get; get_as get_body []] 1 fuel chs) (xs_of [use_get; get_as get_body []] 1 fuel chs) /\ ~ Dangling [use_get; get_as get_body []] 1 fuel chs.
Proof. apply no_percent_soundness; vm_compute; reflexivity. Qed.

(** a route can put nothing into a static object of this kind.  [rec(m: &mut si4, y: &N) routes(y -> *m)] is recursive and is given [&mut COUNT]
    and a local; [get()] then returns [&COUNT], which is read after the local has ended.  Accepted by subroutine and unfolded, where the recursive
    call is judged by its route *)
Definition rec_ : fn := mkFn 3 [(5, TRef KM sInt); (6, TRef KS sN)] None (Some [(SlP 6 0, SlP 5 1)]) [SIf [SCall [] 3 [5;6]] []].
Definition p_route : prog := [main_ [SDecl 9 iS;
  SBlk [SObj 1 (TSt sN); SDecl 2 sNr; SRef 2 KS (PObj 1 []); SDecl 8 iM; SRef 8 KM (PObj 4999 []); SCall [] 3 [8;2]];
  SCall [9] 2 []; SRead (PThru 9 [])]; get_as get_body []; rec_].
Theorem route_accepted : wf p_route 1 = true /\ check_module p_route no_dtor 1 = None /\ check_inline p_route no_dtor 1 = None.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ====================== static mut: stores, &mut COUNT, a load after a store by another subroutine ====================== *)
(** [let m = &mut COUNT; *m = 2; COUNT = 3; *m; set(); *m], where [set] is [{ COUNT = 4; }] *)
Definition set_count : fn := mkFn 2 [] None (Some []) [SSetk (PObj 4999 [])].
Definition p_mut : prog := [main_ (static_ref KM sInt 7 4999 [] ++
  [SSetk (PThru 7 []); SSetk (PObj 4999 []); SRead (PThru 7 []); SCall [] 2 []; SRead (PThru 7 [])]); set_count].
Theorem mut_accepted : accepted_run p_mut. Proof. acc_. Qed.
Example mut_touched : touched p_mut = [(true, sobj 4); (true, sobj 4); (false, sobj 4); (true, sobj 4); (false, sobj 4)].
Proof. vm_compute. reflexivity. Qed.
(** a static object used in two subroutines: one stores through [&mut COUNT], the other returns [&COUNT] *)
Definition put_count : fn := mkFn 3 [] None (Some []) (static_ref KM sInt 7 4999 [] ++ [SSetk (PThru 7 [])]).
Definition p_two : prog := [main_ [SDecl 5 iS; SCall [5] 2 []; SCall [] 3 []; SRead (PThru 5 [])]; get_as get_body []; put_count].
Theorem two_accepted : accepted_run p_two. Proof. acc_. Qed.
Example two_touched : touched p_two = [(true, sobj 4); (false, sobj 4)]. Proof. vm_compute. reflexivity. Qed.

(* ====================== $COUNT, $mut COUNT, $*(&mut COUNT) ====================== *)
(** an exclusive reference expression on the name is written [SRef] on the name, for every static object *)
Theorem dollar_refused : refused [main_ [SDecl 2 (TRef KN sInt); SRef 2 KN (PObj 4999 [])]]. Proof. ref_. Qed.
Theorem dollar_mut_refused : refused [main_ [SDecl 2 (TRef KX sInt); SRef 2 KX (PObj 4999 [])]]. Proof. ref_. Qed.
Example dollar_through_ill : wf [main_ (static_ref KM sInt 7 4999 [] ++ [SDecl 8 (TRef KN sInt); SRef 8 KN (PThru 7 [])])] 1 = false.
Proof. vm_compute. reflexivity. Qed.

(* ====================== a struct static without references, and its fields ====================== *)
(** [let s = &S; let f = &mut S.x; *f = 1; S = ..; use s; use f] *)
Definition p_struct : prog := [main_ (static_ref KS sSub 7 2999 [] ++ static_ref KM sInt 9 2999 [1] ++
  [SSetk (PThru 9 []); SSetk (PObj 2999 []); SRead (PThru 7 [1]); SRead (PThru 9 [])])].
Theorem struct_accepted : accepted_run p_struct. Proof. acc_. Qed.
Example struct_touched : touched p_struct =
  [(true, (oobj 4, [1])); (true, sobj 2); (false, (oobj 4, [1])); (false, (oobj 4, [1]))]. Proof. vm_compute. reflexivity. Qed.

(* ====================== a literal of a type that holds no reference ====================== *)
(** [SLit] yields a [&] to struct 0 alone: it is no [&si4] *)
Example lit_not_int : wf [main_ [SDecl 2 iS; SLit 2]] 1 = false. Proof. vm_compute. reflexivity. Qed.
(** and it designates the object of the literals, not a static object: a store by the name and a load through it access different objects *)
Example lit_elsewhere : touched [main_ [SDecl 2 sNr; SLit 2; SSetk (PObj 999 [0]); SRead (PThru 2 [0])]]
  = [(true, (oobj 2, [0])); (false, (oobj 3, [0]))]. Proof. vm_compute. reflexivity. Qed.

(* ====================== §8.1.1: what is reached directly through [%] ====================== *)
(** [struct { x: $mut N, s: &N }] is struct 5.  [fn g(p: %S) -> $S { return $*p; }] needs no route: the reference holds nothing behind.
    [fn h(q: $S) -> $S { return $*q; }], through a managed reference, needs one.  [check_module] judges what the root reaches: each is called *)
Definition g_pct (ro:option (list (slot*slot))) : fn := mkFn 2 [(5, TRef KR 5)] (Some (TRef KN 5)) ro [SDecl 6 (TRef KN 5); SMng 6 KN 5; SRet [6]].
Definition g_mng (ro:option (list (slot*slot))) : fn := mkFn 2 [(5, TRef KN 5)] (Some (TRef KN 5)) ro
  [SDecl 6 (TRef KN 5); SRef 6 KN (PThru 5 []); SRet [6]].
Definition call_pct (g:fn) : prog := [main_ [SObj 10 (TSt 5); SDecl 1 (TRef KR 5); SRef 1 KR (PObj 10 []); SDecl 2 (TRef KN 5); SCall [2] 2 [1]]; g].
Definition call_mng (g:fn) : prog := [main_ [SObj 10 (TSt 5); SDecl 1 (TRef KN 5); SRef 1 KN (PObj 10 []); SDecl 2 (TRef KN 5); SCall [2] 2 [1]]; g].
Example pct_holds_none : wf (call_pct (g_pct (Some []))) 1 = true /\ check_module (call_pct (g_pct (Some []))) no_dtor 1 = None.
Proof. split; vm_compute; reflexivity. Qed.
(** clause 3 of the checker, in subroutine 2: the routes *)
Example mng_holds : wf (call_mng (g_mng (Some []))) 1 = true /\ check_module (call_mng (g_mng (Some []))) no_dtor 1 = Some (2,3)
  /\ check_module (call_mng (g_mng None)) no_dtor 1 = None.
Proof. repeat split; vm_compute; reflexivity. Qed.
(** §8.1.4, M.4.4.1: a signature without a [routes] clause routes from every fixed parameter, one without a managed reference included.
    [fn g(p: %S) -> &N { let r = $*p; return &*r.x; }] is accepted as written: what is behind the result and what is further behind are both
    behind what [r.x] designates, and the default route says as much of the result.  With [routes()] written it is refused *)
Definition g_fld (ro:option (list (slot*slot))) : fn := mkFn 2 [(5, TRef KR 5)] (Some sNr) ro
  [SDecl 6 (TRef KN 5); SMng 6 KN 5; SDecl 7 sNr; SRef 7 KS (PCell (PThru 6 [3]) []); SRet [7]].
Definition call_fld (g:fn) : prog := [main_ [SObj 10 (TSt 5); SDecl 1 (TRef KR 5); SRef 1 KR (PObj 10 []); SDecl 2 sNr; SCall [2] 2 [1]]; g].
Example fld_default_route : wf (call_fld (g_fld None)) 1 = true /\ check_module (call_fld (g_fld None)) no_dtor 1 = None
  /\ check_module (call_fld (g_fld (Some []))) no_dtor 1 = Some (2,3).
Proof. repeat split; vm_compute; reflexivity. Qed.

(** [{ let mut a; let x = $mut a; *(%mut s) = x; }] with [s] outside the block: [s] receives nothing.  Written [s.x = x] it is refused *)
Definition put_pct : prog := [main_ [SObj 10 (TSt 5); SBlk [SObj 1 N; SDecl 2 xN; SRef 2 KX (PObj 1 []); SDecl 3 (TRef KR 5); SRef 3 KR (PObj 10 []);
  SRPut 3 [3] 2]]].
Definition put_mng : prog := [main_ [SObj 10 (TSt 5); SBlk [SObj 1 N; SDecl 2 xN; SRef 2 KX (PObj 1 []); SStore (PObj 10 [3]) 2]]].
Theorem pct_receives_none : accepted_run put_pct. Proof. acc_. Qed.
Theorem mng_receives : refused put_mng. Proof. ref_. Qed.

(* ====================== §8.1.1: an object and its constituent objects hold the same references ====================== *)
(** [{ let s = P.{ .x = $mut a, .s = &b }; r = s.s; } a = 1; use r] is refused; without the struct it is accepted *)
Definition p_same : prog := [main_ [SObj 1 N; SObj 2 N; SDecl 3 sNr;
  SBlk [SDecl 4 xN; SRef 4 KX (PObj 1 []); SDecl 5 sNr; SRef 5 KS (PObj 2 []); SObj 6 (TSt 5); SStore (PObj 6 [3]) 4; SStore (PObj 6 [4]) 5; SLoad 3 (PObj 6 [4])];
  SSetk (PObj 1 [0]); SRead (PThru 3 [0])]].
Definition p_apart : prog := [main_ [SObj 1 N; SObj 2 N; SDecl 3 sNr;
  SBlk [SDecl 4 xN; SRef 4 KX (PObj 1 []); SDecl 5 sNr; SRef 5 KS (PObj 2 []); SCopy 3 5];
  SSetk (PObj 1 [0]); SRead (PThru 3 [0])]].
Theorem same_refused : refused p_same. Proof. ref_. Qed.
Theorem apart_accepted : accepted_run p_apart. Proof. acc_. Qed.
