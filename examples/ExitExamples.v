(** ExitExamples.v -- [break], [continue] and [express] ([SLab], [SExit]): programmes accepted, refused and not vouched for, and their runs.
    [break] is an exit of a label round the loop, [continue] of a label round its body, [express] of the label of its block, behind the store of the
    value.  A [loop] is left by its exits alone, and [SLoop] at the head of any lap; so what follows a loop stands behind an exit of
    the label [never_lab] ([loop_]), which says that control never comes there. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace TraceSem Honest TraceTests Prefix TableSample Statements.
Import ListNotations.
#[local] Existing Instance table0.
Definition tN := TSt sN. Definition mN := TRef KM sN. Definition sNt := TRef KS sN. Definition xN := TRef KX sN.
Definition rI := TRef KR sInt. Definition nI := TRef KN sInt.
Definition loop_ (b:list stmt) : list stmt := [SLoop b; SExit never_lab].
Definition when (b:list stmt) : stmt := SIf b [].
Definition root (b:list stmt) : prog := [mkFn 1 [] None (Some []) b].
Definition ok (o:option (nat*nat)) : bool := match o with None => true | Some _ => false end.
(** well formed; accepted by subroutine; accepted unfolded *)
Definition judged (P:prog) : bool * bool * bool := (wf P 1, ok (check_module P no_dtor 1), ok (check_inline P no_dtor 1)).
(** the run comes to an end; it is vouched for *)
Definition done (P:prog) (c:list nat) : bool * bool := (match fst (run P 1 60 c) with Some _ => true | None => false end, honest_b P 1 60 c).

(** [a: { loop { b: { if _ { continue; } if _ { break.a; } loop { if _ { break.a; } } read; } } } write;] *)
Definition many : prog := root [SObj 1 tN;
  SLab 10 (loop_ [SLab 11 ([when [SExit 11]; when [SExit 10]] ++ loop_ [when [SExit 10]] ++ [SRead (PObj 1 [0])])]); SSetk (PObj 1 [0])].
(** a run that takes the [continue], and one that leaves two loops at once from the inner one *)
Example many_runs : done many [1;0;1;1;0] = (true, true) /\ done many [1;1;1;1;1;1;0] = (true, true).
Proof. split; vm_compute; reflexivity. Qed.

(** [a: loop { let e = $mut x; if _ { break.a; } consume(e); x.0 = _; }]: [e] ceases to be a holder after [consume(e)], exit or no exit *)
Definition consume : fn := mkFn 2 [(9, xN)] None (Some []) [].
Definition cease : prog := root [SObj 1 tN; SLab 10 (loop_ [SDecl 2 xN; SRef 2 KX (PObj 1 []);
  when [SExit 10]; SCall [] 2 [2]; SSetk (PObj 1 [0])])] ++ [consume].
(** a lap that leaves by [break] at once, and one that goes on *)
Example cease_runs : done cease [1;0] = (true, true) /\ done cease [1;1;1;0] = (true, true).
Proof. split; vm_compute; reflexivity. Qed.
(** an item that is itself compound transfers too: the block after the exit empties [e] *)
Definition cease_blk : prog := root [SObj 1 tN; SDecl 2 xN; SRef 2 KX (PObj 1 []); SLab 10 [SExit 10; SBlk [SCall [] 2 [2]];
  SRead (PObj 1 [0])]] ++ [consume].
(** [a: loop { let e = $mut x; if _ { consume(e); } else { break.a; } x.0 = _; }]: accepted whether or not the exit says that [e] ends on its path *)
Definition both (ks:list nat) : prog := root [SObj 1 tN; SLab 10 (loop_ [SDecl 2 xN; SRef 2 KX (PObj 1 []);
  SIf [SCall [] 2 [2]] (map SKill ks ++ [SExit 10]); SSetk (PObj 1 [0])])] ++ [consume].

(** refused: [let e = $mut x.0; loop { if _ { break; } x.0 = _; } *e = _;] *)
Definition brk_bad : prog := root [SObj 1 tN; SDecl 2 (TRef KX sInt); SRef 2 KX (PObj 1 [0]);
  SLab 10 (loop_ [when [SExit 10]; SSetk (PObj 1 [0])]); SSetk (PThru 2 [])].
(** refused: [let w = a: { let t = _; express.a &t; };] *)
Definition ex_bad : prog := root [SDecl 2 sNt; SLab 10 [SObj 4 tN; SDecl 3 sNt; SRef 3 KS (PObj 4 []); SCopy 2 3; SExit 10]; SRead (PThru 2 [0])].

(** a callee that leaves a loop by [break] and by [return]: accepted by subroutine and unfolded *)
Definition calls (b:list stmt) : prog := root [SObj 1 tN; SDecl 2 mN; SRef 2 KM (PObj 1 []); SDecl 3 mN; SCall [3] 2 [2]; SRead (PThru 3 [0])] ++
  [mkFn 2 [(9, mN)] (Some mN) None b].
Definition c_ok : list stmt := [SLab 10 (loop_ [when [SRet [9]]; SExit 10]); SRet [9]].
Definition c_bad : list stmt := [SObj 5 tN; SDecl 6 mN; SLab 10 (loop_ [SRef 6 KM (PObj 5 []); SExit 10]); SRet [6]].
(** [a: { break.a; x.0 = _; } x.1 = _;] *)
Definition dead : prog := root [SObj 1 tN; SLab 10 [SExit 10; SSetk (PObj 1 [0])]; SSetk (PObj 1 [1])].

Example accepted : map judged [many; cease; cease_blk; both []; both [2]; calls c_ok; dead] = repeat (true, true, true) 7.
Proof. vm_compute. reflexivity. Qed.
Example refused : map judged [brk_bad; ex_bad; calls c_bad] = repeat (true, false, false) 3.
Proof. vm_compute. reflexivity. Qed.
Theorem c_ok_inline : check_inline (calls c_ok) no_dtor 1 = None /\ contract_all_b (calls c_ok) no_dtor 1 = true.
Proof. split; [apply module_below_inline|apply call_contract]; vm_compute; reflexivity. Qed.
Theorem many_safe : forall fuel chs n, honest_tr (firstn n (tr_of many 1 fuel chs)) -> safe_tr (firstn n (tr_of many 1 fuel chs)).
Proof. intros. apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|assumption]. Qed.

(** not vouched for: an unchecked [$] to [x.0], and behind a loop left by [break] a store into [x.0] by name, then a use of the [$] *)
Definition brk_unv : prog := root [SObj 1 tN; SDecl 8 sNt; SRef 8 KS (PObj 1 []); SDecl 4 rI; SUnm 4 8;
  SDecl 3 nI; SMng 3 KN 4; SLab 10 (loop_ [when [SExit 10]]); SSetk (PObj 1 [0]); SRead (PThru 3 [])].
Example brk_unv_ran : (judged brk_unv, done brk_unv [4;1;0;1;0]) = ((true, true, true), (true, false)). Proof. vm_compute. reflexivity. Qed.

(** [{ x.0 = _; e = $mut x.0; if _ { express; } } read *e;], and the same written one block for each path: both are accepted, since the two blocks are the
    branches of one conditional and no run goes through both *)
Definition pre : list stmt := [SSetk (PObj 1 [0]); SRef 2 KX (PObj 1 [0])].
Definition split_paths : prog := root [SObj 1 tN; SDecl 2 (TRef KX sInt); SIf [SBlk pre] [SBlk pre]; SRead (PThru 2 [])].
Definition kept_once : prog := root [SObj 1 tN; SDecl 2 (TRef KX sInt); SLab 10 (pre ++ [when [SExit 10]]); SRead (PThru 2 [])].
Example no_copies : map judged [kept_once; split_paths] = repeat (true, true, true) 2.
Proof. vm_compute. reflexivity. Qed.

(** two blocks declare one name: each declaration is given a name of its own by the resolution, which the check begins with *)
Example renamed_first : judged (root [SBlk [SObj 1 tN]; SBlk [SObj 1 tN]]) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.

(* ====================== runs that do not come to an end ====================== *)
(** [x = _; loop { a: { x.0 = _; if _ { continue; } read x.0; } }], run with more laps than there are steps *)
Definition forever : prog := root ([SObj 1 tN] ++ loop_ [SLab 11 [SSetk (PObj 1 [0]); when [SExit 11]; SRead (PObj 1 [0])]]).
Definition laps : list nat := [1;0; 1;0; 1;0; 1;0; 1;0; 1;0].
(** the run has not ended: there is no result, and there is a trace.  A theorem on ended runs says nothing of it; [prefix_soundness] does *)
Example forever_runs : (match fst (run forever 1 9 laps) with None => true | Some _ => false end,
   Nat.ltb 3 (length (tr_of forever 1 9 laps)), honest_b forever 1 9 laps) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.
Theorem forever_safe : forall fuel chs n, honest_tr (firstn n (tr_of forever 1 fuel chs)) -> safe_tr (firstn n (tr_of forever 1 fuel chs)).
Proof. intros. apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|assumption]. Qed.

(** a run that stops inside a labelled block, at a binding that holds nothing *)
Definition stops : prog := root [SObj 1 tN; SSetk (PObj 1 [0]); SLab 10 [SDecl 3 sNt; when [SExit 10]; SRead (PThru 3 [0])]].
Example stops_runs : judged stops = (true, true, true) /\ fst (run stops 1 9 [1]) = None /\ tr_of stops 1 9 [1] <> [].
Proof. split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|vm_compute; discriminate]]. Qed.
Theorem stops_safe : forall fuel chs n, honest_tr (firstn n (tr_of stops 1 fuel chs)) -> safe_tr (firstn n (tr_of stops 1 fuel chs)).
Proof. intros. apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|assumption]. Qed.

(* ====================== an item of several operations ====================== *)
(** [let mut d = $mut x; let v = $mut *d; d = f(v);] for an [f] whose routes are empty.  The store into [d] is a part of the item that mentions [v]
    last, and [v] ceases to be a holder after that item: the store disturbs [v].  Written as one [SCall] into [d] it is two operations in one statement,
    which [Rule] accepts ([CeaseExamples.joined]).  The second programme receives into another binding *)
Definition receives (dst:nat) : prog := [
  mkFn 1 [] None (Some []) [SObj 1 tN; SObj 7 tN; SDecl 2 xN; SRef 2 KX (PObj 1 []); SDecl 5 xN; SRef 5 KX (PObj 7 []);
     SDecl 3 xN; SRef 3 KX (PThru 2 []); SBlk [SDecl 4 xN; SCall [4] 2 [3]; SCopy dst 4]];
  mkFn 2 [(10, xN)] (Some xN) (Some []) [SDecl 11 (TRef KR sN); SRaw 11 sN; SDecl 12 xN; SMng 12 KX 11; SRet [12]]].
Example receiver : map (fun d => judged (receives d)) [2; 5] = [(true, false, false); (true, true, true)].
Proof. vm_compute. reflexivity. Qed.

(** scopes with destructors.  [G = { $mut int }] has one.  Where a way out leaves its scope, the rest of the scope behind the declaration of [g] is a
    block in a label of its own, which the way out leaves, and the destructor stands behind that label: once for the end of the scope, once for each
    way out; the way out then goes on *)
Definition tG := TSt (wid KX sN).
Definition g_of (g x:nat) : list stmt := [SObj g tG; SBlk [SDecl 50 xN; SRef 50 KX (PObj x []); SStore (PObj g [ff]) 50]].
Definition end_ (g:nat) : stmt := SBlk [SDecl 51 (TRef KX (wid KX sN)); SRef 51 KX (PObj g []); SCall [] 9 [51]].
Definition dtorG : fn := mkFn 9 [(60, TRef KX (wid KX sN))] None (Some []) [SSetk (PCell (PThru 60 [ff]) [0])].
(** [rest] in the scope of [g]: its end goes on behind, the exit [out] goes on as [on] *)
Definition region (g fin out:nat) (rest on:list stmt) : stmt := SLab fin ([SLab out [SBlk rest; end_ g; SExit fin]; end_ g] ++ on).
Definition k_of (g:nat) : list stmt := [SDecl 7 xN; SRef 7 KX (PCell (PObj g [ff]) [])].
(** [{ let g = G{ .0 = $mut x }; let k: $mut int = $mut *g.0; if c { return; } }] *)
Definition left_by_return : prog := [mkFn 1 [] None (Some [])
  [SObj 1 tN; SBlk (g_of 2 1 ++ [region 2 20 21 (k_of 2 ++ [when [SExit 21]]) [SRet []]])]; dtorG].
(** the same with the invocation copied flat before the [return]: the item that empties [k] on the way out leaves it filled on the other way, so [k]
    is a holder still when the destructor takes [g], and the rule refuses it *)
Definition left_flat : prog := [mkFn 1 [] None (Some [])
  [SObj 1 tN; SBlk (g_of 2 1 ++ k_of 2 ++ [when [SKill 7; end_ 2; SRet []]; SKill 7; end_ 2])]; dtorG].
(** a [return] of a value through two such scopes: the value is kept outside them, and each exit goes on to the next one outward.
    [fn f(p: &int) -> &int { let x; let y; let g = G{ .0 = $mut x }; let h = G{ .0 = $mut y }; let k = $mut *h.0; if c { return p; } *k = _; return p; }] *)
Definition two_scopes (v:list stmt) : prog := [
  mkFn 1 [] None (Some []) [SObj 1 tN; SDecl 3 sNt; SRef 3 KS (PObj 1 []); SDecl 4 sNt; SCall [4] 2 [3]; SRead (PThru 4 [0])];
  mkFn 2 [(30, sNt)] (Some sNt) None ([SDecl 31 sNt; SCopy 31 30; SDecl 32 sNt; SObj 11 tN; SObj 12 tN] ++ g_of 13 11 ++
    [SLab 41 [SBlk (g_of 14 12 ++ [SLab 43 [SBlk (k_of 14 ++ [when (v ++ [SExit 43]); SSetk (PThru 7 [0])] ++ v ++ [SExit 43])]; end_ 14; SExit 41])];
     end_ 13; SRet [32]]); dtorG].
Example scopes_left : map judged [left_by_return; two_scopes [SCopy 32 31]; left_flat; two_scopes [SRef 32 KS (PObj 12 [])]] =
  [(true, true, true); (true, true, true); (true, false, false); (true, false, false)].
Proof. vm_compute. reflexivity. Qed.
Theorem left_by_return_safe : forall fuel chs n, honest_tr (firstn n (tr_of left_by_return 1 fuel chs)) -> safe_tr (firstn n (tr_of left_by_return 1 fuel chs)).
Proof. intros. apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|assumption]. Qed.
Theorem two_scopes_safe : forall fuel chs n, honest_tr (firstn n (tr_of (two_scopes [SCopy 32 31]) 1 fuel chs)) -> safe_tr (firstn n (tr_of (two_scopes [SCopy 32 31]) 1 fuel chs)).
Proof. intros. apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|assumption]. Qed.

(** the reading of MAP.md, "Scopes with destructors": the items of the scope stand in the innermost list, and there are declared the variables that cease to
    be holders after one of them.  [{ let v; let q; q = $mut v; let g = G{ .0 = $mut x }; drop(q); return; }] *)
Definition g_item (g x:nat) : stmt := SBlk [SDecl 50 xN; SRef 50 KX (PObj x []); SStore (PObj g [ff]) 50].
Definition drop_var (q:nat) : stmt := SBlk [SDecl 6 xN; SCopy 6 q].
Definition dropped : prog := [mkFn 1 [] None (Some [])
  [SObj 1 tN; SBlk [SObj 3 tN; SObj 2 tG; region 2 20 21 [SDecl 5 xN; SRef 5 KX (PObj 3 []); g_item 2 1; drop_var 5; SExit 21] [SRet []]]]; dtorG].
(** [{ let g = G{ .0 = $mut x }; let q = $mut *g.0; if _ { return; } drop(q); }]: here the text has [q] a holder still where the [return] leaves, and refuses
    the programme; the model accepts it *)
Definition dropped_late : prog := [mkFn 1 [] None (Some [])
  [SObj 1 tN; SBlk [SObj 2 tG; region 2 20 21 [SDecl 5 xN; g_item 2 1; SRef 5 KX (PCell (PObj 2 [ff]) []); when [SExit 21]; drop_var 5] [SRet []]]]; dtorG].
Example scopes_dropped : map judged [dropped; dropped_late] = [(true, true, true); (true, true, true)].
Proof. vm_compute. reflexivity. Qed.
Theorem dropped_safe : forall fuel chs n, honest_tr (firstn n (tr_of dropped 1 fuel chs)) -> safe_tr (firstn n (tr_of dropped 1 fuel chs)).
Proof. intros. apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|assumption]. Qed.

(* ====================== an object with a destructor that is transferred whole ====================== *)
(** MAP.md, "Scopes with destructors": the receiver has the destructor from there on.  [drop_ g]: [drop(g);], the subroutine [drop] with its parameter in an
    object of its own; [move_ g h]: [let h = g;].  [x0]: [x.0 = _;] *)
Definition dropG : fn := mkFn 10 [(61, xN)] None (Some []) [SObj 62 tG; SBlk [SStore (PObj 62 [ff]) 61]; end_ 62].
Definition drop_ (g:nat) : stmt := SBlk [SDecl 52 xN; SLoad 52 (PObj g [ff]); SAcc AV (PObj g []); SCall [] 10 [52]].
Definition move_ (g h:nat) : stmt := SBlk [SDecl 53 xN; SLoad 53 (PObj g [ff]); SAcc AV (PObj g []); SStore (PObj h [ff]) 53].
Definition x0 : stmt := SSetk (PObj 1 [0]).
Definition guarded (l:list stmt) : prog := [mkFn 1 [] None (Some []) (SObj 1 tN :: l); dtorG; dropG].
(** [let g = G{ .0 = $mut x }; drop(g); x.0 = _;]: no trace leaves [g] with a value, so no destructor is invoked at its end, and it ends behind [drop(g);] *)
Definition guard_dropped : prog := guarded [SObj 2 tG; g_item 2 1; drop_ 2; SKill 2; x0].
(** [{ let g = G{ .0 = $mut x }; let h = g; l }]: [h] is destroyed at the end, by the destructor *)
Definition guard_moved (l:list stmt) : prog := guarded [SBlk [SObj 3 tG; SBlk ([SObj 2 tG; g_item 2 1; move_ 2 3; SKill 2] ++ l); end_ 3]; x0].
(** [{ let g = G{ .0 = $mut x }; if _ { drop(g); } l }]: some trace leaves [g] with a value and some does not: the invocation stands under a choice, and [g] is a
    holder to the end of the scope *)
Definition guard_branch (l:list stmt) : prog := guarded [SBlk [SObj 2 tG; SBlk ([g_item 2 1; when [drop_ 2]] ++ l); when [end_ 2]]; x0].
(** [{ let g = G{ .0 = $mut x }; if _ { return; } early drop(g); if _ { return; } late }]: the scope once for each statement that leaves it, up to that
    statement, and once for its end *)
Definition guard_returns (early late:list stmt) : prog := guarded [
  SIf [SObj 2 tG; SLab 20 [SLab 21 [SBlk [g_item 2 1; when [SExit 21]; SExit never_lab]; SExit 20]; end_ 2; SRet []]]
 [SIf ([SObj 2 tG; g_item 2 1; when [SExit never_lab]] ++ early ++ [drop_ 2; SKill 2; when [SRet []]; SExit never_lab])
      ([SObj 2 tG; g_item 2 1; when [SExit never_lab]] ++ early ++ [drop_ 2; SKill 2; when [SExit never_lab]] ++ late)]; x0].
Example guards_accepted : map judged [guard_dropped; guard_moved []; guard_branch []; guard_returns [] [x0]] = repeat (true, true, true) 4.
Proof. vm_compute. reflexivity. Qed.
Example guards_refused : map judged [guarded [SBlk [SObj 2 tG; SBlk [g_item 2 1; x0]; end_ 2]]; guard_moved [x0]; guard_branch [x0]; guard_returns [x0] []] = repeat (true, false, false) 4.
Proof. vm_compute. reflexivity. Qed.
(** the runs: [g] dropped, [g] moved, the branch taken and not, the first [return], the second, and the end *)
Example guards_run : done guard_dropped [] = (true, true) /\ done (guard_moved []) [] = (true, true) /\
  map (fun c => done (guard_branch []) c) [[0;1]; [1;0]] = repeat (true, true) 2 /\
  map (fun c => done (guard_returns [] [x0]) c) [[0;0]; [1;0;1;0]; [1;1;1;1]] = repeat (true, true) 3.
Proof. vm_compute. repeat split; reflexivity. Qed.
Theorem guard_returns_safe : forall fuel chs n, honest_tr (firstn n (tr_of (guard_returns [] [x0]) 1 fuel chs)) -> safe_tr (firstn n (tr_of (guard_returns [] [x0]) 1 fuel chs)).
Proof. intros. apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|assumption]. Qed.
