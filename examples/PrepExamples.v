(** PrepExamples.v -- [Prep.prep]: a reference let go at the very end of a block, and accesses that are never reached (accepted without it too).  [x] = object 9. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract TableSample Prep.
Import ListNotations.
#[local] Existing Instance table0.
Definition N := TSt sN. Definition xN := TRef KX sN.
Definition ok (o:option (nat*nat)) : bool := match o with None => true | Some _ => false end.
Definition on (P:prog) : bool * bool * bool := (wf P 1, ok (check_module P no_dtor 1), ok (check_inline P no_dtor 1)).
Definition text (b:list stmt) := on [mkFn 1 [] None (Some []) b].
Definition prepared (b:list stmt) := on (prep [mkFn 1 [] None (Some []) b]).
Definition x9 := PObj 9 [0]. Definition wr := SSetk x9.
Definition o_ := [SObj 9 N; SDecl 3 xN; SRef 3 KX (PObj 9 [])].
(** A: [a = $mut y; drop(a)] as the last thing of a block *)
Definition a_ (drop:stmt) := [SObj 1 N; SDecl 2 xN; SRef 2 KX (PObj 1 []); SObj 9 N; SRef 2 KX (PObj 9 []); drop].
Definition dropb := SBlk [SDecl 4 xN; SCopy 4 2].
Example end_text : map text [a_ dropb; [SBlk (a_ dropb)]] = [(true,false,false); (true,false,false)].
Proof. vm_compute. reflexivity. Qed.
Example end_prepared : map prepared [a_ dropb; [SBlk (a_ dropb)]] = [(true,true,true); (true,true,true)].
Proof. vm_compute. reflexivity. Qed.
(** C: the last item that mentions [a] also defines it: [{ a = $mut y; drop(a) }], [y] ending before [a].  [a] = variable 2, [y] = object 9;
    [eat] takes its argument by transfer *)
Definition eat := mkFn 5 [(10, xN)] None (Some []) [].
Definition callee_text (b:list stmt) := on [mkFn 1 [] None (Some []) b; eat].
Definition callee_prepared (b:list stmt) := on (prep [mkFn 1 [] None (Some []) b; eat]).
Definition c_ (inner:list stmt) := [SObj 1 N; SDecl 2 xN; SRef 2 KX (PObj 1 []); SObj 9 N; SBlk inner].
Definition mk9 := SRef 2 KX (PObj 9 []).
Definition drop_ (t:nat) := SBlk [SDecl t xN; SCopy t 2].
Definition c_forms : list (list stmt) := [
  c_ [mk9; drop_ 4];                                        (* a straight line *)
  c_ [SBlk [mk9; SBlk [drop_ 4]]];                          (* nested blocks *)
  c_ [mk9; SIf [drop_ 4] [drop_ 6]];                        (* both branches of an [if] *)
  c_ [mk9; SIf [drop_ 4] [SIf [drop_ 6] [drop_ 7]]];        (* a match lowered to [if]s *)
  c_ [SIf [mk9; drop_ 4] [mk9; drop_ 6]];
  c_ [mk9; SCall [] 5 [2]];                                 (* a call that takes [a] by transfer *)
  c_ [mk9; SKill 2] ].
Example c_text : map callee_text c_forms = repeat (true,false,false) 7.
Proof. vm_compute. reflexivity. Qed.
Example c_prepared : map callee_prepared c_forms = repeat (true,true,true) 7.
Proof. vm_compute. reflexivity. Qed.
(** where some way through the item leaves [a] holding, it stays a holder *)
Definition c_bad : list (list stmt) := [ c_ [mk9; SIf [drop_ 4] []]; c_ [mk9; SIf [] [drop_ 4]]; c_ [mk9; drop_ 4; mk9] ].
Example c_bad_refused : map callee_prepared c_bad = repeat (true,false,false) 3.
Proof. vm_compute. reflexivity. Qed.
(** ... through labelled blocks and loops ([lp l b]: [loop { b }] whose [break] is [SExit l]) *)
Definition lp (l:nat) (b:list stmt) := SLab l [SLoop b; SExit never_lab].
Definition d_forms : list (list stmt) := [
  c_ [SLab 5 [mk9; drop_ 4; SExit 5]];                                            (* 'E: { ...; express 'E } *)
  c_ [lp 6 [mk9; drop_ 4; SExit 6]];                                              (* loop { ...; break } *)
  c_ [SLab 5 [mk9; SIf [drop_ 4; SExit 5] [drop_ 6; SExit 5]]];                   (* a match in a labelled block *)
  c_ [lp 6 [mk9; SIf [drop_ 4; SExit 6] [drop_ 6; SExit 6]]];
  c_ [lp 6 [lp 7 [mk9; drop_ 4; SExit 7]; SExit 6]];
  c_ [drop_ 4; SIf [mk9; drop_ 6] []] ].                                          (* uninitialized already on the other way *)
Example d_text : map callee_text d_forms = repeat (true,false,false) 6.
Proof. vm_compute. reflexivity. Qed.
Example d_prepared : map callee_prepared d_forms = repeat (true,true,true) 6.
Proof. vm_compute. reflexivity. Qed.
Definition d_bad : list (list stmt) := [
  c_ [lp 6 [mk9; SIf [SExit 6] []; drop_ 4]];                                     (* one break before the transfer *)
  c_ [lp 6 [SIf [] [SExit 6]; SBlk [mk9; drop_ 4]]];                              (* while c { ... }: [a] held before *)
  c_ [SLab 5 [mk9; SIf [drop_ 4; SExit 5] [SExit 5]]] ].
Example d_bad_refused : map callee_prepared d_bad = repeat (true,false,false) 3.
Proof. vm_compute. reflexivity. Qed.
(** refused, as by the text: [a] is mentioned again, so it is a holder until after its last mention, and the second making disturbs the first
    reference.  In a line: [a = $mut y; drop(a); a = $mut y; *a = ..]; in a loop with a further lap: [loop { a = $mut y; drop(a); if c { break } }] *)
Definition refill : list (list stmt) := [ [SObj 9 N; SDecl 2 xN; mk9; drop_ 4; mk9; SSetk (PThru 2 [0])]; c_ [lp 6 [mk9; drop_ 4; SIf [SExit 6] []]] ].
Example refill_refused : map callee_prepared refill = repeat (true,false,false) 2.
Proof. vm_compute. reflexivity. Qed.
(** [a] declared and not yet stored into holds nothing: [let a; let y; { if c { a = $mut y; drop(a) } }], alone and in a loop with a [break] *)
Definition unset (inner:list stmt) := [SDecl 2 xN; SObj 9 N; SBlk inner].
Definition once := SIf [mk9; drop_ 4] [].
Definition e_forms : list (list stmt) := [ unset [once]; unset [lp 6 [once; SExit 6]]; unset [SIf [mk9; drop_ 4] [mk9; drop_ 6]]; unset [SIf [once] []] ].
Example e_text : map callee_text e_forms = repeat (true,false,false) 4.
Proof. vm_compute. reflexivity. Qed.
Example e_prepared : map callee_prepared e_forms = repeat (true,true,true) 4.
Proof. vm_compute. reflexivity. Qed.
(** where [a] holds before, stored into or a parameter, the way round the [if] leaves it holding *)
Definition take := mkFn 7 [(2, xN)] None (Some []) [SObj 9 N; SBlk [once]].
Definition e_bad : list (list stmt) := [ [SObj 1 N; SDecl 2 xN; SRef 2 KX (PObj 1 []); SObj 9 N; SBlk [once]];
                                         [SObj 1 N; SDecl 2 xN; SRef 2 KX (PObj 1 []); SObj 9 N; SBlk [lp 6 [once; SExit 6]]] ].
Example e_bad_refused : map callee_prepared e_bad = repeat (true,false,false) 2.
Proof. vm_compute. reflexivity. Qed.
Definition caller := mkFn 1 [] None (Some []) [SObj 1 N; SDecl 3 xN; SRef 3 KX (PObj 1 []); SCall [] 7 [3]].
Example e_param_refused : on (prep [caller; take]) = (true,false,false).
Proof. vm_compute. reflexivity. Qed.

(** B: [o = $mut x; leave; x = 0]: no way leads from the making to the store, so the text is accepted as it stands *)
Definition forms : list (list stmt) := [
  o_ ++ [SRet []; wr];                                              (* return *)
  o_ ++ [SLab 1 [SLoop [SLab 2 [SExit 1; wr]]]];                    (* break *)
  o_ ++ [SLab 1 [SLoop [SLab 2 [SExit 2; wr]]; SExit 1]];           (* continue *)
  o_ ++ [SLab 5 [SExit 5; wr]];                                     (* express *)
  o_ ++ [SLoop []; SExit never_lab; wr];                                   (* loop {} *)
  o_ ++ [SIf [SRet []] [SExit 99]; wr];                             (* two branches that leave *)
  o_ ++ [SBlk [SRet []; SIf [wr] []]; wr] ].
Example leave_text : map text forms = repeat (true,true,true) 7.
Proof. vm_compute. reflexivity. Qed.
Example leave_prepared : map prepared forms = repeat (true,true,true) 7.
Proof. vm_compute. reflexivity. Qed.
(** the same with [x] a static object and [o] a [&mut] (a [$mut] to a static object is refused in the root whatever follows) *)
Definition st0 := [SDecl 3 (TRef KM sN); SRef 3 KM (PObj (stn 0) []); SRet []; SSetk (PObj (stn 0) [0])].
Example static_leave : (text st0, prepared st0) = ((true,true,true), (true,true,true)).
Proof. vm_compute. reflexivity. Qed.
(** a store that is reached is judged as before *)
Definition reached : list (list stmt) := [
  o_ ++ [SIf [SRet []] []; wr; SSetk (PThru 3 [0])];
  o_ ++ [SLab 5 [SIf [SExit 5] []; wr]; SSetk (PThru 3 [0])];
  o_ ++ [wr; SSetk (PThru 3 [0]); SRet []] ].
Example reached_refused : map prepared reached = repeat (true,false,false) 3.
Proof. vm_compute. reflexivity. Qed.
