(** RuleExamples.v -- positive and negative instances: the safety properties on runs, and the definitions of the rule.  All by computation. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax.
From Staccato Require Import Syntax Sem Lower Rule Check Wf CallContract Trace TraceSem Honest.
Import ListNotations.
From Staccato Require Import TableSample.
#[local] Existing Instance table0.

(* types and fields: N = TSt 0; field 0 = a (int), 3 = r (&mut N) *)
Definition N := TSt sN.
Definition xN := TRef KX sN. Definition mN := TRef KM sN. Definition sNr := TRef KS sN.
Definition main_ (b:list stmt) : fn := mkFn 1 [] None (Some []) b.
Definition P1 (b:list stmt) : prog := [main_ b].
Definition runs (P:prog) := (viol_b P 1 40 [], dang_b P 1 40 [], negb (honest_b P 1 40 [])).   (* (S2 broken, S1 broken, dishonest) *)
Definition verdict (P:prog) := (wf P 1, check_module P no_dtor 1, check_inline P no_dtor 1).

(* a write by name while the exclusive reference is still used *)
Definition exR1 := P1 [SObj 1 N; SDecl 2 xN; SRef 2 KX (PObj 1 []); SSetk (PObj 1 [0]); SSetk (PThru 2 [0])].
Example R1_run : runs exR1 = (true, false, false). Proof. vm_compute. reflexivity. Qed.
Example R1_verdict : verdict exR1 = (true, Some (1,2), Some (1,2)). Proof. vm_compute. reflexivity. Qed.
(* the same with the write after the last use: the run is safe; the rule is lexical, so it is refused unless the holder's scope has ended *)
Definition exR1' := P1 [SObj 1 N; SDecl 2 xN; SRef 2 KX (PObj 1 []); SSetk (PThru 2 [0]); SSetk (PObj 1 [0])].
Definition exR1'' := P1 [SObj 1 N; SBlk [SDecl 2 xN; SRef 2 KX (PObj 1 []); SSetk (PThru 2 [0])]; SSetk (PObj 1 [0])].
Example R1'_run : (runs exR1', verdict exR1') = ((false,false,false), (true, Some (1,2), Some (1,2))). Proof. vm_compute. reflexivity. Qed.
Example R1''_verdict : (runs exR1'', verdict exR1'') = ((false,false,false), (true,None,None)). Proof. vm_compute. reflexivity. Qed.
(* two shared references write one object *)
Definition exA1 := P1 [SObj 1 N; SDecl 2 mN; SRef 2 KM (PObj 1 []); SDecl 3 mN; SRef 3 KM (PObj 1 []); SSetk (PThru 2 [0]); SSetk (PThru 3 [0])].
Example A1_run : runs exA1 = (false, false, false). Proof. vm_compute. reflexivity. Qed.
Example A1_verdict : verdict exA1 = (true, None, None). Proof. vm_compute. reflexivity. Qed.
(* S1: a cell keeps a reference to an object of an inner block, and it is used after the block *)
Definition exS1 := P1 [SObj 1 N; SBlk [SObj 2 N; SDecl 3 mN; SRef 3 KM (PObj 2 []); SStore (PObj 1 [3]) 3]; SDecl 5 mN; SLoad 5 (PObj 1 [3]); SRead (PThru 5 [0])].
Example S1_run : runs exS1 = (false, true, false). Proof. vm_compute. reflexivity. Qed.
Example S1_verdict : verdict exS1 = (true, Some (1,2), Some (1,2)). Proof. vm_compute. reflexivity. Qed.
(* order of ends in one block: the referent declared first is accepted; declared second it is refused although no run goes wrong *)
Definition exA4 := P1 [SObj 2 N; SObj 1 N; SDecl 3 mN; SRef 3 KM (PObj 2 []); SStore (PObj 1 [3]) 3; SDecl 5 mN; SLoad 5 (PObj 1 [3]); SRead (PThru 5 [0])].
Definition exR4 := P1 [SObj 1 N; SObj 2 N; SDecl 3 mN; SRef 3 KM (PObj 2 []); SStore (PObj 1 [3]) 3; SDecl 5 mN; SLoad 5 (PObj 1 [3]); SRead (PThru 5 [0])].
Example A4_R4 : (runs exA4, verdict exA4, runs exR4, verdict exR4)
  = ((false,false,false), (true,None,None), (false,false,false), (true, Some (1,2), Some (1,2))). Proof. vm_compute. reflexivity. Qed.
(* (6): in a loop, a reference made each lap into an object that lasts beyond the lap *)
Definition exL := P1 [SObj 1 N; SDecl 2 xN; SLoop [SDecl 3 xN; SRef 3 KX (PObj 1 []); SSetk (PThru 3 [0])]].
Definition exL2 := P1 [SObj 1 N; SDecl 2 xN; SLoop [SSetk (PObj 1 [0]); SRef 2 KX (PObj 1 [])]].
Example loop_lap : (runs (exL), verdict (exL)) = ((false,false,false), (true,None,None)). Proof. vm_compute. reflexivity. Qed.

Example loop_across : (runs exL2, verdict exL2) = ((false,false,false), (true, Some (1,2), Some (1,2))). Proof. vm_compute. reflexivity. Qed.

(* `%`: a managed reference made from raw memory is trusted when made (honest) and ordinary afterwards *)
Definition exPct := P1 [SDecl 1 (TRef KR sN); SRaw 1 sN; SDecl 2 xN; SMng 2 KX 1; SSetk (PThru 2 [0])].
Definition exPct_bad := P1 [SDecl 1 (TRef KR sN); SRaw 1 sN; SDecl 2 xN; SMng 2 KX 1; SDecl 3 xN; SRef 3 KX (PThru 2 []); SSetk (PThru 2 [0]); SSetk (PThru 3 [0])].
(* dishonest: a managed reference from `%` to memory that a name denotes and that is used later *)
Definition exDis := P1 [SObj 1 N; SDecl 2 mN; SRef 2 KM (PObj 1 []); SDecl 3 (TRef KR sN); SUnm 3 2; SDecl 4 xN; SMng 4 KX 3; SSetk (PThru 2 [0]); SSetk (PThru 4 [0])].
Example pct_dishonest : runs exDis = (true, false, true). Proof. vm_compute. reflexivity. Qed.
(* an allocator hands the same memory out again after every reference to its earlier use is dead: honest, and safe.  [SUnm 3 2] takes the
   address of the block from the first reference; [SMng 4] makes the second one there *)
Definition exReuse := P1 [SDecl 1 (TRef KR sN); SRaw 1 sN; SDecl 2 xN; SMng 2 KX 1; SSetk (PThru 2 [0]); SDecl 3 (TRef KR sN); SUnm 3 2;
                          SDecl 4 xN; SMng 4 KX 3; SSetk (PThru 4 [0])].
Example reuse_ok : (runs exReuse, verdict exReuse) = ((false,false,false), (true,None,None)). Proof. vm_compute. reflexivity. Qed.
(* the same, but the first reference is still used: dishonest *)
Definition exStill := P1 [SDecl 1 (TRef KR sN); SRaw 1 sN; SDecl 2 xN; SMng 2 KX 1; SDecl 4 xN; SMng 4 KX 1; SSetk (PThru 4 [0]); SSetk (PThru 2 [0])].
Example still_dishonest : runs exStill = (true, false, true). Proof. vm_compute. reflexivity. Qed.
(* a name that is dead at the making does not count *)
Definition exNameDead := P1 [SObj 1 N; SDecl 2 mN; SRef 2 KM (PObj 1 []); SDecl 3 (TRef KR sN); SUnm 3 2; SDecl 4 xN; SMng 4 KX 3; SSetk (PThru 4 [0])].
Example name_dead_honest : runs exNameDead = (false, false, false). Proof. vm_compute. reflexivity. Qed.

(* (10),(11): put(s, x) { s.r = x; } needs the route x -> s *)
Definition put_ (ro:option (list (slot*slot))) : fn := mkFn 2 [(1,mN);(2,mN)] None ro [SStore (PThru 1 [3]) 2].
Definition call_put := main_ [SObj 1 N; SObj 2 N; SDecl 3 mN; SRef 3 KM (PObj 2 []); SDecl 4 mN; SRef 4 KM (PObj 1 []); SCall [] 2 [3;4]].
Definition exPut0 : prog := [call_put; put_ None].
Definition exPut1 : prog := [call_put; put_ (Some [(SlP 2 0, SlP 1 0)])].
Example put_without : check_module exPut0 no_dtor 1 = Some (2,3). Proof. vm_compute. reflexivity. Qed.
Example put_with : verdict exPut1 = (true, None, None). Proof. vm_compute. reflexivity. Qed.
Example contract_pos : contract_all_b exPut1 no_dtor 1 = true. Proof. vm_compute. reflexivity. Qed.
Example contract_neg : contract_all_b exPut0 no_dtor 1 = false. Proof. vm_compute. reflexivity. Qed.
(* module <= inline is one direction only: the unfolded programme may be accepted where a signature is refused *)
Example inline_laxer : check_inline exPut0 no_dtor 1 = None. Proof. vm_compute. reflexivity. Qed.

(* ---------- the definitions of the rule ---------- *)
Definition v0 := V (HVar 0 1) 0. Definition w0 := V (HVar 0 2) 0. Definition v1 := V (HVar 0 1) 1. Definition w1 := V (HVar 0 2) 1.
(* (3) dependence: positive and negative; kin: a store behind [w] made from [v] is a store behind [v] *)
Example dep_pos : depends (s3_copy [v0] [w0]) v0 w0. Proof. apply reach_spec, nmem_In. vm_compute. reflexivity. Qed.
Example dep_neg : ~ depends (s3_copy [v0] [w0]) w0 v0. Proof. intro H. apply reach_spec, nmem_In in H. vm_compute in H. discriminate H. Qed.
Definition ex_kin := s3_copy [v1] [w1] ++ s3_store [V (HVar 0 3) 0] w1.
Example kin_pos : depends ex_kin (V (HVar 0 3) 0) v1. Proof. apply reach_spec, nmem_In. vm_compute. reflexivity. Qed.
Example kin_neg : ~ depends (s3_copy [v1] [w1]) (V (HVar 0 3) 0) v1. Proof. intro H. apply reach_spec, nmem_In in H. vm_compute in H. discriminate H. Qed.
(* (2), (4) *)
Example view_pos : view (V HStat 0) = STAT. Proof. reflexivity. Qed.
Example view_neg : view (V HStat 1) <> STAT. Proof. discriminate. Qed.
Example overlap_pos : s4_overlap (BObj 0 1) [1] (BObj 0 1) [1;0] = true. Proof. reflexivity. Qed.
Example overlap_neg : s4_overlap (BObj 0 1) [1] (BObj 0 1) [2] = false /\ s4_overlap (BObj 0 1) [] (BObj 0 2) [] = false. Proof. split; reflexivity. Qed.
(* (5) a binding that holds nothing after its last mention *)
Definition fr_ex := mkFr 0 (mkTI [(2,xN);(3,xN)] [] []) None [] [] [] None [] 1 (0,0).
Example early_pos : s5_early [] fr_ex [SCopy 3 2] 2 = true. Proof. vm_compute. reflexivity. Qed.
Example early_neg : s5_early [] fr_ex [SCopy 3 2; SRead (PThru 2 [0])] 2 = false /\ s5_early [] fr_ex [SLoop [SCopy 3 2]] 2 = false. Proof. split; vm_compute; reflexivity. Qed.
(* (8), (12) *)
Example later_pos : later (Some 5, Some 1) (Some 5, Some 2) = true. Proof. reflexivity. Qed.
Example later_neg : later (Some 5, None) (Some 5, Some 2) = false /\ later (Some 4, Some 1) (Some 5, Some 2) = false. Proof. split; reflexivity. Qed.
Example default_pos : s12_routes (mkFn 2 [(1,mN)] (Some mN) None []) = [(SlP 1 0, SlRet 0); (SlP 1 1, SlRet 0); (SlP 1 2, SlRet 0)]. Proof. reflexivity. Qed.
Example default_neg : s12_routes (mkFn 2 [(1,mN)] None None []) = []. Proof. reflexivity. Qed.
(* (7): a read disturbs nothing: a `%` expression through a stored reference leaves the `$` alone, a `&mut` made there does not *)
Definition exPr (k:kd) := P1 [SObj 1 N; SObj 2 N; SDecl 3 mN; SRef 3 KM (PObj 1 []); SStore (PObj 2 [3]) 3; SDecl 4 xN; SRef 4 KX (PObj 2 []);
                              SDecl 6 mN; SLoad 6 (PObj 2 [3]); SDecl 5 (TRef k sN); SRef 5 k (PThru 6 []); SSetk (PThru 4 [0])].
Example raw_through : (runs (exPr KR), verdict (exPr KR)) = ((false,false,false), (true,None,None)). Proof. vm_compute. reflexivity. Qed.
Example mut_through : verdict (exPr KM) = (true, None, None). Proof. vm_compute. reflexivity. Qed.
(* what is behind the stored [&mut] is reached through a copy of it, not through the object that the [$] holds; a place with two
   dereferences through a copyable cell is not an IR place *)
Example copy_cell_wf : wf (P1 [SObj 1 N; SObj 2 N; SDecl 3 mN; SRef 3 KM (PObj 1 []); SStore (PObj 2 [3]) 3; SRead (PCell (PObj 2 [3]) [0])]) 1 = false.
Proof. vm_compute. reflexivity. Qed.
(* (7): making a [&] from the locus of a [$] still used disturbs the [$] *)
Definition exF := P1 [SObj 1 N; SDecl 4 xN; SRef 4 KX (PObj 1 []); SDecl 5 sNr; SRef 5 KS (PObj 1 []); SRead (PThru 4 [0])].
Example shared_disturbs_exclusive : check_module exF no_dtor 1 = Some (1,2). Proof. vm_compute. reflexivity. Qed.
Definition exPn := P1 [SObj 1 N; SDecl 4 xN; SRef 4 KX (PObj 1 []); SDecl 5 (TRef KR sN); SRef 5 KR (PObj 1 []); SSetk (PThru 4 [0])].
Example raw_name : (runs exPn, verdict exPn) = ((false,false,false), (true,None,None)). Proof. vm_compute. reflexivity. Qed.
Example reads_pos : through_reads [] [star; 4; star; 1] = [[]; [star; 4]]. Proof. reflexivity. Qed.
Example reads_neg : through_reads [] [4; 1] = []. Proof. reflexivity. Qed.

(* ---------- references loaded from memory reached through `%` (vouching by origin) ---------- *)
Definition rawN := TRef KR sN.
(* memory left over from an earlier use: the reference stored by the first making is loaded through the second one; its referent has ended *)
Definition exLeft := P1 [SDecl 1 rawN; SRaw 1 sN; SBlk [SObj 9 N; SDecl 2 xN; SMng 2 KX 1; SDecl 3 mN; SRef 3 KM (PObj 9 []); SStore (PThru 2 [3]) 3];
  SDecl 4 xN; SMng 4 KX 1; SDecl 5 mN; SLoad 5 (PThru 4 [3]); SRead (PThru 5 [0])].
(* two `&mut` from `%`: stored through the second, loaded through the first *)
Definition exSecond := P1 [SDecl 1 rawN; SRaw 1 sN; SDecl 4 mN; SMng 4 KM 1; SBlk [SObj 9 N; SDecl 2 mN; SMng 2 KM 1; SDecl 3 mN; SRef 3 KM (PObj 9 []); SStore (PThru 2 [3]) 3];
  SDecl 5 mN; SLoad 5 (PThru 4 [3]); SRead (PThru 5 [0])].
(* stored through a reference from `%`, loaded by the name *)
Definition exByName := P1 [SObj 8 N; SDecl 2 mN; SRef 2 KM (PObj 8 []); SDecl 3 rawN; SUnm 3 2; SBlk [SObj 9 N; SDecl 4 mN; SMng 4 KM 3; SDecl 5 mN; SRef 5 KM (PObj 9 []); SStore (PThru 4 [3]) 5];
  SDecl 6 mN; SLoad 6 (PObj 8 [3]); SRead (PThru 6 [0])].
(* a round trip: an object that holds a reference to a longer-lived one, reached again through `%` *)
Definition exRound := P1 [SObj 7 N; SObj 8 N; SDecl 2 mN; SRef 2 KM (PObj 7 []); SStore (PObj 8 [3]) 2; SDecl 3 mN; SRef 3 KM (PObj 8 []); SDecl 4 rawN; SUnm 4 3;
  SDecl 5 mN; SMng 5 KM 4; SDecl 6 mN; SLoad 6 (PThru 5 [3]); SSetk (PThru 6 [0])].
(* stored and loaded through the same reference from `%`: nobody vouches; the run is honest and unsafe, so the rule has to refuse it *)
Definition exOwn := P1 [SDecl 1 rawN; SRaw 1 sN; SDecl 4 mN; SMng 4 KM 1; SBlk [SObj 9 N; SDecl 3 mN; SRef 3 KM (PObj 9 []); SStore (PThru 4 [3]) 3];
  SDecl 5 mN; SLoad 5 (PThru 4 [3]); SRead (PThru 5 [0])].
(* (S2 broken, S1 broken, dishonest), (wf, module, inline) *)
Example left_dishonest : (runs exLeft, verdict exLeft) = ((false,true,true), (true,None,None)). Proof. vm_compute. reflexivity. Qed.
Example second_dishonest : (runs exSecond, verdict exSecond) = ((false,true,true), (true,None,None)). Proof. vm_compute. reflexivity. Qed.
Example byname_dishonest : (runs exByName, verdict exByName) = ((false,true,true), (true,None,None)). Proof. vm_compute. reflexivity. Qed.
Example round_honest : (runs exRound, verdict exRound) = ((false,false,false), (true,None,None)). Proof. vm_compute. reflexivity. Qed.
Example own_refused : (runs exOwn, verdict exOwn) = ((false,true,false), (true, Some (1,2), Some (1,2))). Proof. vm_compute. reflexivity. Qed.
(* a vouched reference is a making of its own: what lies behind it is loaded by another origin again, although the reference it was loaded
   through stored it *)
Definition exBehind := P1 [SObj 1 N; SDecl 2 mN; SRef 2 KM (PObj 1 []); SDecl 3 rawN; SUnm 3 2; SStore (PObj 1 [3]) 2; SDecl 9 sNr;
  SBlk [SObj 8 N; SDecl 4 mN; SMng 4 KM 3; SDecl 5 sNr; SRef 5 KS (PObj 8 []); SStore (PThru 4 [4]) 5; SDecl 6 mN; SLoad 6 (PThru 4 [3]);
        SDecl 7 sNr; SLoad 7 (PThru 6 [4]); SCopy 9 7];
  SRead (PThru 9 [0])].
Example behind_dishonest : (runs exBehind, verdict exBehind) = ((false,true,true), (true,None,None)). Proof. vm_compute. reflexivity. Qed.

(* ---------- a parameter has no movement that its routes do not write; copies of references in cells ---------- *)
(* a list of four local nodes, the referents declared first: node 4 <- node 3 <- node 2 <- node 1; [arg] is [&mut] node 1 *)
Definition list4 : list stmt :=
  [SObj 4 N; SObj 3 N; SObj 2 N; SObj 1 N; SDecl 5 mN; SRef 5 KM (PObj 4 []); SStore (PObj 3 [3]) 5; SDecl 6 mN; SRef 6 KM (PObj 3 []); SStore (PObj 2 [3]) 6;
   SDecl 7 mN; SRef 7 KM (PObj 2 []); SStore (PObj 1 [3]) 7; SDecl 8 mN; SRef 8 KM (PObj 1 [])].
(* touch(l): x = l.r; read x.a -- reads only, no clause *)
Definition touch : fn := mkFn 2 [(1,mN)] None None [SDecl 2 mN; SLoad 2 (PThru 1 [3]); SRead (PThru 2 [0])].
Definition exTouch : prog := [main_ (list4 ++ [SCall [] 2 [8]]); touch].
Example touch_accepted : (runs exTouch, verdict exTouch) = ((false,false,false), (true,None,None)). Proof. vm_compute. reflexivity. Qed.
(* pop(l): h = l.r; n = h.r; l.r = n; return h *)
Definition pop_ (ro:option (list (slot*slot))) : fn := mkFn 2 [(1,mN)] (Some mN) ro
  [SDecl 2 mN; SLoad 2 (PThru 1 [3]); SDecl 3 mN; SLoad 3 (PThru 2 [3]); SStore (PThru 1 [3]) 3; SRet [2]].
Definition list3 : list stmt :=
  [SObj 3 N; SObj 2 N; SObj 1 N; SDecl 6 mN; SRef 6 KM (PObj 3 []); SStore (PObj 2 [3]) 6; SDecl 7 mN; SRef 7 KM (PObj 2 []); SStore (PObj 1 [3]) 7;
   SDecl 8 mN; SRef 8 KM (PObj 1 [])].
Definition call_pop := main_ (list3 ++ [SDecl 9 mN; SCall [9] 2 [8]; SRead (PThru 9 [0])]).
Definition exPop0 : prog := [call_pop; pop_ None].
Definition exPop1 : prog := [call_pop; pop_ (Some [(SlP 1 1, SlRet 0); (SlP 1 2, SlP 1 1)])].      (* routes( *l -> return, **l -> *l) *)
Example pop_without : check_module exPop0 no_dtor 1 = Some (2,3). Proof. vm_compute. reflexivity. Qed.
Example pop_with : (runs exPop1, verdict exPop1) = ((false,false,false), (true,None,None)). Proof. vm_compute. reflexivity. Qed.
(* a target [**p] (level 3) is further behind only; level 2 is every depth *)
Example further_only : dest_store [V (HVar 0 1) 0] (HVar 0 2) 3 = s3_store [V (HVar 0 1) 0] (V (HVar 0 2) 2). Proof. reflexivity. Qed.
Example further_not_direct : existsb (fun e => node_eqb (snd e) (V (HVar 0 2) 1)) (dest_store [V (HVar 0 1) 0] (HVar 0 2) 3) = false /\
  existsb (fun e => node_eqb (snd e) (V (HVar 0 2) 1)) (dest_store [V (HVar 0 1) 0] (HVar 0 2) 2) = true. Proof. split; reflexivity. Qed.

(* a parameter is a holder for the routes whatever its type *)
Definition thr (t:ty) := mkFn 2 [(7,t);(8,mN);(9,mN)] None (Some [(SlP 8 1, SlP 7 1); (SlP 7 1, SlP 9 1)]) [SDecl 10 mN; SLoad 10 (PThru 8 [3]); SStore (PThru 9 [3]) 10].
Definition thr_call := [SObj 4 N; SStore (PObj 4 [3]) 3; SDecl 5 mN; SRef 5 KM (PObj 4 []); SDecl 6 mN; SRef 6 KM (PObj 1 []); SDecl 11 TInt; SCall [] 2 [11;5;6]].
Definition thr_bad (t:ty) := [mkFn 1 [] None (Some []) [SObj 1 N; SBlk ([SObj 2 N; SDecl 3 mN; SRef 3 KM (PObj 2 [])] ++ thr_call); SRead (PObj 1 [])]; thr t].
Definition thr_ok (t:ty) := [mkFn 1 [] None (Some []) ([SObj 2 N; SObj 1 N; SDecl 3 mN; SRef 3 KM (PObj 2 [])] ++ thr_call ++ [SDecl 12 mN; SLoad 12 (PObj 1 [3]); SRead (PThru 12 [0])]); thr t].
Example thr_bad_int : check_frame (res_prog (thr_bad TInt)) no_dtor false true (hd (thr TInt) (res_prog (thr_bad TInt))) = Some 2. Proof. vm_compute. reflexivity. Qed.
Example thr_ok_int : check_frame (res_prog (thr_ok TInt)) no_dtor false true (hd (thr TInt) (res_prog (thr_ok TInt))) = None. Proof. vm_compute. reflexivity. Qed.
(* (2),(3): an int or a [%] value carries no dependence.  The callee of [exInt k] stores its parameter behind its [&mut]; the caller passes a value
   loaded from an object that holds a reference to a shorter-lived object ([k]: the field, its type the field's) *)
Definition exCarry (f:nat) (t:ty) : prog :=
  [mkFn 1 [] None None [SObj 101 N; SDecl 6 mN; SRef 6 KM (PObj 101 []);
                        SBlk [SObj 102 N; SObj 103 N; SDecl 4 mN; SRef 4 KM (PObj 102 []); SStore (PObj 103 [3]) 4; SDecl 5 t; SLoad 5 (PObj 103 [f]); SCall [] 2 [5;6]]];
   mkFn 2 [(10,t);(11,mN)] None None [SStore (PThru 11 [f]) 10]].
Example carry_int : verdict (exCarry 0 TInt) = (true, None, None). Proof. vm_compute. reflexivity. Qed.
Example carry_raw : verdict (exCarry 7 (TRef KR sN)) = (true, None, None). Proof. vm_compute. reflexivity. Qed.
Example carry_pos : carries (Some mN) = true /\ carries (Some (TSt sN)) = true. Proof. vm_compute. split; reflexivity. Qed.
Example carry_neg : carries (Some TInt) = false /\ carries (Some (TRef KR sN)) = false /\ carries (Some (TSt sSub)) = false. Proof. vm_compute. repeat split. Qed.
(* the evaluation root is invoked by nothing: a programme that calls its entry is no Kurt programme *)
Example root_pos : root_uncalled [mkFn 1 [] None None [SCall [] 2 []]; mkFn 2 [] None None []] 1 = true. Proof. reflexivity. Qed.
Example root_neg : root_uncalled [mkFn 1 [] None None [SCall [] 2 []]; mkFn 2 [] None None [SIf [SCall [] 1 []] []]] 1 = false. Proof. reflexivity. Qed.
(* a name is declared before it is mentioned *)
Example declared_pos : declared_fn (mkFn 1 [] None None [SDecl 3 mN; SBlk [SDecl 4 sNr; SRef 4 KS (PThru 3 [])]]) = true. Proof. reflexivity. Qed.
Example declared_neg : declared_fn (mkFn 1 [] None None [SDecl 4 sNr; SRef 4 KS (PThru 3 []); SDecl 3 mN]) = false. Proof. reflexivity. Qed.

(* ---------- pairs of programmes, lowered by hand (accepted / refused) ---------- *)
Definition mI := TRef KM sInt. Definition xL := TRef KX sL. Definition Px := TSt 33. Definition Dv := TSt 39. Definition Dm := TSt 45.
(* the ban on a transfer out of an immortal object (specification §8.7): read through [static] / move the [$] field out *)
Definition gS : prog := [mkFn 1 [] None (Some []) [SDecl 3 mI; SCall [3] 2 []; SRead (PThru 3 [])]; mkFn 2 [] (Some mI) (Some [(SlStatic, SlRet 0)]) [SDecl 1 mI; SRef 1 KM (PCell (PObj 1999 [3]) [0]); SRet [1]]].
Example gS_v : verdict gS = (true, None, None). Proof. vm_compute. reflexivity. Qed.
Definition gS_bad : prog := [mkFn 1 [] None (Some []) [SDecl 3 mI; SCall [3] 2 []; SDecl 4 xN; SLoad 4 (PObj 1999 [3]); SRead (PThru 3 [])]; mkFn 2 [] (Some mI) (Some [(SlStatic, SlRet 0)]) [SDecl 1 mI; SRef 1 KM (PCell (PObj 1999 [3]) [0]); SRet [1]]].
Example gS_bad_v : verdict gS_bad = (true, Some (1,1), Some (1,1)). Proof. vm_compute. reflexivity. Qed.
(* destruction as a call: the destructor reads [self] / gives what [self] denotes to [static] without a route *)
Definition dt : prog := [mkFn 1 [] None (Some []) [SObj 1 N; SDecl 2 xN; SRef 2 KX (PObj 1 []); SCall [] 2 [2]]; mkFn 2 [(5,xN)] None None [SSetk (PThru 5 [0])]].
Example dt_v : verdict dt = (true, None, None). Proof. vm_compute. reflexivity. Qed.
Definition dt_bad : prog := [mkFn 1 [] None (Some []) [SObj 1 N; SDecl 2 xN; SRef 2 KX (PObj 1 []); SCall [] 2 [2]]; mkFn 2 [(5,xN)] None None [SDecl 6 mN; SRef 6 KM (PThru 5 []); SGst 6]].
Example dt_bad_v : verdict dt_bad = (true, Some (2,3), Some (1,2)). Proof. vm_compute. reflexivity. Qed.
(* destruction of a replaced value: no reference is left / one is still used *)
Definition rp : prog := [mkFn 1 [] None (Some []) [SObj 1 N; SIf [SDecl 2 xN; SRef 2 KX (PObj 1 []); SCall [] 2 [2]] []; SSetk (PObj 1 [0])]; mkFn 2 [(5,xN)] None None [SSetk (PThru 5 [0])]].
Example rp_v : verdict rp = (true, None, None). Proof. vm_compute. reflexivity. Qed.
Definition rp_bad : prog := [mkFn 1 [] None (Some []) [SObj 1 N; SDecl 3 xN; SRef 3 KX (PObj 1 []); SIf [SDecl 2 xN; SRef 2 KX (PObj 1 []); SCall [] 2 [2]] []; SSetk (PThru 3 [0])]; mkFn 2 [(5,xN)] None None [SSetk (PThru 5 [0])]].
Example rp_bad_v : verdict rp_bad = (true, Some (1,2), Some (1,2)). Proof. vm_compute. reflexivity. Qed.
(* a temporary: a block around the expression / its reference used outside *)
Definition tm : prog := [mkFn 1 [] None (Some []) [SObj 1 N; SBlk [SObj 5 N; SDecl 2 mN; SRef 2 KM (PObj 5 []); SRead (PThru 2 [0])]; SSetk (PObj 1 [0])]].
Example tm_v : verdict tm = (true, None, None). Proof. vm_compute. reflexivity. Qed.
Definition tm_bad : prog := [mkFn 1 [] None (Some []) [SDecl 2 mN; SBlk [SObj 5 N; SRef 2 KM (PObj 5 [])]; SRead (PThru 2 [0])]].
Example tm_bad_v : verdict tm_bad = (true, Some (1,2), Some (1,2)). Proof. vm_compute. reflexivity. Qed.
(* a whole struct value ([SAcc] and a leaf at a time). [st_bad] transfers the same [$] leaf twice: the rule of the chain accepts it (no run goes
   wrong, [Sem] stops); it is the initialization rule that refuses it, which is no part of this model.  [mv_bad]: a whole transfer while a part
   is still referred to *)
Definition st_ex : prog := [mkFn 1 [] None (Some []) [SObj 2 N; SAcc AR (PObj 2 []); SDecl 4 mN; SLoad 4 (PObj 2 [3]); SAcc AR (PObj 2 []); SDecl 5 mN; SLoad 5 (PObj 2 [3])]].
Example st_ex_v : verdict st_ex = (true, None, None). Proof. vm_compute. reflexivity. Qed.
Definition st_bad : prog := [mkFn 1 [] None (Some []) [SObj 1 N; SObj 2 (TSt 5); SDecl 3 xN; SRef 3 KX (PObj 1 []); SStore (PObj 2 [3]) 3; SAcc AV (PObj 2 []); SDecl 4 xN; SLoad 4 (PObj 2 [3]); SAcc AV (PObj 2 []); SDecl 5 xN; SLoad 5 (PObj 2 [3]); SSetk (PThru 4 [0]); SSetk (PThru 5 [0]); SSetk (PThru 4 [0])]].
Example st_bad_v : verdict st_bad = (true, None, None). Proof. vm_compute. reflexivity. Qed.
Definition mv_bad : prog := [mkFn 1 [] None (Some []) [SObj 2 N; SDecl 3 (TRef KS sInt); SRef 3 KS (PObj 2 [0]); SAcc AV (PObj 2 []); SRead (PThru 3 [])]].
Example mv_bad_v : verdict mv_bad = (true, Some (1,2), Some (1,2)). Proof. vm_compute. reflexivity. Qed.
(* elements of an array: all are one *)
Definition ar : prog := [mkFn 1 [] None (Some []) [SObj 1 (TSt (aid sN)); SDecl 2 mN; SRef 2 KM (PObj 1 [fE]); SDecl 3 mN; SRef 3 KM (PObj 1 [fE]); SSetk (PThru 2 [0]); SSetk (PThru 3 [0])]].
Example ar_v : verdict ar = (true, None, None). Proof. vm_compute. reflexivity. Qed.
Definition ar_bad : prog := [mkFn 1 [] None (Some []) [SObj 1 (TSt (aid sN)); SDecl 2 xN; SRef 2 KX (PObj 1 [fE]); SDecl 3 xN; SRef 3 KX (PObj 1 [fE]); SSetk (PThru 2 [0]); SSetk (PThru 3 [0])]].
Example ar_bad_v : verdict ar_bad = (true, Some (1,2), Some (1,2)). Proof. vm_compute. reflexivity. Qed.
(* a composite argument, a parameter per leaf: the body moves what is behind one leaf to behind the other, which (10) allows without a route inside one parameter,
   so a lowering writes the routes [*p_i -> *p_j] / without them it refuses what the text accepts *)
Definition pa : prog := [mkFn 1 [] None (Some []) [SObj 1 N; SObj 2 N; SDecl 3 xN; SRef 3 KX (PObj 1 []); SDecl 4 mN; SRef 4 KM (PObj 2 []); SCall [] 2 [3;4]]; mkFn 2 [(8,xN);(9,mN)] None (Some [(SlP 8 1, SlP 9 1); (SlP 9 1, SlP 8 1)]) [SDecl 6 mN; SLoad 6 (PThru 9 [3]); SStore (PThru 8 [3]) 6]].
Example pa_v : verdict pa = (true, None, None). Proof. vm_compute. reflexivity. Qed.
Definition pa_bad : prog := [mkFn 1 [] None (Some []) [SObj 1 N; SObj 2 N; SDecl 3 xN; SRef 3 KX (PObj 1 []); SDecl 4 mN; SRef 4 KM (PObj 2 []); SCall [] 2 [3;4]]; mkFn 2 [(8,xN);(9,mN)] None (Some []) [SDecl 6 mN; SLoad 6 (PThru 9 [3]); SStore (PThru 8 [3]) 6]].
Example pa_bad_v : verdict pa_bad = (true, Some (2,3), None). Proof. vm_compute. reflexivity. Qed.
(* an [out] operand: a managed reference from [%] stored / the same made exclusive and used twice over *)
Definition io : prog := [mkFn 1 [] None (Some []) [SDecl 1 (TRef KR sN); SRaw 1 sN; SObj 2 N; SDecl 3 mN; SMng 3 KM 1; SStore (PObj 2 [3]) 3; SDecl 4 mN; SLoad 4 (PObj 2 [3]); SRead (PThru 4 [0])]].
Example io_v : verdict io = (true, None, None). Proof. vm_compute. reflexivity. Qed.
Definition io_bad : prog := [mkFn 1 [] None (Some []) [SDecl 1 (TRef KR sN); SRaw 1 sN; SDecl 3 xN; SMng 3 KX 1; SDecl 4 xN; SRef 4 KX (PThru 3 []); SSetk (PThru 3 [0]); SSetk (PThru 4 [0])]].
Example io_bad_v : verdict io_bad = (true, Some (1,2), Some (1,2)). Proof. vm_compute. reflexivity. Qed.
(* a [%] reinterpreting cast.  Whoever makes a managed reference from `%` vouches that the part there is of the type of the reference: there and back is
   accepted and honest; raw memory of a struct that holds no reference, seen as an integer, is honest; the same of a struct that holds references, or
   seen as another struct, is not: the run is flagged and stops ([prem]) *)
Definition pc : prog := [mkFn 1 [] None (Some []) [SDecl 1 (TRef KR sN); SRaw 1 sN; SDecl 2 (TRef KR sSub); SUnm 2 1; SDecl 3 (TRef KR sN); SUnm 3 2; SDecl 4 xN; SMng 4 KX 3; SSetk (PThru 4 [0])]].
Example pc_v : (verdict pc, prem_b pc 1 40 []) = ((true, None, None), false). Proof. vm_compute. reflexivity. Qed.
Definition as_int (s:nat) : prog := [mkFn 1 [] None (Some []) [SDecl 1 (TRef KR s); SRaw 1 s; SDecl 2 (TRef KR sInt); SUnm 2 1; SDecl 3 (TRef KM sInt); SMng 3 KM 2; SSetk (PThru 3 [])]].
Example int_view_honest : (verdict (as_int sSub), prem_b (as_int sSub) 1 40 []) = ((true, None, None), false). Proof. vm_compute. reflexivity. Qed.
Example int_view_dishonest : (verdict (as_int sN), prem_b (as_int sN) 1 40 []) = ((true, None, None), true). Proof. vm_compute. reflexivity. Qed.
Definition other_struct : prog := [mkFn 1 [] None (Some []) [SDecl 1 (TRef KR sN); SRaw 1 sN; SDecl 2 (TRef KR sSub); SUnm 2 1; SDecl 3 (TRef KM sSub); SMng 3 KM 2]].
Example other_struct_dishonest : prem_b other_struct 1 40 [] = true. Proof. vm_compute. reflexivity. Qed.
(* Parameters end one after the other, in reverse order of position, after the body's scopes (specification §2.2.6).  No reference can be made
   to a parameter variable, so the order shows only for parameter objects, which a lowering writes: [SObj] in the order of position, then the
   body in a block of its own.  Here the objects 1 (x) and 2 (y): [x.r = &y] is refused, [y.r = &x] accepted. *)
Definition exPar (a b:nat) := [mkFn 1 [] None (Some []) [SCall [] 2 []];
  mkFn 2 [] None (Some []) [SObj 1 N; SObj 2 N; SBlk [SDecl 3 mN; SRef 3 KM (PObj b []); SStore (PObj a [3]) 3]]].
Example par_xy : verdict (exPar 1 2) = (true, Some (2,2), Some (1,2)). Proof. vm_compute. reflexivity. Qed.
Example par_yx : verdict (exPar 2 1) = (true, None, None). Proof. vm_compute. reflexivity. Qed.

(* §8.1.2, "shall stay where it is": [*e = { let t = e; ... }] written with the place found at the store.  Kurt refuses both at translation *)
Definition exStay := P1 [SObj 1 N; SDecl 2 xN; SRef 2 KX (PObj 1 []); SDecl 3 xN; SCopy 3 2; SSetk (PThru 2 [0])].
Definition exStay2 := P1 [SObj 1 N; SObj 4 N; SDecl 2 xN; SRef 2 KX (PObj 1 []); SDecl 3 xN; SCopy 3 2; SRef 2 KX (PObj 4 []); SSetk (PThru 2 [0])].
Definition stay_result := Eval vm_compute in (runs exStay, verdict exStay, runs exStay2, verdict exStay2).
Print stay_result.
