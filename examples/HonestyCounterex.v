(** HonestyCounterex.v -- programmes that are accepted (module and inline) and dangle.  Their runs are dishonest by origins: the third component of
    [runs] is [negb honest_b]. *)
From Stdlib Require Import List. Import ListNotations.
From Staccato Require Import Syntax.
From Staccato Require Import Syntax Sem Lower Rule Check Wf CallContract Trace TraceSem Honest RuleExamples.
From Staccato Require Import TableSample.
#[local] Existing Instance table0.
(* c's address is taken, a `%`-made `&mut` to c stores a local into it, c is then read by name *)
Definition exAlias := P1 [SObj 1 N; SDecl 2 mN; SRef 2 KM (PObj 1 []); SDecl 3 (TRef KR sN); SUnm 3 2;
   SBlk [SObj 4 N; SDecl 5 mN; SMng 5 KM 3; SDecl 6 mN; SRef 6 KM (PObj 4 []); SStore (PThru 5 [3]) 6];
   SDecl 7 mN; SLoad 7 (PObj 1 [3]); SRead (PThru 7 [0])].
(* the same through a reference loaded from raw memory: the content was stored there through another `%` reference *)
Definition exLoad := P1 [SDecl 1 (TRef KR sN); SRaw 1 sN; SObj 3 N; SDecl 5 mN; SMng 5 KM 1;
   SDecl 2 mN; SRef 2 KM (PObj 3 []); SStore (PThru 5 [3]) 2;
   SBlk [SObj 4 N; SDecl 8 mN; SMng 8 KM 1; SDecl 9 mN; SLoad 9 (PThru 8 [3]); SDecl 6 mN; SRef 6 KM (PObj 4 []); SStore (PThru 9 [3]) 6];
   SDecl 7 mN; SLoad 7 (PObj 3 [3]); SRead (PThru 7 [0])].
Example alias_dangles : (runs exAlias, verdict exAlias) = ((false,true,true), (true,None,None)). Proof. vm_compute. reflexivity. Qed.
Example load_dangles : (runs exLoad, verdict exLoad) = ((false,true,true), (true,None,None)). Proof. vm_compute. reflexivity. Qed.
(* two `&mut` from `%` on one empty block: a local stored through one, read through the other after it has ended (answered by the load form) *)
Definition exTwo := P1 [SDecl 1 (TRef KR sN); SRaw 1 sN; SDecl 5 mN; SMng 5 KM 1;
   SBlk [SObj 3 N; SDecl 2 mN; SMng 2 KM 1; SDecl 4 mN; SRef 4 KM (PObj 3 []); SStore (PThru 2 [3]) 4];
   SDecl 7 mN; SLoad 7 (PThru 5 [3]); SRead (PThru 7 [0])].
Example two_dangles : (runs exTwo, verdict exTwo) = ((false,true,true), (true,None,None)). Proof. vm_compute. reflexivity. Qed.
