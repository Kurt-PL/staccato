(** LivenessExamples.v -- instances of "live in the run, then still used by the rule". *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax Sem Rule Check CallContract TokenGhost UnfoldedFacts.
From Staccato Require Import Wf.
From Staccato Require Import RuleExamples.
Import ListNotations.
From Staccato Require Import LiveTokens.
From Staccato Require Import TableSample.
#[local] Existing Instance table0.
(** instances: a reference made in one lap and used in the next; a reference assigned again; a block left early; a recursive call.  Each is
    accepted, is checked at every point, and none fails; without (6) the first one fails *)
Definition exNextLap := P1 [SObj 1 N; SDecl 2 mN; SRef 2 KM (PObj 1 []); SLoop [SRead (PThru 2 [0]); SRef 2 KM (PObj 1 [])]].
Definition exAgain := P1 [SObj 1 N; SObj 2 N; SDecl 3 mN; SRef 3 KM (PObj 1 []); SRead (PThru 3 [0]); SRef 3 KM (PObj 2 []); SRead (PThru 3 [0])].
Definition exEarly := P1 [SObj 1 N; SDecl 2 mN; SRef 2 KM (PObj 1 []); SBlk [SDecl 3 mN; SRef 3 KM (PObj 1 []); SCopy 2 3]; SRead (PThru 2 [0])].
Definition exRec := [main_ [SObj 1 N; SDecl 2 mN; SRef 2 KM (PObj 1 []); SCall [] 2 [2]; SRead (PThru 2 [0])];
                     mkFn 2 [(1, mN)] None None [SRead (PThru 1 [0]); SIf [SCall [] 2 [1]] []]].
Definition tl_ (P:prog) (fuel:nat) (chs:list nat) := (wf P 1, ok_u_b P 1 fuel, pos_ok P 1 fuel, live_run P 1 fuel chs).
Example live_next_lap : tl_ exNextLap 40 [1;1;0] = (true, true, true, (mkRes None 2 0, false)). Proof. vm_compute. reflexivity. Qed.
Example live_next_lap_no6 : rbad (fst (live_run_ false exNextLap 1 40 [1;1;0])) <> None. Proof. vm_compute. discriminate. Qed.
Example live_again : tl_ exAgain 40 [] = (true, true, true, (mkRes None 2 0, false)). Proof. vm_compute. reflexivity. Qed.
Example live_early : tl_ exEarly 40 [] = (true, true, true, (mkRes None 1 0, false)). Proof. vm_compute. reflexivity. Qed.
Example live_rec : tl_ exRec 12 [0;0;0;0;0] = (true, true, true, (mkRes None 1 0, false)). Proof. vm_compute. reflexivity. Qed.

