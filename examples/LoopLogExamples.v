(** LoopLogExamples.v -- the fact about the log in [LoopInduction], checked by computation on examples: the premise of the lap case occurs, and the wrong variant
    (positions never go back) fails; between every such pair there is the exit of a lap. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax.
From Staccato Require Import Syntax Sem Lower Rule Check CallContract Wf UnfoldedFacts Trace TraceSem LoggedRun RuleExamples LiveTokens ScopeSurvivors LivenessExamples ScopeExamples.
Import ListNotations.
From Staccato Require Import TableSample.
#[local] Existing Instance table0.
(** the pairs (older, newer) with more events at the newer one and a position that is not larger, where the older one's segment makes a
    reference: the premises of [Lapped] as [LoopLemma.h_lap] uses it.  The log is oldest first; [n0] = the events before the older one *)
Definition makes (e:event) : bool := match e with EMake _ _ _ => true | _ => false end.
Fixpoint backs (t:trace) (n0:nat) (L:list lentry) : list (lentry * lentry * ulog) :=
  match L with
  | [] => []
  | u :: r => let fix go (l M:ulog) := match l with [] => []
                  | v :: l' => (if Nat.ltb (en u) (en v) && Nat.leb (epos v) (epos u) then [(u,v,M)] else []) ++ go l' (v :: M) end in
              (if existsb makes (firstn (en u - n0) (skipn n0 t)) then go r [u] else []) ++ backs t (en u) r
  end.
Definition loops (w:facts) : list (nat*nat) := map (fun p => (bs (snd p), be (snd p))) (filter (fun p => bloop (blook w (fst p))) (fblk w)).
Definition between_ok (w:facts) (x:lentry*lentry*ulog) : bool :=
  let '(u,v,M) := x in
  existsb (fun l => let '(s,e) := l in Nat.leb s (epos v) && Nat.leb (epos u) (S e) && existsb (fun z => Nat.eqb (epos z) (S e)) M) (loops w).
(** (the number of such pairs, is each one covered) *)
Definition lap_test (P:prog) (fuel:nat) (chs:list nat) : nat * bool :=
  let Q := res_prog P in
  match find_fn Q 1 with
  | None => (0, false)
  | Some m => let w := facts_u Q no_dtor fuel m in
      let b := backs (rev (evs (snd (fst (urun Q 1 fuel chs))))) 0 (log_of Q 1 fuel chs) in (length b, forallb (between_ok w) b)
  end.
Definition positive (x:nat*bool) : bool := Nat.ltb 0 (fst x) && snd x.
Example lap_next : positive (lap_test exNextLap 40 [1;1;0]) = true. Proof. vm_compute. reflexivity. Qed.
Example lap_decl : positive (lap_test exLapDecl 40 [1;1;0]) = true. Proof. vm_compute. reflexivity. Qed.
(** nested loops, a call in a loop, an early exit, a recursive call in a loop *)
Definition exNest := [main_ [SObj 1 N; SDecl 2 mN; SLoop [SDecl 3 mN; SRef 3 KM (PObj 1 []); SLoop [SBlk [SRef 2 KM (PObj 1 []); SRead (PThru 2 [0])]];
                                                           SCall [] 2 [3]]; SRead (PObj 1 [0])];
                     mkFn 2 [(1, mN)] None None [SLoop [SIf [SRead (PThru 1 [0])] [SBlk [SCall [] 2 [1]]]]]].
Example lap_nest : positive (lap_test exNest 14 [1;1;1;0;0;1;1;0;0;0;1;0;0;0]) = true. Proof. vm_compute. reflexivity. Qed.
(** the wrong variant: that no position goes back *)
Example no_back_false : fst (lap_test exNest 14 [1;1;1;0;0;1;1;0;0;0;1;0;0;0]) <> 0. Proof. vm_compute. discriminate. Qed.
