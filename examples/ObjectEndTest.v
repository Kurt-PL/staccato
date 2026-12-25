(** ObjectEndTest.v -- computed test of [ObjectEndLog.H_close] (its second clause: only ends after which something is read through).  Codes: 1 the first
    clause (a by-name making on an ended object: even, not static, before the end); 2 no entry past the end; 3 an event between the end and the entry
    that reads through and is no conversion into a variable named at the entry; 4 the block of an object is not left at the entry.  [] : no counterexample. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax.
From Staccato Require Import Syntax Sem Rule Wf CallContract Trace TraceSem UnfoldedFacts LoggedRun GhostTraceRel RuleExamples.
Import ListNotations.
From Staccato Require Import TableSample.
#[local] Existing Instance table0.

Definition named_var (x:lentry) (c:nat) : bool :=
  existsb (fun fm => existsb (fun p => Nat.eqb c (snd p) && match alook (ev (snd (fst fm))) (fst p) with Some (VRef _ _ _ _) => true | _ => false end)
                             (snd fm)) (combine (efr x) (evms x)).
Definition bos (w:facts) (f v:nat) : list nat :=
  flat_map (fun c => if hid_eqb (chid c) (HObj f v) then match chi_blk c with inl i => [i] | inr _ => [] end else []) (fC w).
Definition quiet_b (full:trace) (x:lentry) (m:nat) : bool :=
  match derefs full m with
  | [] => true
  | _ => match nth_error full m with
         | Some (EMake (d,[]) _ _) => Nat.odd d && named_var x (Nat.div2 d) &&
             match look (tmem (firstn (en x) full)) (d,[]) with Some u => Nat.eqb u m | None => false end
         | _ => false end end.
Definition close_codes (P:prog) (entry fuel:nat) (chs:list nat) : list nat :=
  let Q := res_prog P in
  match find_fn Q entry with
  | None => []
  | Some m => let w := facts_u Q no_dtor fuel m in
      let '(_, g, L0) := urun Q entry fuel chs in
      let L := rev L0 in let full := rev (evs g) in let sn := snum_prog Q in
      let idx := seq 0 (length full) in
      flat_map (fun i => match nth_error full i with
        | Some (EEnd o) =>
            (* clause 1 *)
            flat_map (fun r => match nth_error full r with
                        | Some (EMake _ src _) => if Trace.names (snd src) && Nat.eqb (fst src) o
                                                  then if Nat.even o && Nat.ltb (2 + sn) (Nat.div2 o) && Nat.ltb r i then [] else [1] else []
                        | _ => [] end) idx ++
            (if Nat.even o && Nat.ltb (2 + sn) (Nat.div2 o) &&
                existsb (fun j => match derefs full j with [] => false | _ => true end) (seq (S i) (length full - S i)) then
               let id := Nat.div2 o in
               let ok x1 := Nat.ltb i (en x1) && forallb (fun rs => forallb (fun c => negb (Nat.eqb (fst (fst c)) (vobj rs))) (tmem (firstn (en x1) full))) (esl x1) && forallb (fun m => quiet_b full x1 m) (seq (S i) (en x1 - S i)) &&
                    forallb (fun x0 => forallb (fun fe => forallb (fun vo => negb (Nat.eqb (snd vo) id) ||
                               forallb (fun bo => Nat.ltb (be (blook w bo)) (epos x1)) (bos w (fst fe) (fst vo))) (eo (snd fe))) (efr x0)) L in
               if existsb ok L then [] else if existsb (fun x1 => Nat.ltb i (en x1)) L
                  then if existsb (fun x1 => Nat.ltb i (en x1) && forallb (fun m => quiet_b full x1 m) (seq (S i) (en x1 - S i))) L then [4] else [3]
                  else [2]
             else [])
        | _ => [] end) idx
  end.
Definition ends (P:prog) (fuel:nat) (chs:list nat) : nat :=
  length (filter (fun e => match e with EEnd o => Nat.even o | _ => false end) (rev (evs (snd (fst (urun (res_prog P) 1 fuel chs)))))).

Definition T k := TRef k sN.
Definition leaf n (k:kd) := mkFn n [] (Some (T k)) None [SObj 1 N; SDecl 3 (T k); SRef 3 k (PObj 1 []); SRet [3]].
Definition mid n c (mk rk:kd) := mkFn n [] (Some (T rk)) None [SDecl 4 (T mk); SCall [4] c []; SRet [4]].
Definition one (k dk:kd) := [main_ [SDecl 2 (T dk); SCall [2] 2 []]; leaf 2 k].
Definition two (k mk rk dk:kd) := [main_ [SDecl 2 (T dk); SCall [2] 3 []]; leaf 2 k; mid 3 2 mk rk].
Definition used (k dk:kd) := [main_ [SDecl 2 (T dk); SCall [2] 2 []; SRead (PThru 2 [0])]; leaf 2 k].
Definition loop (k dk:kd) := [main_ [SDecl 2 (T dk); SLoop [SCall [2] 2 []; SRead (PThru 2 [0])]]; leaf 2 k].
Definition loopo := [main_ [SDecl 2 (T KM); SLoop [SObj 1 N; SRef 2 KM (PObj 1 [])]; SBlk [SRead (PThru 2 [0])]]].
Definition inblk (k dk:kd) := [main_ [SDecl 2 (T dk); SCall [2] 2 []];
   mkFn 2 [] (Some (T k)) None [SDecl 3 (T k); SBlk [SObj 1 N; SRef 3 k (PObj 1 []); SRet [3]]]].
Definition cexu : prog := [main_ [SDecl 2 (TRef KM sN); SCall [2] 2 []];
   mkFn 2 [] (Some (TRef KX sN)) None [SDecl 3 (TRef KX sN); SBlk [SObj 1 N; SRef 3 KX (PObj 1 []); SRet [3]]]].
(** recursion, and an early return out of nested blocks *)
Definition recur := [main_ [SObj 5 N; SDecl 2 (T KM); SCall [2] 2 []; SRead (PThru 2 [0])];
   mkFn 2 [] (Some (T KM)) None [SObj 1 N; SDecl 3 (T KX); SIf [SCall [3] 3 []] [SBlk [SObj 4 N; SRef 3 KX (PObj 4 [])]]; SRet [3]];
   mkFn 3 [] (Some (T KX)) None [SObj 6 N; SDecl 7 (T KX); SLoop [SBlk [SObj 8 N; SRef 7 KX (PObj 8 []); SIf [SRet [7]] []]];
                                 SRef 7 KX (PObj 6 []); SRet [7]]].

(** the programmes without [SIf] and [SLoop] (they take no choice: one run each), and those with *)
Definition straight : list (prog * nat) :=
  [(one KX KM, 30); (one KX KS, 30); (one KM KS, 30); (one KX KX, 30); (two KX KM KM KS, 40); (two KX KX KX KM, 40); (two KX KX KM KS, 40);
   (two KM KM KS KS, 40); (used KX KM, 30); (inblk KX KM, 40); (cexu, 40)].
Definition branching : list (prog * nat) := [(loop KX KM, 60); (loop KM KS, 60); (loopo, 60); (recur, 60)].
Fixpoint lists (n:nat) : list (list nat) := match n with 0 => [[]] | S k => flat_map (fun l => [0 :: l; 1 :: l]) (lists k) end.
(** (well formed, the codes found over the choice lists [css]) *)
Definition found (css:list (list nat)) (p:prog * nat) : bool * list nat :=
  (wf (fst p) 1, nodup Nat.eq_dec (flat_map (fun chs => close_codes (fst p) 1 (snd p) chs) css)).
(** the most ends of objects of blocks in a run: the test is about something *)
Definition most (css:list (list nat)) (p:prog * nat) : nat := fold_left (fun a chs => Nat.max a (ends (fst p) (snd p) chs)) css 0.

Example straight_found : map (found [[]]) straight = repeat (true, []) 11.
Proof. vm_cast_no_check (eq_refl (repeat (true, @nil nat) 11)). Qed.
Example straight_ends : map (most [[]]) straight = [1;1;1;1;1;1;1;1;1;1;1].
Proof. vm_cast_no_check (eq_refl [1;1;1;1;1;1;1;1;1;1;1]). Qed.
Example branching_found : map (found (lists 4)) branching = repeat (true, []) 4.
Proof. vm_cast_no_check (eq_refl (repeat (true, @nil nat) 4)). Qed.
Example branching_ends : map (most (lists 4)) branching = [1;1;4;4].
Proof. vm_cast_no_check (eq_refl [1;1;4;4]). Qed.

(** a wrong variant: no exception for the conversion at the return ([quiet_b] := nothing is read through at all).  It fails on [cexu]. *)
Definition wrong_b (P:prog) (entry fuel:nat) (chs:list nat) : bool :=
  let Q := res_prog P in
  match find_fn Q entry with
  | None => false
  | Some m => let w := facts_u Q no_dtor fuel m in
      let '(_, g, L0) := urun Q entry fuel chs in
      let L := rev L0 in let full := rev (evs g) in let sn := snum_prog Q in
      let dr j := match derefs full j with [] => false | _ => true end in
      existsb (fun i => match nth_error full i with
        | Some (EEnd o) =>
            Nat.even o && Nat.ltb (2 + sn) (Nat.div2 o) && existsb dr (seq (S i) (length full - S i)) &&
            negb (existsb (fun x1 => Nat.ltb i (en x1) &&
              forallb (fun rs => forallb (fun c => negb (Nat.eqb (fst (fst c)) (vobj rs))) (tmem (firstn (en x1) full))) (esl x1) &&
              negb (existsb dr (seq (S i) (en x1 - S i)))) L)
        | _ => false end) (seq 0 (length full))
  end.
(** the exception for that conversion is needed *)
Example cexu_needs_exception : wrong_b cexu 1 40 [] = true /\ close_codes cexu 1 40 [] = [].
Proof. split; [vm_cast_no_check (eq_refl true)|vm_cast_no_check (eq_refl (@nil nat))]. Qed.
