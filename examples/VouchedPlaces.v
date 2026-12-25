(** VouchedPlaces.v -- what M.4.5.5 vouches for, by example.  Every programme here is well formed and, unless said, accepted by the rule.
    - [fields]: two exclusive references made from one [%], to two fields behind it, used in turn;
    - [fresh]: storage where no object lies, first written with another type than the one that its [%] reference names;
    - [plain2], [ring]: exclusive references without [mut] may lie over one another, and a way may come back to a cell;
    - reinterpretations of a managed reference: a reference made from the address, whatever its place ([reint]); so it is vouched for only while
      no exclusive reference that is still used lies over it. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace TraceSem Honest TraceTests Prefix TableSample.
Import ListNotations.
#[local] Existing Instance table0.
Definition root (b:list stmt) : prog := [mkFn 1 [] None (Some []) b].
Definition tN := TSt sN. Definition rN := TRef KR sN. Definition mN := TRef KM sN. Definition xN := TRef KX sN. Definition nN := TRef KN sN.
Definition iX := TRef KX sInt.
Definition judged (p:prog) : bool * option (nat*nat) := (wf p 1, check_module p no_dtor 1).
(** the run with the choices [c]: honest, the exclusive half of safety, stopped where a vouched place is not of its type *)
Definition ran (p:prog) (c:list nat) : bool * bool * bool :=
  let t := tr_of p 1 40 c in (honest_b p 1 40 c, S2_b t (vuses t), prem_b p 1 40 c).

(* ---------- two fields behind one `%` ---------- *)
(** [let a = $mut p.0; let b = $mut p.1;] for a [p: %N] *)
Definition fields : prog := root [SDecl 1 rN; SRaw 1 sN; SDecl 2 (TRef KR sInt); SUnm 2 1; SDecl 3 iX; SMng 3 KX 2;
  SUnm 2 1; SDecl 5 iX; SMng 5 KX 2; SSetk (PThru 3 []); SSetk (PThru 5 []); SSetk (PThru 3 [])].
(** the runs here have fewer than 40 events, so [firstn 40] is the whole run.  The object behind [p] is 6; the casts take its field 0, then its field 1 *)
Definition two : list nat := [0; 4;1;0; 4;1;1].
Example fields_accepted : judged fields = (true, None). Proof. vm_compute. reflexivity. Qed.
Example fields_ran : ran fields two = (true, true, false). Proof. vm_compute. reflexivity. Qed.
Theorem fields_safe : safe_tr (firstn 40 (tr_of fields 1 40 two)).
Proof. apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|].
  apply honest_ok; vm_compute; reflexivity. Qed.
(** both casts take the field 0: the two overlap, and the run is not vouched for *)
Example fields_same : ran fields [0; 4;1;0; 4;1;0] = (false, false, false). Proof. vm_compute. reflexivity. Qed.

(* ---------- storage where no object lies ---------- *)
Definition fresh : prog := root [SObj 8 tN; SDecl 6 mN; SRef 6 KM (PObj 8 []); SDecl 1 (TRef KR sSub); SRaw 1 sSub; SDecl 2 rN; SUnm 2 1;
  SRPut 2 [3] 6; SDecl 3 mN; SMng 3 KM 2; SDecl 7 mN; SLoad 7 (PThru 3 [3]); SSetk (PThru 7 [0])].
Example fresh_accepted : judged fresh = (true, None). Proof. vm_compute. reflexivity. Qed.
(** the storage is written as a struct N *)
Example fresh_ran : ran fresh [1] = (true, true, false). Proof. vm_compute. reflexivity. Qed.
Theorem fresh_safe : safe_tr (firstn 40 (tr_of fresh 1 40 [1])).
Proof. apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|].
  apply honest_ok; vm_compute; reflexivity. Qed.
(** an object of another type lies there: the write is not vouched for, and the run stops *)
Example fresh_other : ran fresh [2] = (true, true, true). Proof. vm_compute. reflexivity. Qed.

(* ---------- exclusive without `mut` ---------- *)
Definition plain2 (k:kd) : prog := root [SDecl 1 rN; SRaw 1 sN; SDecl 3 nN; SMng 3 KN 1; SDecl 4 (TRef k sN); SMng 4 k 1;
  SRead (PThru 3 [0]); SRead (PThru 4 [0]); SRead (PThru 3 [0])].
Example plain2_accepted : map (fun k => judged (plain2 k)) [KN; KS; KM; KX] = repeat (true, None) 4. Proof. vm_compute. reflexivity. Qed.
(** a `$` beside a `$` or a `&` is vouched for, beside what permits stores it is not *)
Example plain2_ran : map (fun k => ran (plain2 k) []) [KN; KS; KM; KX] = [(true,true,false); (true,true,false); (false,true,false); (false,true,false)].
Proof. vm_compute. reflexivity. Qed.
Theorem plain2_safe : safe_tr (firstn 40 (tr_of (plain2 KN) 1 40 [])).
Proof. apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|].
  apply honest_ok; vm_compute; reflexivity. Qed.
(** a `$` made from a name is exclusive for the rule: no store, and no other reference, while it is still used; no store goes through it *)
Definition named_ (l:list stmt) : prog := root ([SObj 1 tN; SDecl 3 nN; SRef 3 KN (PObj 1 [])] ++ l ++ [SRead (PThru 3 [0])]).
Example named_judged : map judged [named_ []; named_ [SSetk (PObj 1 [0])]; named_ [SDecl 4 (TRef KS sN); SRef 4 KS (PObj 1 [])]; named_ [SSetk (PThru 3 [0])]]
  = [(true, None); (true, Some (1,2)); (true, Some (1,2)); (false, None)].
Proof. vm_compute. reflexivity. Qed.
(** a node whose field 1 holds a `$` to itself, read by the way [**n]: at the second load the cell gives a reference of its own *)
Definition ring : prog := root [SDecl 1 (TRef KR 51); SRaw 1 51; SDecl 2 (TRef KN 51); SMng 2 KN 1; SRPut 1 [1] 2; SDecl 3 (TRef KN 51); SMng 3 KN 1;
  SRead (PCell (PCell (PThru 3 [1]) [1]) [0]); SRead (PThru 3 [0])].
Example ring_accepted : judged ring = (true, None). Proof. vm_compute. reflexivity. Qed.
Example ring_ran : ran ring [] = (true, true, false). Proof. vm_compute. reflexivity. Qed.
Theorem ring_safe : safe_tr (firstn 40 (tr_of ring 1 40 [])).
Proof. apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|].
  apply honest_ok; vm_compute; reflexivity. Qed.
(** the same with `$mut` is not vouched for *)
Definition ringx : prog := root [SDecl 1 (TRef KR 51); SRaw 1 51; SDecl 2 (TRef KX 51); SMng 2 KX 1; SRPut 1 [2] 2; SDecl 3 (TRef KX 51); SMng 3 KX 1;
  SRead (PCell (PCell (PThru 3 [2]) [2]) [0]); SRead (PThru 3 [0])].
Example ringx_ran : (judged ringx, ran ringx []) = ((true, None), (false, true, false)). Proof. vm_compute. reflexivity. Qed.

(** what is made after the second pass over a cell is made from the references read before it as well.  [n] is 5; the cell gives 6 at the first pass
    and 9 at the second; the [&] made at 10 goes on from 9 *)
Definition ring_ref : prog := root [SDecl 1 (TRef KR 51); SRaw 1 51; SDecl 2 (TRef KN 51); SMng 2 KN 1; SRPut 1 [1] 2; SDecl 3 (TRef KN 51); SMng 3 KN 1;
  SDecl 4 (TRef KS sInt); SRef 4 KS (PCell (PCell (PThru 3 [1]) [1]) [0]); SRead (PThru 4 [])].
Example ring_ref_ran : (judged ring_ref, ran ring_ref []) = ((true, None), (true, true, false)). Proof. vm_compute. reflexivity. Qed.
Example ring_ref_made : let t := tr_of ring_ref 1 40 [] in
  map (fun k => (k, via t k, made t k)) (filter (fun k => match lc t k with Some _ => true | None => false end) (seq 0 (length t))) = [(10, [9], [9; 6; 5])].
Proof. vm_compute. reflexivity. Qed.

(* ---------- reinterpretation of a managed reference ---------- *)
(** [let w = airside { r as! k _ };] with the referent type [d], for a [r] whose referent type is [c]: the reference as a [%], this as a [%] of the other
    type, and a managed reference made from it.  The choices of the run say which place it is *)
Definition reint (r:nat) (c d:ty) (t u w:nat) (k:kd) : list stmt :=
  let sr := fun ty => match ty with TSt s => s | _ => sInt end in
  [SDecl t (TRef KR (sr c)); SUnm t r; SDecl u (TRef KR (sr d)); SUnm u t; SDecl w (TRef k (sr d)); SMng w k u].
Definition with_p (a b:list stmt) : prog := root ([SObj 1 tN; SDecl 2 xN; SRef 2 KX (PObj 1 []); SBlk a] ++ b).
Definition p_used : stmt := SSetk (PThru 2 [1]).
(** a result that reaches further: [let r = $mut p.0; let w = r as! $mut N; a]; [b] comes after the block *)
Definition wide_ (a b:list stmt) : prog := with_p ([SDecl 3 iX; SRef 3 KX (PThru 2 [0])] ++ reint 3 TInt tN 4 5 6 KX ++ a) b.
Definition whole : list nat := [0;4;0].
Definition w_used : stmt := SSetk (PThru 6 [1]).
Example wide_accepted : map (fun x => judged (wide_ (fst x) (snd x))) [([p_used; w_used], []); ([w_used], [p_used]); ([w_used], [])] = repeat (true, None) 3.
Proof. vm_compute. reflexivity. Qed.
(** vouched for only where [p] is used no more *)
Example wide_ran : map (fun x => ran (wide_ (fst x) (snd x)) whole) [([p_used; w_used], []); ([w_used], [p_used]); ([w_used], [])]
  = [(false, false, false); (false, false, false); (true, true, false)].
Proof. vm_compute. reflexivity. Qed.
Theorem wide_last_safe : safe_tr (firstn 40 (tr_of (wide_ [w_used] []) 1 40 whole)).
Proof. apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|]. apply honest_ok; vm_compute; reflexivity. Qed.
(** by way of a reference made from [w], and after a transfer of [w] *)
Example wide_laundered : map (fun a => (judged (wide_ a []), ran (wide_ a []) whole))
    [[SDecl 7 iX; SRef 7 KX (PThru 6 [1]); p_used; SSetk (PThru 7 [])]; [SDecl 7 xN; SCopy 7 6; p_used; SSetk (PThru 7 [1])]]
  = repeat ((true, None), (false, false, false)) 2.
Proof. vm_compute. reflexivity. Qed.
(** the first field: [let w = p as! $mut si4;], vouched for where [p] is used no more *)
Definition first_ (b:list stmt) : prog := with_p (reint 2 tN TInt 4 5 6 KX ++ [SSetk (PThru 6 [])]) b.
Example first_ran : map (fun b => (judged (first_ b), ran (first_ b) [0;4;1;0])) [[]; [p_used]] = [((true, None), (true, true, false)); ((true, None), (false, false, false))].
Proof. vm_compute. reflexivity. Qed.
(** [mut] gained: [z] and [y] are a [$] and a [&] made from one [%], [m = y as! &mut N] *)
Definition gain (l:list stmt) : prog := root ([SDecl 1 rN; SRaw 1 sN; SDecl 2 nN; SMng 2 KN 1; SDecl 3 (TRef KS sN); SMng 3 KS 1] ++ l ++ [SRead (PThru 2 [0])]).
Example gain_ran : map (fun l => (judged (gain l), ran (gain l) [])) [[SRead (PThru 3 [0])]; reint 3 tN tN 4 5 6 KM ++ [SSetk (PThru 6 [0])]]
  = [((true, None), (true, true, false)); ((true, None), (false, false, false))].
Proof. vm_compute. reflexivity. Qed.
(** shared to exclusive: [let s = &p.0; let w = s as! $mut si4; *w = _; read *s;] *)
Definition unshare (o:Syntax.place) (b:list stmt) : prog := with_p ([SDecl 3 (TRef KS sInt); SRef 3 KS o] ++ reint 3 TInt TInt 4 5 6 KX ++ [SSetk (PThru 6 []); SRead (PThru 3 [])]) b.
(** where [s] is still used, so is the [p] that it is made from; from [x] by name it is made from no reference *)
Example unshare_ran : (judged (unshare (PThru 2 [0]) []), ran (unshare (PThru 2 [0]) []) []) = ((true, None), (false, false, false)).
Proof. vm_compute. reflexivity. Qed.
Definition unshare_x : prog := root ([SObj 1 tN; SDecl 3 (TRef KS sInt); SRef 3 KS (PObj 1 [0])] ++ reint 3 TInt TInt 4 5 6 KX ++ [SSetk (PThru 6 []); SRead (PThru 3 [])]).
Example unshare_x_ran : (judged unshare_x, ran unshare_x []) = ((true, None), (true, true, false)).
Proof. vm_compute. reflexivity. Qed.
(** a subroutine that hides the reinterpretation behind an empty [routes] *)
Definition hidden_ (a:list stmt) : prog := with_p ([SDecl 3 iX; SRef 3 KX (PThru 2 [0]); SDecl 6 xN; SCall [6] 2 [3]] ++ a) []
  ++ [mkFn 2 [(10, iX)] (Some xN) (Some []) (reint 10 TInt tN 4 5 6 KX ++ [SRet [6]])].
Example hidden_ran : map (fun a => (judged (hidden_ a), ran (hidden_ a) whole)) [[p_used; w_used]; [w_used]]
  = [((true, None), (false, false, false)); ((true, None), (true, true, false))].
Proof. vm_compute. reflexivity. Qed.

(** [let r = $mut p.0; let w = r as! $mut N; p.1 = _; w.1 = _;]: the store by way of [p] overlaps the referent of [w], which is used after it; so the
    execution is not vouched for *)
#[local] Abbreviation wt := (firstn 9 (tr_of (wide_ [p_used; w_used] []) 1 40 whole)).
Theorem wider_not_safe : ~ S2 wt (vuses wt).
Proof. intro H. destruct (H 6 7 (3, [Dr; F 1]) KWrite (6, [1]) [0]) as (u & r & Q & C); try (vm_compute; reflexivity).
  - exists 8, 6. split; [lia|]. split; [vm_compute; lia|]. split; [left; vm_compute; left; reflexivity|constructor].
  - vm_compute. left. reflexivity.
  - injection Q as <- <-. inversion C as [|a t b B]; subst. vm_compute in B. discriminate B. Qed.
Theorem wider_not_vouched : ~ honest_tr wt.
Proof. intro H. refine (wider_not_safe (proj1 (prefix_soundness (wide_ [p_used; w_used] []) 1 40 whole 9 _ _ H))); vm_compute; reflexivity. Qed.
