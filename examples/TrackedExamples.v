(** TrackedExamples.v -- tracked types (specification §8.1.1): "A managed reference type is tracked, and so is each type from which one is reached
    through constituents (§8.7), the type arguments of composite types, and, from a composite type on, the referent types of unmanaged
    references."  A type parameter stands for a type with a managed reference constituent (§8.1.1).  A struct that is tracked and has no managed
    constituent is read with one more field, a [&] to struct 0, last (MAP.md).  The rule is unchanged: a programme [p b] is read with that field
    where [b] is [true] and without it where [false].  All by computation.

    The table:
      0   N      {}                          the referent of literals and of the added field
      20  Slot   {0: &si4}                   the storage of the elements of a [vec[&si4]]
      21  SlotX  {0: $mut si4}
      22  SlotV  {0: &si4, 2: &N}            the storage of a [vec[vec[&si4]]]: an element's own element, and its added field
      30  Vec    {2: %Slot,  4: &N}          [struct vec[T] { data: %mut T }] at [&si4]
      31  VecX   {2: %SlotX, 4: &N}          at [$mut si4]
      32  VecV   {2: %SlotV, 4: &N}          at [vec[&si4]]
      33  VecI   {2: %si4}                   at [si4]: not tracked
      34  VecG   {2: %si4, 4: &N}            the code of [vec[T]] at a plain argument, as a generic declaration gives it
      35  Regs   {0: %si4, 2: %si4}          plain firmware data
      36  VecB   {2: %si4, 4: &N}            [struct vec[T] { data: %mut ui1 }] at [&si4]: tracked by its type argument alone
      37  Rows   {2: %38, 4: &N}             [struct { rows: %mut %mut &si4 }]; 39 without the added field
      38  RowPtr {0: %Slot}                  what the outer [%] is to: a [%mut &si4]
      42  Slot[T] {}                         [struct slot[T] { full: ui1, store: [uaddr; 8] }]: no reference constituent
      43  the same with the added [&]        at a tracked argument, [slot[&si4]]
      44  the same with an added [%]         at a reference-bearing argument that is not tracked, [slot[%ui1]]
    The static objects: 1 has the type 40, 2 to 4 the types 42 to 44, 5 is an int, 6 is [Regs], 7 and 8 are [&si4].
      40  Vec, 41 VecX without the added field: the reading of the text as it was
    Fields are numbered 0, 2, 4. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Lower Rule Check Wf CallContract Trace TraceSem Honest NoPercent TraceTests Statements Prefix.
Import ListNotations.

Definition iS := TRef KS sInt. Definition iM := TRef KM sInt. Definition iX := TRef KX sInt.
Definition litR := TRef KS 0.

Definition fk (s f:nat) : option ty :=
  match s, f with
  | 20, 0 => Some (TRef KS sInt) | 21, 0 => Some (TRef KX sInt)
  | 22, 0 => Some (TRef KS sInt) | 22, 2 => Some (TRef KS 0)
  | 40, 2 => Some (TRef KR 20) | 41, 2 => Some (TRef KR 21)
  | 30, 2 => Some (TRef KR 20) | 30, 4 => Some (TRef KS 0)
  | 31, 2 => Some (TRef KR 21) | 31, 4 => Some (TRef KS 0)
  | 32, 2 => Some (TRef KR 22) | 32, 4 => Some (TRef KS 0)
  | 33, 2 => Some (TRef KR sInt)
  | 43, 4 => Some (TRef KS 0) | 44, 4 => Some (TRef KR sInt)
  | 34, 2 => Some (TRef KR sInt) | 34, 4 => Some (TRef KS 0)
  | 36, 2 => Some (TRef KR sInt) | 36, 4 => Some (TRef KS 0)
  | 37, 2 => Some (TRef KR 38) | 37, 4 => Some (TRef KS 0) | 38, 0 => Some (TRef KR 20) | 39, 2 => Some (TRef KR 38)
  | 35, 0 => Some (TRef KR sInt) | 35, 2 => Some (TRef KR sInt)
  | _, _ => None end.
Definition namesk (s:nat) : list nat := [0; 2; 4].
Lemma fk_ref : forall s f t, fk s f = Some t -> (f = 0 \/ f = 2 \/ f = 4) /\ s <> sInt /\ (exists k c, t = TRef k c) /\ (s = 0 -> False).
Proof. intros s f t H. unfold fk in H.
  do 45 (try (destruct s as [|s]; [do 5 (try (destruct f as [|f]; [try discriminate H; injection H as <-; (split; [lia|split; [unfold sInt; lia|split; [eauto|lia]]])|])); discriminate H|])).
  discriminate H. Qed.
Lemma tk_names : forall s f t, fk s f = Some t -> In (if is_elf f then fE else f) (namesk s).
Proof. intros s f t H. destruct (fk_ref _ _ _ H) as ([->|[->| ->]] & _); cbn; tauto. Qed.
Lemma tk_elem : forall s f, is_elf f = true -> fk s f = fk s fE.
Proof. intros s f E.
  assert (N : forall g, is_elf g = true -> fk s g = None).
  { intros g G. destruct (fk s g) as [t|] eqn:H; [|reflexivity]. destruct (fk_ref _ _ _ H) as ([->|[->| ->]] & _); discriminate G. }
  rewrite (N f E), (N fE eq_refl). reflexivity. Qed.
Lemma tk_nest : forall s f c, fk s f = Some (TSt c) -> 0 < 0.
Proof. intros s f c H. destruct (fk_ref _ _ _ H) as (_ & _ & (k & d & Q) & _). discriminate Q. Qed.
Lemma tk_int : forall f, fk sInt f = None.
Proof. intros f. destruct (fk sInt f) as [t|] eqn:H; [|reflexivity]. destruct (fk_ref _ _ _ H) as (_ & N & _). destruct (N eq_refl). Qed.
Lemma tk_cell : excl_g (members_of fk namesk) (fun _ => 0) sN = false.
Proof. vm_compute. reflexivity. Qed.
#[export] Instance tablek : Table := {| tfield := fk; tnames := namesk; trank := fun _ => 0;
  tstat := fun k => match k with 1 => TSt 40 | 2 => TSt 42 | 3 => TSt 43 | 4 => TSt 44 | 5 => TInt | 6 => TSt 35 | 7 | 8 => TRef KS sInt | _ => TSt 30 end;
  t_names := tk_names; t_elem := tk_elem; t_nest := tk_nest; t_cell := tk_cell; t_int := tk_int; tlay := Trace.no_layout |}.

Definition main_ (b:list stmt) : fn := mkFn 1 [] None (Some []) b.
Definition refused (P:prog) : Prop := wf P 1 = true /\ check_module P no_dtor 1 <> None.
Definition accepted (P:prog) : Prop := wf P 1 = true /\ check_module P no_dtor 1 = None.
(** accepted, the run goes to its end and is honest *)
Definition accepted_run (P:prog) : Prop := accepted P /\ fst (run P 1 80 []) <> None /\ honest P 1 80 [].
Ltac ref_ := split; [vm_compute; reflexivity|vm_compute; discriminate].
Ltac acc_ := split; vm_compute; reflexivity.
Ltac run_ := split; [acc_|split; [vm_compute; discriminate|apply honest_ok; vm_compute; reflexivity]].

(* ====================== the library: its bodies go through [%]; its author writes the routes ====================== *)
(** [b]: with the added field.  A value is written as its leaves, the added one last *)
Definition ph {A} (b:bool) (x:A) : list A := if b then [x] else [].
Definition vc (b:bool) : nat := if b then 30 else 40.
Definition vx (b:bool) : nat := if b then 31 else 41.
(** [vec::new() -> vec[T]] *)
Definition new_ (n code slot:nat) (b:bool) : fn := mkFn n [] (Some (TSt code)) None
  ([SDecl 10 (TRef KR slot); SRaw 10 slot] ++ (if b then [SDecl 11 litR; SLit 11] else []) ++ [SRet (10 :: ph b 11)]).
(** [fn push($mut self, val: T) routes(val -> *self)] *)
Definition push_ (n code slot:nat) (k:kd) : fn := mkFn n [(5,TRef KM code); (6,TRef k sInt)] None (Some [(SlP 6 0, SlP 5 1)])
  [SDecl 7 (TRef KR slot); SLoad 7 (PThru 5 [2]); SRPut 7 [0] 6].
(** [fn get(&self) -> &T], [fn pop($mut self) -> T] *)
Definition get_ (n code slot:nat) (self k:kd) : fn := mkFn n [(5,TRef self code)] (Some (TRef k sInt)) None
  [SDecl 7 (TRef KR slot); SLoad 7 (PThru 5 [2]); SDecl 8 (TRef k sInt); SRTake 8 k 7 [0]; SRet [8]].
(** [fn make(x: T) -> vec[T] routes(x -> return)], written with [%] alone *)
Definition make_ (n:nat) (b:bool) : fn := mkFn n [(6,iS)] (Some (TSt (vc b))) (Some [(SlP 6 0, SlRet 0)])
  ([SDecl 10 (TRef KR 20); SRaw 10 20; SRPut 10 [0] 6] ++ (if b then [SDecl 11 litR; SLit 11] else []) ++ [SRet (10 :: ph b 11)]).
(** [fn iter(&self) -> cursor[T] routes(self -> return)]; the cursor holds a [%] *)
Definition iter_ (n:nat) (b:bool) : fn := mkFn n [(5,TRef KS (vc b))] (Some (TSt (vc b))) (Some [(SlP 5 0, SlRet 0); (SlP 5 1, SlRet 0); (SlP 5 2, SlRet 0)])
  ([SDecl 7 (TRef KR 20); SLoad 7 (PThru 5 [2])] ++ (if b then [SDecl 8 litR; SLoad 8 (PThru 5 [4])] else []) ++ [SRet (7 :: ph b 8)]).

Definition lib (b:bool) : list fn :=
  [new_ 2 (vc b) 20 b; push_ 3 (vc b) 20 KS; get_ 4 (vc b) 20 KS KS; make_ 5 b; iter_ 6 b; new_ 7 (vx b) 21 b; push_ 8 (vx b) 21 KX; get_ 9 (vx b) 21 KM KX].

(* ---------- the user's operations, without [%] ---------- *)
(** [let o = vec::new()]: the leaves are received into [t], [u] and stored *)
Definition let_new (b:bool) (f code slot o t u:nat) : list stmt :=
  [SObj o (TSt code); SDecl t (TSt code)] ++ (if b then [SDecl u litR] else []) ++ [SCall (t :: ph b u) f []; SStore (PObj o [2]) t] ++ (if b then [SStore (PObj o [4]) u] else []).
(** [o2 = o1] *)
Definition move_ (b:bool) (slot o2 o1 t u:nat) : list stmt :=
  [SDecl t (TRef KR slot); SLoad t (PObj o1 [2]); SStore (PObj o2 [2]) t] ++ (if b then [SDecl u litR; SLoad u (PObj o1 [4]); SStore (PObj o2 [4]) u] else []).
Definition call_push (f code o w r:nat) : list stmt := [SBlk [SDecl r (TRef KM code); SRef r KM (PObj o []); SCall [] f [r;w]]].
Definition call_get (f code o p r:nat) : list stmt := [SDecl r (TRef KS code); SRef r KS (PObj o []); SDecl p iS; SCall [p] f [r]].

(* ====================== 1. the three programmes ====================== *)
(** [let mut w = vec::new(); { let x = 1; let mut v = vec::new(); v.push(&x); w = v; } *w.get()] *)
Definition p_move (b:bool) : prog := main_ (let_new b 2 (vc b) 20 20 30 31 ++
  [SBlk ([SObj 1 (TSt sInt)] ++ let_new b 2 (vc b) 20 21 32 33 ++ [SDecl 3 iS; SRef 3 KS (PObj 1 [])] ++ call_push 3 (vc b) 21 3 34 ++ move_ b 20 20 21 35 36)]
  ++ call_get 4 (vc b) 20 41 40 ++ [SRead (PThru 41 [])]) :: lib b.
Theorem move_refused : refused (p_move true). Proof. ref_. Qed.
(** without the added field, which is the reading of the text as it was, it is accepted and its run reads an object that has ended *)
Example move_was_accepted : accepted (p_move false) /\ Sem.dang (snd (run (p_move false) 1 80 [])) = true. Proof. split; [acc_|vm_compute; reflexivity]. Qed.

(** [w = make(&x)], [x] local: the route [x -> return] reaches the caller only through a value of a tracked type *)
Definition p_make (b:bool) : prog := main_ (let_new b 2 (vc b) 20 20 30 31 ++
  [SBlk ([SObj 1 (TSt sInt); SDecl 3 iS; SRef 3 KS (PObj 1 []); SDecl 32 (TSt (vc b))] ++ (if b then [SDecl 33 litR] else []) ++
         [SCall (32 :: ph b 33) 5 [3]; SStore (PObj 20 [2]) 32] ++ (if b then [SStore (PObj 20 [4]) 33] else []))]
  ++ call_get 4 (vc b) 20 41 40 ++ [SRead (PThru 41 [])]) :: lib b.
Theorem make_refused : refused (p_make true). Proof. ref_. Qed.
Example make_was_accepted : accepted (p_make false) /\ Sem.dang (snd (run (p_make false) 1 80 [])) = true. Proof. split; [acc_|vm_compute; reflexivity]. Qed.

(** two exclusive references to one object out of a [vec[$mut si4]] that was moved *)
Definition p_excl (b:bool) : prog := main_ ([SObj 1 (TSt sInt)] ++ let_new b 7 (vx b) 21 21 30 31 ++
  [SBlk (let_new b 7 (vx b) 21 20 32 33 ++ [SDecl 3 iX; SRef 3 KX (PObj 1 [])] ++ call_push 8 (vx b) 20 3 34 ++ move_ b 21 21 20 35 36)]
  ++ [SDecl 4 iX; SRef 4 KX (PObj 1 []); SDecl 41 (TRef KM (vx b)); SRef 41 KM (PObj 21 []); SDecl 5 iX; SCall [5] 9 [41]; SSetk (PThru 4 []); SSetk (PThru 5 [])]) :: lib b.
Theorem excl_refused : refused (p_excl true). Proof. ref_. Qed.
Example excl_was_accepted : accepted (p_excl false) /\ honest_b (p_excl false) 1 80 [] = false. Proof. split; [acc_|vm_compute; reflexivity]. Qed.

(** [let it = v.iter(); let e = $mut v; use it] *)
Definition p_iter (b:bool) : prog := main_ (let_new b 2 (vc b) 20 20 30 31 ++ [SObj 21 (TSt (vc b));
  SBlk ([SDecl 33 (TRef KS (vc b)); SRef 33 KS (PObj 20 []); SDecl 34 (TSt (vc b))] ++ (if b then [SDecl 35 litR] else []) ++
        [SCall (34 :: ph b 35) 6 [33]; SStore (PObj 21 [2]) 34] ++ (if b then [SStore (PObj 21 [4]) 35] else []));
  SDecl 36 (TRef KX (vc b)); SRef 36 KX (PObj 20 []); SDecl 37 (TRef KS (vc b)); SRef 37 KS (PObj 21 []); SRead (PThru 37 [2]); SRead (PThru 36 [2])]) :: lib b.
Theorem iter_refused : refused (p_iter true). Proof. ref_. Qed.
Example iter_was_accepted : accepted (p_iter false). Proof. acc_. Qed.

(* ====================== 1b. tracked by a type argument alone: the storage is bytes ====================== *)
Definition va (b:bool) : nat := if b then 36 else 33.
(** the element is put and taken through the storage seen at another type *)
Definition push_bytes (code:nat) : fn := mkFn 13 [(5,TRef KM code); (6,iS)] None (Some [(SlP 6 0, SlP 5 1)])
  [SDecl 7 (TRef KR sInt); SLoad 7 (PThru 5 [2]); SDecl 8 (TRef KR 20); SUnm 8 7; SRPut 8 [0] 6].
Definition get_bytes (code:nat) : fn := mkFn 14 [(5,TRef KS code)] (Some iS) None
  [SDecl 7 (TRef KR sInt); SLoad 7 (PThru 5 [2]); SDecl 9 (TRef KR 20); SUnm 9 7; SDecl 8 iS; SRTake 8 KS 9 [0]; SRet [8]].
(** [let mut w = vec::new(); { let x = 1; let mut v = vec::new(); v.push(&x); w = v; } *w.get()] *)
Definition p_bytes (b:bool) : prog := main_ (let_new b 12 (va b) sInt 20 30 31 ++
  [SBlk ([SObj 1 (TSt sInt)] ++ let_new b 12 (va b) sInt 21 32 33 ++ [SDecl 3 iS; SRef 3 KS (PObj 1 [])] ++ call_push 13 (va b) 21 3 34 ++ move_ b sInt 20 21 35 36)]
  ++ call_get 14 (va b) 20 41 40 ++ [SRead (PThru 41 [])]) :: [new_ 12 (va b) sInt b; push_bytes (va b); get_bytes (va b)].
Theorem bytes_refused : refused (p_bytes true). Proof. ref_. Qed.
(** without the field it is accepted, and the run in which the storage is one of [Slot] reads an object that has ended *)
Example bytes_was_accepted : accepted (p_bytes false) /\ Sem.dang (snd (run (p_bytes false) 1 80 [21; 21])) = true. Proof. split; [acc_|vm_compute; reflexivity]. Qed.

(* ====================== 1c. tracked through a [%] to a [%]: [struct { rows: %mut %mut &si4 }] ====================== *)
Definition vr (b:bool) : nat := if b then 37 else 39.
(** the storage is seen at the type of the row, where the element is put and taken *)
Definition push_rows (code:nat) : fn := mkFn 13 [(5,TRef KM code); (6,iS)] None (Some [(SlP 6 0, SlP 5 1)])
  [SDecl 7 (TRef KR 38); SLoad 7 (PThru 5 [2]); SDecl 8 (TRef KR 20); SUnm 8 7; SRPut 8 [0] 6].
Definition get_rows (code:nat) : fn := mkFn 14 [(5,TRef KS code)] (Some iS) None
  [SDecl 7 (TRef KR 38); SLoad 7 (PThru 5 [2]); SDecl 9 (TRef KR 20); SUnm 9 7; SDecl 8 iS; SRTake 8 KS 9 [0]; SRet [8]].
(** [let mut w = new(); { let x = 1; let mut v = new(); v.push(&x); w = v; } *w.get()] *)
Definition p_rows (b:bool) : prog := main_ (let_new b 12 (vr b) 38 20 30 31 ++
  [SBlk ([SObj 1 (TSt sInt)] ++ let_new b 12 (vr b) 38 21 32 33 ++ [SDecl 3 iS; SRef 3 KS (PObj 1 [])] ++ call_push 13 (vr b) 21 3 34 ++ move_ b 38 20 21 35 36)]
  ++ call_get 14 (vr b) 20 41 40 ++ [SRead (PThru 41 [])]) :: [new_ 12 (vr b) 38 b; push_rows (vr b); get_rows (vr b)].
Theorem rows_refused : refused (p_rows true). Proof. ref_. Qed.
(** without the field it is accepted, and the run in which the storage is one of [Slot] reads an object that has ended *)
Example rows_was_accepted : accepted (p_rows false) /\ Sem.dang (snd (run (p_rows false) 1 80 [21; 21])) = true. Proof. split; [acc_|vm_compute; reflexivity]. Qed.

(* ====================== 2. a subroutine that returns a vector: the routes spelled out ====================== *)
(** [fn wrap(x: &si4) -> vec[&si4] { let mut v = vec::new(); v.push(x); return v; }], with no [routes] clause and with it spelled out *)
Definition wrap_ (ro:option (list (slot*slot))) : fn := mkFn 20 [(6,iS)] (Some (TSt 30)) ro
  (let_new true 2 30 20 8 9 10 ++ call_push 3 30 8 6 11 ++ [SDecl 12 (TRef KR 20); SLoad 12 (PObj 8 [2]); SDecl 13 litR; SLoad 13 (PObj 8 [4]); SRet [12;13]]).
(** [routes(x -> return, *x -> *...x)] *)
Definition spelled : list (slot*slot) := [(SlP 6 0, SlRet 0); (SlP 6 1, SlP 6 2)].
Definition call_wrap : list stmt := [SDecl 32 (TSt 30); SDecl 33 litR; SCall [32;33] 20 [3]; SStore (PObj 20 [2]) 32; SStore (PObj 20 [4]) 33].
(** used while [x] lives, and after *)
Definition p_wrap (ro:option (list (slot*slot))) : prog := main_ ([SObj 1 (TSt sInt)] ++ let_new true 2 30 20 20 30 31 ++ [SDecl 3 iS; SRef 3 KS (PObj 1 [])] ++
  call_wrap ++ call_get 4 30 20 41 40 ++ [SRead (PThru 41 [])]) :: wrap_ ro :: lib true.
Definition p_wrap_bad (ro:option (list (slot*slot))) : prog := main_ (let_new true 2 30 20 20 30 31 ++
  [SBlk ([SObj 1 (TSt sInt); SDecl 3 iS; SRef 3 KS (PObj 1 [])] ++ call_wrap)] ++ call_get 4 30 20 41 40 ++ [SRead (PThru 41 [])]) :: wrap_ ro :: lib true.
(** with no clause it is refused: the push moves what is behind [x] too, and the default route says nothing of the parameter *)
Example wrap_default_refused : check_module (p_wrap None) no_dtor 1 = Some (20,3). Proof. vm_compute. reflexivity. Qed.
Theorem wrap_spelled_ok : accepted_run (p_wrap (Some spelled)). Proof. run_. Qed.
Theorem wrap_spelled_bad : refused (p_wrap_bad (Some spelled)). Proof. ref_. Qed.

(* ====================== 3. a vector used, moved and returned; 5. its author is vouched for in the run ====================== *)
(** [let x = 1; let mut v = vec::new(); v.push(&x); let mut w = vec::new(); w = v; let u = id(w); *u.get()] *)
Definition id_ : fn := mkFn 21 [(5,TRef KR 20); (6,litR)] (Some (TSt 30)) None [SRet [5;6]].
Definition p_safe : prog := main_ ([SObj 1 (TSt sInt); SDecl 3 iS; SRef 3 KS (PObj 1 [])] ++ let_new true 2 30 20 20 30 31 ++ call_push 3 30 20 3 34 ++
  let_new true 2 30 20 21 32 33 ++ move_ true 20 21 20 35 36 ++
  [SDecl 50 (TRef KR 20); SLoad 50 (PObj 21 [2]); SDecl 51 litR; SLoad 51 (PObj 21 [4]); SDecl 52 (TSt 30); SDecl 53 litR; SCall [52;53] 21 [50;51];
   SObj 22 (TSt 30); SStore (PObj 22 [2]) 52; SStore (PObj 22 [4]) 53] ++ call_get 4 30 22 41 40 ++ [SRead (PThru 41 [])]) :: id_ :: lib true.
Theorem safe_accepted : accepted_run p_safe. Proof. run_. Qed.
(** every honest run of it is safe *)
Theorem safe_vec_safe : forall fuel chs, honest p_safe 1 fuel chs ->
  S2 (tr_of p_safe 1 fuel chs) (xs_of p_safe 1 fuel chs) /\ ~ Dangling p_safe 1 fuel chs.
Proof. intros fuel chs H. apply run_safety; [vm_compute; reflexivity|vm_compute; reflexivity|exact H]. Qed.

(* ====================== 3b. plain [%] data gets no field and needs no route ====================== *)
(** [s.a = p;] [return p;] [s.a = s.a + 1;] [s.b = s.a;] *)
Definition fw_set : fn := mkFn 30 [(5,TRef KM 35); (6,TRef KR sInt)] None None [SStore (PThru 5 [0]) 6].
Definition fw_ret : fn := mkFn 31 [(5,TRef KR sInt)] (Some (TRef KR sInt)) None [SRet [5]].
Definition fw_bump : fn := mkFn 32 [(5,TRef KM 35)] None None
  [SDecl 7 (TRef KR sInt); SLoad 7 (PThru 5 [0]); SDecl 8 (TRef KR sInt); SUnm 8 7; SStore (PThru 5 [0]) 8].
Definition fw_copy : fn := mkFn 33 [(5,TRef KM 35)] None None [SDecl 7 (TRef KR sInt); SLoad 7 (PThru 5 [0]); SStore (PThru 5 [2]) 7].
Definition p_fw : prog := [main_ [SObj 20 (TSt 35); SDecl 9 (TRef KR sInt); SRaw 9 sInt; SStore (PObj 20 [0]) 9; SDecl 10 (TRef KM 35); SRef 10 KM (PObj 20 []);
  SCall [] 30 [10;9]; SDecl 11 (TRef KR sInt); SCall [11] 31 [9]; SCall [] 32 [10]; SCall [] 33 [10]]; fw_set; fw_ret; fw_bump; fw_copy].
Theorem firmware_unchanged : accepted p_fw. Proof. acc_. Qed.

(* ====================== 4. a generic vector at a plain argument ====================== *)
(** [vec[T]] is read with the field.  At [T = si4] the type is not tracked: the caller writes a literal for the field where it would read it, and
    empties what it receives for it.  The body is the one that is written at every argument; nothing is added to the theorems.
    [fn same(v: &vec[T]) -> vec[T] routes(v -> return)] *)
Definition same_ : fn := mkFn 40 [(5,TRef KS 34)] (Some (TSt 34)) (Some [(SlP 5 0, SlRet 0); (SlP 5 1, SlRet 0); (SlP 5 2, SlRet 0)])
  [SDecl 7 (TRef KR sInt); SLoad 7 (PThru 5 [2]); SDecl 8 litR; SLoad 8 (PThru 5 [4]); SRet [7;8]].
(** [let c = same(&v); let e = $mut v; use c].  [kept]: the caller stores the field that it received, as at a tracked type; else it stores a
    literal, as at a plain argument.  Received and not stored, the field ties nothing *)
Definition call_same (kept:bool) : prog := [main_ [SObj 20 (TSt 34); SDecl 9 (TRef KR sInt); SRaw 9 sInt; SStore (PObj 20 [2]) 9; SDecl 10 litR; SLit 10; SStore (PObj 20 [4]) 10;
  SObj 21 (TSt 34);
  SBlk ([SDecl 11 (TRef KS 34); SRef 11 KS (PObj 20 []); SDecl 12 (TSt 34); SDecl 13 litR; SCall [12;13] 40 [11]; SStore (PObj 21 [2]) 12] ++
        (if kept then [SStore (PObj 21 [4]) 13] else [SDecl 15 litR; SLit 15; SStore (PObj 21 [4]) 15]));
  SDecl 14 (TRef KX 34); SRef 14 KX (PObj 20 []); SDecl 16 (TRef KS 34); SRef 16 KS (PObj 21 []); SRead (PThru 16 [2]); SRead (PThru 14 [2])]; same_].
Theorem plain_accepted : accepted_run (call_same false). Proof. run_. Qed.
Example kept_refused : refused (call_same true). Proof. ref_. Qed.

(* ====================== 6. vectors stored by value in vectors ====================== *)
(** [fn push($mut self, val: vec[&si4]) routes(val -> *self)]: the element of [val] and the added field go into the storage; [pop] makes a new
    vector with them *)
Definition pushv : fn := mkFn 50 [(5,TRef KM 32); (6,TRef KR 20); (7,litR)] None (Some [(SlP 6 0, SlP 5 1); (SlP 7 0, SlP 5 1)])
  [SDecl 8 iS; SRTake 8 KS 6 [0]; SDecl 9 (TRef KR 22); SLoad 9 (PThru 5 [2]); SRPut 9 [0] 8; SRPut 9 [2] 7].
Definition popv : fn := mkFn 51 [(5,TRef KM 32)] (Some (TSt 30)) None
  [SDecl 9 (TRef KR 22); SLoad 9 (PThru 5 [2]); SDecl 8 iS; SRTake 8 KS 9 [0]; SDecl 10 (TRef KR 20); SRaw 10 20; SRPut 10 [0] 8;
   SDecl 11 litR; SRTake 11 KS 9 [2]; SRet [10;11]].
Definition newv : fn := new_ 52 32 22 true.
(** [let mut o = vec::new(); { let x; let mut v = vec::new(); v.push(&x); o.push(v); } let u = o.pop(); *u.get()] *)
Definition vv (first:list stmt) (inner:list stmt -> list stmt) : prog := main_ (first ++ let_new true 52 32 22 20 30 31 ++
  inner ([SDecl 3 iS; SRef 3 KS (PObj 1 [])] ++ let_new true 2 30 20 21 32 33 ++ call_push 3 30 21 3 34 ++
         [SBlk [SDecl 60 (TRef KM 32); SRef 60 KM (PObj 20 []); SDecl 61 (TRef KR 20); SLoad 61 (PObj 21 [2]); SDecl 62 litR; SLoad 62 (PObj 21 [4]); SCall [] 50 [60;61;62]]]) ++
  [SBlk [SDecl 63 (TRef KM 32); SRef 63 KM (PObj 20 []); SDecl 64 (TSt 30); SDecl 65 litR; SCall [64;65] 51 [63]; SObj 22 (TSt 30); SStore (PObj 22 [2]) 64; SStore (PObj 22 [4]) 65;
         SDecl 41 (TRef KS 30); SRef 41 KS (PObj 22 []); SDecl 42 iS; SCall [42] 4 [41]; SRead (PThru 42 [])]]) :: pushv :: popv :: newv :: lib true.
(** [x] lives as long as the outer vector, or ends before it is used *)
Definition vv_ok : prog := vv [SObj 1 (TSt sInt)] (fun l => l).
Definition vv_bad : prog := vv [] (fun l => [SBlk (SObj 1 (TSt sInt) :: l)]).
Theorem vv_accepted : accepted_run vv_ok. Proof. run_. Qed.
Theorem vv_refused : refused vv_bad. Proof. ref_. Qed.

(* ====================== 7. a static object that is reference-bearing by a type argument (§2.2.6) ====================== *)
(** [static S: slot[T]], whose storage keeps what is put into it without a constituent of a reference type.  The element goes through [%] into
    storage of its own, which the static object 1 holds by a [%]; the route says that it is put behind [self].
    [S.set(&x)] with [x] local; [x] ends; [*S.get()] *)
Definition set_s (code:nat) : fn := mkFn 61 [(5,TRef KM code); (6,iS)] None (Some [(SlP 6 0, SlP 5 1)])
  [SDecl 7 (TRef KR 20); SLoad 7 (PObj 1999 [2]); SRPut 7 [0] 6].
Definition get_s (code:nat) : fn := mkFn 62 [(5,TRef KS code)] (Some iS) None
  [SDecl 7 (TRef KR 20); SLoad 7 (PObj 1999 [2]); SDecl 8 iS; SRTake 8 KS 7 [0]; SRet [8]].
Definition p_slot (code S:nat) : prog := [main_ [SDecl 10 (TRef KR 20); SRaw 10 20; SStore (PObj 1999 [2]) 10;
  SBlk [SObj 1 (TSt sInt); SDecl 3 iS; SRef 3 KS (PObj 1 []); SDecl 4 (TRef KM code); SRef 4 KM (PObj S []); SCall [] 61 [4;3]];
  SDecl 5 (TRef KS code); SRef 5 KS (PObj S []); SDecl 6 iS; SCall [6] 62 [5]; SRead (PThru 6 [])]; set_s code; get_s code].
(** with the added field the static object is deemed one of those of reference-bearing type, and receives what the route brings *)
Theorem slot_refused : refused (p_slot 43 3999). Proof. ref_. Qed.
Theorem slot_percent_refused : refused (p_slot 44 4999). Proof. ref_. Qed.
(** without the field it is accepted, and the run reads an object that has ended *)
Example slot_was_accepted : accepted (p_slot 42 2999) /\ Sem.dang (snd (run (p_slot 42 2999) 1 80 [])) = true. Proof. split; [acc_|vm_compute; reflexivity]. Qed.
(** which static objects are at no place: an int, an array of ints, not a struct with a [%] field *)
Example at_no_place : is_ref TInt = false /\ plain_op (PObj 5999 []) = true /\ plain_op (PObj 6999 [0]) = false /\ plain_op (PObj 3999 []) = false
  /\ plain_op (PObj 2999 []) = true.
Proof. vm_compute. repeat split. Qed.

(* ====================== 8. M.4.1.8: [static mut A: &si4; static mut B: &si4; A = B;] needs no route ====================== *)
Definition move_static : fn := mkFn 63 [] None (Some []) [SDecl 5 iS; SLoad 5 (PObj 8999 []); SStore (PObj 7999 []) 5].
Definition p_static : prog := [main_ [SCall [] 63 []]; move_static].
Theorem static_to_static : accepted p_static /\ check_inline p_static no_dtor 1 = None. Proof. split; [acc_|vm_compute; reflexivity]. Qed.
