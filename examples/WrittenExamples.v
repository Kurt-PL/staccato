(** WrittenExamples.v -- a programme of generic subroutines, written out ([InstanceWritten.write]), accepted and safe by [written_safe] alone:
    each generic body is judged once, and its condition is a boolean of it.
      [struct box[T] { val: T }]     [fn take[T](b: $mut box[T], x: T) -> T], with the routes [*b -> return] and [x -> *b]: what [b] holds goes out through [%], and [x] in
      [fn sink[T](x: T) {}]
      [fn outer[T](x: T, y: T)], with the routes [*x -> **y] and [*y -> **x]: [{ let mut o = box { x }; let t = take($mut o, y); sink(t); }]      a generic call within a generic body
      [fn deep[T](x: T) { if _ { let mut o = box { x }; deep($mut o); } else { sink(x); } }]        invokes itself at another argument
    The type arguments: a struct of a [$] and a [&]; [&]; an int. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace TraceSem Honest TraceTests Prefix Statements InstanceWalk InstanceWrite InstanceWritten.
Import ListNotations.

(** 5 = {0: int}; 20: stands for T; 6 = box[T] {1: T}; 9 = {1: $5, 2: &5}; 8, 10, 11, 12: the box of that struct, of [&5], of an int, of [$mut] to 8; 21: stands
    for a copyable T; 7 = box[T] for it; 13: the box of [&mut 5] *)
Definition fld (s f:nat) : option ty :=
  match s, f with
  | 5, 0 => Some TInt | 6, 1 => Some (TRef KX 20) | 9, 1 => Some (TRef KX 5) | 9, 2 => Some (TRef KS 5) | 8, 1 => Some (TSt 9) | 10, 1 => Some (TRef KS 5) | 11, 1 => Some (TRef KR 5)
  | 12, 1 => Some (TRef KX 8) | 7, 1 => Some (TRef KS 21) | 13, 1 => Some (TRef KM 5) | _, _ => None end.
Definition cases : list (nat*nat*ty) := [(5,0,TInt);(6,1,TRef KX 20);(9,1,TRef KX 5);(9,2,TRef KS 5);(8,1,TSt 9);(10,1,TRef KS 5);(11,1,TRef KR 5);(12,1,TRef KX 8);(7,1,TRef KS 21);(13,1,TRef KM 5)].
Lemma fld_cases : forall s f t, fld s f = Some t -> In (s,f,t) cases.
Proof. intros s f t H. unfold fld in H. do 14 (destruct s as [|s]; [do 3 (destruct f as [|f]; [first [discriminate H|injection H as <-; vm_compute; tauto]|]); discriminate H|]). discriminate H. Qed.
#[local] Instance tbl : Table.
Proof. refine {| tfield := fld; tnames := fun _ => [0;1;2]; trank := fun s => if Nat.eqb s 8 then 1 else 0; tstat := fun _ => TInt; tlay := Trace.no_layout |}.
  - intros s f t H. apply fld_cases in H. repeat (destruct H as [H|H]; [injection H as <- <- <-; cbn; auto|]). destruct H.
  - intros s f E. assert (N : forall g, is_elf g = true -> fld s g = None).
    { intros g K. destruct (fld s g) as [t|] eqn:Q; [|reflexivity]. apply fld_cases in Q. repeat (destruct Q as [Q|Q]; [injection Q as <- <- <-; discriminate K|]). destruct Q. }
    rewrite (N f E), (N fE is_elf_fE). reflexivity.
  - intros s f c H. apply fld_cases in H. repeat (destruct H as [H|H]; [first [discriminate H|injection H as <- <- <-; cbn; lia]|]). destruct H.
  - vm_compute. reflexivity.
  - intros f. destruct (fld sInt f) as [t|] eqn:Q; [|exact Q]. apply fld_cases in Q. repeat (destruct Q as [Q|Q]; [discriminate Q|]). destruct Q.
Defined.

Definition TT := TRef KX 20.  Definition BT := TRef KX 6.
(* ---------- the generic subroutines ---------- *)
Definition take : fn := mkFn 1 [(1, BT); (2, TT)] (Some TT) (Some [(SlP 1 1, SlRet 0); (SlP 2 0, SlP 1 1)]) [SDecl 4 (TRef KR 6); SUnm 4 1; SDecl 3 TT; SRTake 3 KX 4 [1]; SRPut 4 [1] 2; SKill 2; SRet [3]; SKill 3].
Definition sink : fn := mkFn 2 [(1, TT)] None (Some []) [].
Definition outer : fn := mkFn 3 [(1, TT); (2, TT)] None (Some [(SlP 1 1, SlP 2 2); (SlP 2 1, SlP 1 2)])
  [SObj 5 (TSt 6); SStore (PObj 5 [1]) 1; SKill 1; SDecl 3 TT; SDecl 4 BT; SRef 4 KX (PObj 5 []); SCall [3] 1 [4; 2]; SKill 4; SKill 2; SCall [] 2 [3]; SKill 3].
(** [deep[T]] invokes [deep[$mut box[T]]]: 102 is the name of that callee's heading *)
Definition deep : fn := mkFn 4 [(1, TT)] None (Some [])
  [SIf [SObj 5 (TSt 6); SStore (PObj 5 [1]) 1; SKill 1; SDecl 4 BT; SRef 4 KX (PObj 5 []); SCall [] 102 [4]; SKill 4] [SCall [] 2 [1]; SKill 1]].
Definition deep_h : fn := mkFn 102 [(1, BT)] None (Some []) [].
Definition G : prog := [take; sink; outer; deep; deep_h].
Definition generic_ok (g:fn) : Prop := frame_ok G no_dtor false false g.
Lemma by_frame : forall g, check_frame G no_dtor false false g = None -> generic_ok g.
Proof. intros g H. exact (proj1 (check_frame_spec _ _ _ _ _) H). Qed.

(* ---------- the type arguments ---------- *)
From Stdlib Require Import Cantor.
(** the [i]th constituent of [v]: an even number, where the objects of these bodies are odd, and no static name is even *)
Definition enc (v i:nat) : nat := 2 * to_nat (v,i).
Definition mv (x:nat) : nat := fst (of_nat (x / 2)).  Definition ix (x:nat) : nat := snd (of_nat (x / 2)).
Lemma enc_div : forall v i, enc v i / 2 = to_nat (v,i).
Proof. intros. unfold enc. rewrite Nat.mul_comm. apply Nat.div_mul. lia. Qed.
Lemma enc_mv : forall v i, mv (enc v i) = v. Proof. intros. unfold mv. rewrite enc_div, cancel_of_to. reflexivity. Qed.
Lemma enc_ix : forall v i, ix (enc v i) = i. Proof. intros. unfold ix. rewrite enc_div, cancel_of_to. reflexivity. Qed.
Lemma enc_static : forall v i, isstatn (enc v i) = false.
Proof. intros v i. unfold isstatn, enc. apply Nat.eqb_neq. generalize (to_nat (v,i)). intros n E. pose proof (Nat.div_mod (2*n) 1000 ltac:(lia)) as D. rewrite E in D. lia. Qed.
(** [T] := the type [u] with the constituents [a]; [box[T]] is the struct [b]; the subroutines are numbered from [k], and [102] is written as [d] *)
Definition arg_of (cp:bool) (a:targ) (u:ty) (b k d:nat) : targs :=
  mkTA (fun s => if Nat.eqb s (if cp then 21 else 20) then Some a else None) (fun _ => u) (fun _ => cp) (fun s => if Nat.eqb s (if cp then 7 else 6) then b else s) enc mv ix
    (fun f => if Nat.eqb f 102 then d else k + f) (fun _ => mv) (fun _ => true) (fun _ => true).
Definition arg := arg_of false.
Lemma arg_of_ok : forall cp a u b k d,
  match a with ARefs l => l <> [] /\ forallb (fun qt => match walk_path u (fst qt) with Some t => ty_eqb t (snd qt) | None => false end && is_ref0 (snd qt) && implb cp (negb (excl_ty (Some (snd qt))))) l = true | AData _ => excl_ty (Some u) = false /\ carries (Some u) = false end ->
  fld b 1 = Some u -> b <> sInt -> targs_ok (arg_of cp a u b k d).
Proof. intros cp a u b k d Ha Hb Nb. constructor; cbn [arg_of i_arg i_ty i_cp i_sig i_enc i_mv i_ix].
  - intros s l H. destruct (Nat.eqb s _); [|discriminate H]. injection H as ->. destruct Ha as [A B]. split; [exact A|]. rewrite forallb_forall in B.
    split; intros q t I; specialize (B (q,t) I); cbn [fst snd] in B; apply andb_prop in B as [B B3]; apply andb_prop in B as [B1 B2]; [|exact B2].
    split; [|intros ->; apply negb_true_iff; exact B3]. destruct (walk_path u q) as [t'|]; [|discriminate B1]. f_equal. apply ty_eqb_eq, B1.
  - intros s c H. destruct (Nat.eqb s _); [|discriminate H]. injection H as ->. exact Ha.
  - intros s f t H. apply fld_cases in H. repeat (destruct H as [H|H]; [injection H as <- <- <-; destruct cp; first [exact Hb|reflexivity]|]). destruct H.
  - intro s. destruct (Nat.eqb_spec s (if cp then 7 else 6)) as [->|N]; [split; [intro H; contradiction|destruct cp; discriminate]|reflexivity].
  - intros k0 p t H. change (stat_ty k0) with TInt in H. destruct p; [injection H as <-; split; reflexivity|discriminate H].
  - exact enc_mv.
  - exact enc_ix.
  - exact enc_static. Qed.
Lemma arg_ok : forall a u b k d,
  match a with ARefs l => l <> [] /\ forallb (fun qt => match walk_path u (fst qt) with Some t => ty_eqb t (snd qt) | None => false end && is_ref0 (snd qt) && implb false (negb (excl_ty (Some (snd qt))))) l = true | AData _ => excl_ty (Some u) = false /\ carries (Some u) = false end ->
  fld b 1 = Some u -> b <> sInt -> targs_ok (arg a u b k d).
Proof. exact (arg_of_ok false). Qed.

Definition A1 : targs := arg (ARefs [([1], TRef KX 5); ([2], TRef KS 5)]) (TSt 9) 8 10 24.   (* the struct of a [$mut] and a [&] *)
Definition A1' : targs := arg (ARefs [([], TRef KX 8)]) (TRef KX 8) 12 20 34.                (* [$mut] to the box of that struct *)
Definition A2 : targs := arg (ARefs [([], TRef KS 5)]) (TRef KS 5) 10 40 0.                   (* [&] *)
Definition A3 : targs := arg (AData 5) (TRef KR 5) 11 50 0.                                   (* an int: a cell of it holds what stands for the datum *)
Lemma args_ok : targs_ok A1 /\ targs_ok A1' /\ targs_ok A2 /\ targs_ok A3.
Proof. repeat match goal with |- _ /\ _ => split end; apply arg_ok; try reflexivity; try discriminate; split; try discriminate; reflexivity. Qed.
(** the condition on the generic bodies, computed, and their acceptance: each once *)
Example bodies_ok : forallb (fun g => gen_ok A1 G g) [take; sink; outer; deep] = true. Proof. vm_compute. reflexivity. Qed.
Example same_for_all : map (fun N => forallb (gen_ok N G) [take; sink; outer; deep]) [A1; A1'; A2; A3] = [true; true; true; true]. Proof. vm_compute. reflexivity. Qed.
Lemma generic_accepted : generic_ok take /\ generic_ok sink /\ generic_ok outer /\ generic_ok deep.
Proof. repeat match goal with |- _ /\ _ => split end; apply by_frame; vm_compute; reflexivity. Qed.

(* ---------- the programme written out ---------- *)
Definition Mx := TRef KX 5.  Definition Sh := TRef KS 5.  Definition Da := TRef KR 5.
(** the third turn of [deep] is not entered by the runs below: its body is any that is accepted *)
Definition stop : fn := mkFn 34 [(enc 1 0, TRef KX 12)] None (Some []) [SLoop []].
Definition main_ : fn := mkFn' 0 [] None (Some [])
  [SObj 1 (TSt 5); SObj 2 (TSt 5); SObj 3 (TSt 5); SObj 4 (TSt 5); SDecl 11 Mx; SRef 11 KX (PObj 1 []); SDecl 12 Sh; SRef 12 KS (PObj 2 []); SDecl 13 Mx; SRef 13 KX (PObj 3 []);
   SCall [] 13 [11; 12; 13; 12]; SKill 11; SKill 13; SDecl 14 Mx; SRef 14 KX (PObj 4 []); SCall [] 14 [14; 12]; SKill 14; SCall [] 43 [12; 12];
   SDecl 15 Da; SRaw 15 5; SDecl 16 Da; SRaw 16 5; SCall [] 53 [15; 16]; SSetk (PObj 1 [0])] true.
Definition Q : prog := [main_; write A1 G 11 take; write A1 G 12 sink; write A1 G 13 outer; write A1 G 14 deep; write A1' G 22 sink; write A1' G 24 deep; stop;
  write A2 G 41 take; write A2 G 42 sink; write A2 G 43 outer; write A3 G 51 take; write A3 G 52 sink; write A3 G 53 outer].
Example Q_wf : wf Q 0 = true. Proof. vm_once. Qed.
Lemma apart_all : forall N g, i_enc N = enc -> forallb Nat.odd (keys (flat_map obs (body g))) = true -> apart N g.
Proof. intros N g E O v i I. rewrite forallb_forall in O. specialize (O _ I). rewrite E in O. unfold enc in O. rewrite Nat.odd_mul in O. discriminate O. Qed.
Lemma written_by : forall a u b k d g nm, let N := arg a u b k d in targs_ok N -> gen_ok N G g = true -> forallb Nat.odd (keys (flat_map obs (body g))) = true -> ret_written N g ->
  forallb (head_b N G (res_prog Q) enc) (fn_calls g) = true -> generic_ok g -> written (res_prog Q) (write N G nm g).
Proof. intros a u b k d g nm N OK Ge Od Rw Hd F. exists N, G, g, nm. split; [exact OK|]. split; [exact Ge|]. split; [exact (apart_all N g eq_refl Od)|]. split; [exact Rw|].
  split; [|split; [exact F|reflexivity]]. intros f I. rewrite forallb_forall in Hd. exact (head_b_ok N G (res_prog Q) enc f (Hd f I)). Qed.
(** each subroutine that is reached is written from a generic one, or is judged as it stands *)
Theorem Q_written : written_out Q 0.
Proof. intros n I. destruct args_ok as (O1 & O1' & O2 & O3). destruct generic_accepted as (G1 & G2 & G3 & G4).
  assert (R : reachable (res_prog Q) 0 = [0; 13; 14; 43; 53; 11; 12; 24; 41; 42; 51; 52; 34; 22]) by vm_once. rewrite R in I.
  assert (W : forall h, find_fn (res_prog Q) n = Some h -> n <> 0 -> written (res_prog Q) h -> exists h, find_fn (res_prog Q) n = Some h /\ (frame_ok (res_prog Q) no_dtor false (Nat.eqb n 0) h \/ (n <> 0 /\ written (res_prog Q) h))).
  { intros h E Ne W0. exists h. split; [exact E|]. right. split; [exact Ne|exact W0]. }
  assert (S : forall h, find_fn (res_prog Q) n = Some h -> check_frame (res_prog Q) no_dtor false (Nat.eqb n 0) h = None -> exists h, find_fn (res_prog Q) n = Some h /\ (frame_ok (res_prog Q) no_dtor false (Nat.eqb n 0) h \/ (n <> 0 /\ written (res_prog Q) h))).
  { intros h E C. exists h. split; [exact E|]. left. exact (proj1 (check_frame_spec _ _ _ _ _) C). }
  Local Ltac wr N g nm := match goal with W : _ |- _ => apply (W (write N G nm g)); [vm_once|discriminate|apply written_by; [assumption|vm_once|vm_once|vm_compute; reflexivity|vm_once|assumption]] end.
  repeat (destruct I as [<-|I]).
  - apply (S main_); vm_once.
  - wr A1 outer 13. - wr A1 deep 14. - wr A2 outer 43. - wr A3 outer 53. - wr A1 take 11. - wr A1 sink 12. - wr A1' deep 24.
  - wr A2 take 41. - wr A2 sink 42. - wr A3 take 51. - wr A3 sink 52.
  - apply (S stop); vm_once.
  - wr A1' sink 22.
  - destruct I. Qed.
Theorem Q_accepted : check_module Q no_dtor 0 = None. Proof. exact (written_accepted Q 0 Q_written). Qed.
Theorem Q_safe : forall fuel chs n, honest_tr (firstn n (tr_of Q 0 fuel chs)) -> safe_tr (firstn n (tr_of Q 0 fuel chs)).
Proof. intros fuel chs n. exact (written_safe Q 0 fuel chs n Q_wf Q_written). Qed.
(** runs of the whole programme, [deep] turning once and not at all: vouched for, and completed *)
Example Q_runs : map (fun c => (honest_b Q 0 80 c, match fst (run Q 0 80 c) with Some _ => true | None => false end)) [[]; [0; 0; 1; 0]] = [(true, true); (true, true)].
Proof. vm_once. Qed.

(* ---------- the text with the arguments written in is another programme ---------- *)
(** [fn pick[T](b: $mut box[T], y: T) -> T { return y; }], with no routes clause, and
      [fn g[T](x: T, y: T) { let t: T; let mut o = box { x }; t = pick($mut o, y); sink(t); }]
    [T] is uncopyable, so [sink(t)] transfers [t] (specification 8.7: a parameter is judged in the body, for every argument), and [t] is no holder when [o] is
    destroyed.  Write [&int] for [T] in the text, and [sink(t)] copies: [t] stays a holder, and by the routes of [pick] it may hold a reference to [o].
    The instance of the generic body is accepted; the text written out is refused.  The empty block is the end of the scope: [t] ceases before it. *)
Definition pick : fn := mkFn 5 [(1, BT); (2, TT)] (Some TT) None [SRet [2]; SKill 2].
Definition gg (kill:bool) (b k:nat) (t:ty) : fn := let e v := if kill then [SKill v] else [] in mkFn 6 [(1, t); (2, t)] None (Some [])
  ([SDecl 3 t; SObj 5 (TSt b); SStore (PObj 5 [1]) 1] ++ e 1 ++ [SDecl 4 (TRef KX b); SRef 4 KX (PObj 5 []); SCall [3] (k+5) [4; 2]; SKill 4] ++ e 2 ++ [SCall [] (k+2) [3]] ++ e 3 ++ [SBlk []]).
Definition G2 : prog := [pick; sink; gg true 6 0 TT].
Definition A4 : targs := arg (ARefs [([], Sh)]) Sh 10 40 0.
(** the subroutines at [&int], as a text that writes them so *)
Definition T2 : prog := [mkFn 45 [(1, TRef KX 10); (2, Sh)] (Some Sh) None [SRet [2]]; mkFn 42 [(1, Sh)] None (Some []) []; gg false 10 40 Sh].
Theorem two_programmes : check_frame G2 no_dtor false false (gg true 6 0 TT) = None /\
  (let g' := write A4 G2 46 (gg true 6 0 TT) in check_frame [write A4 G2 45 pick; write A4 G2 42 sink; g'] no_dtor false false g' = None) /\
  check_frame T2 no_dtor false false (gg false 10 40 Sh) = Some 2.
Proof. split; [|split]; vm_compute; reflexivity. Qed.

(* ---------- a copyable type parameter ---------- *)
(** [fn put2[T: copyable](b: &mut box[T], c: &mut box[T], x: T) routes(x -> *b, x -> *c) { b.val = x; c.val = x; }]: [x] is copied, and nothing empties it; at
    an int the instance does not mention the variable at the second store any more than at the first.  The arguments: [&], [&mut], an int *)
Definition UU := TRef KS 21.  Definition BU := TRef KM 7.
Definition put2 : fn := mkFn 8 [(1, BU); (2, BU); (3, UU)] None (Some [(SlP 3 0, SlP 1 1); (SlP 3 0, SlP 2 1); (SlP 3 1, SlP 1 2); (SlP 3 1, SlP 2 2); (SlP 1 2, SlP 2 2); (SlP 2 2, SlP 1 2); (SlP 1 2, SlP 3 1); (SlP 2 2, SlP 3 1); (SlP 1 2, SlP 3 2); (SlP 2 2, SlP 3 2)])
  [SStore (PThru 1 [1]) 3; SStore (PThru 2 [1]) 3].
Definition C1 := arg_of true (ARefs [([], Sh)]) Sh 10 60 0.
Definition C2 := arg_of true (ARefs [([], TRef KM 5)]) (TRef KM 5) 13 70 0.
Definition C3 := arg_of true (AData 5) Da 11 80 0.
Theorem put2_everywhere : frame_ok [put2] no_dtor false false put2 /\
  Forall (fun N => forall P', frame_ok P' no_dtor false false (write N [put2] 8 put2)) [C1; C2; C3].
Proof.
  assert (F : frame_ok [put2] no_dtor false false put2) by (apply (proj1 (check_frame_spec _ _ _ _ _)); vm_compute; reflexivity). split; [exact F|].
  assert (W : forall N, i_enc N = enc -> targs_ok N -> gen_ok N [put2] put2 = true -> ret_written N put2 -> forall P', frame_ok P' no_dtor false false (write N [put2] 8 put2)).
  { intros N E OK Ge Rw P'. apply (write_ok N OK [put2] P' put2 8 Ge (apart_all N put2 E eq_refl) Rw); [intros f []|exact F]. }
  constructor; [|constructor; [|constructor; [|constructor]]]; (apply W; [reflexivity|apply arg_of_ok; try reflexivity; try discriminate; split; try discriminate; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity]). Qed.
Example datum_unsaid : body (write C3 [put2] 8 put2) = [SAcc AW (PThru (enc 1 0) [1]); SAcc AW (PThru (enc 2 0) [1])]. Proof. vm_compute. reflexivity. Qed.

(* ====================== an object that ceases to be a holder within its scope ====================== *)
(** [fn unbox[T](x: T) { let b = box { x }; let t = b.val; sink(t); }]: [b] is an object, and is emptied by the second item, behind which its end is written.
    The instance ends the object by its own name, and each constituent of a variable by that constituent's *)
Definition unbox : fn := mkFn 7 [(1, TT)] None (Some [])
  [SObj 5 (TSt 6); SStore (PObj 5 [1]) 1; SKill 1; SDecl 3 TT; SLoad 3 (PObj 5 [1]); SKill 5; SCall [] 2 [3]; SKill 3].
Example unbox_ok : gen_ok A1 [unbox; sink] unbox = true /\ check_frame [unbox; sink] no_dtor false false unbox = None /\
  In (SKill 5) (body (write A1 [unbox; sink] 17 unbox)) /\ In (SKill (enc 3 1)) (body (write A1 [unbox; sink] 17 unbox)) /\ ~ In (SKill (enc 5 0)) (body (write A1 [unbox; sink] 17 unbox)).
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. vm_compute. split; [tauto|]. split; [tauto|]. intro H. repeat (destruct H as [H|H]; [discriminate H|]). destruct H. Qed.
