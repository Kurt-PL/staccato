(** InstanceWritten.v -- a generic subroutine with its type arguments written in ([write]) is accepted where the generic body is
    ([write_ok]); so a programme whose subroutines are each accepted as they stand or written from an accepted generic body is accepted
    ([written_accepted]) and safe ([written_safe]).  Nothing is asked of an instance: what is asked of the generic body is a boolean of that body
    ([gen_ok]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Check Wf ModuleInline Resolve CrossRoutes InstanceFrame InstanceWalkRel InstanceWalk InstanceAccept InstanceDecide CallContract Trace TraceSem Honest Statements Prefix OwnNames InstanceWrite.
Import ListNotations.
Section WithTable.
Context {TB:Table}.
Variable N : targs.
Hypothesis OK : targs_ok N.

(* ====================== the subroutine ====================== *)
Definition gtypes (g:fn) : list (nat*ty) := params g ++ flat_map dts (body g).
(** ... an object has a struct type, whichever: this is what tells it from a variable ([InstanceWrite.obj]) *)
Definition gty (g:fn) (v:nat) : ty := match tlookup (gtypes g) v with Some t => t | None => match tlookup (flat_map obs (body g)) v with Some _ => TSt sN | None => TInt end end.
Definition gvok (g:fn) (v:nat) : bool := match tlookup (gtypes g) v with Some _ => true | None => false end.
Definition no_struct (t:ty) : bool := match t with TSt _ => false | _ => true end.
Definition fr0 (P:prog) (g:fn) : Rule.frame := new_fr P g 0 None [] (0,0).
Definition own_b (g:fn) : bool := let ns := map fst (params g) ++ flat_map dnums (body g) in nodup_b ns && forallb (fun v => negb (isstatn v)) ns.
(** what is asked of the generic body, in the headings [P]: each declaration has its own name, and stands before what defines the variable; a
    variable is of a reference type; and the values of type parameters are moved whole ([body_ok]), a transfer being followed by the emptying *)
Definition gen_ok (P:prog) (g:fn) : bool :=
  own_b g && forallb (fun p => std N (snd p) && no_struct (snd p)) (gtypes g) && ordl (body g) (keys (params g)) &&
  forallb (body_ok N (gty g) (infer P g) (gvok g) P (ret g)) (body g) && cov (gty g) P (fr0 P g) (body g).
(** the first receiver of each call, with the callee *)
Fixpoint rcv (s:stmt) : list (nat*nat) :=
  match s with SCall (v :: _) f _ => [(v,f)] | SIf a b => flat_map rcv a ++ flat_map rcv b | SLoop b | SBlk b | SLab _ b => flat_map rcv b | _ => [] end.
Definition rc (P:prog) (g:fn) (v:nat) : option ty :=
  match find (fun p => Nat.eqb (fst p) v) (flat_map rcv (body g)) with Some p => match find_fn P (snd p) with Some h => ret h | None => None end | None => None end.
(** the first receiver of a result is declared with the type of the result, which may be a struct in the instance *)
Definition dty (P:prog) (g:fn) (x:nat) : ty :=
  let t := vty N (gty g) x in
  if Nat.eqb (i_ix N x) 0 then match rc P g (i_mv N x) with Some r => if ty_eqb (res_ty (tau N r)) t then tau N r else t | None => t end else t.
(** the subroutine [nm], written from [g], whose callees have the headings [P] *)
Definition write (P:prog) (nm:nat) (g:fn) : fn :=
  mkFn' nm (flat_map (fun pt => map (fun x => (x, vty N (gty g) x)) (vs N (gty g) (fst pt))) (params g)) (option_map (tau N) (ret g))
    (Some (prod_routes (vs N (gty g)) (s12_routes g))) (insl N (gty g) (dty P g) (body g)) (eroot g).

(* ====================== the declarations of the instance ====================== *)
Section Decl.
Variable T : nat -> ty.
(** what the declarations of the instance write *)
Variable dc : nat -> ty.
Abbreviation VS := (vs N T).
Abbreviation VT := (vty N T).
Abbreviation INS := (ins N T dc).
Lemma simp_dts : forall m, simp m -> dts m = [] /\ (match m with SObj _ _ => True | _ => obs m = [] end).
Proof. intros m H. destruct m; try destruct H; split; try reflexivity; exact I. Qed.
Lemma nil_flat : forall (A B:Type) (f:A -> list B) l, (forall a, In a l -> f a = []) -> flat_map f l = [].
Proof. intros A B f l H. induction l as [|a l IH]; [reflexivity|]. cbn [flat_map]. rewrite (H a (or_introl eq_refl)). apply IH. intros b I. apply H. right. exact I. Qed.
Definition imgd (l:list nat) : list (nat*ty) := flat_map (fun v => map (fun x => (x, res_ty (dc x))) (VS v)) l.
Lemma dts_ins : forall s, flat_map dts (INS s) = imgd (keys (dts s)).
Proof.
  assert (L : forall l, Forall (fun s => flat_map dts (INS s) = imgd (keys (dts s))) l -> flat_map dts (insl N T dc l) = imgd (keys (flat_map dts l))).
  { intros l H. induction H as [|s r Hs _ IH]; [reflexivity|]. unfold insl. cbn [flat_map]. rewrite flat_map_app, Hs, keys_app. unfold imgd in *. rewrite flat_map_app, <- IH. reflexivity. }
  apply (stmt_ind_l (fun s => flat_map dts (INS s) = imgd (keys (dts s)))). intro s.
  assert (Lf : simp s -> flat_map dts (INS s) = imgd (keys (dts s))).
  { intro Sm. rewrite (proj1 (simp_dts s Sm)). apply nil_flat. intros m Im. exact (proj1 (simp_dts m (ins_simp N T dc s m Sm Im))). }
  destruct s; try (apply Lf; exact I); clear Lf.
  - intros Ha Hb. rewrite ins_if. cbn [flat_map dts]. rewrite app_nil_r, (L a Ha), (L b Hb), keys_app. unfold imgd. rewrite flat_map_app. reflexivity.
  - intros Ha. rewrite ins_loop. cbn [flat_map dts]. rewrite app_nil_r. exact (L b Ha).
  - intros Ha. rewrite ins_blk. cbn [flat_map dts]. rewrite app_nil_r. exact (L b Ha).
  - cbn [ins dts keys map fst]. unfold imgd. cbn [flat_map]. rewrite app_nil_r, flat_map_map. induction (VS v) as [|x l IH]; [reflexivity|]. cbn [flat_map map]. rewrite IH. reflexivity.
  - intros Ha. rewrite ins_lab. cbn [flat_map dts]. rewrite app_nil_r. exact (L b Ha). Qed.
Lemma dts_insl : forall l, flat_map dts (insl N T dc l) = imgd (keys (flat_map dts l)).
Proof. induction l as [|s r IH]; [reflexivity|]. unfold insl. cbn [flat_map]. rewrite flat_map_app, dts_ins, keys_app. unfold imgd in *. rewrite flat_map_app, <- IH. reflexivity. Qed.
Lemma obs_insl : forall l, flat_map obs (insl N T dc l) = map (fun ot => (fst ot, tau N (snd ot))) (flat_map obs l).
Proof.
  assert (L : forall l, Forall (fun s => flat_map obs (INS s) = map (fun ot => (fst ot, tau N (snd ot))) (obs s)) l -> flat_map obs (insl N T dc l) = map (fun ot => (fst ot, tau N (snd ot))) (flat_map obs l)).
  { intros l H. induction H as [|s r Hs _ IH]; [reflexivity|]. unfold insl. cbn [flat_map]. rewrite flat_map_app, Hs, map_app, <- IH. reflexivity. }
  assert (A : forall s, flat_map obs (INS s) = map (fun ot => (fst ot, tau N (snd ot))) (obs s)).
  2:{ intro l. apply L, Forall_forall. intros s _. apply A. }
  apply (stmt_ind_l (fun s => flat_map obs (INS s) = map (fun ot => (fst ot, tau N (snd ot))) (obs s))). intro s.
  assert (Ob : forall m, simp m -> (forall o t, m <> SObj o t) -> obs m = []) by (intros m Sm H; destruct m; try destruct Sm; try reflexivity; exfalso; exact (H _ _ eq_refl)).
  destruct s as [v t|p|p|v k p|v w|v p|p w|w|v|v|v u|v c|v k r|m p|a b|b|b|us|d f a|r q|r q w|v k r q|w|v t|xl xb|xe]; try reflexivity.
  - cbn [ins]. rewrite flat_map_map. apply nil_flat. reflexivity.
  - cbn [ins]. apply nil_flat. intros m Im. destruct (dat N T v); [destruct Im as [<-|[<-|[]]]; reflexivity|]. apply in_app_iff in Im as [Im|Im]; [destruct (isp N (T v) && i_lw N p); [destruct Im as [<-|[]]; reflexivity|destruct Im]|].
    apply in_map_iff in Im as (z & <- & _). reflexivity.
  - cbn [ins]. apply nil_flat. intros m Im. destruct (dat N T w); [destruct Im as [<-|[]]; reflexivity|]. apply in_app_iff in Im as [Im|Im]; [|destruct (isp N (T w) && i_sw N p); [destruct Im as [<-|[]]; reflexivity|destruct Im]].
    apply in_map_iff in Im as (z & <- & _). reflexivity.
  - intros Ha Hb. rewrite ins_if. cbn [flat_map obs]. rewrite app_nil_r, (L a Ha), (L b Hb), map_app. reflexivity.
  - intros Ha. rewrite ins_loop. cbn [flat_map obs]. rewrite app_nil_r. exact (L b Ha).
  - intros Ha. rewrite ins_blk. cbn [flat_map obs]. rewrite app_nil_r. exact (L b Ha).
  - cbn [ins]. apply nil_flat. intros m Im. destruct (dat N T w); [destruct Im as [<-|[]]; reflexivity|]. apply in_map_iff in Im as (z & <- & _). reflexivity.
  - cbn [ins]. apply nil_flat. intros m Im. destruct (dat N T v); [destruct Im as [<-|[<-|[]]]; reflexivity|]. apply in_map_iff in Im as (z & <- & _). reflexivity.
  - cbn [ins]. destruct (obj T w); [reflexivity|]. apply nil_flat. intros m Im. apply in_map_iff in Im as (z & <- & _). reflexivity.
  - cbn [ins]. apply nil_flat. intros m Im. apply in_map_iff in Im as (z & <- & _). reflexivity.
  - intros Ha. rewrite ins_lab. cbn [flat_map obs]. rewrite app_nil_r. exact (L xb Ha).
Qed.
Lemma keys_imgd : forall l, keys (imgd l) = flat_map VS l.
Proof. intro l. unfold imgd, keys. induction l as [|v l IH]; [reflexivity|]. cbn [flat_map]. rewrite map_app, IH, map_map. cbn [fst]. rewrite map_id. reflexivity. Qed.

(** what the instance defines is a constituent of what the generic statement defines *)
Lemma owner : forall s m x, simp s -> In m (INS s) -> In x (st_defs m) -> exists v, In v (st_defs s) /\ In x (VS v).
Proof.
  intros s m x Sm Im Ix. destruct s as [v t|p|p|v k p|v w|v p|p w|w|v|v|v u|v c|v k r|m0 p|a b|b|b|us|d f a|r q|r q w|v k r q|w|v t|xl xb|xe]; try destruct Sm; cbn [ins] in Im;
    try (destruct Im as [<-|[]]; first [destruct Ix as [<-|[]]; exists v; split; [left; reflexivity|apply rn_in; exact (vs_ne N OK T)]|destruct Ix]; fail).
  - apply in_map_iff in Im as ([y z] & <- & I). destruct Ix as [<-|[]]. exists v. split; [left; reflexivity|exact (in_combine_l _ _ _ _ I)].
  - exists v. split; [left; reflexivity|]. destruct (dat N T v); [destruct Im as [<-|[<-|[]]]; [destruct Ix|destruct Ix as [<-|[]]; apply rn_in; exact (vs_ne N OK T)]|].
    apply in_app_iff in Im as [Im|Im]; [destruct (isp N (T v) && i_lw N p); [destruct Im as [<-|[]]; destruct Ix|destruct Im]|].
    apply in_map_iff in Im as ([y z] & <- & I). destruct Ix as [<-|[]]. exact (in_combine_l _ _ _ _ I).
  - exfalso. destruct (dat N T w); [destruct Im as [<-|[]]; destruct Ix|]. apply in_app_iff in Im as [Im|Im]; [|destruct (isp N (T w) && i_sw N p); [destruct Im as [<-|[]]; destruct Ix|destruct Im]].
    apply in_map_iff in Im as (z & <- & _). destruct Ix.
  - destruct Im as [<-|[]]. cbn [st_defs] in *. apply in_flat_map in Ix as (v & A & B). eauto.
  - exfalso. destruct (dat N T w); [destruct Im as [<-|[]]; destruct Ix|]. apply in_map_iff in Im as (z & <- & _). destruct Ix.
  - exists v. split; [left; reflexivity|]. destruct (dat N T v); [destruct Im as [<-|[<-|[]]]; [destruct Ix|destruct Ix as [<-|[]]; apply rn_in; exact (vs_ne N OK T)]|].
    apply in_map_iff in Im as ([y z] & <- & I). destruct Ix as [<-|[]]. exact (in_combine_l _ _ _ _ I).
  - exfalso. destruct (obj T w); [destruct Im as [<-|[]]; destruct Ix|]. apply in_map_iff in Im as (z & <- & _). destruct Ix.
Qed.
Lemma ordl_app : forall a b seen, ordl (a ++ b) seen = ordl a seen && ordl b (seen ++ keys (flat_map dts a)).
Proof. induction a as [|s a IH]; intros b seen; [cbn; rewrite app_nil_r; reflexivity|]. cbn [app ordl flat_map]. rewrite IH, keys_app, app_assoc, andb_assoc. reflexivity. Qed.
Lemma ordl_simp : forall l seen, (forall m, In m l -> simp m) -> (forall m x, In m l -> In x (st_defs m) -> In x seen) -> ordl l seen = true.
Proof. induction l as [|m l IH]; intros seen Sm D; [reflexivity|]. cbn [ordl]. rewrite (proj1 (simp_dts m (Sm m (or_introl eq_refl)))). cbn [keys map]. rewrite app_nil_r.
  rewrite IH; [rewrite andb_true_r|intros; apply Sm; right; assumption|intros m0 x I; apply D; right; exact I].
  assert (E : forallb (fun v => smem_ v seen) (st_defs m) = true) by (apply forallb_forall; intros x I; apply smem_iff; exact (D m x (or_introl eq_refl) I)).
  specialize (Sm m (or_introl eq_refl)). destruct m; try destruct Sm; exact E. Qed.
Definition O_ok (s:stmt) : Prop := forall seen seen', ord s seen = true -> (forall v x, In v seen -> In x (VS v) -> In x seen') -> ordl (INS s) seen' = true.
Lemma grow : forall s seen seen', (forall v x, In v seen -> In x (VS v) -> In x seen') -> forall v x, In v (seen ++ keys (flat_map dts s)) -> In x (VS v) -> In x (seen' ++ keys (flat_map dts (insl N T dc s))).
Proof. intros s seen seen' H v x I J. apply in_app_iff in I as [I|I]; apply in_app_iff; [left; exact (H v x I J)|right]. rewrite dts_insl, keys_imgd. apply in_flat_map. eauto. Qed.
Lemma ol_ok : forall l, Forall O_ok l -> forall seen seen', ordl l seen = true -> (forall v x, In v seen -> In x (VS v) -> In x seen') -> ordl (insl N T dc l) seen' = true.
Proof. intros l H. induction H as [|s r Hs _ IH]; intros seen seen' O Hi; [reflexivity|]. cbn [ordl] in O. apply andb_prop in O as [O1 O2]. unfold insl. cbn [flat_map]. rewrite ordl_app.
  rewrite (Hs seen seen' O1 Hi). apply (IH (seen ++ keys (dts s))); [exact O2|]. intros v x I J.
  assert (Z : keys (dts s) = keys (flat_map dts [s])) by (cbn [flat_map]; rewrite app_nil_r; reflexivity). rewrite Z in I.
  pose proof (grow [s] seen seen' Hi v x I J) as K. unfold insl in K. cbn [flat_map] in K. rewrite app_nil_r in K. exact K. Qed.
Lemma o_ok : forall s, O_ok s.
Proof. apply (stmt_ind_l O_ok). intro s.
  assert (Lf : simp s -> O_ok s).
  { intros Sm seen seen' O Hi. apply ordl_simp; [intros m Im; exact (ins_simp N T dc s m Sm Im)|]. intros m x Im Ix. destruct (owner s m x Sm Im Ix) as (v & A & B). apply (Hi v x); [|exact B].
    assert (E : forallb (fun v => smem_ v seen) (st_defs s) = true) by (destruct s; try destruct Sm; exact O). rewrite forallb_forall in E. apply smem_iff. exact (E v A). }
  destruct s; try (apply Lf; exact I); clear Lf.
  - intros Ha Hb seen seen' O Hi. rewrite ord_if in O. apply andb_prop in O as [O1 O2]. rewrite ins_if. cbn [ordl]. rewrite ord_if, (ol_ok a Ha seen seen' O1 Hi), andb_true_r. exact (ol_ok b Hb _ _ O2 (grow a seen seen' Hi)).
  - intros Ha seen seen' O Hi. rewrite ord_loop in O. rewrite ins_loop. cbn [ordl]. rewrite ord_loop, andb_true_r. exact (ol_ok b Ha seen seen' O Hi).
  - intros Ha seen seen' O Hi. rewrite ord_blk in O. rewrite ins_blk. cbn [ordl]. rewrite ord_blk, andb_true_r. exact (ol_ok b Ha seen seen' O Hi).
  - intros seen seen' _ _. cbn [ins]. generalize seen'. induction (VS v) as [|x l IH]; intro sn; [reflexivity|]. cbn [map ordl]. rewrite IH. reflexivity.
  - intros Ha seen seen' O Hi. change (ord (SLab l b) seen) with (ord (SBlk b) seen) in O. rewrite ord_blk in O. rewrite ins_lab. cbn [ordl]. change (ord (SLab l (insl N T dc b)) seen') with (ord (SBlk (insl N T dc b)) seen').
    rewrite ord_blk, andb_true_r. exact (ol_ok b Ha seen seen' O Hi). Qed.

(* ---------- the names are distinct ---------- *)
(** a declared name, with whether it is that of an object *)
Fixpoint tn (s:stmt) : list (bool*nat) :=
  match s with SObj v _ => [(true,v)] | SDecl v _ => [(false,v)] | SIf a b => flat_map tn a ++ flat_map tn b | SLoop b | SBlk b | SLab _ b => flat_map tn b | _ => [] end.
Definition img1 (z:bool*nat) : list (bool*nat) := if fst z then [z] else map (pair false) (VS (snd z)).
Lemma by_blocks : forall (A:Type) (f:stmt -> list A) (h:stmt -> list A), (forall s, simp s -> h s = f s) -> (forall v t, h (SDecl v t) = f (SDecl v t)) ->
  (forall a b, h (SIf a b) = flat_map h a ++ flat_map h b) -> (forall a b, f (SIf a b) = flat_map f a ++ flat_map f b) ->
  (forall b, h (SLoop b) = flat_map h b) -> (forall b, f (SLoop b) = flat_map f b) -> (forall b, h (SBlk b) = flat_map h b) -> (forall b, f (SBlk b) = flat_map f b) ->
  (forall l b, h (SLab l b) = flat_map h b) -> (forall l b, f (SLab l b) = flat_map f b) -> forall s, h s = f s.
Proof. intros A f h S D I1 I2 L1 L2 B1 B2 K1 K2.
  assert (L : forall l, Forall (fun s => h s = f s) l -> flat_map h l = flat_map f l) by (intros l H; induction H as [|s r Hs _ IH]; [reflexivity|]; cbn [flat_map]; rewrite Hs, IH; reflexivity).
  apply (stmt_ind_l (fun s => h s = f s)). intro s. destruct s; try (apply S; exact I).
  - intros Ha Hb. rewrite I1, I2, (L a Ha), (L b Hb). reflexivity.
  - intros Ha. rewrite L1, L2. exact (L b Ha).
  - intros Ha. rewrite B1, B2. exact (L b Ha).
  - apply D.
  - intros Ha. rewrite K1, K2. exact (L b Ha). Qed.
Lemma dnums_go : forall l, (fix go (l:list stmt) : list nat := match l with [] => [] | x::r => dnums x ++ go r end) l = flat_map dnums l.
Proof. induction l as [|s r IH]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma map_flat : forall (A B C:Type) (f:B -> C) (g:A -> list B) l, map f (flat_map g l) = flat_map (fun a => map f (g a)) l.
Proof. intros A B C f g l. induction l as [|a l IH]; [reflexivity|]. cbn [flat_map]. rewrite map_app, IH. reflexivity. Qed.
Lemma filter_flat : forall (A B:Type) (f:B -> bool) (g:A -> list B) l, filter f (flat_map g l) = flat_map (fun a => filter f (g a)) l.
Proof. intros A B f g l. induction l as [|a l IH]; [reflexivity|]. cbn [flat_map]. rewrite filter_app, IH. reflexivity. Qed.
Lemma tn_dnums : forall s, map snd (tn s) = dnums s.
Proof. apply (by_blocks nat dnums (fun s => map snd (tn s))).
  - intros s Sm. destruct s; try destruct Sm; reflexivity.
  - reflexivity.
  - intros a b. cbn [tn]. rewrite map_app, !map_flat. reflexivity.
  - intros a b. cbn [dnums]. rewrite !dnums_go. reflexivity.
  - intros b. cbn [tn]. apply map_flat.
  - intros b. cbn [dnums]. apply dnums_go.
  - intros b. cbn [tn]. apply map_flat.
  - intros b. cbn [dnums]. apply dnums_go.
  - intros l b. cbn [tn]. apply map_flat.
  - intros l b. cbn [dnums]. apply dnums_go. Qed.
Lemma tn_dts : forall s, map snd (filter (fun z => negb (fst z)) (tn s)) = keys (dts s).
Proof. apply (by_blocks nat (fun s => keys (dts s)) (fun s => map snd (filter (fun z => negb (fst z)) (tn s)))).
  - intros s Sm. destruct s; try destruct Sm; reflexivity.
  - reflexivity.
  - intros a b. cbn [tn]. rewrite filter_app, map_app, !filter_flat, !map_flat. reflexivity.
  - intros a b. cbn [dts]. unfold keys. rewrite map_app, !map_flat. reflexivity.
  - intros b. cbn [tn]. rewrite filter_flat. apply map_flat.
  - intros b. cbn [dts]. apply map_flat.
  - intros b. cbn [tn]. rewrite filter_flat. apply map_flat.
  - intros b. cbn [dts]. apply map_flat.
  - intros l b. cbn [tn]. rewrite filter_flat. apply map_flat.
  - intros l b. cbn [dts]. apply map_flat. Qed.
Lemma tn_obs : forall s, map snd (filter fst (tn s)) = keys (obs s).
Proof. apply (by_blocks nat (fun s => keys (obs s)) (fun s => map snd (filter fst (tn s)))).
  - intros s Sm. destruct s; try destruct Sm; reflexivity.
  - reflexivity.
  - intros a b. cbn [tn]. rewrite filter_app, map_app, !filter_flat, !map_flat. reflexivity.
  - intros a b. cbn [obs]. unfold keys. rewrite map_app, !map_flat. reflexivity.
  - intros b. cbn [tn]. rewrite filter_flat. apply map_flat.
  - intros b. cbn [obs]. apply map_flat.
  - intros b. cbn [tn]. rewrite filter_flat. apply map_flat.
  - intros b. cbn [obs]. apply map_flat.
  - intros l b. cbn [tn]. rewrite filter_flat. apply map_flat.
  - intros l b. cbn [obs]. apply map_flat. Qed.
Lemma flat_map_flat : forall (A B C:Type) (f:B -> list C) (g:A -> list B) l, flat_map f (flat_map g l) = flat_map (fun a => flat_map f (g a)) l.
Proof. intros A B C f g l. induction l as [|a l IH]; [reflexivity|]. cbn [flat_map]. rewrite flat_map_app, IH. reflexivity. Qed.
Lemma tn_ins : forall s, flat_map tn (INS s) = flat_map img1 (tn s).
Proof.
  apply (by_blocks _ (fun s => flat_map img1 (tn s)) (fun s => flat_map tn (INS s))).
  - intros s Sm. assert (E : (exists v t, s = SObj v t) \/ (forall v t, s <> SObj v t)) by (destruct s; try (right; discriminate); left; eauto). destruct E as [(v & t & ->)|E]; [reflexivity|].
    replace (tn s) with (@nil (bool*nat)) by (destruct s; try destruct Sm; try reflexivity; exfalso; exact (E _ _ eq_refl)). apply nil_flat. intros m Im.
    pose proof (ins_simp N T dc s m Sm Im) as Smm. destruct m; try destruct Smm; try reflexivity. exfalso.
    assert (O : In (v,t) (flat_map obs (insl N T dc [s]))) by (apply in_flat_map; exists (SObj v t); split; [unfold insl; cbn [flat_map]; rewrite app_nil_r; exact Im|left; reflexivity]).
    rewrite obs_insl in O. cbn [flat_map] in O. rewrite app_nil_r in O. replace (obs s) with (@nil (nat*ty)) in O by (destruct s; try destruct Sm; try reflexivity; exfalso; exact (E _ _ eq_refl)). destruct O.
  - intros v t. cbn [ins tn flat_map]. unfold img1. cbn [fst snd]. rewrite app_nil_r, flat_map_map. induction (VS v) as [|x l IH]; [reflexivity|]. cbn [flat_map map]. rewrite IH. reflexivity.
  - intros a b. rewrite ins_if. cbn [flat_map tn]. rewrite app_nil_r. unfold insl. rewrite !flat_map_flat. reflexivity.
  - intros a b. cbn [tn]. rewrite flat_map_app, !flat_map_flat. reflexivity.
  - intros b. rewrite ins_loop. cbn [flat_map tn]. rewrite app_nil_r. unfold insl. apply flat_map_flat.
  - intros b. cbn [tn]. apply flat_map_flat.
  - intros b. rewrite ins_blk. cbn [flat_map tn]. rewrite app_nil_r. unfold insl. apply flat_map_flat.
  - intros b. cbn [tn]. apply flat_map_flat.
  - intros l b. rewrite ins_lab. cbn [flat_map tn]. rewrite app_nil_r. unfold insl. apply flat_map_flat.
  - intros l b. cbn [tn]. apply flat_map_flat. Qed.
End Decl.

(* ====================== the subroutine written is an instance ====================== *)
Lemma nodup_filter : forall (f:bool*nat -> bool) l, NoDup (map snd l) -> NoDup (map snd (filter f l)).
Proof. intros f l. induction l as [|z l IH]; intro H; [constructor|]. cbn [map] in H. apply NoDup_cons_iff in H as [A B]. cbn [filter]. destruct (f z); [|exact (IH B)].
  cbn [map]. constructor; [|exact (IH B)]. intro I0. apply A. apply in_map_iff in I0 as (y & E & I0). apply filter_In in I0 as [I0 _]. apply in_map_iff. eauto. Qed.
Lemma filter_vars : forall l:list nat, map snd (filter (fun z:bool*nat => negb (fst z)) (map (pair false) l)) = l.
Proof. induction l as [|v l IH]; [reflexivity|]. cbn [map filter fst negb snd]. rewrite IH. reflexivity. Qed.
Lemma nodup_img : forall T l, (forall v i, ~ In (true, i_enc N v i) l) -> NoDup (map snd l) -> NoDup (map snd (flat_map (img1 T) l)).
Proof. intros T l F. induction l as [|z l IH]; intro H; [constructor|]. cbn [map flat_map] in *. apply NoDup_cons_iff in H as [A B]. rewrite map_app. apply NoDup_app.
  - unfold img1. destruct (fst z); [repeat constructor; intros []|]. rewrite map_map. cbn [snd]. rewrite map_id. apply (vs_nodup N OK).
  - apply IH; [intros v i J; exact (F v i (or_intror J))|exact B].
  - intros x I J. apply in_map_iff in J as (y & Ey & J). apply in_flat_map in J as (z' & Iz & J). apply A. apply in_map_iff. exists z'. split; [|exact Iz].
    unfold img1 in I, J. destruct z as [bz nz], z' as [bz' nz']. cbn [fst snd] in *.
    destruct bz, bz'; cbn [map] in I.
    + destruct I as [<-|[]]. destruct J as [<-|[]]. cbn [snd] in Ey. exact Ey.
    + exfalso. destruct I as [<-|[]]. apply in_map_iff in J as (u & <- & J). cbn [snd] in Ey. subst u. apply in_vs in J as (i & _ & E). exact (F nz' i (or_introl (f_equal (pair true) E))).
    + exfalso. destruct J as [<-|[]]. cbn [snd] in Ey. subst x. rewrite map_map in I. cbn [snd] in I. rewrite map_id in I. apply in_vs in I as (i & _ & E). apply (F nz i). right. rewrite <- E. exact Iz.
    + rewrite map_map in I. cbn [snd] in I. rewrite map_id in I. apply in_map_iff in J as (u & <- & J). cbn [snd] in Ey. subst u. rewrite <- (vs_mv N OK T _ _ I), <- (vs_mv N OK T _ _ J). reflexivity. Qed.
Lemma vcs_flat : forall t a, no_struct t = true -> In a (vcs N t) -> no_struct a = true.
Proof. intros t a H I. unfold vcs in I. destruct (par N t) as [[l|c]|] eqn:E.
  - apply in_map_iff in I as ([q u] & <- & I). destruct t as [| |k s]; try discriminate E. pose proof (proj2 (proj2 (io_refs N OK s l E)) q u I) as R. destruct u; [reflexivity|discriminate R|reflexivity].
  - destruct I as [<-|[]]. reflexivity.
  - destruct I as [<-|[]]. destruct t; [reflexivity|discriminate H|reflexivity]. Qed.
Lemma look_fun : forall (f:nat -> ty) e, (forall p, In p e -> snd p = f (fst p)) -> forall x, In x (keys e) -> tlookup e x = Some (f x).
Proof. intros f e. induction e as [|[y t] e IH]; intros H x I; [destruct I|]. cbn [tlookup]. destruct (Nat.eqb_spec y x) as [->|Ne]; [f_equal; exact (H (x,t) (or_introl eq_refl))|].
  apply IH; [intros p J; apply H; right; exact J|]. destruct I as [E|I]; [exfalso; exact (Ne E)|exact I]. Qed.
Lemma look_map : forall (h:ty -> ty) e o, tlookup (map (fun ot => (fst ot, h (snd ot))) e) o = option_map h (tlookup e o).
Proof. intros h e o. induction e as [|[y t] e IH]; [reflexivity|]. cbn. destruct (Nat.eqb y o); [reflexivity|exact IH]. Qed.

Variables (P P':prog) (g:fn) (nm:nat).
(** the names of the constituents are the names of no object of the body *)
Definition apart : Prop := forall v i, ~ In (i_enc N v i) (keys (flat_map obs (body g))).
(** the type of the result, with the arguments written in, has the constituents of the leaves of the generic one, in order *)
Definition ret_written : Prop := ret_tys (option_map (tau N) (ret g)) = flat_map (fun t => map snd (fcs N t)) (ret_tys (ret g)).
Hypothesis Ge : gen_ok P g = true.
Hypothesis Ap : apart.
Hypothesis Rw : ret_written.
Hypothesis Hd : forall f, In f (fn_calls g) -> head_ok N P P' f.
Abbreviation T := (gty g).
Abbreviation g' := (write P nm g).
Abbreviation Dg := (dty P g).
Definition ltn : list (bool*nat) := map (pair false) (keys (params g)) ++ flat_map tn (body g).

Lemma ge_split : own_b g = true /\ (forall p, In p (gtypes g) -> std N (snd p) = true /\ no_struct (snd p) = true) /\ ordl (body g) (keys (params g)) = true /\
  forallb (body_ok N T (infer P g) (gvok g) P (ret g)) (body g) = true /\ cov T P (fr0 P g) (body g) = true.
Proof. unfold gen_ok in Ge. apply andb_prop in Ge as [H E]. apply andb_prop in H as [H D]. apply andb_prop in H as [H C]. apply andb_prop in H as [A B].
  split; [exact A|]. split; [|auto]. intros p I. rewrite forallb_forall in B. apply andb_prop. exact (B p I). Qed.
Lemma ltn_names : map snd ltn = map fst (params g) ++ flat_map dnums (body g).
Proof. unfold ltn. rewrite map_app, map_map, map_flat. cbn [snd]. rewrite map_id. f_equal. apply flat_map_ext. exact tn_dnums. Qed.
Lemma ltn_nodup : NoDup (map snd ltn).
Proof. rewrite ltn_names. destruct ge_split as [A _]. unfold own_b in A. cbv zeta in A. apply andb_prop in A as [A _]. apply nodup_iff, A. Qed.
Lemma ltn_static : forall v, In v (map snd ltn) -> isstatn v = false.
Proof. rewrite ltn_names. destruct ge_split as [A _]. unfold own_b in A. cbv zeta in A. apply andb_prop in A as [_ A]. intros v I. rewrite forallb_forall in A. apply negb_true_iff, (A v I). Qed.
Lemma ltn_vars : map snd (filter (fun z => negb (fst z)) ltn) = keys (gtypes g).
Proof. unfold ltn, gtypes. rewrite filter_app, map_app, keys_app, filter_flat, map_flat. f_equal.
  - induction (keys (params g)) as [|v l IH]; [reflexivity|]. cbn. rewrite IH. reflexivity.
  - unfold keys at 1. rewrite map_flat. apply flat_map_ext. exact tn_dts. Qed.
Lemma ltn_objs : map snd (filter fst ltn) = keys (flat_map obs (body g)).
Proof. unfold ltn. rewrite filter_app, map_app, filter_flat, map_flat. replace (map snd (filter fst (map (pair false) (keys (params g))))) with (@nil nat).
  - unfold keys at 1. rewrite map_flat. cbn [app]. apply flat_map_ext. exact tn_obs.
  - induction (keys (params g)) as [|v l IH]; [reflexivity|exact IH]. Qed.
Lemma gty_flat : forall v, gvok g v = true -> no_struct (T v) = true.
Proof. intros v V. unfold gvok in V. unfold gty. destruct (tlookup (gtypes g) v) as [t|] eqn:E; [|discriminate V]. destruct ge_split as (_ & B & _).
  assert (I : exists p, In p (gtypes g) /\ snd p = t).
  { revert E. generalize (gtypes g). intro e. induction e as [|[a u] e IH]; intro E; [discriminate E|]. cbn in E. destruct (Nat.eqb a v); [injection E as ->; exists (a,t); split; [left|]; reflexivity|].
    destruct (IH E) as (p & A & C). exists p. split; [right; exact A|exact C]. }
  destruct I as (p & A & <-). exact (proj2 (B p A)). Qed.
Lemma gty_std : forall v, gvok g v = true -> std N (T v) = true.
Proof. intros v V. unfold gvok in V. unfold gty. destruct (tlookup (gtypes g) v) as [t|] eqn:E; [|discriminate V]. destruct ge_split as (_ & B & _).
  assert (I : exists p, In p (gtypes g) /\ snd p = t).
  { revert E. generalize (gtypes g). intro e. induction e as [|[a u] e IH]; intro E; [discriminate E|]. cbn in E. destruct (Nat.eqb a v); [injection E as ->; exists (a,t); split; [left|]; reflexivity|].
    destruct (IH E) as (p & A & C). exists p. split; [right; exact A|exact C]. }
  destruct I as (p & A & <-). exact (proj1 (B p A)). Qed.
Lemma vty_flat : forall x, gvok g (i_mv N x) = true -> res_ty (vty N T x) = vty N T x.
Proof. intros x V. assert (F : no_struct (vty N T x) = true).
  { unfold vty. destruct (nth_in_or_default (i_ix N x) (vcs N (T (i_mv N x))) TInt) as [I0| ->]; [exact (vcs_flat _ _ (gty_flat _ V) I0)|reflexivity]. }
  destruct (vty N T x); [reflexivity|discriminate F|reflexivity]. Qed.

Lemma dty_res : forall x, gvok g (i_mv N x) = true -> res_ty (Dg x) = vty N T x.
Proof. intros x V. unfold dty. destruct (Nat.eqb (i_ix N x) 0); [|apply vty_flat, V]. destruct (rc P g (i_mv N x)) as [r|]; [|apply vty_flat, V].
  destruct (ty_eqb (res_ty (tau N r)) (vty N T x)) eqn:E; [exact (ty_eqb_eq _ _ E)|apply vty_flat, V]. Qed.
Lemma ltn' : map (pair false) (keys (params g')) ++ flat_map tn (body g') = flat_map (img1 T) ltn.
Proof. unfold ltn. rewrite flat_map_app. f_equal.
  - cbn [write params]. unfold keys. rewrite map_flat, map_flat. rewrite !flat_map_map. apply flat_map_ext. intros [v t]. unfold img1. cbn [fst snd]. rewrite !map_map. cbn [fst]. reflexivity.
  - cbn [write body]. unfold insl. rewrite !flat_map_flat. apply flat_map_ext. exact (tn_ins T Dg). Qed.
Lemma names' : map fst (params g') ++ flat_map dnums (body g') = map snd (flat_map (img1 T) ltn).
Proof. rewrite <- ltn', map_app, map_map, map_flat. cbn [snd]. rewrite map_id. f_equal. symmetry. apply flat_map_ext. exact tn_dnums. Qed.
Lemma obj_in : forall o, In (true,o) ltn -> In o (keys (flat_map obs (body g))).
Proof. intros o I. rewrite <- ltn_objs. apply in_map_iff. exists (true,o). split; [reflexivity|]. apply filter_In. auto. Qed.
Lemma own' : resolve_fn g' = g' /\ resolve_body g' = body g'.
Proof. apply own_resolved; rewrite names'.
  - apply nodup_img; [|exact ltn_nodup]. intros v i J. exact (Ap v i (obj_in _ J)).
  - intros x I. apply in_map_iff in I as ([b y] & <- & I). cbn [snd]. apply in_flat_map in I as ([b0 z] & I & J). unfold img1 in J. cbn [fst snd] in J. destruct b0.
    + destruct J as [E|[]]. injection E as <- <-. apply ltn_static. apply in_map_iff. exists (true,z). auto.
    + apply in_map_iff in J as (u & E & J). injection E as <- <-. apply in_vs in J as (i & _ & ->). apply (io_names N OK). Qed.
Lemma own_g : resolve_body g = body g.
Proof. apply own_resolved; rewrite <- ltn_names; [exact ltn_nodup|exact ltn_static]. Qed.
Lemma ti_g : vars (infer P g) = gtypes g /\ objs (infer P g) = flat_map obs (body g).
Proof. unfold infer. rewrite own_g. destruct ge_split as (_ & _ & O & _).
  pose proof (nodup_filter (fun z => negb (fst z)) _ ltn_nodup) as Nv. rewrite ltn_vars in Nv. unfold gtypes in Nv. rewrite keys_app in Nv. destruct (nodup_split _ _ _ Nv) as (A1 & A2 & A3).
  pose proof (nodup_filter fst _ ltn_nodup) as No. rewrite ltn_objs in No.
  destruct (infer_l P (body g) (proj2 (Forall_forall _ _) (fun s _ => infer_all P s)) (mkTI (params g) [] []) (keys (params g)) O (fun v I => I) A2 No) as [E1 E2]; [|intros v _ []|split; [exact E1|exact E2]].
  intros v I J. exact (A3 v J I). Qed.
Lemma ti_g' : vars (infer P' g') = params g' ++ imgd T Dg (keys (flat_map dts (body g))) /\ objs (infer P' g') = map (fun ot => (fst ot, tau N (snd ot))) (flat_map obs (body g)).
Proof. unfold infer. rewrite (proj2 own'). destruct ge_split as (_ & _ & O & _).
  assert (Nd : NoDup (map snd (map (pair false) (keys (params g')) ++ flat_map tn (body g')))) by (rewrite ltn'; apply nodup_img; [intros v i J; exact (Ap v i (obj_in _ J))|exact ltn_nodup]).
  pose proof (nodup_filter (fun z => negb (fst z)) _ Nd) as Nv. rewrite filter_app, map_app, filter_flat, map_flat in Nv. rewrite (flat_map_ext _ _ tn_dts) in Nv.
  assert (Ep : map snd (filter (fun z => negb (fst z)) (map (pair false) (keys (params g')))) = keys (params g')) by apply filter_vars.
  rewrite Ep in Nv. destruct (nodup_split _ _ _ Nv) as (_ & A2 & A3).
  pose proof (nodup_filter fst _ Nd) as No. rewrite filter_app, map_app, filter_flat, map_flat in No. rewrite (flat_map_ext _ _ tn_obs) in No. apply nodup_split in No as (_ & No & _).
  assert (Kd : flat_map (fun s => keys (dts s)) (body g') = keys (flat_map dts (body g'))) by (unfold keys; rewrite map_flat; reflexivity).
  assert (Ko : flat_map (fun s => keys (obs s)) (body g') = keys (flat_map obs (body g'))) by (unfold keys; rewrite map_flat; reflexivity).
  rewrite Kd in A2, A3. rewrite Ko in No.
  assert (O' : ordl (body g') (keys (params g')) = true).
  { cbn [write body]. apply (ol_ok T Dg (body g) (proj2 (Forall_forall _ _) (fun s _ => o_ok T Dg s)) (keys (params g)) _ O). intros v x I J. cbn [write params]. unfold keys. rewrite map_flat. apply in_flat_map.
    apply in_map_iff in I as (pt & <- & I). exists pt. split; [exact I|]. rewrite map_map. cbn [fst]. rewrite map_id. exact J. }
  destruct (infer_l P' (body g') (proj2 (Forall_forall _ _) (fun s _ => infer_all P' s)) (mkTI (params g') [] []) (keys (params g')) O' (fun v I => I) A2 No) as [E1 E2]; [|intros v _ []|].
  - intros v I J. exact (A3 v J I).
  - cbn [vars objs app] in E1, E2. rewrite E1, E2. cbn [write body]. rewrite dts_insl, obs_insl. auto. Qed.

(** neither a constituent nor a variable of the generic body has the name of an object *)
Lemma enc_obj : forall v i, obj T (i_enc N v i) = false.
Proof. intros v i. unfold obj, gty. destruct (tlookup (gtypes g) (i_enc N v i)) as [t|] eqn:E.
  - assert (V : gvok g (i_enc N v i) = true) by (unfold gvok; rewrite E; reflexivity). pose proof (gty_flat _ V) as F. unfold gty in F. rewrite E in F. destruct t; [reflexivity|discriminate F|reflexivity].
  - destruct (tlookup (flat_map obs (body g)) (i_enc N v i)) eqn:O; [|reflexivity]. exfalso. apply (Ap v i), look_in. congruence. Qed.
Lemma pars_obj : forall p, In p (map fst (params g)) -> ~ OB T p.
Proof. intros p I. assert (V : gvok g p = true).
  { unfold gvok. assert (K : In p (keys (gtypes g))) by (unfold gtypes; rewrite keys_app; apply in_app_iff; left; exact I). apply look_in in K. destruct (tlookup (gtypes g) p); [reflexivity|congruence]. }
  unfold OB. rewrite (vok_obj N T (gvok g) gty_std p V). discriminate. Qed.
Theorem written_instance : instance_rel (vs N T) (i_mv N) (am N (fn_calls g)) no_ins (nev N T (gvok g)) P P' g g'.
Proof.
  destruct ti_g as [V O]. destruct ti_g' as [V' O']. destruct ge_split as (_ & _ & _ & Bo & Co).
  assert (Tv1 : forall v x, gvok g v = true -> In x (vs N T v) -> tlookup (vars (infer P' g')) x = Some (vty N T x)).
  { intros v x H I. rewrite V'. apply (look_fun (vty N T)).
    * intros p J. apply in_app_iff in J as [J|J].
      -- cbn [write params] in J. apply in_flat_map in J as (pt & _ & J). apply in_map_iff in J as (y & <- & _). reflexivity.
      -- unfold imgd in J. apply in_flat_map in J as (w & Iw & J). apply in_map_iff in J as (y & <- & Iy). cbn [fst snd]. apply dty_res. rewrite (vs_mv N OK T _ _ Iy).
         assert (K : In w (keys (gtypes g))) by (unfold gtypes; rewrite keys_app; apply in_app_iff; right; exact Iw). apply look_in in K. unfold gvok. destruct (tlookup (gtypes g) w); [reflexivity|congruence].
    * assert (K : In v (keys (gtypes g))) by (apply look_in; unfold gvok in H; destruct (tlookup (gtypes g) v); [discriminate|discriminate H]).
      unfold gtypes in K. rewrite keys_app in K. rewrite keys_app. apply in_app_iff. apply in_app_iff in K as [K|K]; [left|right].
      -- cbn [write params]. unfold keys. rewrite map_flat. apply in_flat_map. apply in_map_iff in K as (pt & <- & K). exists pt. split; [exact K|]. rewrite map_map. cbn [fst]. rewrite map_id. exact I.
      -- rewrite keys_imgd. apply in_flat_map. eauto. }
  exists (OB T), (OB T). constructor.
  - exists (vty N T). reflexivity.
  - exact pars_obj.
  - cbn [write body ret]. apply (written_rel N OK T Dg (infer P g) (infer P' g') (gvok g) gty_std enc_obj) with (F0 := fr0 P g).
    + intros v H. rewrite V. unfold gvok in H. unfold gty. destruct (tlookup (gtypes g) v); [reflexivity|discriminate H].
    + exact Tv1.
    + intros o t H. rewrite O in H. rewrite O', look_map, H. reflexivity.
    + exact Rw.
    + split; reflexivity.
    + reflexivity.
    + exact Bo.
    + exact Co.
    + exact Hd.
  - intros a b a' b' I Ea Eb Va Vb. unfold s12_routes at 1. cbn [write routes]. apply prod_routes_prod with (kap := i_mv N) (ps' := map fst (params g')) (a := a) (b := b); try assumption.
    intros q Iq. cbn [write params] in Iq. rewrite map_flat in Iq. apply in_flat_map in Iq as (pt & _ & Iq). rewrite map_map in Iq. cbn [fst] in Iq. rewrite map_id in Iq. rewrite (vs_mv N OK T _ _ Iq). exact Iq.
  - unfold s12_routes at 1. cbn [write routes]. unfold further_ret. generalize (s12_routes g). intro rs.
    assert (E : forall ab, existsb (fun r:slot*slot => match snd r with SlRet l => Nat.eqb l 3 | _ => false end) (list_prod (lifts (vs N T) (fst ab)) (lifts (vs N T) (snd ab))) = match snd ab with SlRet l => Nat.eqb l 3 | _ => false end).
    { intros [a b]. cbn [fst snd].
      assert (Y : forall a0 c, existsb (fun r:slot*slot => match snd r with SlRet l => Nat.eqb l 3 | _ => false end) (map (fun y => (a0,y)) c) = existsb (fun s => match s with SlRet l => Nat.eqb l 3 | _ => false end) c).
      { intros a0 c. induction c as [|y c IHc]; [reflexivity|]. cbn [map existsb snd]. rewrite IHc. reflexivity. }
      assert (Z : forall A c, existsb (fun r:slot*slot => match snd r with SlRet l => Nat.eqb l 3 | _ => false end) (list_prod A c) = match A with [] => false | _ => existsb (fun s => match s with SlRet l => Nat.eqb l 3 | _ => false end) c end).
      { intros A c. induction A as [|a0 A IH]; [reflexivity|]. cbn [list_prod]. rewrite existsb_app, IH.
        rewrite Y. destruct A; [apply orb_false_r|apply orb_diag]. }
      rewrite Z. assert (Na : lifts (vs N T) a <> []) by (destruct a as [p l|l|]; cbn; [pose proof (vs_ne N OK T p) as X; destruct (vs N T p); [congruence|discriminate]|discriminate|discriminate]).
      destruct (lifts (vs N T) a); [congruence|]. destruct b as [pb lb|lb|]; cbn [lifts]; [|cbn; apply orb_false_r|reflexivity]. induction (vs N T pb) as [|q r IH]; [reflexivity|exact IH]. }
    induction rs as [|ab rs IH]; [reflexivity|]. unfold prod_routes. cbn [flat_map existsb]. rewrite existsb_app, E. f_equal. exact IH.
  - intros v u Nv Iu. cbn [write body ret]. apply (data_off N OK T Dg (infer P g) (infer P' g') (gvok g) Tv1 P P' (ret g) (option_map (tau N) (ret g)) Rw (body g) Bo Hd v u Nv Iu).
Qed.
Theorem write_ok : forall dt, frame_ok P dt false false g -> frame_ok P' dt false false g'.
Proof. intros dt F. eapply (instance_same_ok (vs_mv N OK T) (vs_nodup N OK T) (vs_ne N OK T)); [|exact written_instance|exact F]. reflexivity. Qed.
End WithTable.

(* ====================== the headings, as a boolean ====================== *)
Section Heads.
Context {TB:Table}.
Definition params_eqb (a b:list (nat*ty)) : bool := Nat.eqb (length a) (length b) && forallb (fun z => Nat.eqb (fst (fst z)) (fst (snd z)) && ty_eqb (snd (fst z)) (snd (snd z))) (combine a b).
Lemma params_eqb_ok : forall a b, params_eqb a b = true -> a = b.
Proof. intros a. induction a as [|[x t] a IH]; intros [|[y u] b] H; try discriminate H; [reflexivity|]. unfold params_eqb in *. cbn [length combine forallb fst snd] in H.
  apply andb_prop in H as [L H]. apply andb_prop in H as [H R]. apply andb_prop in H as [A B]. apply Nat.eqb_eq in A. apply ty_eqb_eq in B. subst. f_equal. apply IH. rewrite R, andb_true_r. exact L. Qed.
(** [cn p i]: the name that the callee of the instance has for the [i]th constituent of the parameter [p] *)
Definition head_b (N:targs) (P Q:prog) (cn:nat -> nat -> nat) (f:nat) : bool :=
  match find_fn P f, find_fn Q (i_fn N f) with
  | Some h, Some h' =>
      params_eqb (params h') (flat_map (fun pt => map (fun i => (cn (fst pt) i, nth i (vcs N (snd pt)) TInt)) (seq 0 (length (vcs N (snd pt))))) (params h)) &&
      forallb (fun ab => slot_in (ksl (i_cm N f) (fst ab)) (ksl (i_cm N f) (snd ab)) (s12_routes h)) (s12_routes h') &&
      Bool.eqb (further_ret (s12_routes h')) (further_ret (s12_routes h)) &&
      forallb (fun pt => forallb (fun i => Nat.eqb (i_cm N f (cn (fst pt) i)) (fst pt)) (seq 0 (length (vcs N (snd pt))))) (params h)
  | None, _ => true | _, None => false end.
Lemma head_b_ok : forall N P Q cn f, head_b N P Q cn f = true -> head_ok N P Q f.
Proof. intros N P Q cn f H h E. unfold head_b in H. rewrite E in H. destruct (find_fn Q (i_fn N f)) as [h'|]; [|discriminate H]. apply andb_prop in H as [H Hn]. apply andb_prop in H as [H C]. apply andb_prop in H as [A B].
  exists h', cn. split; [reflexivity|]. split; [exact (params_eqb_ok _ _ A)|]. split; [|split; [|apply Bool.eqb_prop, C]].
  - intros p t i I L. rewrite forallb_forall in Hn. specialize (Hn _ I). cbn [fst snd] in Hn. rewrite forallb_forall in Hn. apply Nat.eqb_eq, Hn, in_seq. lia.
  - intros a b I. rewrite forallb_forall in B. exact (slot_in_ok _ _ _ (B (a,b) I)). Qed.
End Heads.

(* ====================== programmes ====================== *)
Section Programmes.
Context {TB:Table}.
(** [h] is written from a generic subroutine whose body is accepted.  The body is judged once, in headings [P] of the subroutines that it invokes; each
    call of it goes in [Q] to a subroutine that has the heading of that callee with the arguments written in ([head_ok]): itself written, from a
    generic subroutine or from the same one at other arguments, or not generic *)
Definition written (Q:prog) (h:fn) : Prop := exists (N:targs) (P:prog) (g:fn) (nm:nat),
  targs_ok N /\ gen_ok N P g = true /\ apart N g /\ ret_written N g /\ (forall f, In f (fn_calls g) -> head_ok N P Q f) /\
  frame_ok P no_dtor false false g /\ h = write N P nm g.
Definition written_out (Q:prog) (entry:nat) : Prop := forall n, In n (reachable (res_prog Q) entry) ->
  exists h, find_fn (res_prog Q) n = Some h /\ (frame_ok (res_prog Q) no_dtor false (Nat.eqb n entry) h \/ (n <> entry /\ written (res_prog Q) h)).
Theorem written_accepted : forall Q entry, written_out Q entry -> check_module Q no_dtor entry = None.
Proof. intros Q entry H. apply check_module_spec. intros n I. destruct (H n I) as (h & E & [F|[Ne (N & P & g & nm & OK & Ge & Ap & Rw & Hd & F & ->)]]); rewrite E; [exact F|].
  destruct (Nat.eqb_spec n entry) as [->|_]; [congruence|]. exact (write_ok N OK P (res_prog Q) g nm Ge Ap Rw Hd no_dtor F). Qed.
(** SAFETY of the programme with its type arguments written in, from the judgement of the generic bodies *)
Theorem written_safe : forall Q entry fuel chs n, wf Q entry = true -> written_out Q entry ->
  honest_tr (firstn n (tr_of Q entry fuel chs)) -> safe_tr (firstn n (tr_of Q entry fuel chs)).
Proof. intros Q entry fuel chs n W H. apply prefix_soundness; [exact W|exact (written_accepted Q entry H)]. Qed.
End Programmes.
