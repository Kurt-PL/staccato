(** UseCells.v -- the use hypothesis [H_use] and its data: the entries of the log ([Entry_at]), the uses of a token ([used]), the entries whose result
    cells are empty ([settled]); a cell of an object is held by a usable holder ([obj_other]).  [UseHypothesis.v] proves [H_use]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Trace TraceSem OriginGhost OriginInv GhostTraceRel LockstepBase LoggedRun NoDangling LockstepLog ObjectEnd CoreInv.
From Staccato Require Import Custody Trace.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** the cell of a filled cell of a living object *)
Definition ObjCell (s:Sem.st) (q:Trace.place) : Prop :=
  exists o ob p y l, q = (oobj o, p) /\ alook (objt s) o = Some ob /\ alive ob = true /\ plook (cells ob) p = Some y /\ OriginGhost.managedv y = Some l.

(** an object cell is held, with J1 and J2, at the slot of the origin that stored it: it is usable where that slot is *)
Theorem obj_other : forall w E fr R t vm rs gh e s x o ob p y l, Rel t vm rs gh e s -> OriginInv.Inv E fr R e s gh ->
  alook (objt s) o = Some ob -> alive ob = true -> plook (cells ob) p = Some y -> OriginGhost.managedv y = Some l ->
  usable E gh (sv_of w x) (OriginGhost.alpha_w gh (OriginGhost.corig gh o p)) -> Other w E t gh x (oobj o, p).
Proof.
  intros w E fr R t vm rs gh e s x o ob p y l Rl Iv Ho Al Hp M U.
  destruct (rl_cell Rl _ _ Ho Al Hp M) as ((k & Qk & Rk & Lk) & _ & _).
  pose proof (proj2 (OriginInv.ic Iv _ _ Ho Hp)) as Gd. rewrite Qk in Gd.
  exists (OriginGhost.alpha_w gh (OriginGhost.corig gh o p)), k, y, l. split; [exact U|]. split; [exact (OriginInv.alpha_depth _ Iv)|].
  split; [exact Gd|]. split; [exact M|]. exists k. auto. Qed.

(* ====================== the entries whose result cells are empty ====================== *)
(** no result slot of the entry is filled *)
Definition settled (t:trace) (x:lentry) : Prop := forall rs, In rs (esl x) -> look (tmem t) (vobj rs, []) = None.

Lemma rep_managed : forall t H q y u, CoreInv.Rep t H -> In (q,y) H -> look (tmem t) q = Some u -> exists l, OriginGhost.managedv y = Some l.
Proof.
  intros t H q y u R I L. pose proof (R _ I) as V. unfold SimInv.val_ok in V. cbn [fst snd] in V. change (sm (Trace.st t (length t))) with (tmem t) in V.
  destruct y as [|k l lam f]; [rewrite L in V; discriminate V|]. destruct k; try (exists l; reflexivity). rewrite L in V. discriminate V. Qed.
Lemma frame_holding : forall e vm v y c, alook (ev e) v = Some y -> alook vm v = Some c -> In ((vobj c, []), y) (SimInv.h_frame e vm).
Proof.
  intros e vm v y c Hv Hc. unfold SimInv.h_frame. apply in_map_iff. exists (v,y). split; [|exact (RunKinds.alook_In _ _ Hv)].
  cbn [fst snd]. unfold SimInv.vplace. rewrite Hc. reflexivity. Qed.

(* ====================================================================================================================================
   the use hypothesis, of the data of the log entry itself
   ==================================================================================================================================== *)
(** the uses of a token: read through, used by value (by the origin that stored), or the source of a copy *)
Definition used (tr:trace) (k:nat) (q:Trace.place) (v:nat) : Prop :=
  held tr k q v /\ (In v (derefs tr k) \/ In v (vuses tr k)
                    \/ exists e q0, nth_error tr k = Some e /\ Custody.source e (st tr k) = Some q0 /\ look (sm (st tr k)) q0 = Some v).

(** the data of one log entry, as [LockstepLog.entry_ok] gives them ([Fs]: the stopped frames) *)
Definition Entry_at (E:list edge) (full:trace) (x:lentry) (fr:nat) (R:node) (e:env) (s:Sem.st) (gh:OriginGhost.ghost)
    (vm0:list (nat*nat)) (rs0:nat) (Fs:list sframe) (K:list (Trace.place * nat)) : Prop :=
  let t := firstn (en x) full in
  efr x = (fr, e) :: map (fun F => (sfr F, sen F)) Fs /\ evms x = vm0 :: map svm Fs /\ ers x = rs0 :: map srs Fs /\
  en x <= length full /\ Rel t vm0 rs0 gh e s /\ OriginInv.Inv E fr R e s gh /\ FullC t s /\ Held t e vm0 s Fs /\
  Kept t gh K /\ Forall (sgood E gh K) Fs /\ Slots fr e s gh Fs.

(** [H_use]: at a settled entry, what is made before it and still used after it, before the event [bnd], out of a cell that is filled at the entry, is in a variable
    of a live frame or with a holder that is usable *)
Definition H_use_at (P:prog) (entry fuel:nat) (chs:list nat) (bnd:nat) (x:lentry) : Prop :=
  let Q := res_prog P in let E := OriginGhost.body_edges Q entry fuel in let full := full_tr Q entry fuel chs in
    settled (firstn (en x) full) x ->
    forall fr R e s gh vm0 rs0 Fs K, Entry_at E full x fr R e s gh vm0 rs0 Fs K ->
    let t := firstn (en x) full in
    forall a, a < en x -> (exists q u k, anc full a u /\ en x <= k /\ k < bnd /\ held full (en x) q u /\ used full k q u) ->
    exists q u, anc full a u /\ look (tmem t) q = Some u /\ (VarCell x q \/ Other (run_facts Q entry fuel) E t gh x q).
Definition H_use (P:prog) (entry fuel:nat) (chs:list nat) (bnd:nat) : Prop :=
  forall x, In x (log_of (res_prog P) entry fuel chs) -> H_use_at P entry fuel chs bnd x.
End WithTable.
