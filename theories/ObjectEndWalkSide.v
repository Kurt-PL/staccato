(** ObjectEndWalkSide.v -- the walk side of [ObjectEndLog.H_close]: every object that the facts have declared ([Rule.Born]) is one of the table [objsl]
    (the frame, the name, and the position where the block that declares it ends), and the keys of that table are distinct. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule Resolve TokenGhost UnfoldedFacts WalkCounters CallContract Branches Stops.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Definition key := (nat * nat)%type.
Definition tab := list (key * nat).

(** an object that is never destroyed ([Rule.stay_mark]) has the end 0 in the table, which no position is *)
Definition ent (y:stmt) (r:list stmt) (E:nat) : nat := match y with SObj _ _ => if gets_out r then E else 0 | _ => E end.

Section Tab.
  Variable P : prog.
  (** the statements of a list of the frame [fr]: [o] the table of one statement, [nf], [np] the frames and positions it spends *)
  Definition walkl (o:stmt -> nat -> nat -> nat -> nat -> tab) (nf np:stmt -> nat) (fr:nat) :=
    fix go (l:list stmt) (base p E:nat) {struct l} : tab :=
      match l with [] => [] | y::r => o y fr base p (ent y r E) ++ go r (base + nf y) (p + np y) E end.
  Definition step (call:nat -> nat -> nat -> tab) (nf np:stmt -> nat) :=
    fix st_ (x:stmt) (fr base p E:nat) {struct x} : tab :=
      let go := fix go (l:list stmt) (base p E:nat) {struct l} : tab :=
          match l with [] => [] | y::r => st_ y fr base p (ent y r E) ++ go r (base + nf y) (p + np y) E end in
      match x with
      | SObj v _ => [((fr,v),E)]
      | SBlk b | SLoop b | SLab _ b => go b base p (p + fold_right (fun y n => np y + n) 0 b)
      | SIf a b => go a base p (p + fold_right (fun y n => np y + n) 0 a) ++
                   go b (base + fold_right (fun y n => nf y + n) 0 a) (p + fold_right (fun y n => np y + n) 0 a + 1)
                        (p + fold_right (fun y n => np y + n) 0 a + 1 + fold_right (fun y n => np y + n) 0 b)
      | SCall _ g _ => call g base p
      | _ => [] end.
  Fixpoint objs (dep:nat) : stmt -> nat -> nat -> nat -> nat -> tab :=
    step (match dep with
          | 0 => fun _ _ _ => []
          | S d => fun g base p =>
              match find_fn P g with
              | Some h => walkl (objs d) (nframes P d) (npos P d) (S base) (body h) (S base) (S p) (S p + nposl P d (body h))
              | None => [] end
          end) (nframes P dep) (npos P dep).
  (** a list of the frame [fr] *)
  Definition objsl (d:nat) (l:list stmt) (fr base p E:nat) : tab := walkl (objs d) (nframes P d) (npos P d) fr l base p E.

  Lemma objsl_cons : forall d y r fr base p E,
    objsl d (y::r) fr base p E = objs d y fr base p (ent y r E) ++ objsl d r fr (base + nframes P d y) (p + npos P d y) E.
  Proof. reflexivity. Qed.
  Lemma objs_obj : forall d v t fr base p E, objs d (SObj v t) fr base p E = [((fr,v),E)].
  Proof. intros [|d]; reflexivity. Qed.
  Lemma objs_blk : forall d b fr base p E, objs d (SBlk b) fr base p E = objsl d b fr base p (p + nposl P d b).
  Proof. intros [|d]; reflexivity. Qed.
  Lemma objs_loop : forall d b fr base p E, objs d (SLoop b) fr base p E = objsl d b fr base p (p + nposl P d b).
  Proof. intros [|d]; reflexivity. Qed.
  Lemma objs_lab : forall d l b fr base p E, objs d (SLab l b) fr base p E = objs d (SBlk b) fr base p E.
  Proof. intros [|d]; reflexivity. Qed.
  Lemma objs_if : forall d a b fr base p E, objs d (SIf a b) fr base p E =
    objsl d a fr base p (p + nposl P d a) ++ objsl d b fr (base + nframesl P d a) (p + nposl P d a + 1) (p + nposl P d a + 1 + nposl P d b).
  Proof. intros [|d]; reflexivity. Qed.
  Lemma objs_call0 : forall v g args fr base p E, objs 0 (SCall v g args) fr base p E = [].
  Proof. reflexivity. Qed.
  Lemma objs_call : forall d v g args fr base p E, objs (S d) (SCall v g args) fr base p E =
    match find_fn P g with Some h => objsl d (body h) (S base) (S base) (S p) (S p + nposl P d (body h)) | None => [] end.
  Proof. reflexivity. Qed.
  (** a statement or a list with an entry spends a position *)
  Lemma objs_pos : forall d x fr base p E k, In k (map fst (objs d x fr base p E)) -> 1 <= npos P d x.
  Proof. intros d. apply (@stmt_ind2 (fun x => forall fr base p E k, In k (map fst (objs d x fr base p E)) -> 1 <= npos P d x)).
    all: assert (L : forall l, Forall (fun x => forall fr base p E k, In k (map fst (objs d x fr base p E)) -> 1 <= npos P d x) l ->
                     forall fr base p E k, In k (map fst (objsl d l fr base p E)) -> 1 <= nposl P d l).
    1,3,5,7,9: intros l F; induction F as [|y r Hy _ IH]; intros fr base p E k I; [destruct I|];
      rewrite objsl_cons, map_app in I; unfold nposl; cbn [fold_right]; apply in_app_or in I as [I|I];
      [pose proof (Hy _ _ _ _ _ I); lia|pose proof (IH _ _ _ _ _ I) as Q; unfold nposl in Q; lia].
    - intros s Cs fr base p E k I. destruct s; try discriminate Cs; try (rewrite objs_other in I by exact Logic.I; destruct I).
      all: destruct d as [|d']; cbn [npos] in *; repeat match goal with |- context [match ?q with _ => _ end] => destruct q end; try lia; try (cbn in I; destruct I).
    - intros a b _ _ fr base p E k _. rewrite npos_sif. lia.
    - intros b Hb fr base p E k I. rewrite objs_loop in I. pose proof (L _ Hb _ _ _ _ _ I). rewrite npos_sloop. lia.
    - intros b Hb fr base p E k I. rewrite objs_blk in I. pose proof (L _ Hb _ _ _ _ _ I). rewrite npos_sblk. lia.
    - intros l b Hb fr base p E k I. rewrite objs_lab in I. specialize (Hb _ _ _ _ _ I). rewrite npos_sblk in Hb. rewrite npos_slab. lia. Qed.
  Lemma objsl_pos : forall d l fr base p E k, In k (map fst (objsl d l fr base p E)) -> 1 <= nposl P d l.
  Proof. intros d l. induction l as [|y r IH]; intros fr base p E k I; [destruct I|]. rewrite objsl_cons, map_app in I.
    unfold nposl. cbn [fold_right]. apply in_app_or in I as [I|I]; [pose proof (objs_pos _ _ _ _ _ _ _ I); lia|pose proof (IH _ _ _ _ _ I) as Q; unfold nposl in Q; lia]. Qed.
  Lemma objs_other : forall d s fr base p E, match s with SObj _ _ | SBlk _ | SLoop _ | SLab _ _ | SIf _ _ | SCall _ _ _ => False | _ => True end ->
    objs d s fr base p E = [].
  Proof. intros d s fr base p E H. destruct s; try (exfalso; exact H); destruct d; reflexivity. Qed.

  (* ---------- the keys ---------- *)
  Definition key_in (fr base n:nat) (ds:list nat) (k:key) : Prop := (fst k = fr /\ In (snd k) ds) \/ base < fst k <= base + n.
  Hypothesis Qnd : forall g h, find_fn P g = Some h -> NoDup (dnl (body h)).
  Definition KS (d:nat) (s:stmt) : Prop := forall fr base p E, fr <= base ->
    (forall k, In k (map fst (objs d s fr base p E)) -> key_in fr base (nframes P d s) (dnums s) k) /\
    (NoDup (dnums s) -> NoDup (map fst (objs d s fr base p E))).
  Definition KL (d:nat) (l:list stmt) : Prop := forall fr base p E, fr <= base ->
    (forall k, In k (map fst (objsl d l fr base p E)) -> key_in fr base (nframesl P d l) (dnl l) k) /\
    (NoDup (dnl l) -> NoDup (map fst (objsl d l fr base p E))).

  Lemma nodup_app : forall (A:Type) (a b:list A), NoDup a -> NoDup b -> (forall x, In x a -> ~ In x b) -> NoDup (a ++ b).
  Proof. intros A a b Ha Hb D. induction Ha as [|x a Nx Ha IH]; [exact Hb|]. cbn. constructor.
    - intro I. apply in_app_or in I as [I|I]; [exact (Nx I)|exact (D x (or_introl eq_refl) I)].
    - apply IH. intros y Iy. apply D. right. exact Iy. Qed.
  Lemma keys_app : forall fr base n m da db (a b:tab), fr <= base ->
    (forall k, In k (map fst a) -> key_in fr base n da k) -> (forall k, In k (map fst b) -> key_in fr (base + n) m db k) ->
    (forall k, In k (map fst (a ++ b)) -> key_in fr base (n + m) (da ++ db) k) /\
    (NoDup (map fst a) -> NoDup (map fst b) -> (forall x, In x da -> ~ In x db) -> NoDup (map fst (a ++ b))).
  Proof. intros fr base n m da db a b L Ha Hb. split.
    - intros k I. rewrite map_app in I. apply in_app_or in I as [I|I].
      + destruct (Ha k I) as [[A B]|A]; [left; split; [exact A|apply in_or_app; auto]|right; lia].
      + destruct (Hb k I) as [[A B]|A]; [left; split; [exact A|apply in_or_app; auto]|right; lia].
    - intros Na Nb D. rewrite map_app. apply nodup_app; try assumption. intros k Ia Ib.
      destruct (Ha k Ia) as [[A B]|A]; destruct (Hb k Ib) as [[C E]|C]; try lia. exact (D _ B E). Qed.

  Lemma kl_of : forall d l, Forall (KS d) l -> KL d l.
  Proof. intros d l H. induction H as [|s r Hs _ IH]; intros fr base p E L.
    - split; [intros k []|intros _; constructor].
    - change (dnl (s::r)) with (dnums s ++ dnl r). rewrite objsl_cons.
      destruct (Hs fr base p (ent s r E) L) as [A B]. destruct (IH fr (base + nframes P d s) (p + npos P d s) E ltac:(lia)) as [C D].
      destruct (@keys_app fr base (nframes P d s) (nframesl P d r) (dnums s) (dnl r) _ _ L A C) as [G H]. split; [exact G|].
      intro N. destruct (@nodup_split _ _ _ N) as (N1 & N2 & N3). apply H; auto. Qed.

  Lemma ks_all : forall d s, KS d s.
  Proof.
    induction d as [|d IH].
    all: apply stmt_ind2.
    all: try (intros s Cs fr base p E L; match type of s with stmt => idtac end; destruct s; try discriminate Cs;
              try (rewrite objs_other by exact I; split; [intros k0 []|intros _; constructor]);
              try (rewrite objs_obj; split; [intros k0 [<-|[]]; left; split; [reflexivity|left; reflexivity]|
                   intros _; constructor; [intros []|constructor]])).
    all: try (intros a b Ha Hb; match goal with |- KS ?dd (SIf _ _) => intros fr base p E L; rewrite objs_if, nframes_sif, dnums_if;
              destruct (kl_of Ha p (p + nposl P dd a) L) as [A B];
              destruct (@kl_of _ _ Hb fr (base + nframesl P dd a) (p + nposl P dd a + 1) (p + nposl P dd a + 1 + nposl P dd b) ltac:(lia)) as [C D];
              destruct (@keys_app fr base _ _ (dnl a) (dnl b) _ _ L A C) as [G H]; split; [exact G|];
              intro N; destruct (@nodup_split _ _ _ N) as (N1 & N2 & N3); apply H; auto end).
    all: try (intros b Hb; match goal with |- KS ?dd _ => intros fr base p E L; rewrite ?objs_loop, ?objs_blk, ?nframes_sloop, ?nframes_sblk;
              change (dnums (SLoop b)) with (dnums (SBlk b)); rewrite dnums_blk; exact (kl_of Hb p (p + nposl P dd b) L) end).
    all: try (intros l0 b Hb; exact Hb).
    - rewrite objs_call0. split; [intros k []|intros _; constructor].
    - rewrite objs_call. cbn [nframes]. match goal with |- context [find_fn P ?q] => destruct (find_fn P q) as [h|] eqn:Fg end; [|split; [intros k []|intros _; constructor]].
      assert (Hb : Forall (KS d) (body h)) by (apply Forall_forall; intros x _; apply IH).
      destruct (kl_of Hb (S p) (S p + nposl P d (body h)) (le_n (S base))) as [A B]. split.
      + intros k I. right. change (fold_right (fun y n => nframes P d y + n) 0 (body h)) with (nframesl P d (body h)).
        destruct (A k I) as [[C _]|C]; lia.
      + intros _. apply B. exact (Qnd _ Fg).
  Qed.
  Lemma objsl_nodup : forall d l fr base p E, fr <= base -> NoDup (dnl l) -> NoDup (map fst (objsl d l fr base p E)).
  Proof. intros d l fr base p E L N. refine (proj2 (@kl_of d l _ fr base p E L) N). apply Forall_forall. intros x _. apply ks_all. Qed.
End Tab.

(* ---------- the walk ---------- *)
(** the notes about objects *)
Definition onote (r:way) : bool := match r with Stay _ _ | Born _ _ _ _ => true | _ => false end.
Definition NH (w w':facts) : Prop := forall r, onote r = true -> In r (falt w') -> In r (falt w).
(** [w'] has, beyond [w], notes of objects at places of declaration after [lo] *)
Definition OC (lo b:nat) (w w':facts) (l:tab) (E:nat) : Prop :=
  (forall f v bo q, In (Born f v bo q) (falt w') -> In (Born f v bo q) (falt w) \/
     exists e, lo < q /\ q <= fpos w' /\ In ((f,v),e) l /\
       (e = 0 \/ (bo = b /\ e = E) \/ (fnblk w <= bo < fnblk w' /\ be (blook w' bo) = e)) /\
       (e <> 0 -> In (stay_mark (bo,q)) (falt w') -> In (stay_mark (bo,q)) (falt w))) /\
  (forall bo q, In (stay_mark (bo,q)) (falt w') -> In (stay_mark (bo,q)) (falt w) \/ (lo < q /\ q <= fpos w')).

Lemma nh_same : forall w w', falt w' = falt w -> NH w w'.
Proof. intros w w' A r _ I. rewrite <- A. exact I. Qed.
Lemma nh_refl : forall w, NH w w. Proof. intro. apply nh_same; reflexivity. Qed.
Lemma nh_trans : forall a b c, NH a b -> NH b c -> NH a c.
Proof. intros a b c A B r N I. exact (A r N (B r N I)). Qed.
Lemma nh_fold_in : forall (A:Type) (f:facts -> A -> facts) l, (forall w a, In a l -> NH w (f w a)) -> forall w, NH w (fold_left f l w).
Proof. intros A f l. induction l as [|a r IH]; intros H w; [apply nh_refl|]. cbn [fold_left].
  eapply nh_trans; [apply (H w a (or_introl eq_refl))|]. apply IH. intros u x Ix. apply H. right. exact Ix. Qed.
Lemma nh_fold : forall (A:Type) (f:facts -> A -> facts), (forall w a, NH w (f w a)) -> forall l w, NH w (fold_left f l w).
Proof. intros A f H l w. apply nh_fold_in. intros u a _. apply H. Qed.
Lemma oc_nh : forall lo b w w' l E, NH w w' -> OC lo b w w' l E.
Proof. intros lo b w w' l E H. split; intros; left; (apply H; [reflexivity|assumption]). Qed.
Lemma oc_weak : forall lo lo' b w w' l E, lo' <= lo -> OC lo b w w' l E -> OC lo' b w w' l E.
Proof. intros lo lo' b w w' l E L [A B]. split.
  - intros f v bo q I. destruct (A f v bo q I) as [J|(e & Lq & R)]; [left; exact J|right]. exists e. split; [lia|exact R].
  - intros bo q K. destruct (B bo q K) as [J|[J1 J2]]; [left; exact J|right; lia]. Qed.
Lemma oc_trans : forall lo b w w1 w2 l1 l2 E n m, OC lo b w w1 l1 E -> OC (fpos w1) b w1 w2 l2 E -> ext n m w1 w2 -> fnblk w <= fnblk w1 -> lo <= fpos w1 ->
  OC lo b w w2 (l1 ++ l2) E.
Proof. intros lo b w w1 w2 l1 l2 E n m [A A'] [B B'] X L P.
  pose proof (ext_pos X) as Px. pose proof (ext_nb X) as Nb. split.
  - intros f v bo q I. destruct (B f v bo q I) as [J|(e & Lq & Uq & T & G & M)].
    + destruct (A f v bo q J) as [K|(e & Lq & Uq & T & G & M)]; [left; exact K|right]. exists e.
      split; [exact Lq|]. split; [lia|]. split; [apply in_or_app; auto|]. split.
      * destruct G as [G|[G|[G1 G2]]]; [left; exact G|right; left; exact G|right; right]. split; [lia|]. rewrite (ext_B X) by lia. exact G2.
      * intros Ne K2. destruct (B' _ _ K2) as [K1|[K1 _]]; [exact (M Ne K1)|lia].
    + right. exists e. split; [lia|]. split; [exact Uq|]. split; [apply in_or_app; auto|]. split.
      * destruct G as [G|[G|[G1 G2]]]; [left; exact G|right; left; exact G|right; right]. split; [lia|exact G2].
      * intros Ne K2. destruct (A' _ _ (M Ne K2)) as [K|[_ K]]; [exact K|lia].
  - intros bo q K. destruct (B' _ _ K) as [J|[J1 J2]]; [destruct (A' _ _ J) as [J'|[J1' J2']]; [left; exact J'|right; lia]|right; lia]. Qed.
(** the part that adds no object may come before or after *)
Lemma oc_nh_l : forall lo b w w1 w2 l E, NH w w1 -> OC lo b w1 w2 l E -> fnblk w <= fnblk w1 -> OC lo b w w2 l E.
Proof. intros lo b w w1 w2 l E A [B B'] L. split.
  - intros f v bo q I. destruct (B f v bo q I) as [J|(e & Lq & Uq & T & G & M)]; [left; exact (A (Born f v bo q) eq_refl J)|right].
    exists e. split; [exact Lq|]. split; [exact Uq|]. split; [exact T|]. split.
    + destruct G as [G|[G|[G1 G2]]]; [left; exact G|right; left; exact G|right; right]. split; [lia|exact G2].
    + intros Ne K. exact (A (stay_mark (bo,q)) eq_refl (M Ne K)).
  - intros bo q K. destruct (B' _ _ K) as [J|J]; [left; exact (A (stay_mark (bo,q)) eq_refl J)|right; exact J]. Qed.
Lemma oc_nh_r : forall lo b w w1 w2 l E n m, OC lo b w w1 l E -> NH w1 w2 -> ext n m w1 w2 -> fnblk w <= fnblk w1 -> OC lo b w w2 l E.
Proof. intros lo b w w1 w2 l E n m [A A'] B X L. pose proof (ext_pos X) as Px. pose proof (ext_nb X) as Nb. split.
  - intros f v bo q I. destruct (A f v bo q (B (Born f v bo q) eq_refl I)) as [K|(e & Lq & Uq & T & G & M)]; [left; exact K|right]. exists e.
    split; [exact Lq|]. split; [lia|]. split; [exact T|]. split.
    + destruct G as [G|[G|[G1 G2]]]; [left; exact G|right; left; exact G|right; right]. split; [lia|]. rewrite (ext_B X) by lia. exact G2.
    + intros Ne K2. exact (M Ne (B (stay_mark (bo,q)) eq_refl K2)).
  - intros bo q K. destruct (A' _ _ (B (stay_mark (bo,q)) eq_refl K)) as [J|[J1 J2]]; [left; exact J|right; lia]. Qed.
(** an entry of another kind changes nothing *)
Lemma nh_alt : forall w ij, onote ij = false -> NH w (with_alt ij w).
Proof. intros w ij N r R [E|I]; [congruence|exact I]. Qed.
(** a block opened, walked and closed *)
Lemma oc_block : forall lo b w w1 w2 l par lp s E n m,
  w1 = open_blk par lp s w -> OC lo (fnblk w) w1 w2 l (fpos w2) -> ext n m w1 w2 -> OC lo b w (close_blk (fnblk w) w2) l E.
Proof. intros lo b w w1 w2 l par lp s E n m -> [A A'] X.
  assert (Fc : fpos (close_blk (fnblk w) w2) = S (fpos w2)) by reflexivity.
  split; [|intros bo q K; destruct (A' bo q K) as [J|[J1 J2]]; [left; exact J|right; lia]]. intros f v bo q I. change (falt (close_blk (fnblk w) w2)) with (falt w2) in I.
  destruct (A f v bo q I) as [J|(e & Lq & Uq & T & G & M)]; [left; exact J|right].
  exists e. split; [exact Lq|]. split; [lia|]. split; [exact T|]. split; [|exact M].
  pose proof (ext_nb X) as Nb. cbn [open_blk fnblk] in Nb. change (fnblk (close_blk (fnblk w) w2)) with (fnblk w2).
  destruct G as [G|[[-> ->]|[G1 G2]]].
  - left; exact G.
  - right; right. split; [lia|]. unfold blook, close_blk, alook_. cbn [fblk find fst snd]. rewrite !Nat.eqb_refl. reflexivity.
  - right; right. cbn [open_blk fnblk] in G1. split; [lia|]. rewrite (@blook_cons w2 (close_blk (fnblk w) w2) bo (fnblk w) _ eq_refl) by lia. exact G2. Qed.

(** the operations that add no object *)
Lemma h_declare : forall F w b sq v early, NH w (snd (s5_declare F w b sq v early)).
Proof. intros. unfold s5_declare. cbn [snd]. destruct early; apply nh_same; reflexivity. Qed.
Lemma h_ended : forall P F w b st rest decls, NH w (s5_ended P F w b st rest decls).
Proof. intros. unfold s5_ended. apply nh_fold. intros u v. destruct (ends_here P F st rest v); apply nh_same; reflexivity. Qed.
Lemma h_params : forall P g b F w, NH w (snd (declare_params P g b F w)).
Proof. intros P g b F w. unfold declare_params.
  assert (G : forall (l:list (nat*ty)) (Fw:Rule.frame * facts), NH w (snd Fw) ->
    NH w (snd (fold_left (fun Fw p => let '(F,w) := Fw in
                         let '(F,w) := s5_declare F w b (bs (blook w b) - 1) (fst p) (s5_early P F (body g) (fst p)) in
                         (fr_def F (fst p), w)) l Fw))).
  { induction l as [|p l IH]; intros [F0 w0] H; [exact H|]. cbn [fold_left]. apply IH.
    pose proof (h_declare F0 w0 b (bs (blook w0 b) - 1) (fst p) (s5_early P F0 (body g) (fst p))) as D.
    destruct (s5_declare _ _ _ _ _ _) as [F1 w1]. cbn [snd] in *. exact (nh_trans H D). }
  apply G, nh_refl. Qed.

Section W.
  Variables (P:prog) (dt:nat -> bool).
  Section D.
  Variables (d:nat) (call:caller).
  Hypothesis Ck : call_ok P d call.
  (** a call, made after the tick of its statement *)
  Definition call_oc : Prop := forall F w v g args b p E, fpos w = S p ->
    OC p b w (snd (call F w v g args b)) (objs P d (SCall v g args) (ffid F) (fnf w) p E) E.
  Hypothesis Co : call_oc.

  Lemma leaf_oc : forall s rest b F w p E, compound s = false -> (forall v t, s <> SDecl v t) -> fpos w = S p ->
    OC p b w (snd (s_leaf dt call s rest b F w)) (objs P d s (ffid F) (fnf w) p (ent s rest E)) E.
  Proof.
    intros s rest b F w p E Cs Nd Fp.
    destruct (match s with SObj _ _ | SCall _ _ _ => true | _ => false end) eqn:Sp.
    - destruct s as [v t|pl|pl|v k pl|v w0|v pl|pl w0|w0|v|v|v w0|v n|v k r|md pl|a0 b0|b0|b0|vs|ds g args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe]; try discriminate Sp.
      + rewrite objs_obj. cbn [s_leaf snd ent].
        assert (Mk : forall r, onote r = true -> In r (falt (note_obj F w v b rest)) ->
                  In r (falt w) \/ r = Born (ffid F) v b (fpos w) \/ (r = stay_mark (b, fpos w) /\ gets_out rest = false)).
        { intros r _ K. unfold note_obj in K. cbv zeta in K. assert (K2 : In r (falt (with_alt (Born (ffid F) v b (fpos w)) (if gets_out rest then w else with_alt (stay_mark (b, fpos w)) w)))) by (destruct (existsb (kills_o v) rest); exact K).
          clear K. destruct K2 as [K|K]; [right; left; symmetry; exact K|]. destruct (gets_out rest); [left; exact K|]. destruct K as [K|K]; [right; right; split; [symmetry; exact K|reflexivity]|left; exact K]. }
        assert (Fpx : fpos (note_obj F w v b rest) = fpos w) by (apply (note_obj_inv (fun x => fpos x = fpos w)); auto).
        split.
        * intros f u bo q I. destruct (Mk (Born f u bo q) eq_refl I) as [J|[J|[J _]]]; [left; exact J| |discriminate J]. right. injection J as -> -> -> ->.
          exists (if gets_out rest then E else 0). rewrite Fpx. split; [lia|]. split; [lia|]. split; [left; reflexivity|]. split.
          -- destruct (gets_out rest); [right; left; split; reflexivity|left; reflexivity].
          -- intros Ne K. destruct (Mk (stay_mark (b, fpos w)) eq_refl K) as [J|[J|[J G0]]]; [exact J|discriminate J|]. rewrite G0 in Ne. destruct (Ne eq_refl).
        * intros bo q K. destruct (Mk (stay_mark (bo,q)) eq_refl K) as [J|[J|[J _]]]; [left; exact J|discriminate J|right].
          injection J as -> ->. rewrite Fpx. lia.
      + cbn [s_leaf]. exact (@Co F w ds g args b p E Fp).
    - assert (Ncall : forall v g args, s <> SCall v g args) by (intros v g args ->; discriminate Sp).
      assert (Nobj : forall v t, s <> SObj v t) by (intros v t ->; discriminate Sp).
      replace (ent s rest E) with E by (destruct s; try reflexivity; discriminate Sp).
      destruct (stops s) eqn:Sts.
      { apply oc_nh. destruct s; try discriminate Sts; cbn [s_leaf snd].
        - eapply nh_trans; [apply nh_same; exact (proj1 (sa_rets F b (enum vs) w))|apply nh_alt; reflexivity].
        - apply nh_alt. destruct (Nat.eqb l never_lab); reflexivity. }
      destruct (match s with SKill _ => true | _ => false end) eqn:Sk.
      { apply oc_nh. destruct s; try discriminate Sk. cbn [s_leaf snd].
        apply (end_obj_inv (NH w)); [| | | |apply nh_refl]; intros; (eapply nh_trans; [eassumption|]); [apply nh_same; reflexivity|apply nh_same; reflexivity|apply nh_same; reflexivity|apply nh_alt; reflexivity]. }
      apply oc_nh, nh_same. eapply (fun H : same_alt _ _ => proj1 H). apply sa_leaf; try assumption. intros v0 ->; discriminate Sk.
  Qed.

  Definition LOC (l:list stmt) : Prop := forall b decls F w E, 1 <= fpos w ->
    OC (fpos w) b w (snd (walk_list P dt call (walk_s P dt call) l b decls F w)) (objsl P d l (ffid F) (fnf w) (fpos w) E) E.
  Definition SOC (s:stmt) : Prop := compound s = true -> forall b F w E, 1 <= fpos w ->
    OC (fpos w) b w (snd (walk_s P dt call s b F w)) (objs P d s (ffid F) (fnf w) (fpos w) E) E.

  Lemma walk_ok1 : forall s, (compound s = false -> stmt_ext P dt d call s) /\ walk_ext P dt d call s.
  Proof. intro s. apply walk_all, Ck. Qed.

  Lemma list_oc : forall l, Forall SOC l -> LOC l.
  Proof. intros l H. induction H as [|s r Hs _ IH]; intros b decls F w E P1.
    - apply oc_nh, nh_refl.
    - rewrite objsl_cons. destruct (walk_ok1 s) as [Xl Xw].
      assert (Rest : forall F1 w1 decls1 l1, OC (fpos w) b w w1 l1 E -> ffid F1 = ffid F -> fnf w1 = fnf w + nframes P d s -> fpos w1 = fpos w + npos P d s ->
                fnblk w <= fnblk w1 ->
                OC (fpos w) b w (snd (walk_list P dt call (walk_s P dt call) r b decls1 F1 w1))
                   (l1 ++ objsl P d r (ffid F) (fnf w + nframes P d s) (fpos w + npos P d s) E) E).
      { intros F1 w1 decls1 l1 A If Fn Fp Nb.
        assert (W : Forall (fun s => (compound s = false -> stmt_ext P dt d call s) /\ walk_ext P dt d call s) r)
          by (apply Forall_forall; intros x _; apply walk_ok1).
        destruct (@walk_list_ok _ P dt d call r W b decls1 F1 w1) as [_ Ex].
        pose proof (IH b decls1 F1 w1 E ltac:(lia)) as B. rewrite If, Fn in B.
        replace (objsl P d r (ffid F) (fnf w + nframes P d s) (fpos w + npos P d s) E)
          with (objsl P d r (ffid F) (fnf w + nframes P d s) (fpos w1) E) by (rewrite Fp; reflexivity).
        exact (oc_trans A B Ex Nb ltac:(lia)). }
      destruct (compound s) eqn:Cs.
      + assert (Q : walk_list P dt call (walk_s P dt call) (s::r) b decls F w =
                    let '(F1,w1) := walk_s P dt call s b F w in
                    walk_list P dt call (walk_s P dt call) r b decls F1 (s5_ended P F1 w1 b s r decls))
          by (destruct s; try discriminate Cs; reflexivity).
        rewrite Q. unfold walk_ext in Xw. rewrite Cs in Xw. specialize (Xw b F w). specialize (Hs Cs b F w E P1).
        replace (ent s r E) with E by (destruct s; try reflexivity; discriminate Cs).
        destruct (walk_s _ _ _ _ _ _ _) as [F1 w1]. destruct Xw as [[S0 _] Ex]. cbn [fst snd] in *.
        pose proof (e_ended P F1 w1 b s r decls) as Ee.
        apply Rest.
        * exact (oc_nh_r Hs (h_ended _ _ _ _ _ _ _) Ee (ext_nb Ex)).
        * exact S0.
        * rewrite (ext_nf Ee), (ext_nf Ex). lia.
        * rewrite (ext_pos Ee), (ext_pos Ex). lia.
        * pose proof (ext_nb Ex). pose proof (ext_nb Ee). lia.
      + destruct (match s with SDecl _ _ => true | _ => false end) eqn:Ds.
        * destruct s; try discriminate Ds. cbn [walk_list].
          pose proof (e_declare F w b (decl_seq w b r v) v (s5_early P F r v)) as De.
          pose proof (h_declare F w b (decl_seq w b r v) v (s5_early P F r v)) as Dh.
          destruct (s5_declare _ _ _ _ _ _) as [F1 w1]. destruct De as [[S0 _] Ex]. cbn [fst snd] in *.
          rewrite objs_other by exact I. apply (Rest F1 w1 (v :: decls) []).
          -- apply oc_nh, Dh.
          -- exact S0.
          -- rewrite (ext_nf Ex). replace (nframes P d (SDecl v t)) with 0 by (destruct d; reflexivity). reflexivity.
          -- rewrite (ext_pos Ex). replace (npos P d (SDecl v t)) with 0 by (destruct d; reflexivity). reflexivity.
          -- exact (ext_nb Ex).
        * assert (Q : walk_list P dt call (walk_s P dt call) (s::r) b decls F w =
                      let w0 := s5_ended P F (tickw w) b s r decls in
                      let '(F1,w1) := s_leaf dt call s r b F w0 in walk_list P dt call (walk_s P dt call) r b decls F1 w1)
            by (destruct s; try discriminate Cs; try discriminate Ds; reflexivity).
          rewrite Q. cbv zeta. set (w0 := s5_ended P F (tickw w) b s r decls).
          assert (E0 : ext 1 0 w w0) by (eapply ext_trans; [apply e_tick|apply e_ended|reflexivity|reflexivity]).
          assert (H0 : NH w w0) by exact (nh_trans (@nh_same w (tickw w) eq_refl) (h_ended _ _ _ _ _ _ _)).
          assert (N1 : 1 <= npos P d s).
          { destruct s; try discriminate Cs; try discriminate Ds; destruct d; cbn [npos]; try lia; match goal with |- context [find_fn P ?gg] => destruct (find_fn P gg) end; lia. }
          assert (Nd : forall v t, s <> SDecl v t) by (intros v t ->; discriminate Ds).
          assert (Fp0 : fpos w0 = S (fpos w)) by (rewrite (ext_pos E0); lia).
          assert (Fn0 : fnf w0 = fnf w) by (rewrite (ext_nf E0); lia).
          pose proof (@leaf_oc s r b F w0 (fpos w) E Cs Nd Fp0) as L. rewrite Fn0 in L.
          specialize (Xl eq_refl r b F w0 Cs).
          assert (Xl' : ext2 (npos P d s - 1) (nframes P d s) (ncalls P s) F w0 (s_leaf dt call s r b F w0))
            by (destruct s; try discriminate Ds; exact Xl).
          destruct (s_leaf _ _ _ _ _ _ _) as [F1 w1]. destruct Xl' as [[S0 _] Ex]. cbn [fst snd] in *.
          apply Rest.
          -- exact (oc_nh_l H0 L (ext_nb E0)).
          -- exact S0.
          -- rewrite (ext_nf Ex), Fn0. reflexivity.
          -- rewrite (ext_pos Ex), Fp0. lia.
          -- pose proof (ext_nb E0). pose proof (ext_nb Ex). lia.
  Qed.

  (** one block of a compound statement *)
  Lemma sub_oc : forall l, LOC l -> forall b lp F w E, 1 <= fpos w ->
    let i := fnblk w in let w1 := open_blk (Some b) lp (S (fpos w)) w in
    let r := walk_list P dt call (walk_s P dt call) l i [] F w1 in
    OC (fpos w) b w (close_blk i ((snd r))) (objsl P d l (ffid F) (fnf w) (fpos w) (fpos w + nposl P d l)) E.
  Proof. intros l H b lp F w E P1 i w1 r.
    assert (W : Forall (fun s => (compound s = false -> stmt_ext P dt d call s) /\ walk_ext P dt d call s) l)
      by (apply Forall_forall; intros x _; apply walk_ok1).
    destruct (@walk_list_ok _ P dt d call l W i [] F w1) as [_ Ex]. fold r in Ex.
    assert (Fp : fpos (snd r) = fpos w + nposl P d l) by (rewrite (ext_pos Ex); reflexivity).
    pose proof (H i [] F w1 (fpos w + nposl P d l) P1) as A. fold r in A. change (fnf w1) with (fnf w) in A. change (fpos w1) with (fpos w) in A.
    set (w2 := (snd r)).
    assert (Ed : ext 0 0 (snd r) w2) by apply WalkCounters.ext_refl.
    assert (A2 : OC (fpos w) i w1 w2 (objsl P d l (ffid F) (fnf w) (fpos w) (fpos w + nposl P d l)) (fpos w2)).
    { replace (fpos w2) with (fpos w + nposl P d l) by (rewrite (ext_pos Ed); lia).
      exact (oc_nh_r A (nh_same _ _ eq_refl) Ed (ext_nb Ex)). }
    eapply (@oc_block (fpos w) b w w1 w2 _ (Some b) lp (S (fpos w))); [reflexivity|exact A2|].
    eapply ext_trans; [exact Ex|exact Ed|reflexivity|reflexivity]. Qed.

  Lemma soc_all : forall s, SOC s.
  Proof. apply stmt_ind2.
    - intros s Cs Ct. congruence.
    - intros a b Ha Hb _ bb F w E P1. rewrite objs_if. cbn [walk_s].
      pose proof (@sub_oc a (list_oc Ha) bb false F w E P1) as A. cbv zeta in A.
      assert (W : forall l, Forall (fun s => (compound s = false -> stmt_ext P dt d call s) /\ walk_ext P dt d call s) l)
        by (intro l; apply Forall_forall; intros x _; apply walk_ok1).
      destruct (@walk_list_ok _ P dt d call a (W a) (fnblk w) [] F (open_blk (Some bb) false (S (fpos w)) w)) as [[S1 _] X1].
      destruct (walk_list P dt call (walk_s P dt call) a (fnblk w) [] F _) as [F1 w1]. cbn [fst snd] in *.
      set (u := close_blk (fnblk w) w1) in *.
      assert (Eu : ext (nposl P d a + 1) (nframesl P d a) w u).
      { eapply e_block. eapply ext_trans; [exact X1|apply WalkCounters.ext_refl|lia|lia]. }
      assert (Pu : fpos w <= fpos u) by (rewrite (ext_pos Eu); lia).
      pose proof (@sub_oc b (list_oc Hb) bb false F1 u E ltac:(lia)) as B. cbv zeta in B.
      destruct (@walk_list_ok _ P dt d call b (W b) (fnblk u) [] F1 (open_blk (Some bb) false (S (fpos u)) u)) as [_ X2].
      destruct (walk_list P dt call (walk_s P dt call) b (fnblk u) [] F1 (open_blk (Some bb) false (S (fpos u)) u)) as [F2 w2] eqn:Wb. cbv beta iota. cbn [fst snd] in *.
      eapply oc_nh_r; [|eapply nh_trans; apply nh_alt; reflexivity|eapply ext0; apply WalkCounters.e_alt|].
      2:{ pose proof (ext_nb Eu) as Nu. change (fnblk (close_blk (fnblk u) w2)) with (fnblk w2).
          pose proof (ext_nb X2) as N2. cbn [open_blk fnblk] in N2. lia. }
      rewrite S1, (ext_nf Eu) in B.
      replace (objsl P d b (ffid F) (fnf w + nframesl P d a) (fpos w + nposl P d a + 1) (fpos w + nposl P d a + 1 + nposl P d b))
        with (objsl P d b (ffid F) (fnf w + nframesl P d a) (fpos u) (fpos u + nposl P d b)) by (rewrite (ext_pos Eu), Nat.add_assoc; reflexivity).
      eapply oc_trans; [exact A|exact B| |exact (ext_nb Eu)|exact Pu].
      eapply e_block. eapply ext_trans; [exact X2|apply WalkCounters.ext_refl|reflexivity|reflexivity].
    - intros b Hb _ bb F w E P1. rewrite objs_loop. cbn [walk_s]. pose proof (@sub_oc b (list_oc Hb) bb true F w E P1) as A. cbv zeta in A.
      assert (W : Forall (fun s => (compound s = false -> stmt_ext P dt d call s) /\ walk_ext P dt d call s) b)
        by (apply Forall_forall; intros x _; apply walk_ok1).
      destruct (@walk_list_ok _ P dt d call b W (fnblk w) [] F (open_blk (Some bb) true (S (fpos w)) w)) as [_ Ex].
      destruct (walk_list _ _ _ _ _ _ _ _ _) as [F1 w1]. cbn [snd] in *. eapply oc_nh_r; [exact A|apply nh_alt; reflexivity|apply WalkCounters.e_alt|].
      pose proof (ext_nb Ex) as Nx. cbn [open_blk fnblk] in Nx. cbn [close_blk fnblk]. lia.
    - intros b Hb _ bb F w E P1. rewrite objs_blk. cbn [walk_s]. pose proof (@sub_oc b (list_oc Hb) bb false F w E P1) as A. cbv zeta in A.
      destruct (walk_list _ _ _ _ _ _ _ _ _) as [F1 w1]. exact A.
    - intros l b Hb _ bb F w E P1. rewrite objs_lab.
      change (walk_s P dt call (SLab l b) bb F w) with
        (let '(F1,w1) := walk_s P dt call (SBlk b) bb F w in (F1, with_alt (Catch (fnblk w) (ffid F1) (Some l) (fpos w1)) w1)).
      pose proof (Hb eq_refl bb F w E P1) as A.
      assert (Nb : fnblk w <= fnblk (snd (walk_s P dt call (SBlk b) bb F w))).
      { cbn [walk_s]. cbv zeta.
        assert (W : Forall (fun s => (compound s = false -> stmt_ext P dt d call s) /\ walk_ext P dt d call s) b)
          by (apply Forall_forall; intros x _; apply walk_ok1).
        destruct (@walk_list_ok _ P dt d call b W (fnblk w) [] F (open_blk (Some bb) false (S (fpos w)) w)) as [_ Ex].
        destruct (walk_list P dt call (walk_s P dt call) b (fnblk w) [] F (open_blk (Some bb) false (S (fpos w)) w)) as [F2 w2]. cbn [fst snd] in *.
        pose proof (ext_nb Ex) as Nx. cbn [open_blk fnblk] in Nx. cbn [close_blk fnblk]. lia. }
      destruct (walk_s P dt call (SBlk b) bb F w) as [F1 w1]. cbn [snd] in *.
      eapply oc_nh_r; [exact A|apply nh_alt; reflexivity|apply WalkCounters.e_alt|exact Nb].
  Qed.
  Lemma body_oc : forall l, LOC l.
  Proof. intro l. apply list_oc, Forall_forall. intros x _. apply soc_all. Qed.
  End D.

  Lemma recvs_cells : forall R l Fw, ext 0 0 (snd Fw) (snd (fold_left (recv_one R) l Fw)).
  Proof. intros R l Fw. apply (recvs_inv (fun Y => ext 0 0 (snd Fw) (snd Y)) R); [|apply WalkCounters.ext_refl].
    intros [F0 u0] x X. cbn [snd] in X. unfold recv_one. pose proof (e_define F0 u0 x) as De.
    destruct (s1_define F0 u0 x) as [F1 w1]. destruct De as [_ X1]. cbn [snd] in *.
    eapply ext0; [exact X|]. eapply ext0; [exact X1|apply e_E]. Qed.

  Lemma recvs_alt : forall R l Fw, same_alt (snd Fw) (snd (fold_left (recv_one R) l Fw)).
  Proof. intros R. induction l as [|y r IH]; intros Fw; [apply sa_refl|]. cbn [fold_left]. eapply sa_trans; [|apply IH]. destruct Fw as [G0 u0]. unfold recv_one.
    pose proof (sa_define G0 u0 y) as D. destruct (s1_define G0 u0 y) as [G1 u1]. cbn [snd] in *. eapply sa_trans; [exact D|repeat split]. Qed.
  Lemma call_u_oc : forall d, call_oc d (call_u P dt d).
  Proof. induction d as [|d IH]; unfold call_oc; intros F w v g args b p E Fp.
    all: assert (Post : forall w2 t R n m l, ext n m w w2 -> OC p b w w2 l E -> (forall f u, R <> HObj f u) ->
        OC p b w (snd (let w3 := tickw w2 in let w4 := with_C (mkC R t (inr (Some (fpos w3))) None) w3 in
           fold_left (recv_one R) v (fr_call F, w4))) l E).
    1,3: intros w2 t R n m l X A NR; cbv zeta;
         set (w4 := with_C (mkC R t (inr (Some (fpos (tickw w2)))) None) (tickw w2));
         assert (N4 : NH w2 w4) by (apply nh_same; reflexivity);
         assert (X4 : ext 1 0 w2 w4) by (eapply ext_trans; [apply e_tick|apply e_C|reflexivity|reflexivity]);
         assert (A4 : OC p b w w4 l E) by (exact (oc_nh_r A N4 X4 (ext_nb X)));
         pose proof (recvs_cells R v (fr_call F, w4)) as X5; cbn [snd] in X5;
         (eapply oc_nh_r; [exact A4| | |pose proof (ext_nb X); pose proof (ext_nb X4); lia]);
         [apply nh_same; exact (proj1 (recvs_alt R v (fr_call F, w4)))|exact X5].
    - cbn [call_s]. rewrite objs_call0. destruct (find_fn P g) as [h|] eqn:Fg; [|apply oc_nh, nh_same; reflexivity]. cbv zeta.
      match goal with |- context [with_E ?ee (fold_left ?f ?l ?u)] => set (w2 := with_E ee (fold_left f l u));
        assert (X : ext 0 0 w w2); [|assert (H2 : NH w w2)] end.
      { eapply ext0; [|apply e_E]. eapply ext0; [|apply e_args].
        match goal with |- ext 0 0 w (if ?c then _ else _) => destruct c; [apply WalkCounters.ext_refl|apply e_bad] end. }
      { eapply nh_trans; [|apply nh_same; reflexivity]. eapply nh_trans; [|apply nh_fold].
        - match goal with |- NH w (if ?c then _ else _) => destruct c; apply nh_same; reflexivity end.
        - intros u [[q pt] a]. cbv zeta. eapply nh_trans; [|apply nh_same; exact (proj1 (sa_put _ _ _ _ _ _))].
          apply nh_same; reflexivity. }
      apply (Post w2 (fpos w) (HRes (ffid F) (fcall F)) 0 0 [] X (oc_nh _ _ _ _ H2)). intros f u H. discriminate H.
    - cbn [call_s]. rewrite objs_call. destruct (find_fn P g) as [h|] eqn:Fg; [|apply oc_nh, nh_same; reflexivity]. cbv zeta.
      change (st_never g (fstack F)) with false. cbv iota.
      match goal with |- context [new_frame ?x] => assert (E0 : ext 0 0 w x); [|assert (H0 : NH w x); [|set (w1 := x) in *; clearbody w1]] end.
      { eapply ext0; [|apply e_args]. match goal with |- ext 0 0 w (if ?c then _ else _) => destruct c; [apply WalkCounters.ext_refl|apply e_bad] end. }
      { eapply nh_trans; [|apply nh_fold].
        - match goal with |- NH w (if ?c then _ else _) => destruct c; apply nh_same; reflexivity end.
        - intros u [[q pt] a]. cbv zeta. eapply nh_trans; [|apply nh_same; exact (proj1 (sa_put _ _ _ _ _ _))].
          apply nh_same; reflexivity. }
      set (w2 := new_frame w1). set (i := fnblk w2). set (w3 := open_blk (Some b) false (fpos w2) w2).
      set (G := new_fr P h (fnf w3) (Some (HRes (ffid F) (fcall F))) (g :: fstack F) (i, pred (fpos w3))).
      pose proof (e_params P h i G w3) as D. pose proof (h_params P h i G w3) as Dh.
      destruct (declare_params P h i G w3) as [G1 w4]. destruct D as [[Gf _] E4]. cbn [fst snd] in *.
      match goal with |- context [walk_body P dt (call_u P dt d) (body h) i ?ds G1 ?x] =>
        assert (E5 : ext 0 0 w4 x);
        [apply e_fold; intros u q; match goal with |- context [alook_ ?a ?k] => destruct (alook_ a k) end; [apply e_E|apply ext_refl]
        |assert (H5 : NH w4 x); [apply nh_fold; intros u q; match goal with |- context [alook_ ?a ?k] => destruct (alook_ a k) end; [apply nh_same; reflexivity|apply nh_refl]
        |set (w5 := x) in *; clearbody w5]] end.
      pose proof (walk_body_ok dt (call_u_ok P dt d) (body h) i (map fst (params h)) G1 w5) as R.
      assert (P5' : fpos w5 = S p) by (rewrite (ext_pos E5), (ext_pos E4); cbn; rewrite (ext_pos E0); lia).
      pose proof (@body_oc d (call_u P dt d) (call_u_ok P dt d) IH (body h) i (map fst (params h)) G1 w5) as Ro.
      unfold walk_body in *. destruct (walk_list P dt (call_u P dt d) (walk_s P dt (call_u P dt d)) (body h) i (map fst (params h)) G1 w5) as [G2 w6].
      destruct R as [_ E6]. cbn [snd] in *.
      assert (F1 : fnf w1 = fnf w) by (rewrite (ext_nf E0); lia).
      assert (P1 : fpos w1 = S p) by (rewrite (ext_pos E0); lia).
      assert (F5 : fnf w5 = S (fnf w)) by (rewrite (ext_nf E5), (ext_nf E4); cbn; lia).
      assert (P5 : fpos w5 = S p) by (rewrite (ext_pos E5), (ext_pos E4); cbn; lia).
      assert (Gi : ffid G1 = S (fnf w)) by (rewrite Gf; cbn; lia).
      specialize (Ro (S p + nposl P d (body h)) ltac:(lia)). rewrite Gi, F5, P5 in Ro. apply (@oc_weak (S p) p) in Ro; [|lia].
      set (w7 := with_alt (Catch i (ffid G2) None (S (fpos w6))) w6).
      assert (E7 : ext 0 0 w6 w7) by apply WalkCounters.e_alt.
      assert (X36 : ext (nposl P d (body h)) (nframesl P d (body h)) w3 w6).
      { eapply ext_trans; [eapply ext0; [exact E4|exact E5]|exact E6|reflexivity|reflexivity]. }
      assert (X37 : ext (nposl P d (body h)) (nframesl P d (body h)) w3 w7) by (eapply ext_trans; [exact X36|exact E7|lia|lia]).
      assert (P6 : 1 <= fpos w6) by (rewrite (ext_pos E6); lia).
      assert (A37 : OC p i w3 w7 (objsl P d (body h) (S (fnf w)) (S (fnf w)) (S p) (S p + nposl P d (body h))) (fpos w7)).
      { assert (P7 : fpos w7 = S p + nposl P d (body h)).
        { rewrite (ext_pos X37). change (fpos w3) with (fpos w1). lia. }
        rewrite P7. eapply oc_nh_r; [|unfold w7; apply nh_alt; reflexivity|exact E7|].
        - eapply (@oc_nh_l p i w3 w5 w6).
          + exact (nh_trans Dh H5).
          + exact Ro.
          + pose proof (ext_nb E4). pose proof (ext_nb E5). lia.
        - exact (ext_nb X36). }
      assert (A2 : OC p b w2 (close_blk i w7) (objsl P d (body h) (S (fnf w)) (S (fnf w)) (S p) (S p + nposl P d (body h))) E).
      { eapply (@oc_block p b w2 w3 w7 _ (Some b) false (fpos w2)); [reflexivity|exact A37|exact X37]. }
      assert (X2 : ext 0 1 w w2) by (eapply ext_trans; [exact E0|apply e_frame|reflexivity|reflexivity]).
      assert (H2 : NH w w2) by (eapply nh_trans; [exact H0|apply nh_same; reflexivity]).
      assert (Xc : ext (nposl P d (body h) + 1) (nframesl P d (body h)) w2 (close_blk i w7)) by (eapply e_block; exact X37).
      refine (Post (close_blk i w7) (fpos w) (HRes (ffid F) (fcall F)) (nposl P d (body h) + 1) (S (nframesl P d (body h))) _ _ (oc_nh_l H2 A2 (ext_nb X2)) _).
      + eapply ext_trans; [exact X2|exact Xc|lia|lia].
      + intros f u H. discriminate H.
  Qed.

  (** the root *)
  Theorem walk_objs : forall D m f v bo q, In (Born f v bo q) (falt (facts_u P dt D m)) ->
    exists e, In ((f,v), e) (objsl P D (body m) 0 0 1 (1 + nposl P D (body m))) /\
      (e <> 0 -> e = be (blook (facts_u P dt D m) bo) /\ ~ In (stay_mark (bo,q)) (falt (facts_u P dt D m))).
  Proof. intros D m f v bo q I. unfold facts_u in I |- *. cbv zeta in I |- *.
    set (w0 := with_C _ (with_C _ (open_blk None false 1 facts0))) in *.
    set (F := new_fr P m 0 (Some HRet) [fname m] (0,0)) in *.
    pose proof (e_params P m 0 F w0) as E1. pose proof (h_params P m 0 F w0) as H1.
    destruct (declare_params P m 0 F w0) as [F1 w1]. destruct E1 as [[Ff _] E1]. cbn [fst snd] in *.
    match type of I with context [walk_body P dt (call_u P dt D) (body m) 0 ?ds F1 (fold_left ?f ?A w1)] =>
      assert (E2 : ext 0 0 w1 (fold_left f A w1)); [apply e_fold; intros u pa; eapply ext0; [apply e_C|apply e_E]|];
      assert (H2 : NH w1 (fold_left f A w1)) by (apply nh_fold; intros u pa; apply nh_same; reflexivity);
      set (w2 := fold_left f A w1) in * end.
    pose proof (walk_body_ok dt (call_u_ok P dt D) (body m) 0 (map fst (params m)) F1 w2) as R.
    pose proof (@body_oc D (call_u P dt D) (call_u_ok P dt D) (call_u_oc D) (body m) 0 (map fst (params m)) F1 w2 (1 + nposl P D (body m))) as Ro.
    unfold walk_body in *. destruct (walk_list P dt (call_u P dt D) (walk_s P dt (call_u P dt D)) (body m) 0 (map fst (params m)) F1 w2) as [F2 w3].
    destruct R as [_ R]. cbn [snd] in *.
    assert (Fi : ffid F1 = 0) by (rewrite Ff; reflexivity).
    assert (Fn : fnf w2 = 0) by (rewrite (ext_nf E2), (ext_nf E1); reflexivity).
    assert (Fp : fpos w2 = 1) by (rewrite (ext_pos E2), (ext_pos E1); reflexivity).
    rewrite Fi, Fn, Fp in Ro.
    set (w4 := w3).
    assert (E4 : ext 0 0 w3 w4) by apply WalkCounters.ext_refl.
    assert (X : ext (nposl P D (body m)) (nframesl P D (body m)) w0 w4).
    { eapply ext_trans; [eapply ext0; [exact E1|exact E2]|eapply ext_trans; [exact R|exact E4|reflexivity|reflexivity]|lia|lia]. }
    assert (Pw : fpos w4 = 1 + nposl P D (body m)) by (rewrite (ext_pos X); reflexivity).
    change (falt (close_blk 0 w3)) with (falt w3) in I.
    destruct (proj1 (Ro (le_n 1)) f v bo q I) as [J|(e & Lq & Uq & T & G & M)]; [destruct (nh_trans H1 H2 (Born f v bo q) eq_refl J)|].
    exists e. split; [exact T|]. intro Ne.
    assert (B0 : be (blook (close_blk 0 w4) 0) = fpos w4) by (unfold blook, close_blk; cbn [fblk alook_ find fst snd Nat.eqb be]; reflexivity).
    split.
    - destruct G as [G|[[-> ->]|[G1 G2]]]; [destruct (Ne G)| |].
      + rewrite B0, Pw. reflexivity.
      + assert (N1 : 1 <= fnblk w2) by (pose proof (ext_nb E1); pose proof (ext_nb E2); cbn in *; lia).
        rewrite (@blook_cons w4 (close_blk 0 w4) bo 0 _ eq_refl) by lia.
        symmetry. exact G2.
    - intro K. change (In (stay_mark (bo,q)) (falt w4)) in K.
      assert (K3 : In (stay_mark (bo,q)) (falt w3)).
      { exact K. }
      destruct (nh_trans H1 H2 (stay_mark (bo,q)) eq_refl (M Ne K3)).
  Qed.
End W.
End WithTable.
