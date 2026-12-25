(** Simulation.v -- two walks side by side, the items of the second a renaming of those of the first: frame numbers in nodes and loci (injective),
    positions, block ids and access indices (order kept; the second walk may run ahead where a call was unfolded).  Used by (A) and (A'). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Lower Rule Ways LeadsMap Renaming ModuleInline Naturality.
Import ListNotations.
Set Implicit Arguments.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

(* ---------- counter maps: a shift by [c], and jumps: [(th, d)] adds [d] to everything from [th] on ---------- *)
Definition jsum (J:list (nat*nat)) (t:nat) : nat := fold_right (fun p s => (if fst p <=? t then snd p else 0) + s) 0 J.
Definition jmp (c:nat) (J:list (nat*nat)) (t:nat) : nat := t + c + jsum J t.
Definition below (J:list (nat*nat)) (n:nat) : Prop := Forall (fun p => fst p <= n) J.
Lemma jsum_mono : forall J a b, a <= b -> jsum J a <= jsum J b.
Proof. intros J a b H. induction J as [|[th d] r IH]; cbn [jsum fold_right fst snd]; [lia|]. fold (jsum r a) (jsum r b).
  destruct (th <=? a) eqn:A; [|destruct (th <=? b); lia]. apply Nat.leb_le in A. assert (B : th <=? b = true) by (apply Nat.leb_le; lia). rewrite B. lia. Qed.
Lemma jmp_strict : forall c J, strict (jmp c J).
Proof. intros c J a b H. unfold jmp. pose proof (@jsum_mono J a b). lia. Qed.
Lemma jsum_tail : forall J n t, below J n -> n <= t -> jsum J t = jsum J n.
Proof. intros J n t H L. induction H as [|[th d] r Hp Hr IH]; [reflexivity|]. cbn [fst] in Hp. cbn [jsum fold_right fst snd]. fold (jsum r t) (jsum r n). rewrite IH.
  assert (A : th <=? n = true) by (apply Nat.leb_le; lia). assert (B : th <=? t = true) by (apply Nat.leb_le; lia). rewrite A, B. reflexivity. Qed.
Lemma jmp_S : forall c J n, below J n -> jmp c J (S n) = S (jmp c J n).
Proof. intros c J n H. unfold jmp. rewrite (@jsum_tail J n (S n) H) by lia. lia. Qed.
Lemma jmp_new : forall c th d J t, th <= t -> jmp c ((th,d)::J) t = jmp c J t + d.
Proof. intros c th d J t H. unfold jmp. cbn [jsum fold_right fst snd]. fold (jsum J t). assert (A : th <=? t = true) by (apply Nat.leb_le; exact H). rewrite A. lia. Qed.
Lemma jmp_old : forall c th d J t, t < th -> jmp c ((th,d)::J) t = jmp c J t.
Proof. intros c th d J t H. unfold jmp. cbn [jsum fold_right fst snd]. fold (jsum J t). assert (A : th <=? t = false) by (apply Nat.leb_gt; exact H). rewrite A. lia. Qed.

(* ---------- lists keyed by an injectively renamed key ---------- *)
Lemma alook_map : forall X Y (g:nat -> nat) (h:X -> Y) l k, (forall a b, g a = g b -> a = b) ->
  alook_ (map (fun q => (g (fst q), h (snd q))) l) (g k) = option_map h (alook_ l k).
Proof. intros X Y g h l k I. unfold alook_. induction l as [|p r IH]; [reflexivity|]. cbn [map find fst].
  assert (E : Nat.eqb (g (fst p)) (g k) = Nat.eqb (fst p) k).
  { apply Bool.eq_iff_eq_true. rewrite !Nat.eqb_eq. split; [apply I|congruence]. }
  rewrite E. destruct (Nat.eqb (fst p) k); [reflexivity|exact IH]. Qed.
Lemma alook_val : forall X Y (h:X -> Y) l k, alook_ (map (fun q => (fst q, h (snd q))) l) k = option_map h (alook_ l k).
Proof. intros X Y h l k. apply (@alook_map X Y (fun x => x) h l k). auto. Qed.
Lemma alook_In : forall X (l:list (nat*X)) k v, alook_ l k = Some v -> In (k,v) l.
Proof. intros X l k v H. unfold alook_ in H. destruct (find _ l) as [[a b]|] eqn:E; [|discriminate H]. apply find_some in E as [I Q]. cbn in H, Q.
  apply Nat.eqb_eq in Q. injection H as <-. subst. exact I. Qed.
Lemma str_inj : forall f, strict f -> forall a b, f a = f b -> a = b.
Proof. intros f S a b. apply (strict_eq S). Qed.

(** an access of no hold: what [skip] puts in the place of the accesses of a callee *)
Definition is_dum (a:access) : Prop := exists f, abase a = BObj f 999.
Definition goodbase (b:base) : Prop := forall f o, b = BObj f o -> isstatn o = false.
Lemma resolve_base : forall F w pl, goodbase (rbase (s4_resolve F w pl)).
Proof. intros F w. induction pl as [o p|v p|c IH p]; cbn [s4_resolve].
  - destruct (isstatn o) eqn:E; cbn [rbase]; intros f o' H; [discriminate H|]. injection H as _ <-. exact E.
  - cbn [rbase]. intros f o H. discriminate H.
  - cbn [rbase]. exact IH. Qed.
Lemma goodbase_var : forall f v, goodbase (BVar f v). Proof. intros f v a b H. discriminate H. Qed.

Record maps := mkM { jp : list (nat*nat); jb : list (nat*nat); ji : list (nat*nat) }.
Definition m0 : maps := mkM [] [] [].

Section Sim.
  Variable P : prog.
  Variable dt : nat -> bool.
  (** frame numbers *)
  Variable rf : nat -> nat.
  (** holders *)
  Variable rh : hid -> hid.
  Hypothesis rh_inj : forall a b, rh a = rh b -> a = b.
  Hypothesis rh_stat : rh HStat = HStat.
  Hypothesis rh_var : forall f v, rh (HVar f v) = HVar (rf f) v.
  Hypothesis rh_obj : forall f o, rh (HObj f o) = HObj (rf f) o.
  Hypothesis rh_arg : forall f n p, 1 <= n -> rh (HArg f n p) = HArg (rf f) n p.
  Hypothesis rh_res : forall f n, 1 <= n -> rh (HRes f n) = HRes (rf f) n.
  (** the constant shifts of positions, block ids, access indices; the caller block of the body in the second walk *)
  Variables cp cb ci : nat.
  Variable rp : option nat.
  Hypothesis rp_low : forall b, rp = Some b -> b < cb.
  (** frame counters; what every frame of the walk keeps *)
  Variable Fn : nat -> nat -> Prop.
  Variable FI : nat -> list nat -> Prop.

  (** loci *)
  Variable rb : base -> base.
  Hypothesis rb_stat : rb BStat = BStat.
  Hypothesis rb_var : forall f v, rb (BVar f v) = BVar (rf f) v.
  Hypothesis rb_obj : forall f o, rb (BObj f o) = BObj (rf f) o.
  Hypothesis Fn_S : forall a b, Fn a b -> Fn (S a) (S b).
  Definition phi (m:maps) : nat -> nat := jmp cp (jp m).
  Definition beta (m:maps) : nat -> nat := jmp cb (jb m).
  Definition iota (m:maps) : nat -> nat := jmp ci (ji m).
  Lemma phi_s : forall m, strict (phi m). Proof. intro m. apply jmp_strict. Qed.
  Lemma beta_s : forall m, strict (beta m). Proof. intro m. apply jmp_strict. Qed.
  Lemma iota_s : forall m, strict (iota m). Proof. intro m. apply jmp_strict. Qed.
  Notation rn := (Renaming.rn rh).
  Notation re := (Renaming.re rh).
  Definition rcv m (c:cover) : cover := Renaming.rcov rh (phi m) (beta m) c.
  Definition rhd m (h:hold) : hold := Renaming.rhold rh rb (phi m) (beta m) (iota m) h.
  Definition rac m (a:access) : access := Renaming.racc rb (phi m) a.
  Definition rbv m (p:nat*nat) : nat*nat := Renaming.rbs (phi m) (beta m) p.
  Definition bmap m (bl:blk) : blk :=
    mkB (match bpar bl with Some p => Some (beta m p) | None => rp end) (bloop bl) (phi m (bs bl)) (phi m (be bl)).
  Definition mblk m (l:list (nat*blk)) : list (nat*blk) := map (fun q => (beta m (fst q), bmap m (snd q))) l.
  Definition mend m (l:list (nat*(nat*nat))) : list (nat*(nat*nat)) := map (fun q => (iota m (fst q), rbv m (snd q))) l.

  (* ----- what the first walk has, all of it behind its counters ([k = 1]: a place of declaration may be one ahead) ----- *)
  Definition cbnd (k:nat) (x:facts) (c:cover) : Prop :=
    clo c <= fpos x + k /\ match chi_blk c with inl i => i < fnblk x | inr e => forall a, e = Some a -> a <= fpos x + k end
    /\ forall s, cseq c = Some s -> s <= fpos x + k.
  Definition bbnd (k:nat) (x:facts) (o:nat*nat) : Prop := fst o < fnblk x /\ snd o <= fpos x + k.
  Definition hbnd (k:nat) (x:facts) (h:hold) : Prop :=
    hpos h <= fpos x + k /\ hblk h < fnblk x /\ (forall o, hborn h = Some o -> bbnd k x o) /\ hown h < length (fA x) /\ goodbase (hbase h).
  Definition kbnd (k:nat) (m:maps) (x:facts) (i:nat) (bl:blk) : Prop :=
    i < fnblk x /\ (forall p, bpar bl = Some p -> p < i) /\ bs bl <= fpos x + k /\ be bl <= fpos x + k /\ 1 <= bs bl /\ S (phi m (bs bl - 1)) = phi m (bs bl).

  Definition wbnd (k:nat) (x:facts) (r:way) : Prop :=
    match r with
    | Also p q | Goto p q => p <= fpos x + k /\ q <= fpos x + k
    | Leave p _ _ | Stop p => p <= fpos x + k
    | Catch i _ _ q => i < fnblk x /\ q <= fpos x + k
    | Stay b s => b < fnblk x /\ s <= fpos x + k
    | Born _ _ b s => b < fnblk x /\ s <= fpos x + k | Ends _ _ p => p <= fpos x + k end.
  Lemma wbnd_le : forall k k' x x' r, fpos x + k <= fpos x' + k' -> fnblk x <= fnblk x' -> wbnd k x r -> wbnd k' x' r.
  Proof. intros k k' x x' r A B H. destruct r; cbn [wbnd] in *; lia. Qed.

  Record sim (k:nat) (m:maps) (x y:facts) : Prop := mkSim {
    s_bad_ : fbad y = fbad x;
    s_pos : fpos y = phi m (fpos x);
    s_nblk : fnblk y = beta m (fnblk x);
    s_len : length (fA y) = iota m (length (fA x));
    s_nf : Fn (fnf x) (fnf y);
    s_one : 1 <= fpos x;
    s_jp : below (jp m) (fpos x);
    s_jb : below (jb m) (fnblk x);
    s_ji : below (ji m) (length (fA x));
    s_E_ : fE_ y = map re (fE_ x);
    s_C_ : forall c, In c (fC y) -> exists c0, In c0 (fC x) /\ c = rcv m c0;
    s_H_ : fH y = map (rhd m) (fH x);
    s_A_ : forall i a, nth_error (fA x) i = Some a -> nth_error (fA y) (iota m i) = Some (rac m a);
    s_D : forall j b, nth_error (fA y) j = Some b -> is_dum b \/ exists i a, j = iota m i /\ nth_error (fA x) i = Some a;
    s_blk : fblk y = mblk m (fblk x);
    s_end_ : fend y = mend m (fend x);
    b_has : forall i, i < fnblk x -> has x i;
    b_blk : forall i bl, In (i,bl) (fblk x) -> kbnd k m x i bl;
    b_cov : forall c, In c (fC x) -> cbnd k x c;
    b_hold : forall h, In h (fH x) -> hbnd k x h;
    b_acc : forall a, In a (fA x) -> apos a <= fpos x;
    b_end : forall i o, In (i,o) (fend x) -> i < length (fA x) /\ bbnd k x o;
    s_alt : falt y = map (rway (phi m) (beta m) rf) (falt x);
    b_way : forall r, In r (falt x) -> wbnd k x r }.

  Definition fbnd (k:nat) (x:facts) (F:frame) : Prop :=
    (forall v o, In (v,o) (fvar F) -> bbnd k x o) /\ (forall o b s, In (o,(b,s)) (fobj F) -> bbnd k x (b,s))
    /\ bbnd k x (fdflt F) /\ 1 <= fcall F /\ FI (ffid F) (fstack F).
  Definition robj m (p:nat*nat) : nat*nat := (beta m (fst p), phi m (snd p)).
  Definition rF m (F:frame) : frame :=
    mkFr (rf (ffid F)) (fty F) (fret F) (map (fun q => (fst q, rbv m (snd q))) (fvar F)) (fdefd F)
         (map (fun q => (fst q, robj m (snd q))) (fobj F)) (option_map rh (fR F)) (fstack F) (fcall F) (rbv m (fdflt F)).

  (** the second walk only ever runs further ahead *)
  Definition mono (x x':facts) : Prop := fpos x <= fpos x' /\ fnblk x <= fnblk x' /\ length (fA x) <= length (fA x') /\ incl (fC x) (fC x').
  Definition agree (j:nat) (x:facts) (m m':maps) : Prop :=
    (forall t, t <= fpos x + j -> phi m' t = phi m t) /\ (forall b, b < fnblk x -> beta m' b = beta m b) /\ (forall i, i < length (fA x) -> iota m' i = iota m i).
  Definition adv (j:nat) (x x':facts) (m m':maps) : Prop := mono x x' /\ agree j x m m'.
  Lemma mono_refl : forall x, mono x x. Proof. intro x. repeat split; try lia. apply incl_refl. Qed.
  Lemma mono_trans : forall a b c, mono a b -> mono b c -> mono a c.
  Proof. intros a b c (A1 & A2 & A3 & A4) (B1 & B2 & B3 & B4). repeat split; try lia. eapply incl_tran; eassumption. Qed.
  Lemma adv_refl : forall j x m, adv j x x m m. Proof. intros. split; [apply mono_refl|repeat split]. Qed.
  Lemma adv_trans : forall j x x' x'' m m' m'', adv j x x' m m' -> adv j x' x'' m' m'' -> adv j x x'' m m''.
  Proof. intros j x x' x'' m m' m'' [M (A & B & C)] [M' (A' & B' & C')]. split; [eapply mono_trans; eassumption|]. destruct M as (M1 & M2 & M3 & _).
    repeat split.
    - intros t Ht. rewrite A' by lia. apply A, Ht.
    - intros b Hb. rewrite B' by lia. apply B, Hb.
    - intros i Hi. rewrite C' by lia. apply C, Hi. Qed.
  Lemma adv_mono_l : forall j x x0 x' m m', mono x x0 -> adv j x0 x' m m' -> adv j x x' m m'.
  Proof. intros j x x0 x' m m' M [M' (A & B & C)]. split; [eapply mono_trans; eassumption|]. destruct M as (M1 & M2 & M3 & _). repeat split.
    - intros t Ht. apply A. lia.
    - intros b Hb. apply B. lia.
    - intros i Hi. apply C. lia. Qed.
  Lemma bbnd_mono : forall k x x' o, mono x x' -> bbnd k x o -> bbnd k x' o.
  Proof. intros k x x' o (M1 & M2 & _) [A B]. split; lia. Qed.
  Lemma fbnd_mono : forall k x x' F, mono x x' -> fbnd k x F -> fbnd k x' F.
  Proof. intros k x x' F M (A & B & C & D & E). split; [|split; [|split; [|split; [exact D|exact E]]]].
    - intros v o H. eapply bbnd_mono; [exact M|eauto].
    - intros o b s H. eapply bbnd_mono; [exact M|eauto].
    - eapply bbnd_mono; eassumption. Qed.

  (* ----- the actions.  []: what [sim] asks, one line per field ----- *)
  Ltac mk S := destruct S; constructor; cbn [with_E with_C with_A with_H with_end with_bad tickw new_frame fpos fnf fnblk fblk fE_ fC fA fH fend fbad]; try assumption.

  Lemma sim_E : forall k m x y e, sim k m x y -> sim k m (with_E e x) (with_E (map re e) y).
  Proof. intros k m x y e S. mk S. rewrite s_E_0, map_app. reflexivity. Qed.
  Lemma sim_C : forall k m x y c, sim k m x y -> cbnd k x c -> sim k m (with_C c x) (with_C (rcv m c) y).
  Proof. intros k m x y c S H. mk S.
    - intros c1 I. apply in_app_iff in I as [I|[<-|[]]].
      + destruct (s_C_0 _ I) as (c0 & I0 & E). exists c0. split; [apply in_app_iff; left; exact I0|exact E].
      + exists c. split; [apply in_app_iff; right; left; reflexivity|reflexivity].
    - intros c0 I. apply in_app_iff in I as [I|[<-|[]]]; [exact (b_cov0 _ I)|exact H]. Qed.
  Lemma sim_Cx : forall k m x y c, sim k m x y -> cbnd k x c -> sim k m (with_C c x) y.
  Proof. intros k m x y c S H. mk S.
    - intros c1 I. destruct (s_C_0 _ I) as (c0 & I0 & E). exists c0. split; [apply in_app_iff; left; exact I0|exact E].
    - intros c0 I. apply in_app_iff in I as [I|[<-|[]]]; [exact (b_cov0 _ I)|exact H]. Qed.
  Lemma iota_next : forall m n, below (ji m) n -> iota m (S n) = S (iota m n).
  Proof. intros. apply jmp_S. assumption. Qed.
  Lemma sim_A : forall k m x y a, sim k m x y -> apos a <= fpos x -> sim k m (with_A a x) (with_A (rac m a) y).
  Proof. intros k m x y a S H. mk S; rewrite ?length_app; cbn [length]; rewrite ?Nat.add_1_r.
    - rewrite s_len0, iota_next by assumption. reflexivity.
    - unfold below in *. eapply Forall_impl; [|exact s_ji0]. cbn. intros. lia.
    - intros i b Hi. apply nth_snoc in Hi as [[L Hi]|[-> ->]].
      + pose proof (s_A_0 _ _ Hi) as Q. rewrite nth_error_app1; [exact Q|]. rewrite s_len0. apply (iota_s m). exact L.
      + rewrite nth_error_app2; rewrite s_len0; [rewrite Nat.sub_diag; reflexivity|lia].
    - intros j b Hj. apply nth_snoc in Hj as [[L Hj]|[-> ->]].
      + destruct (s_D0 _ _ Hj) as [D|(i & a0 & -> & Q)]; [left; exact D|right]. exists i, a0. split; [reflexivity|].
        rewrite nth_error_app1; [exact Q|]. apply nth_error_Some. congruence.
      + right. exists (length (fA x)), a. split; [exact s_len0|]. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
    - intros h I. destruct (b_hold0 _ I) as (A & B & C & D & E). split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [|exact E]. cbn [with_A fA]. rewrite length_app. lia.
    - intros a0 I. apply in_app_iff in I as [I|[<-|[]]]; [exact (b_acc0 _ I)|exact H].
    - intros i o I. destruct (b_end0 _ _ I) as [A B]. split; [lia|exact B]. Qed.
  Lemma sim_H : forall k m x y h, sim k m x y -> hbnd k x h -> sim k m (with_H h x) (with_H (rhd m h) y).
  Proof. intros k m x y h S H. mk S.
    - rewrite s_H_0, map_app. reflexivity.
    - intros h0 I. apply in_app_iff in I as [I|[<-|[]]]; [exact (b_hold0 _ I)|exact H]. Qed.
  Lemma sim_alt : forall m x y r, sim 1 m x y -> wbnd 1 x r -> sim 1 m (with_alt r x) (with_alt (rway (phi m) (beta m) rf r) y).
  Proof. intros m x y r [] H. constructor; try assumption.
    - cbn [with_alt falt map]. rewrite s_alt0. reflexivity.
    - intros z [<-|I]; [exact H|exact (b_way0 z I)]. Qed.
  Lemma sim_note : forall m x y b, sim 1 m x y -> b < fnblk x ->
    sim 1 m (with_alt (stay_mark (b, fpos x)) x) (with_alt (stay_mark (beta m b, phi m (fpos x))) y).
  Proof. intros m x y b S Hb. apply (sim_alt (stay_mark (b, fpos x)) S). split; [exact Hb|cbn; lia]. Qed.
  Lemma sim_bad : forall k m x y, sim k m x y -> sim k m (with_bad x) (with_bad y).
  Proof. intros k m x y S. mk S. reflexivity. Qed.
  Lemma weaken : forall k m x y, k <= 1 -> sim k m x y -> sim 1 m x y.
  Proof. intros k m x y L S. destruct S. constructor; try assumption.
    - intros i bl I. destruct (b_blk0 _ _ I) as (A & B & C & D & E & F). repeat split; try assumption; lia.
    - intros c I. destruct (b_cov0 _ I) as (A & B & C). split; [lia|split].
      + destruct (chi_blk c); [exact B|]. intros a Ha. specialize (B a Ha). lia.
      + intros q Q. specialize (C q Q). lia.
    - intros h I. destruct (b_hold0 _ I) as (A & B & C & D & E). split; [lia|]. split; [exact B|]. split; [|split; assumption].
      intros o Ho. destruct (C o Ho) as [X Y]. split; [exact X|lia].
    - intros i o I. destruct (b_end0 _ _ I) as [A [B C]]. repeat split; [exact A|exact B|lia].
    - intros z Iz. eapply wbnd_le; [| |exact (b_way0 z Iz)]; lia. Qed.
  Lemma fbnd_weaken : forall k x F, k <= 1 -> fbnd k x F -> fbnd 1 x F.
  Proof. intros k x F L (A & B & C & D).
    assert (W : forall o, bbnd k x o -> bbnd 1 x o) by (intros o [X Y]; split; [exact X|lia]).
    split; [intros v o H; apply W; eauto|]. split; [intros o b s H; apply W; eauto|]. split; [apply W; exact C|exact D]. Qed.
  (** a tick: everything is now strictly behind the next position *)
  Lemma sim_tick : forall m x y, sim 1 m x y -> sim 0 m (tickw x) (tickw y).
  Proof. intros m x y S. mk S.
    - rewrite s_pos0. symmetry. apply jmp_S. assumption.
    - lia.
    - unfold below in *. eapply Forall_impl; [|exact s_jp0]. cbn. intros. lia.
    - intros i bl I. destruct (b_blk0 _ _ I) as (A & B & C & D & E & F). repeat split; try assumption; cbn; lia.
    - intros c I. destruct (b_cov0 _ I) as (A & B & C). split; [cbn; lia|split].
      + destruct (chi_blk c); [exact B|]. intros a Ha. specialize (B a Ha). cbn. lia.
      + intros q Q. specialize (C q Q). cbn. lia.
    - intros h I. destruct (b_hold0 _ I) as (A & B & C & D & E). split; [cbn; lia|]. split; [exact B|]. split; [|split; assumption].
      intros o Ho. destruct (C o Ho) as [X Y]. split; [exact X|cbn; lia].
    - intros a I. specialize (b_acc0 _ I). cbn. lia.
    - intros i o I. destruct (b_end0 _ _ I) as [A [B C]]. repeat split; [exact A|exact B|cbn; lia].
    - intros z Iz. eapply wbnd_le; [| |exact (b_way0 z Iz)]; cbn; lia. Qed.
  Lemma fbnd_tick : forall x F, fbnd 1 x F -> fbnd 0 (tickw x) F.
  Proof. intros x F (A & B & C & D).
    assert (W : forall o, bbnd 1 x o -> bbnd 0 (tickw x) o) by (intros o [X Y]; split; [exact X|cbn; lia]).
    split; [intros v o H; apply W; eauto|]. split; [intros o b s H; apply W; eauto|]. split; [apply W; exact C|exact D]. Qed.
  Lemma beta_inj : forall m a b, beta m a = beta m b -> a = b.
  Proof. intros m. apply str_inj, beta_s. Qed.
  Lemma iota_inj : forall m a b, iota m a = iota m b -> a = b.
  Proof. intros m. apply str_inj, iota_s. Qed.
  Lemma sim_blk : forall k m x y b, sim k m x y -> b < fnblk x -> blook y (beta m b) = bmap m (blook x b) /\ In (b, blook x b) (fblk x).
  Proof. intros k m x y b S H. pose proof (b_has S H) as Q. unfold has in Q. unfold blook. rewrite (s_blk S). unfold mblk.
    rewrite (@alook_map _ _ (beta m) (bmap m) (fblk x) b (@beta_inj m)). destruct (alook_ (fblk x) b) as [bl|] eqn:E; [|congruence].
    split; [reflexivity|apply alook_In; exact E]. Qed.
  Lemma sim_bs : forall k m x y b, sim k m x y -> b < fnblk x ->
    bs (blook y (beta m b)) = phi m (bs (blook x b)) /\ bs (blook x b) <= fpos x + k /\ 1 <= bs (blook x b)
    /\ phi m (bs (blook x b) - 1) = bs (blook y (beta m b)) - 1.
  Proof. intros k m x y b S H. destruct (sim_blk S H) as [E I]. destruct (b_blk S _ _ I) as (_ & _ & A & _ & B & C).
    rewrite E. cbn [bmap bs]. repeat split; try assumption. lia. Qed.
  (** a new block that begins at [s] on the first side, at [phi s] on the second *)
  Lemma sim_open : forall k m x y p lp s, sim k m x y -> p < fnblk x -> s <= fpos x + k -> 1 <= s -> S (phi m (s - 1)) = phi m s ->
    sim k m (open_blk (Some p) lp s x) (open_blk (Some (beta m p)) lp (phi m s) y).
  Proof. intros k m x y p lp s S Hp Hs H1 Hp1. destruct S.
    assert (N : beta m (Datatypes.S (fnblk x)) = Datatypes.S (beta m (fnblk x))) by (apply jmp_S; assumption).
    constructor; cbn [open_blk fpos fnf fnblk fblk fE_ fC fA fH fend fbad]; try assumption.
    - rewrite s_nblk0, N. reflexivity.
    - unfold below in *. eapply Forall_impl; [|exact s_jb0]. cbn. intros. lia.
    - rewrite s_blk0, s_nblk0. reflexivity.
    - intros i Hi. unfold has. cbn [open_blk fblk]. rewrite alook_cons. destruct (Nat.eqb (fnblk x) i) eqn:E; [discriminate|].
      apply Nat.eqb_neq in E. apply b_has0. lia.
    - intros i bl [E|I].
      + injection E as <- <-. split; [cbn; lia|]. split; [intros q Q; injection Q as <-; exact Hp|]. cbn [bs be bpar bloop fpos fnblk open_blk]. repeat split; assumption.
      + destruct (b_blk0 _ _ I) as (A & B & C & D & E & F). split; [cbn; lia|]. split; [exact B|]. repeat split; assumption.
    - intros c I. destruct (b_cov0 _ I) as (A & B & C). split; [exact A|split; [|exact C]]. destruct (chi_blk c); [cbn; lia|exact B].
    - intros h I. destruct (b_hold0 _ I) as (A & B & C & D & E). split; [exact A|]. split; [cbn; lia|]. split; [|split; assumption].
      intros o Ho. destruct (C o Ho) as [X Y]. split; [cbn; lia|exact Y].
    - intros i o I. destruct (b_end0 _ _ I) as [A [B C]]. repeat split; [exact A|cbn; lia|exact C].
    - intros z Iz. eapply wbnd_le; [| |exact (b_way0 z Iz)]; cbn; lia. Qed.
  Lemma sim_close : forall k m x y i, k <= 1 -> sim k m x y -> i < fnblk x -> sim 0 m (close_blk i x) (close_blk (beta m i) y).
  Proof. intros k m x y i Hk S Hi. apply (weaken Hk) in S. clear Hk. destruct (sim_blk S Hi) as [Ey Ix]. destruct (b_blk S _ _ Ix) as (_ & Bp & Bs & _ & B1 & Bm).
    destruct S.
    assert (N : phi m (Datatypes.S (fpos x)) = Datatypes.S (phi m (fpos x))) by (apply jmp_S; assumption).
    constructor; cbn [close_blk fpos fnf fnblk fblk fE_ fC fA fH fend fbad]; try assumption.
    - rewrite s_pos0, N. reflexivity.
    - lia.
    - unfold below in *. eapply Forall_impl; [|exact s_jp0]. cbn. intros. lia.
    - rewrite s_blk0, Ey, s_pos0. cbn [mblk map fst snd]. unfold bmap at 1 2 3 4. cbn [bpar bloop bs be]. reflexivity.
    - intros j Hj. unfold has. cbn [close_blk fblk]. rewrite alook_cons. destruct (Nat.eqb i j) eqn:E; [discriminate|]. apply b_has0. exact Hj.
    - intros j bl [E|I].
      + injection E as <- <-. split; [exact Hi|]. split; [exact Bp|]. cbn [bs be bpar bloop fpos close_blk]. repeat split; try assumption; lia.
      + destruct (b_blk0 _ _ I) as (A & B & C & D & E & F). split; [exact A|]. split; [exact B|]. cbn [fpos close_blk]. repeat split; try assumption; lia.
    - intros c I. destruct (b_cov0 _ I) as (A & B & C). split; [cbn [fpos close_blk]; lia|split].
      + destruct (chi_blk c); [exact B|]. intros a Ha. specialize (B a Ha). cbn [fpos close_blk]. lia.
      + intros q Q. specialize (C q Q). cbn [fpos close_blk]. lia.
    - intros h I. destruct (b_hold0 _ I) as (A & B & C & D & E). split; [cbn [fpos close_blk]; lia|]. split; [exact B|]. split; [|split; assumption].
      intros o Ho. destruct (C o Ho) as [X Y]. split; [exact X|cbn [fpos close_blk]; lia].
    - intros a I. specialize (b_acc0 _ I). cbn [fpos close_blk]. lia.
    - intros j o I. destruct (b_end0 _ _ I) as [A [B C]]. repeat split; [exact A|exact B|cbn [fpos close_blk]; lia].
    - intros z Iz. eapply wbnd_le; [| |exact (b_way0 z Iz)]; cbn; lia. Qed.
  Lemma close_mono : forall i x, mono x (close_blk i x).
  Proof. intros. repeat split; cbn; try lia. apply incl_refl. Qed.

  (* ----- the expressions ----- *)
  Ltac mon := repeat split; cbn; try rewrite ?length_app; cbn; try lia; try apply incl_refl; try (apply incl_appl, incl_refl).
  Lemma mono_E : forall e x, mono x (with_E e x). Proof. intros. mon. Qed.
  Lemma mono_C : forall c x, mono x (with_C c x). Proof. intros. mon. Qed.
  Lemma mono_A : forall a x, mono x (with_A a x). Proof. intros. mon. Qed.
  Lemma mono_H : forall h x, mono x (with_H h x). Proof. intros. mon. Qed.
  Lemma mono_bad : forall x, mono x (with_bad x). Proof. intros. mon. Qed.
  Lemma mono_tick : forall x, mono x (tickw x). Proof. intros. mon. Qed.

  (** the result of an action that only appends: related, and nothing went back *)
  Definition stp (k:nat) (m:maps) (x:facts) (x' y':facts) : Prop := sim k m x' y' /\ mono x x'.

  Lemma sim_acc : forall k m x y b p md, sim k m x y -> stp k m x (acc x b p md) (acc y (rb b) p md).
  Proof. intros k m x y b p md S. split; [|apply mono_A]. unfold acc. rewrite (s_pos S).
    change (mkA (phi m (fpos x)) (rb b) p md) with (rac m (mkA (fpos x) b p md)). apply sim_A; [exact S|cbn; lia]. Qed.
  Lemma isx_rF : forall m F v, isx (rF m F) v = isx F v. Proof. reflexivity. Qed.
  Lemma rbase_var : forall m F v, BVar (ffid (rF m F)) v = rb (BVar (ffid F) v). Proof. intros. symmetry. apply rb_var. Qed.
  Lemma sim_moveread : forall k m x y F v d, sim k m x y -> stp k m x (s9_moveread F x v d) (s9_moveread (rF m F) y v d).
  Proof. intros k m x y F v d S. unfold s9_moveread. rewrite rbase_var. apply sim_acc. exact S. Qed.
  Lemma born_rF : forall m F x y v, born_var (rF m F) y v = rbv m (born_var F x v).
  Proof. intros. unfold born_var. cbn [rF fvar fdflt]. rewrite alook_val. destruct (alook_ (fvar F) v); reflexivity. Qed.
  Lemma born_bnd : forall k x F v, fbnd k x F -> bbnd k x (born_var F x v).
  Proof. intros k x F v (A & _ & D & _). unfold born_var. destruct (alook_ (fvar F) v) eqn:E; [apply alook_In in E; eauto|exact D]. Qed.
  (** a resolved place *)
  Definition rpl m (r:rplace) : rplace := mkR (rb (rbase r)) (rpath r) (rn (rcont r)) (map rn (rthru r)) (option_map (rbv m) (rborn r)).
  Lemma rn_V : forall h d, rn (V h d) = V (rh h) d. Proof. reflexivity. Qed.
  Lemma rh_vhid : forall m F v, rh (vhid F v) = vhid (rF m F) v. Proof. intros. apply rh_var. Qed.
  Lemma vnodes_rF : forall m F v, vnodes (rF m F) v = map rn (vnodes F v).
  Proof. intros. unfold vnodes. rewrite <- (rh_vhid m F v). reflexivity. Qed.
  Lemma resolve_rF : forall m F x y pl, s4_resolve (rF m F) y pl = rpl m (s4_resolve F x pl).
  Proof. intros m F x y. induction pl as [o p|v p|c IH p]; cbn [s4_resolve].
    - destruct (isstatn o); unfold rpl; cbn [rbase rpath rcont rthru rborn map option_map].
      + rewrite rn_V, rh_stat, rb_stat. reflexivity.
      + rewrite rn_V, rh_obj, rb_obj. cbn [rF fobj ffid]. rewrite (alook_val (robj m)). destruct (alook_ (fobj F) o) as [[b s]|]; reflexivity.
    - unfold rpl. cbn [rbase rpath rcont rthru rborn map option_map]. rewrite rb_var, !rn_V, <- !(rh_vhid m F), (born_rF m F x y). reflexivity.
    - rewrite IH. unfold rpl. cbn [rbase rpath rcont rthru rborn]. rewrite map_app. reflexivity. Qed.
  Lemma resolve_bnd : forall k x F pl o, fbnd k x F -> rborn (s4_resolve F x pl) = Some o -> bbnd k x o.
  Proof. intros k x F pl o B. induction pl as [q p|v p|c IH p]; cbn [s4_resolve].
    - destruct (isstatn q); cbn [rborn]; [discriminate|]. destruct (alook_ (fobj F) q) as [[b s]|] eqn:E; [|discriminate].
      intro H. injection H as <-. apply alook_In in E. destruct B as (_ & B & _). eapply B. exact E.
    - cbn [rborn]. intro H. injection H as <-. apply born_bnd. exact B.
    - cbn [rborn]. exact IH. Qed.

  Lemma sim_hold : forall k m x y r p tr n b born own, sim k m x y -> goodbase r -> b < fnblk x -> (forall o, born = Some o -> bbnd k x o) ->
    own < length (fA x) ->
    stp k m x (s4_hold x r p tr n b born own) (s4_hold y (rb r) p tr (rn n) (beta m b) (option_map (rbv m) born) (iota m own)).
  Proof. intros k m x y r p tr n b born own S G Hb Ho Hw. split; [|apply mono_H]. unfold s4_hold. rewrite (s_pos S).
    change (mkH (phi m (fpos x)) (rb r) p tr (rn n) (beta m b) (option_map (rbv m) born) (iota m own))
      with (rhd m (mkH (fpos x) r p tr n b born own)).
    apply sim_H; [exact S|]. unfold hbnd. cbn [hpos hblk hborn hown hbase]. repeat split; try assumption; try lia; apply Ho; assumption. Qed.
  Lemma sim_nacc : forall k m x y, sim k m x y -> nacc y = iota m (nacc x). Proof. intros. exact (s_len H). Qed.
  Lemma sim_decay : forall k m x y F v dest n b, sim k m x y -> fbnd k x F -> b < fnblk x ->
    stp k m x (s1_decay F x v dest n b) (s1_decay (rF m F) y v dest (rn n) (beta m b)).
  Proof. intros k m x y F v dest n b S B Hb. unfold s1_decay. change (vtype (rF m F) v) with (vtype F v).
    assert (Id : stp k m x x y) by (split; [exact S|apply mono_refl]).
    assert (Main : forall dk, stp k m x
      (let own := nacc x in s4_hold (acc x (BVar (ffid F) v) [star] (md_of dk)) (BVar (ffid F) v) [star] dk n b (Some (born_var F x v)) own)
      (let own := nacc y in s4_hold (acc y (BVar (ffid (rF m F)) v) [star] (md_of dk)) (BVar (ffid (rF m F)) v) [star] dk (rn n) (beta m b) (Some (born_var (rF m F) y v)) own)).
    { intro dk. cbv zeta. rewrite (sim_nacc S), !rbase_var, (born_rF m F x y).
      destruct (sim_acc (BVar (ffid F) v) [star] (md_of dk) S) as [S1 M1].
      change (Some (rbv m (born_var F x v))) with (option_map (rbv m) (Some (born_var F x v))).
      set (x1 := acc x (BVar (ffid F) v) [star] (md_of dk)) in *.
      assert (H : stp k m x1 (s4_hold x1 (BVar (ffid F) v) [star] dk n b (Some (born_var F x v)) (nacc x))
                 (s4_hold (acc y (rb (BVar (ffid F) v)) [star] (md_of dk)) (rb (BVar (ffid F) v)) [star] dk (rn n) (beta m b)
                          (option_map (rbv m) (Some (born_var F x v))) (iota m (nacc x)))).
      { apply sim_hold; [exact S1|apply goodbase_var|unfold x1; cbn; exact Hb| |unfold x1, nacc, acc; cbn; rewrite length_app; cbn; lia].
        intros o Q. injection Q as <-. eapply bbnd_mono; [exact M1|apply born_bnd; exact B]. }
      destruct H as [H1 H2]. split; [exact H1|eapply mono_trans; eassumption]. }
    destruct (vtype F v) as [[| |[] ?]|]; try exact Id; destruct dest as [[| |dk ?]|]; try exact Id; destruct dk; try exact Id; apply Main. Qed.
  Lemma put_node_nat : forall c, put_node (rn c) = rn (put_node c).
  Proof. intro c. unfold put_node. change (nd (rn c)) with (nd c). destruct (Nat.eqb (nd c) 0); [reflexivity|apply ins_node_nat]. Qed.
  Lemma sim_put : forall k m x y F u dest c b, sim k m x y -> fbnd k x F -> b < fnblk x ->
    stp k m x (s3_put F x u dest c b) (s3_put (rF m F) y u dest (rn c) (beta m b)).
  Proof. intros k m x y F u dest c b S B Hb. unfold s3_put.
    rewrite vnodes_rF, (@put_edges_nat rh rh_inj), (@of_value_nat _ rh), put_node_nat.
    set (e := of_value dest (put_edges (vnodes F u) c)).
    destruct (@sim_decay k m (with_E e x) (with_E (map re e) y) F u dest (put_node c) b (sim_E e S)
                (fbnd_mono (mono_E e x) B) Hb) as [H1 H2].
    split; [exact H1|eapply mono_trans; [apply mono_E|exact H2]]. Qed.
  Lemma sim_define : forall k m x y F v, sim k m x y ->
    let '(G,x') := s1_define F x v in let '(G',y') := s1_define (rF m F) y v in
    G' = rF m G /\ stp k m x x' y' /\ (forall j z, fbnd j z F -> fbnd j z G).
  Proof. intros k m x y F v S. unfold s1_define. change (fdefd (rF m F)) with (fdefd F). destruct (smem_ v (fdefd F)).
    - split; [reflexivity|]. split; [|auto]. rewrite rbase_var. apply sim_acc. exact S.
    - split; [reflexivity|]. split; [split; [exact S|apply mono_refl]|]. intros j z H. exact H. Qed.
  Lemma reads_stp : forall k m b l x y, sim k m x y ->
    stp k m x (fold_left (fun w q => acc w b q MR) l x) (fold_left (fun w q => acc w (rb b) q MR) l y).
  Proof. intros k m b l. induction l as [|q r IH]; intros x y S; [split; [exact S|apply mono_refl]|]. cbn [fold_left].
    destruct (sim_acc b q MR S) as [S1 M1]. destruct (IH _ _ S1) as [S2 M2]. split; [exact S2|eapply mono_trans; eassumption]. Qed.
  Lemma sim_reads : forall k m x y F pl, sim k m x y -> stp k m x (s7_read_through F x pl) (s7_read_through (rF m F) y pl).
  Proof. intros k m x y F pl S. unfold s7_read_through. cbv zeta. rewrite (resolve_rF m F x y). cbn [rpl rbase rpath]. apply reads_stp. exact S. Qed.

  (* ----- declarations and ends ----- *)
  Lemma sim_declare : forall m x y F b seqn v early, sim 1 m x y -> fbnd 1 x F -> b < fnblk x -> seqn <= fpos x + 1 ->
    let '(G,x') := s5_declare F x b seqn v early in let '(G',y') := s5_declare (rF m F) y (beta m b) (phi m seqn) v early in
    G' = rF m G /\ stp 1 m x x' y' /\ fbnd 1 x' G.
  Proof. intros m x y F b seqn v early S B Hb Hs. unfold s5_declare.
    split; [reflexivity|].
    assert (H : stp 1 m x (if early then x else with_C (mkC (vhid F v) (bs (blook x b)) (inl b) (Some seqn)) x)
                (if early then y else with_C (mkC (vhid (rF m F) v) (bs (blook y (beta m b))) (inl (beta m b)) (Some (phi m seqn))) y)).
    { destruct early; [split; [exact S|apply mono_refl]|]. destruct (sim_bs S Hb) as (E & L & _). rewrite E, <- (rh_vhid m F).
      change (mkC (rh (vhid F v)) (phi m (bs (blook x b))) (inl (beta m b)) (Some (phi m seqn)))
        with (rcv m (mkC (vhid F v) (bs (blook x b)) (inl b) (Some seqn))).
      split; [apply sim_C; [exact S|]|apply mono_C]. unfold cbnd. cbn. repeat split; try assumption. intros q Q. injection Q as <-. exact Hs. }
    split; [exact H|]. destruct H as [_ M]. apply (fbnd_mono M) in B. destruct B as (A1 & A2 & A3 & A4).
    split; [|split; [exact A2|split; [exact A3|exact A4]]]. cbn [fr_var fvar]. intros u o [E|I]; [|eauto]. injection E as <- <-.
    destruct M as (M1 & M2 & _). split; cbn [fst snd]; lia. Qed.
  Lemma sim_decl_seq : forall m x y b r v, sim 1 m x y -> b < fnblk x ->
    decl_seq y (beta m b) r v = phi m (decl_seq x b r v) /\ decl_seq x b r v <= fpos x + 1.
  Proof. intros m x y b r v S Hb. unfold decl_seq. destruct (sim_bs S Hb) as (E & L & L1 & E1).
    assert (N : phi m (Datatypes.S (fpos x)) = Datatypes.S (phi m (fpos x))) by (apply jmp_S; apply (s_jp S)).
    split; [exact (s_pos S)|lia]. Qed.
  Lemma empties_rF : forall m F P0 y v, s5_empties P0 (rF m F) y v = s5_empties P0 F y v.
  Proof. intros m F P0 y v. apply empties_ext. intros z _ _. destruct z; reflexivity. Qed.
  Lemma early_rF : forall m F l v, s5_early P (rF m F) l v = s5_early P F l v.
  Proof. intros. unfold s5_early. destruct (last_mention l v); [|reflexivity]. rewrite empties_rF. reflexivity. Qed.
  Lemma ends_rF : forall m F st r v, ends_here P (rF m F) st r v = ends_here P F st r v.
  Proof. intros. unfold ends_here. rewrite empties_rF. reflexivity. Qed.
  Lemma sim_ended : forall k m F b st r decls x y, sim k m x y -> fbnd k x F -> b < fnblk x ->
    stp k m x (s5_ended P F x b st r decls) (s5_ended P (rF m F) y (beta m b) st r decls).
  Proof. intros k m F b st r decls. unfold s5_ended. induction decls as [|v d IH]; intros x y S B Hb; [split; [exact S|apply mono_refl]|].
    cbn [fold_left]. rewrite ends_rF. destruct (ends_here P F st r v); [|apply IH; assumption].
    destruct (sim_bs S Hb) as (E & L & _). rewrite E, (s_pos S), (born_rF m F x y v), <- (rh_vhid m F).
    change (mkC (rh (vhid F v)) (phi m (bs (blook x b))) (inr (Some (phi m (fpos x)))) (Some (snd (rbv m (born_var F x v)))))
      with (rcv m (mkC (vhid F v) (bs (blook x b)) (inr (Some (fpos x))) (Some (snd (born_var F x v))))).
    set (c := mkC (vhid F v) (bs (blook x b)) (inr (Some (fpos x))) (Some (snd (born_var F x v)))).
    assert (C : cbnd k x c).
    { unfold cbnd, c. cbn [clo chi_blk cseq]. split; [exact L|]. split; [intros a Q; injection Q as <-; lia|].
      intros q Q. injection Q as <-. apply (born_bnd v B). }
    destruct (IH (with_C c x) (with_C (rcv m c) y) (sim_C S C) (fbnd_mono (mono_C c x) B) Hb) as [H1 H2].
    split; [exact H1|eapply mono_trans; [apply mono_C|exact H2]]. Qed.
  (* ----- the statements ----- *)
  Lemma stp_trans : forall k m x x1 y1 x2 y2, stp k m x x1 y1 -> stp k m x1 x2 y2 -> stp k m x x2 y2.
  Proof. intros k m x x1 y1 x2 y2 [_ A] [B C]. split; [exact B|eapply mono_trans; eassumption]. Qed.
  Definition done (m:maps) (x:facts) (p q:frame * facts) : Prop :=
    fst q = rF m (fst p) /\ stp 1 m x (snd p) (snd q) /\ fbnd 1 (snd p) (fst p).
  Lemma done_here : forall m x x1 y1 F, stp 1 m x x1 y1 -> fbnd 1 x F -> done m x (F, x1) (rF m F, y1).
  Proof. intros m x x1 y1 F S B. split; [reflexivity|]. split; [exact S|]. eapply fbnd_mono; [exact (proj2 S)|exact B]. Qed.
  Lemma done_define : forall m x x1 y1 F v, stp 1 m x x1 y1 -> fbnd 1 x F -> done m x (s1_define F x1 v) (s1_define (rF m F) y1 v).
  Proof. intros m x x1 y1 F v S B. pose proof (@sim_define 1 m x1 y1 F v (proj1 S)) as D. unfold done.
    destruct (s1_define F x1 v) as [G x2], (s1_define (rF m F) y1 v) as [G' y2]. destruct D as (E & S2 & K). cbn [fst snd].
    pose proof (stp_trans S S2) as S3. split; [exact E|]. split; [exact S3|]. apply K. eapply fbnd_mono; [exact (proj2 S3)|exact B]. Qed.
  Lemma stat_b : forall b, base_eqb (rb b) BStat = base_eqb b BStat.
  Proof. intros [|f v|f v]; rewrite ?rb_stat, ?rb_var, ?rb_obj; reflexivity. Qed.
  Lemma nodes_rn : forall F m v, [V (vhid (rF m F) v) 1; V (vhid (rF m F) v) 2; V (vhid (rF m F) v) 2] = map rn [V (vhid F v) 1; V (vhid F v) 2; V (vhid F v) 2].
  Proof. intros. cbn [map]. rewrite !rn_V, <- (rh_vhid m F). reflexivity. Qed.
  Lemma V_rF : forall F m v d, V (vhid (rF m F) v) d = rn (V (vhid F v) d).
  Proof. intros. rewrite rn_V, <- (rh_vhid m F). reflexivity. Qed.
  Lemma done_ref : forall m x y F v b pl r kk, sim 1 m x y -> fbnd 1 x F -> b < fnblk x ->
    goodbase (rbase r) -> (forall o, rborn r = Some o -> bbnd 1 x o) ->
    forall tb,
    done m x (refbody tb kk F v b pl r x) (refbody tb kk (rF m F) v (beta m b) pl (rpl m r) y).
  Proof. intros m x y F v b pl r kk S B Hb Gb Br tb. unfold refbody. cbv zeta. cbn [rpl rbase rpath rcont rthru rborn].
    assert (H1 : stp 1 m x (if tb then with_bad x else x) (if tb then with_bad y else y)).
    { destruct tb; [split; [apply sim_bad; exact S|apply mono_bad]|split; [exact S|apply mono_refl]]. }
    set (x1 := if tb then with_bad x else x) in *. set (y1 := if tb then with_bad y else y) in *. clearbody x1 y1.
    rewrite (sim_nacc (proj1 H1)).
    pose proof (stp_trans H1 (sim_acc (rbase r) (rpath r) (md_of kk) (proj1 H1))) as H2.
    assert (Lw : nacc x1 < length (fA (acc x1 (rbase r) (rpath r) (md_of kk)))) by (unfold nacc, acc; cbn; rewrite length_app; cbn; lia).
    set (xa := acc x1 (rbase r) (rpath r) (md_of kk)) in *. set (ya := acc y1 (rb (rbase r)) (rpath r) (md_of kk)) in *.
    assert (U : stp 1 m x xa ya) by exact H2.
    assert (UL : length (fA xa) <= length (fA xa)) by lia.
    pose proof (@sim_define 1 m xa ya F v (proj1 U)) as D.
    destruct (s1_define F xa v) as [G x3] eqn:E3, (s1_define (rF m F) ya v) as [G' y3]. destruct D as (-> & S3 & K).
    pose proof (stp_trans U S3) as S4.
    assert (B3 : fbnd 1 x3 G) by (apply K; eapply fbnd_mono; [exact (proj2 S4)|exact B]).
    rewrite (V_rF G m v 0), (nodes_rn G m v), (@through_nat rh rh_inj).
    replace (behind pl (rn (rcont r))) with (map rn (behind pl (rcont r)))
      by (unfold behind; destruct (plain_op pl); [reflexivity|symmetry; apply (@view_nat rh)]).
    rewrite (@copy_nat rh rh_inj).
    set (e1 := s3_through (rthru r) (V (vhid G v) 0)). set (e2 := s3_copy (behind pl (rcont r)) [V (vhid G v) 1; V (vhid G v) 2; V (vhid G v) 2]).
    replace (at_static pl (vnodes (rF m G) v)) with (map re (at_static pl (vnodes G v)))
      by (unfold at_static; destruct (static_op pl); [rewrite (vnodes_rF m G v), <- (@copy_nat rh rh_inj), (@stat_nat rh rh_stat); reflexivity|reflexivity]).
    set (e3 := at_static pl (vnodes G v)).
    pose proof (stp_trans S4 (conj (sim_E e1 (proj1 S3)) (mono_E e1 x3))) as S5.
    pose proof (stp_trans S5 (conj (sim_E e2 (proj1 S5)) (mono_E e2 (with_E e1 x3)))) as S6.
    pose proof (stp_trans S6 (conj (sim_E e3 (proj1 S6)) (mono_E e3 (with_E e2 (with_E e1 x3))))) as S7.
    assert (L3 : nacc x1 < length (fA (with_E e3 (with_E e2 (with_E e1 x3))))).
    { cbn [with_E fA]. destruct S3 as [_ (_ & _ & Q & _)]. lia. }
    unfold done. cbn [fst snd]. split; [reflexivity|].
    assert (M6 : mono x1 (with_E e3 (with_E e2 (with_E e1 x3)))).
    { eapply mono_trans; [apply (mono_A (mkA (fpos x1) (rbase r) (rpath r) (md_of kk)))|]. eapply mono_trans; [|apply (mono_trans (mono_E e1 x3) (mono_trans (mono_E e2 (with_E e1 x3)) (mono_E e3 (with_E e2 (with_E e1 x3)))))].
      destruct S3 as [_ S3]. eapply mono_trans; [|exact S3]. apply mono_refl. }
    assert (BR : forall o, rborn r = Some o -> bbnd 1 (with_E e3 (with_E e2 (with_E e1 x3))) o).
    { intros o Q. eapply bbnd_mono; [|apply Br; exact Q]. exact (proj2 S7). }
    assert (BL : b < fnblk (with_E e3 (with_E e2 (with_E e1 x3)))) by (destruct (proj2 S7) as (_ & Q & _); lia).
    destruct (@sim_hold 1 m _ _ (rbase r) (rpath r) kk (V (vhid G v) 0) b (rborn r) (nacc x1) (proj1 S7) Gb BL BR L3) as [H7 M7].
    split; [split; [exact H7|eapply mono_trans; [exact (proj2 S7)|exact M7]]|].
    eapply fbnd_mono; [|exact B3]. eapply mono_trans; [apply (mono_trans (mono_E e1 x3) (mono_trans (mono_E e2 (with_E e1 x3)) (mono_E e3 (with_E e2 (with_E e1 x3)))))|exact M7]. Qed.

  Lemma sim_leaf : forall m c c' st rest b F x y, (forall v g a, st <> SCall v g a) -> sim 1 m x y -> fbnd 1 x F -> b < fnblk x ->
    done m x (s_leaf dt c st rest b F x) (s_leaf dt c' st rest (beta m b) (rF m F) y).
  Proof. intros m c c' st rest b F x y NC S B Hb.
    assert (I : stp 1 m x x y) by (split; [exact S|apply mono_refl]).
    assert (Bad : done m x (F, with_bad x) (rF m F, with_bad y)).
    { apply done_here; [split; [apply sim_bad; exact S|apply mono_bad]|exact B]. }
    destruct st as [v t|p|p|v k p|v u|v p|p u|u|v|v|v u|v s|v k r|md p|xa ya|la|lb|vs|ds g args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe]; cbn [s_leaf];
      try exact Bad; try (apply done_define; assumption).
    - (* SObj *)
      destruct (sim_bs S Hb) as (E & L & _). unfold done. cbn [fst snd].
      set (cv := mkC (HObj (ffid F) v) (bs (blook x b)) (inl b) (Some (fpos x))).
      assert (C : cbnd 1 x cv). { unfold cbnd, cv. cbn. repeat split; try assumption. intros q Q. injection Q as <-. lia. }
      assert (EC : mkC (HObj (ffid (rF m F)) v) (bs (blook y (beta m b))) (inl (beta m b)) (Some (fpos y)) = rcv m cv).
      { unfold rcv, Renaming.rcov, cv. cbn [chid clo chi_blk cseq option_map]. rewrite rh_obj, E, (s_pos S). reflexivity. }
      assert (Nt : stp 1 m x (note_obj F x v b rest) (note_obj (rF m F) y v (beta m b) rest)).
      { unfold note_obj. cbv zeta. rewrite EC. fold cv. rewrite (s_pos S).
        set (x1 := with_alt (Born (ffid F) v b (fpos x)) (if gets_out rest then x else with_alt (stay_mark (b, fpos x)) x)).
        set (y1 := with_alt (Born (ffid (rF m F)) v (beta m b) (phi m (fpos x))) (if gets_out rest then y else with_alt (stay_mark (beta m b, phi m (fpos x))) y)).
        assert (S1 : sim 1 m x1 y1).
        { unfold x1, y1. apply (sim_alt (Born (ffid F) v b (fpos x))).
          - destruct (gets_out rest); [exact S|exact (sim_note S Hb)].
          - destruct (gets_out rest); (split; [exact Hb|cbn; lia]). }
        assert (Mx : mono x x1) by (unfold x1; destruct (gets_out rest); exact (mono_refl x)).
        destruct (existsb (kills_o v) rest); [split; [exact S1|exact Mx]|].
        split; [apply sim_C; [exact S1|unfold x1; destruct (gets_out rest); exact C]|exact (mono_trans Mx (mono_C cv x1))]. }
      split; [|split; [exact Nt|]].
      + rewrite (s_pos S). unfold fr_obj, rF. cbn [ffid fty fret fvar fdefd fobj fR fstack fcall fdflt map fst snd robj]. reflexivity.
      + apply (fbnd_mono (proj2 Nt)) in B. destruct B as (B1 & B2 & B3 & B4). split; [exact B1|]. split; [|split; [exact B3|exact B4]].
        intros o b0 s0 I0. cbn [fr_obj fobj] in I0. destruct I0 as [Q|I0]; [|exact (B2 _ _ _ I0)].
        injection Q as <- <- <-. apply (bbnd_mono (proj2 Nt)). split; cbn; [exact Hb|lia].
    - (* SSetk *) cbv zeta. rewrite (resolve_rF m F x y). cbn [rpl rbase rpath]. apply done_here; [apply sim_acc; exact S|exact B].
    - (* SRead *) cbv zeta. rewrite (resolve_rF m F x y). cbn [rpl rbase rpath]. apply done_here; [apply sim_acc; exact S|exact B].
    - (* SRef *)
      assert (KRr : done m x (s1_define F (s7_read_through F x p) v) (s1_define (rF m F) (s7_read_through (rF m F) y p) v)).
      { apply done_define; [apply sim_reads; exact S|exact B]. }
      assert (Ref : forall kk, done m x (refbody (kx kk && base_eqb (rbase (s4_resolve F x p)) BStat) kk F v b p (s4_resolve F x p) x)
                (refbody (kx kk && base_eqb (rbase (s4_resolve (rF m F) y p)) BStat) kk (rF m F) v (beta m b) p (s4_resolve (rF m F) y p) y)).
      { intros kk. rewrite (resolve_rF m F x y). cbn [rpl rbase]. rewrite stat_b. apply done_ref; try assumption; [apply resolve_base|].
        intros o Q. eapply resolve_bnd; eassumption. }
      destruct k; try exact KRr; cbv zeta; [apply (Ref KX)|apply (Ref KM)|apply (Ref KS)|apply (Ref KN)].
    - (* SCopy *)
      cbv zeta. change (vtype (rF m F) v) with (vtype F v).
      pose proof (sim_moveread F u (vtype F v) S) as H1.
      pose proof (@sim_define 1 m _ _ F v (proj1 H1)) as D.
      destruct (s1_define F (s9_moveread F x u _) v) as [G x2], (s1_define (rF m F) (s9_moveread (rF m F) y u _) v) as [G' y2].
      destruct D as (-> & S2 & K). pose proof (stp_trans H1 S2) as H2.
      assert (B2 : fbnd 1 x2 G) by (apply K; eapply fbnd_mono; [exact (proj2 H2)|exact B]).
      assert (BL : b < fnblk x2) by (destruct (proj2 H2) as (_ & Q & _); lia).
      rewrite (V_rF G m v 0). destruct (@sim_put 1 m x2 y2 G u (vtype G v) (V (vhid G v) 0) b (proj1 H2) B2 BL) as [H3 M3].
      change (vtype (rF m G) v) with (vtype G v).
      unfold done. cbn [fst snd]. split; [reflexivity|]. split; [split; [exact H3|eapply mono_trans; [exact (proj2 H2)|exact M3]]|].
      eapply fbnd_mono; [exact M3|exact B2].
    - (* SLoad *)
      cbv zeta. rewrite (resolve_rF m F x y). cbn [rpl rbase rpath rcont rthru rborn]. change (fty (rF m F)) with (fty F). change (vtype (rF m F) v) with (vtype F v).
      set (r := s4_resolve F x p). rewrite !stat_b.
      match goal with |- context [if ?c then with_bad x else x] =>
        assert (H0 : stp 1 m x (if c then with_bad x else x) (if c then with_bad y else y))
          by (destruct c; [split; [apply sim_bad; exact S|apply mono_bad]|split; [exact S|apply mono_refl]]);
        set (xx := if c then with_bad x else x) in *; set (yy := if c then with_bad y else y) in *; clearbody xx yy end.
      set (md := if moves_ty _ _ then MV else MR).
      pose proof (stp_trans H0 (sim_acc (rbase r) (rpath r) md (proj1 H0))) as H1.
      pose proof (@sim_define 1 m _ _ F v (proj1 H1)) as D.
      destruct (s1_define F (acc xx (rbase r) (rpath r) md) v) as [G x2], (s1_define (rF m F) (acc yy (rb (rbase r)) (rpath r) md) v) as [G' y2].
      destruct D as (-> & S2 & K). pose proof (stp_trans H1 S2) as H2.
      assert (B2 : fbnd 1 x2 G) by (apply K; eapply fbnd_mono; [exact (proj2 H2)|exact B]).
      rewrite (vnodes_rF m G v), (@view_nat rh), (@copy_nat rh rh_inj), (@of_value_nat _ rh).
      set (e := of_value (vtype F v) (s3_copy (view (rcont r)) (vnodes G v))).
      pose proof (stp_trans H2 (conj (sim_E e (proj1 H2)) (mono_E e x2))) as H3.
      match goal with |- context [if ?t then _ else _] => destruct t end.
      2:{ unfold done. cbn [fst snd]. split; [reflexivity|]. split; [exact H3|]. eapply fbnd_mono; [apply (mono_E e x2)|exact B2]. }
      set (dk := match vtype F v with Some (TRef k _) => k | _ => KS end).
      rewrite (V_rF G m v 0), (@through_nat rh rh_inj). set (e1 := s3_through (rthru r) (V (vhid G v) 0)).
      pose proof (stp_trans H3 (conj (sim_E e1 (proj1 H3)) (mono_E e1 (with_E e x2)))) as H4.
      set (x4 := with_E e1 (with_E e x2)) in *. set (y4 := with_E (map re e1) (with_E (map re e) y2)) in *.
      rewrite (sim_nacc (proj1 H4)).
      pose proof (stp_trans H4 (sim_acc (rbase r) (rpath r ++ [star]) (md_of dk) (proj1 H4))) as H5.
      set (x5 := acc x4 (rbase r) (rpath r ++ [star]) (md_of dk)) in *.
      assert (BL : b < fnblk x5) by (destruct (proj2 H5) as (_ & Q & _); lia).
      assert (BR : forall o, rborn r = Some o -> bbnd 1 x5 o).
      { intros o Q. eapply bbnd_mono; [exact (proj2 H5)|]. eapply resolve_bnd; [exact B|exact Q]. }
      assert (Lw : nacc x4 < length (fA x5)) by (unfold x5, nacc, acc; cbn; rewrite length_app; cbn; lia).
      destruct (@sim_hold 1 m _ _ (rbase r) (rpath r ++ [star]) dk (V (vhid G v) 0) b (rborn r) (nacc x4) (proj1 H5) (resolve_base F x p) BL BR Lw) as [H6 M6].
      unfold done. cbn [fst snd]. split; [reflexivity|]. split; [split; [exact H6|eapply mono_trans; [exact (proj2 H5)|exact M6]]|].
      eapply fbnd_mono; [|exact B2]. eapply mono_trans; [apply (mono_trans (mono_E e x2) (mono_E e1 (with_E e x2)))|].
      eapply mono_trans; [apply (mono_A (mkA (fpos x4) (rbase r) (rpath r ++ [star]) (md_of dk)) x4)|exact M6].
    - (* SStore *)
      cbv zeta. change (fty (rF m F)) with (fty F). set (t := place_ty (fty F) p).
      pose proof (sim_moveread F u t S) as H1. set (x1 := s9_moveread F x u t) in *. set (y1 := s9_moveread (rF m F) y u t) in *.
      rewrite (resolve_rF m F x1 y1). cbn [rpl rbase rpath rcont].
      pose proof (stp_trans H1 (sim_acc (rbase (s4_resolve F x1 p)) (rpath (s4_resolve F x1 p)) MW (proj1 H1))) as H2.
      set (r := s4_resolve F x1 p) in *. set (x2 := acc x1 (rbase r) (rpath r) MW) in *.
      assert (B2 : fbnd 1 x2 F) by (eapply fbnd_mono; [exact (proj2 H2)|exact B]).
      assert (BL : b < fnblk x2) by (destruct (proj2 H2) as (_ & Q & _); lia).
      apply done_here; [|exact B]. eapply stp_trans; [exact H2|]. apply sim_put; [exact (proj1 H2)|exact B2|exact BL].
    - (* SGst *)
      cbv zeta. pose proof (sim_moveread F u (Some global_ty) S) as H1.
      pose proof (stp_trans H1 (sim_acc BStat [] MW (proj1 H1))) as H2. rewrite rb_stat in H2.
      set (x2 := acc (s9_moveread F x u (Some global_ty)) BStat [] MW) in *.
      assert (B2 : fbnd 1 x2 F) by (eapply fbnd_mono; [exact (proj2 H2)|exact B]).
      assert (BL : b < fnblk x2) by (destruct (proj2 H2) as (_ & Q & _); lia).
      assert (EV : V HStat 0 = rn (V HStat 0)) by (rewrite rn_V, rh_stat; reflexivity).
      apply done_here; [|exact B]. eapply stp_trans; [exact H2|]. rewrite EV at 2. apply sim_put; [exact (proj1 H2)|exact B2|exact BL].
    - (* SGld *)
      cbv zeta. pose proof (sim_acc BStat [] MR S) as H1. rewrite rb_stat in H1.
      pose proof (@sim_define 1 m _ _ F v (proj1 H1)) as D.
      destruct (s1_define F (acc x BStat [] MR) v) as [G x2], (s1_define (rF m F) (acc y BStat [] MR) v) as [G' y2].
      destruct D as (-> & S2 & K). pose proof (stp_trans H1 S2) as H2.
      assert (B2 : fbnd 1 x2 G) by (apply K; eapply fbnd_mono; [exact (proj2 H2)|exact B]).
      rewrite (vnodes_rF m G v). assert (ES : s3_copy STAT (map rn (vnodes G v)) = map re (s3_copy STAT (vnodes G v))) by (rewrite <- (@copy_nat rh rh_inj), (@stat_nat rh rh_stat); reflexivity). rewrite ES.
      set (e := s3_copy STAT (vnodes G v)). unfold done. cbn [fst snd]. split; [reflexivity|].
      split; [exact (stp_trans H2 (conj (sim_E e (proj1 H2)) (mono_E e x2)))|]. eapply fbnd_mono; [apply (mono_E e x2)|exact B2].
    - (* SUnm *) cbv zeta. apply done_define; [rewrite rbase_var; apply sim_acc; exact S|exact B].
    - (* SAcc *) cbv zeta. rewrite (resolve_rF m F x y). cbn [rpl rbase rpath]. set (r := s4_resolve F x p). rewrite !stat_b.
      match goal with |- context [acc ?xa (rbase r) (rpath r) ?mm] => idtac end.
      assert (H0 : stp 1 m x (match md with AV => if base_eqb (rbase r) BStat then with_bad x else x | _ => x end)
                             (match md with AV => if base_eqb (rbase r) BStat then with_bad y else y | _ => y end)).
      { destruct md; [split; [exact S|apply mono_refl]|split; [exact S|apply mono_refl]|].
        destruct (base_eqb (rbase r) BStat); [split; [apply sim_bad; exact S|apply mono_bad]|split; [exact S|apply mono_refl]]. }
      apply done_here; [|exact B]. eapply stp_trans; [exact H0|apply sim_acc; exact (proj1 H0)].
    - (* SRet *)
      cbn [snd]. apply done_here; [|exact B].
      assert (G : forall l x0 y0, sim 1 m x0 y0 -> fbnd 1 x0 F -> b < fnblk x0 ->
                  stp 1 m x0 (fold_left (ret_one F b) l x0) (fold_left (ret_one (rF m F) (beta m b)) l y0)).
      { induction l as [|iv l IH]; intros x0 y0 S0 B0 BL0; [split; [exact S0|apply mono_refl]|]. cbn [fold_left].
        assert (One : stp 1 m x0 (ret_one F b x0 iv) (ret_one (rF m F) (beta m b) y0 iv)).
        { unfold ret_one. cbv zeta. change (fret (rF m F)) with (fret F). change (fR (rF m F)) with (option_map rh (fR F)).
          pose proof (sim_moveread F (snd iv) ((ret_ty (fret F) (fst iv))) S0) as H1.
          set (x1 := s9_moveread F x0 (snd iv) (ret_ty (fret F) (fst iv))) in *.
          set (y1 := s9_moveread (rF m F) y0 (snd iv) (ret_ty (fret F) (fst iv))) in *.
          destruct (fR F) as [R|]; cbn [option_map]; [|exact H1].
          assert (B1 : fbnd 1 x1 F) by (eapply fbnd_mono; [exact (proj2 H1)|exact B0]).
          assert (BL : b < fnblk x1) by (destruct (proj2 H1) as (_ & Q & _); lia).
          eapply stp_trans; [exact H1|]. rewrite <- rn_V. apply sim_put; [exact (proj1 H1)|exact B1|exact BL]. }
        eapply stp_trans; [exact One|]. apply IH; [exact (proj1 One)|eapply fbnd_mono; [exact (proj2 One)|exact B0]|destruct (proj2 One) as (_ & Q & _); lia]. }
      destruct (G (enum vs) x y S B Hb) as [G1 G2]. rewrite (s_pos S). change (ffid (rF m F)) with (rf (ffid F)).
      split; [apply (sim_alt (Leave (fpos x) (ffid F) None) G1); destruct G2 as (Q & _); cbn; lia|]. eapply mono_trans; [exact G2|]. repeat split; cbn; try lia; apply incl_refl.
    - (* SCall *) exfalso. exact (NC _ _ _ eq_refl).
    - (* SRSet *) apply done_here; [split; [exact S|apply mono_refl]|exact B].
    - (* SRPut *) cbv zeta. apply done_here; [apply sim_moveread; exact S|exact B].
    - (* SKill *) apply done_here; [|exact B]. unfold end_obj. change (ffid (rF m F)) with (rf (ffid F)). cbn [rF fobj]. rewrite (alook_val (robj m)).
      destruct (alook_ (fobj F) v) as [[bo so]|] eqn:Eo; cbn [option_map robj fst snd]; [|exact I].
      replace (Nat.eqb (beta m bo) (beta m b)) with (Nat.eqb bo b) by (destruct (Nat.eqb_spec bo b) as [->|N]; symmetry; [apply Nat.eqb_refl|apply Nat.eqb_neq; intro Q; apply N; exact (proj1 (strict_eq (beta_s m) _ _) Q)]).
      destruct (Nat.eqb bo b); [|split; [apply sim_bad; exact S|apply mono_bad]]. cbv zeta.
      assert (Io : In (v,(bo,so)) (fobj F)).
      { unfold alook_ in Eo. destruct (find (fun p => Nat.eqb (fst p) v) (fobj F)) as [[v0 p0]|] eqn:Q; [|discriminate Eo]. injection Eo as ->. apply find_some in Q as [Q1 Q2]. apply Nat.eqb_eq in Q2. cbn [fst] in Q2. subst v0. exact Q1. }
      destruct B as (_ & Bo & _). destruct (Bo _ _ _ Io) as [_ Bs]. cbn [snd] in Bs.
      pose proof (sim_acc (BObj (ffid F) v) [] MV S) as [H1 M1]. rewrite rb_obj in H1.
      set (cv := mkC (HObj (ffid F) v) (bs (blook x b)) (inr (Some (fpos x))) (Some so)). destruct (sim_bs S Hb) as (E & L & _).
      assert (C : cbnd 1 x cv). { unfold cbnd, cv. cbn. repeat split; [exact L|intros q Q; injection Q as <-; lia|intros q Q; injection Q as <-; exact Bs]. }
      change (blook (acc x (BObj (ffid F) v) [] MV) b) with (blook x b). change (blook (acc y (BObj (rf (ffid F)) v) [] MV) (beta m b)) with (blook y (beta m b)).
      replace (mkC (HObj (rf (ffid F)) v) (bs (blook y (beta m b))) (inr (Some (fpos y))) (Some (phi m so))) with (rcv m cv)
        by (unfold rcv, Renaming.rcov, cv; cbn [chid clo chi_blk cseq option_map]; rewrite rh_obj, E, (s_pos S); reflexivity).
      rewrite (s_pos S). fold cv.
      assert (H2 : stp 1 m x (with_alt (Ends (ffid F) v (fpos x)) (with_C cv (acc x (BObj (ffid F) v) [] MV)))
                         (with_alt (Ends (rf (ffid F)) v (phi m (fpos x))) (with_C (rcv m cv) (acc y (BObj (rf (ffid F)) v) [] MV)))).
      { split; [|exact (mono_trans M1 (mono_C cv _))]. apply (sim_alt (Ends (ffid F) v (fpos x))); [apply sim_C; [exact H1|exact C]|cbn; lia]. }
      destruct (existsb (fun s => names s v) rest); [|exact H2]. split; [apply sim_bad; exact (proj1 H2)|exact (mono_trans (proj2 H2) (mono_bad _))].
    - (* SExit *) apply done_here; [|exact B]. rewrite (s_pos S). change (ffid (rF m F)) with (rf (ffid F)).
      split; [|repeat split; cbn; try lia; apply incl_refl]. destruct (Nat.eqb xe never_lab).
      + apply (sim_alt (Stop (fpos x)) S). cbn. lia.
      + apply (sim_alt (Leave (fpos x) (ffid F) (Some xe)) S). cbn. lia. Qed.

  Lemma sim_new : forall k m x y, sim k m x y -> sim k m (new_frame x) (new_frame y).
  Proof. intros k m x y S. destruct S. constructor; cbn [new_frame fpos fnf fnblk fblk fE_ fC fA fH fend fbad]; try assumption. apply Fn_S. assumption. Qed.
  Lemma sim_bind : forall m (A:list (nat*hid)) G (l:list (nat*ty)) x y, sim 1 m x y ->
    stp 1 m x (fold_left (fun w p => match alook_ A (fst p) with Some ha => with_E (s3_copy (nodes ha) (vnodes G (fst p))) w | None => w end) l x)
      (fold_left (fun w p => match alook_ (ren_A rh A) (fst p) with Some ha => with_E (s3_copy (nodes ha) (vnodes (rF m G) (fst p))) w | None => w end) l y).
  Proof. intros m A G l. induction l as [|p r IH]; intros x y S; [split; [exact S|apply mono_refl]|]. cbn [fold_left]. rewrite alook_ren.
    destruct (alook_ A (fst p)) as [ha|]; cbn [option_map]; [|apply IH; exact S].
    rewrite (@nodes_nat rh), vnodes_rF, (@copy_nat rh rh_inj). set (e := s3_copy (nodes ha) (vnodes G (fst p))).
    pose proof (conj (sim_E e S) (mono_E e x)) as H. eapply stp_trans; [exact H|]. apply IH. exact (proj1 H). Qed.
  Lemma call_A_rF : forall m F x y h args, 1 <= fcall F -> call_A (rF m F) y h args = ren_A rh (call_A F x h args).
  Proof. intros m F x y h args N. unfold call_A, ren_A. rewrite map_map. apply map_ext. intros [[p t] a]. cbn [fst snd]. rewrite (rh_arg _ _ N). reflexivity. Qed.
  Lemma call_R_rF : forall m F x y, 1 <= fcall F -> call_R (rF m F) y = rh (call_R F x).
  Proof. intros m F x y N. unfold call_R. rewrite (rh_res _ N). reflexivity. Qed.

  (* ----- what [sim] says in the words of [Renaming.renamed] ----- *)
  Lemma anc_low : forall k m x y, sim k m x y -> forall f i b, i < fnblk x -> In b (ancestors x f i) -> b < fnblk x.
  Proof. intros k m x y S. induction f as [|f IH]; intros i b Hi H; [destruct H|]. cbn [ancestors] in H. destruct H as [<-|H]; [exact Hi|].
    destruct (sim_blk S Hi) as [_ I]. destruct (b_blk S _ _ I) as (_ & Bp & _). destruct (bpar (blook x i)) as [q|]; [|destruct H].
    specialize (Bp q eq_refl). apply (IH q); [lia|exact H]. Qed.
  Definition tail_ : list nat := match rp with Some b => [b] | None => [] end.
  Lemma rp_none_blk : forall k m x y b, sim k m x y -> rp = Some b -> blook y b = mkB None false 0 0.
  Proof. intros k m x y b S E. unfold blook. rewrite (s_blk S). unfold mblk.
    assert (N : alook_ (map (fun q => (beta m (fst q), bmap m (snd q))) (fblk x)) b = None).
    { generalize (fblk x). intro l. induction l as [|q r IH]; [reflexivity|]. unfold alook_ in *. cbn [map find fst].
      assert (Nat.eqb (beta m (fst q)) b = false) as ->; [|exact IH]. apply Nat.eqb_neq. specialize (rp_low E). unfold beta, jmp. lia. }
    rewrite N. reflexivity. Qed.
  Lemma anc_root : forall k m x y f', sim k m x y -> 0 < f' -> match rp with Some b => ancestors y f' b | None => [] end = tail_.
  Proof. intros k m x y f' S L. assert (H : forall b, rp = Some b -> blook y b = mkB None false 0 0) by (intros b E; eapply rp_none_blk; eassumption).
    unfold tail_. revert H. generalize rp. intros [b0|] H; [|reflexivity]. destruct f' as [|f']; [lia|]. cbn [ancestors]. rewrite (H b0 eq_refl). reflexivity. Qed.
  Lemma in_tail : forall b, In b tail_ -> rp = Some b.
  Proof. intros b. unfold tail_. generalize rp. intros [b0|] H; [|destruct H]. destruct H as [<-|[]]. reflexivity. Qed.
  Lemma anc_map : forall k m x y, sim k m x y -> forall i, i < fnblk x -> forall f f', i < f -> S i < f' ->
    ancestors y f' (beta m i) = map (beta m) (ancestors x f i) ++ tail_.
  Proof. intros k m x y Sm i. induction i as [i IH] using lt_wf_ind. intros Hi f f' Hf Hf'. destruct f as [|f]; [lia|]. destruct f' as [|f']; [lia|]. cbn [ancestors map app].
    destruct (sim_blk Sm Hi) as [E I]. destruct (b_blk Sm _ _ I) as (_ & Bp & _). rewrite E. cbn [bmap bpar]. f_equal.
    destruct (bpar (blook x i)) as [q|].
    - specialize (Bp q eq_refl). apply IH; lia.
    - apply (anc_root (f':=f') Sm). lia. Qed.
  Lemma blocks_map : forall k m x y i, sim k m x y -> i < fnblk x -> blocks_of y (beta m i) = map (beta m) (blocks_of x i) ++ tail_.
  Proof. intros k m x y i S Hi. unfold blocks_of. pose proof (strict_lt (beta_s m) i (fnblk x)) as L.
    apply (anc_map S Hi); [lia|]. rewrite (s_nblk S). assert (Q : i <= beta m i) by (unfold beta, jmp; lia). lia. Qed.

  Lemma sim_renamed : forall k m x y z, sim k m x y -> (cp = 0 \/ True) ->
    fbad z = fbad y -> fE_ z = fE_ y -> fH z = fH y -> fA z = fA y -> fblk z = fblk y -> fend z = fend y -> fnblk z = fnblk y -> falt z = falt y ->
    fpos z = fpos y -> (forall c, In c (fC z) -> exists c0, In c0 (fC x) /\ c = rcv m c0) ->
    renamed rh rb (phi m) (beta m) (iota m) x z.
  Proof. intros k m x y z S _ Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 ZC.
    assert (B : forall j, blook z j = blook y j) by (intro j; unfold blook; rewrite Z5; reflexivity).
    assert (Anc : forall f j, ancestors z f j = ancestors y f j).
    { induction f as [|f IH]; intro j; [reflexivity|]. cbn [ancestors]. rewrite B. destruct (bpar (blook y j)); rewrite ?IH; reflexivity. }
    assert (Bl : forall j, blocks_of z j = blocks_of y j) by (intro j; unfold blocks_of; rewrite Z7; apply Anc).
    assert (End_ : forall i, i < fnblk x -> be (blook z (beta m i)) = phi m (be (blook x i))).
    { intros i Hi. rewrite B. destruct (sim_blk S Hi) as [E _]. rewrite E. reflexivity. }
    assert (Born : forall h bo so, In h (fH x) -> hborn h = Some (bo,so) -> bo < fnblk x).
    { intros h bo so Ih E. destruct (b_hold S _ Ih) as (_ & _ & C & _). destruct (C _ E) as [C1 _]. exact C1. }
    assert (Fi : forall a b, rf a = rf b -> a = b).
    { intros a b E. assert (Q : rh (HVar a 0) = rh (HVar b 0)) by (rewrite !rh_var, E; reflexivity). apply rh_inj in Q. injection Q as ->. reflexivity. }
    assert (Sb : forall i, i < fnblk x -> same_blk x y (phi m) (beta m) i).
    { intros i Hi. destruct (sim_blk S Hi) as [E _]. unfold same_blk. rewrite E. repeat split. }
    assert (Ct : forall i f l q, In (Catch i f l q) (falt x) -> same_blk x y (phi m) (beta m) i).
    { intros i f l q I. apply Sb. exact (proj1 (b_way S _ I)). }
    assert (Lo : forall j, bloop (blook y j) = true -> exists i, j = beta m i /\ same_blk x y (phi m) (beta m) i /\ Datatypes.S (phi m (Init.Nat.pred (bs (blook x i)))) = phi m (bs (blook x i)) /\ 1 <= bs (blook x i)).
    { intros j Lj. unfold blook in Lj. rewrite (s_blk S) in Lj. destruct (alook_ (mblk m (fblk x)) j) as [bl|] eqn:E; [|discriminate Lj].
      apply alook_In in E. unfold mblk in E. apply in_map_iff in E as ([i b0] & Q & I). cbn [fst snd] in Q. injection Q as <- _.
      destruct (b_blk S _ _ I) as (Hi & _). exists i. split; [reflexivity|]. split; [exact (Sb i Hi)|]. destruct (sim_blk S Hi) as [_ I']. destruct (b_blk S _ _ I') as (_ & _ & _ & _ & A & B').
      replace (Init.Nat.pred (bs (blook x i))) with (bs (blook x i) - 1) by lia. split; assumption. }
    assert (Back : forall s a, leads y (phi m s) (phi m a) -> leads x s a).
    { intros s a. exact (@leads_back x y (phi m) (beta m) rf (@phi_s m) Fi (s_alt S) (s_pos S) Ct Lo s a). }
    constructor.
    - rewrite Z1. exact (s_bad_ S).
    - intros h i a _ _ Hbr. apply (@leads_same z y) in Hbr; [|congruence|congruence|exact Z8]. exact (Back _ _ Hbr).
    - rewrite Z2. exact (s_E_ S).
    - intros h bo so _ _ I. rewrite Z8, (s_alt S). apply (in_map (rway (phi m) (beta m) rf)) in I. exact I.
    - intros h I. rewrite Z3, (s_H_ S) in I. apply in_map_iff in I as (h0 & <- & I0). exists h0. split; [exact I0|reflexivity].
    - exact ZC.
    - intros c i I E. apply End_. destruct (b_cov S _ I) as (_ & C & _). rewrite E in C. exact C.
    - intros h bo so I E. apply End_. eapply Born; eassumption.
    - intros i o E. apply alook_In in E. destruct (b_end S _ _ E) as (_ & C & _). apply End_. exact C.
    - intros i _. rewrite Z6, (s_end_ S). apply (@alook_map _ _ (iota m) (rbv m) (fend x) i (@iota_inj m)).
    - intros h b' Ih Hin Lp Bw. destruct (b_hold S _ Ih) as (_ & Hblk & _).
      rewrite Bl, (blocks_map S Hblk) in Hin. apply in_app_iff in Hin as [Hin|Hin].
      2:{ exfalso. apply in_tail in Hin. assert (Z : blook y b' = mkB None false 0 0) by (eapply rp_none_blk; eassumption). rewrite B, Z in Lp. discriminate Lp. }
      apply in_map_iff in Hin as (b0 & <- & I0). assert (Lb : b0 < fnblk x) by (eapply anc_low; [exact S|exact Hblk|exact I0]).
      destruct (sim_blk S Lb) as [E _]. exists b0. split; [reflexivity|]. split; [exact I0|]. split; [rewrite B, E in Lp; exact Lp|]. split.
      + unfold born_within in *. cbn [rhd Renaming.rhold hborn] in Bw. destruct (hborn h) as [[bo so]|] eqn:Eb; [|reflexivity]. cbn [option_map Renaming.rbs fst] in Bw.
        unfold within_ in *. destruct (smem_ b0 (blocks_of x bo)) eqn:Q; [|reflexivity]. rewrite Bl, (blocks_map S (Born _ _ _ Ih Eb)) in Bw.
        apply smem_In in Q. assert (T : smem_ (beta m b0) (map (beta m) (blocks_of x bo) ++ tail_) = true).
        { apply smem_In, in_app_iff. left. apply in_map. exact Q. }
        congruence.
      + split; [rewrite B, E; reflexivity|]. split; [rewrite B, E; reflexivity|]. rewrite B, E. cbn [bmap be]. split.
        * intro Hbr. apply (@leads_same z y) in Hbr; [|congruence|congruence|exact Z8]. exact (Back _ _ Hbr).
        * intro Hl. apply (left_back x y (phi m) (beta m) rf (@phi_s m) (s_alt S)) in Hl; [|exact (s_pos S)]. unfold left in *. rewrite Z8. exact Hl.
    - intros h j a' Ih Hj M. rewrite Z4 in Hj. destruct (s_D S _ Hj) as [(f & D)|(i & a & -> & Ha)].
      + exfalso. destruct M as [Ov _]. unfold s4_overlap in Ov. apply andb_prop in Ov as [Ov _]. cbn [rhd Renaming.rhold hbase] in Ov. rewrite D in Ov.
        destruct (b_hold S _ Ih) as (_ & _ & _ & _ & G).
        destruct (hbase h) as [|f0 v0|f0 o0] eqn:Q; rewrite ?rb_stat, ?rb_var, ?rb_obj in Ov; cbn [base_eqb] in Ov; try discriminate Ov.
        apply andb_prop in Ov as [_ Ov]. apply Nat.eqb_eq in Ov. subst o0. specialize (G f0 999 eq_refl). discriminate G.
      + pose proof (s_A_ S _ Ha) as Hy. exists i, a. split; [reflexivity|]. split; [|exact Ha]. unfold rac in Hy. congruence. Qed.

  (* ----- the walk ----- *)
  Lemma sim_params : forall m g b F x y, sim 1 m x y -> fbnd 1 x F -> b < fnblk x ->
    let '(G,x') := declare_params P g b F x in let '(G',y') := declare_params P g (beta m b) (rF m F) y in
    G' = rF m G /\ stp 1 m x x' y' /\ fbnd 1 x' G.
  Proof. intros m g b F x y. unfold declare_params. revert F x y. induction (params g) as [|p r IH]; intros F x y S B Hb; cbn [fold_left].
    { split; [reflexivity|]. split; [split; [exact S|apply mono_refl]|exact B]. }
    destruct (sim_bs S Hb) as (_ & L & L1 & E). rewrite <- E, early_rF.
    assert (Hs : bs (blook x b) - 1 <= fpos x + 1) by lia.
    pose proof (@sim_declare m x y F b (bs (blook x b) - 1) (fst p) (s5_early P F (body g) (fst p)) S B Hb Hs) as D.
    destruct (s5_declare F x b _ (fst p) _) as [G x1], (s5_declare (rF m F) y (beta m b) _ (fst p) _) as [G' y1]. destruct D as (-> & S1 & B1).
    change (fr_def (rF m G) (fst p)) with (rF m (fr_def G (fst p))).
    assert (Hb1 : b < fnblk x1) by (destruct (proj2 S1) as (_ & Q & _); lia).
    pose proof (IH (fr_def G (fst p)) x1 y1 (proj1 S1) B1 Hb1) as K.
    match type of K with let '(_,_) := ?a in let '(_,_) := ?c in _ => destruct a as [G2 x2], c as [G3 y2] end.
    destruct K as (E3 & S2 & B2). split; [exact E3|]. split; [exact (stp_trans S1 S2)|exact B2]. Qed.

  Section Walk.
  Variable LP : maps -> list inst -> Prop.
  Variable Site : nat -> list nat -> Prop.
  Definition site (s:stmt) : Prop := match s with SCall _ g args => Site g args | _ => True end.
  Definition sites (st:stmt) : Prop := Forall site (st_all st).

  Definition callS (c1:caller) (c2:callerL) : Prop := forall m F x y L v g args b, Site g args -> sim 0 m x y -> fbnd 0 x F -> b < fnblk x -> LP m L ->
    let '(G,x') := c1 F x v g args b in let '((G',y'),L1) := c2 (rF m F) y v g args (beta m b) in
    exists m', adv 0 x x' m m' /\ G' = rF m' G /\ sim 1 m' x' y' /\ fbnd 1 x' G /\ LP m' (L ++ L1).

  Definition post (m:maps) (x:facts) (p:frame * facts) (q:(frame * facts) * list inst) : Prop :=
    exists m', adv 1 x (snd p) m m' /\ fst (fst q) = rF m' (fst p) /\ sim 1 m' (snd p) (snd (fst q)) /\ fbnd 1 (snd p) (fst p) /\ LP m' (snd q).
  Definition ws_s (w1:stmt -> nat -> frame -> facts -> frame * facts)
      (w2:stmt -> nat -> frame -> facts -> list inst -> (frame * facts) * list inst) (st:stmt) : Prop :=
    forall m b F x y L, sites st -> sim 1 m x y -> fbnd 1 x F -> b < fnblk x -> LP m L ->
    post m x (w1 st b F x) (w2 st (beta m b) (rF m F) y L).
  Lemma post_trans : forall m m' x x1 p q, adv 1 x x1 m m' -> post m' x1 p q -> post m x p q.
  Proof. intros m m' x x1 p q A (m'' & A' & H). exists m''. split; [eapply adv_trans; [exact A|exact A']|exact H]. Qed.
  Lemma adv_of_mono : forall m x x1, mono x x1 -> adv 1 x x1 m m.
  Proof. intros m x x1 H. split; [exact H|repeat split]. Qed.

  Lemma walk_list_sim : forall c1 c2 w1 w2, callS c1 c2 -> forall l, Forall (ws_s w1 w2) l ->
    forall m b decls F x y L, Forall sites l -> sim 1 m x y -> fbnd 1 x F -> b < fnblk x -> LP m L ->
    post m x (walk_list P dt c1 w1 l b decls F x) (walk_list_L P dt c2 w2 l (beta m b) decls (rF m F) y L).
  Proof. intros c1 c2 w1 w2 K l Fa. induction Fa as [|s r Hs Hr IH]; intros m b decls F x y L St S B Hb HL.
    { cbn [walk_list walk_list_L]. exists m. split; [apply adv_refl|]. cbn [fst snd]. split; [reflexivity|]. split; [exact S|]. split; [exact B|exact HL]. }
    inversion St as [|s0 r0 Ss Sr]; subst s0 r0. cbn [walk_list walk_list_L].
    (* a statement that is not compound and not a declaration *)
    assert (Simple : compound s = false -> (forall v t, s <> SDecl v t) ->
      post m x (let w := s5_ended P F (tickw x) b s r decls in let '(F', w') := s_leaf dt c1 s r b F w in walk_list P dt c1 w1 r b decls F' w')
        (let w := s5_ended P (rF m F) (tickw y) (beta m b) s r decls in
          match s with
          | SCall v g args => let '((F', w'), L1) := c2 (rF m F) w v g args (beta m b) in walk_list_L P dt c2 w2 r (beta m b) decls F' w' (L ++ L1)
          | _ => let '(F', w') := s_leaf dt (fun F w _ _ _ _ => (F, w)) s r (beta m b) (rF m F) w in
                 walk_list_L P dt c2 w2 r (beta m b) decls F' w' L end)).
    { intros _ _. cbv zeta.
      pose proof (sim_tick S) as T. pose proof (fbnd_tick B) as BT.
      assert (Hbt : b < fnblk (tickw x)) by exact Hb.
      destruct (@sim_ended 0 m F b s r decls (tickw x) (tickw y) T BT Hbt) as [Se Me].
      set (xa := s5_ended P F (tickw x) b s r decls) in *. set (ya := s5_ended P (rF m F) (tickw y) (beta m b) s r decls) in *.
      assert (Ma : mono x xa) by (eapply mono_trans; [apply mono_tick|exact Me]).
      assert (Ba : fbnd 0 xa F) by (eapply fbnd_mono; [exact Me|exact BT]).
      assert (Hba : b < fnblk xa) by (destruct Ma as (_ & Q & _); lia).
      assert (Leaf : (forall v g a, s <> SCall v g a) ->
        post m x (let '(F', w') := s_leaf dt c1 s r b F xa in walk_list P dt c1 w1 r b decls F' w')
          (let '(F', w') := s_leaf dt (fun F w _ _ _ _ => (F, w)) s r (beta m b) (rF m F) ya in walk_list_L P dt c2 w2 r (beta m b) decls F' w' L)).
      { intro NC. pose proof (@sim_leaf m c1 (fun F w _ _ _ _ => (F, w)) s r b F xa ya NC (@weaken 0 m _ _ (le_S _ _ (le_n 0)) Se)
                                (@fbnd_weaken 0 _ _ (le_S _ _ (le_n 0)) Ba) Hba) as D.
        destruct (s_leaf dt c1 s r b F xa) as [F1 x2], (s_leaf dt _ s r (beta m b) (rF m F) ya) as [F2 y2]. destruct D as (E & S2 & B2). cbn [fst snd] in *. subst F2.
        assert (M2 : mono x x2) by (eapply mono_trans; [exact Ma|exact (proj2 S2)]).
        assert (Hb2 : b < fnblk x2) by (destruct M2 as (_ & Q & _); lia).
        eapply post_trans; [exact (adv_of_mono m M2)|]. apply IH; try assumption. exact (proj1 S2). }
      destruct s; try (apply Leaf; intros; discriminate).
      cbn [s_leaf]. unfold sites in Ss. cbn [st_all] in Ss. inversion Ss as [|? ? Sc _]; subst. cbn [site] in Sc.
      pose proof (K m F xa ya L dsts f args b Sc Se Ba Hba HL) as C.
      destruct (c1 F xa dsts f args b) as [F1 x2], (c2 (rF m F) ya dsts f args (beta m b)) as [[F2 y2] L1].
      destruct C as (m' & A & -> & S2 & B2 & L2).
      assert (A1 : adv 1 x x2 m m').
      { destruct A as [M (P1 & P2 & P3)]. split; [eapply mono_trans; [exact Ma|exact M]|]. destruct Me as (E1 & E2 & E3 & _). cbn in E1, E2, E3. repeat split.
        - intros t Ht. apply P1. lia.
        - intros b0 Hb0. apply P2. lia.
        - intros i Hi. apply P3. lia. }
      assert (Eb : beta m' b = beta m b) by (apply A1; exact Hb). rewrite <- Eb.
      assert (Hb2 : b < fnblk x2) by (destruct A1 as [(_ & Q & _) _]; lia).
      eapply post_trans; [exact A1|]. apply IH; assumption. }
    (* a compound statement *)
    assert (Comp : post m x (let '(F', w') := w1 s b F x in walk_list P dt c1 w1 r b decls F' (s5_ended P F' w' b s r decls))
                     (let '((F', w'), L2) := w2 s (beta m b) (rF m F) y L in
                      walk_list_L P dt c2 w2 r (beta m b) decls F' (s5_ended P F' w' (beta m b) s r decls) L2)).
    { pose proof (Hs m b F x y L Ss S B Hb HL) as C. destruct (w1 s b F x) as [F1 x2], (w2 s (beta m b) (rF m F) y L) as [[F2 y2] L2].
      destruct C as (m' & A & E & S2 & B2 & H2). cbn [fst snd] in *. subst F2.
      assert (Eb : beta m' b = beta m b) by (apply A; exact Hb). rewrite <- Eb.
      assert (Hb2 : b < fnblk x2) by (destruct A as [(_ & Q & _) _]; lia).
      destruct (@sim_ended 1 m' F1 b s r decls x2 y2 S2 B2 Hb2) as [Se Me].
      eapply post_trans; [eapply adv_trans; [exact A|exact (adv_of_mono m' Me)]|].
      apply IH; try assumption; [eapply fbnd_mono; [exact Me|exact B2]|destruct Me as (_ & Q & _); lia]. }
    destruct s as [v t|p|p|v k p|v u|v p|p u|u|v|v|v u|v s|v k r0|md p|xa ya|la|lb|vs|ds g args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe]; cbn [compound];
      try (apply Simple; [reflexivity|intros; discriminate]); try exact Comp.
    (* a declaration *)
    destruct (@sim_decl_seq m x y b r v S Hb) as [E L1]. rewrite E, early_rF.
    pose proof (@sim_declare m x y F b (decl_seq x b r v) v (s5_early P F r v) S B Hb L1) as D.
    destruct (s5_declare F x b (decl_seq x b r v) v (s5_early P F r v)) as [F1 x2], (s5_declare (rF m F) y (beta m b) _ v _) as [F2 y2].
    destruct D as (-> & S2 & B2).
    assert (Hb2 : b < fnblk x2) by (destruct (proj2 S2) as (_ & Q & _); lia).
    eapply post_trans; [exact (adv_of_mono m (proj2 S2))|]. apply IH; try assumption. exact (proj1 S2). Qed.

  (** a new block: its body, its destructors, its end *)
  Lemma sub_sim : forall c1 c2 w1 w2, callS c1 c2 -> forall l, Forall (ws_s w1 w2) l -> forall (lp:bool) m b F x y L,
    Forall sites l -> sim 1 m x y -> fbnd 1 x F -> b < fnblk x -> LP m L ->
    post m x (let i := fnblk x in let w := open_blk (Some b) lp (S (fpos x)) x in
              let '(G, w') := walk_list P dt c1 w1 l i [] F w in (G, close_blk i w'))
             (let i := fnblk y in let w := open_blk (Some (beta m b)) lp (S (fpos y)) y in
              let '((G, w'), L2) := walk_list_L P dt c2 w2 l i [] (rF m F) w L in ((G, close_blk i w'), L2)).
  Proof. intros c1 c2 w1 w2 K l Fa lp m b F x y L St S B Hb HL. cbv zeta.
    assert (N : phi m (Datatypes.S (fpos x)) = Datatypes.S (phi m (fpos x))) by (apply jmp_S; apply (s_jp S)).
    assert (Ey : Datatypes.S (fpos y) = phi m (Datatypes.S (fpos x))) by (rewrite N, (s_pos S); reflexivity).
    rewrite Ey, (s_nblk S).
    assert (S1 : sim 1 m (open_blk (Some b) lp (Datatypes.S (fpos x)) x) (open_blk (Some (beta m b)) lp (phi m (Datatypes.S (fpos x))) y)).
    { apply sim_open; try assumption; try lia. rewrite N. f_equal. f_equal. lia. }
    set (i := fnblk x). set (x1 := open_blk (Some b) lp (Datatypes.S (fpos x)) x) in *. set (y1 := open_blk _ lp _ y) in *.
    assert (M1 : mono x x1) by (repeat split; cbn; try lia; apply incl_refl).
    assert (Hi : i < fnblk x1) by (unfold i, x1; cbn; lia).
    pose proof (@walk_list_sim c1 c2 w1 w2 K l Fa m i [] F x1 y1 L St S1 (fbnd_mono M1 B) Hi HL) as C.
    destruct (walk_list P dt c1 w1 l i [] F x1) as [F1 x2], (walk_list_L P dt c2 w2 l (beta m i) [] (rF m F) y1 L) as [[F2 y2] L2].
    destruct C as (m' & A & E & S2 & B2 & H2). cbn [fst snd] in *. subst F2.
    assert (Ei : beta m' i = beta m i) by (apply A; exact Hi). rewrite <- Ei.
    assert (Hi2 : i < fnblk x2) by (destruct A as [(_ & Q & _) _]; lia).
    pose proof S2 as Sd. pose proof (mono_refl x2) as Md. set (x3 := x2) in *. set (y3 := y2) in *.
    assert (Hi3 : i < fnblk x3) by (destruct Md as (_ & Q & _); lia).
    pose proof (@sim_close 1 m' x3 y3 i (le_n 1) Sd Hi3) as Sc.
    assert (M3 : mono x2 (close_blk i x3)) by (eapply mono_trans; [exact Md|apply close_mono]).
    exists m'. cbn [fst snd]. split.
    { eapply adv_trans; [|exact (adv_of_mono m' M3)]. eapply adv_mono_l; [exact M1|].
      (* agreement behind [x] follows from agreement behind the opened block *)
      exact A. }
    split; [reflexivity|]. split; [apply (@weaken 0); [lia|exact Sc]|]. split; [|exact H2].
    exact (fbnd_mono M3 B2). Qed.

  Lemma walk_sim : forall c1 c2, callS c1 c2 -> forall st, ws_s (walk_s P dt c1) (walk_s_L P dt c2) st.
  Proof. intros c1 c2 K. apply (stmt_ind_l (ws_s (walk_s P dt c1) (walk_s_L P dt c2))). intro s. unfold ws_s.
    assert (Bad : forall m F x y L, sim 1 m x y -> fbnd 1 x F -> LP m L -> post m x (F, with_bad x) ((rF m F, with_bad y), L)).
    { intros m F x y L S B HL. exists m. cbn [fst snd]. split; [exact (adv_of_mono m (mono_bad x))|]. split; [reflexivity|]. split; [apply sim_bad; exact S|].
      split; [eapply fbnd_mono; [apply mono_bad|exact B]|exact HL]. }
    assert (Sub : forall l, incl (body_all l) (tl (st_all s)) -> sites s -> Forall sites l).
    { intros l I H. apply Forall_forall. intros q Hq. unfold sites. apply Forall_forall. intros z Hz. unfold sites in H.
      rewrite Forall_forall in H. apply H. assert (In z (tl (st_all s))) by (apply I; unfold body_all; apply in_flat_map; exists q; auto).
      destruct (st_all s); [destruct H0|right; exact H0]. }
    destruct s as [v t|p|p|v k p|v u|v p|p u|u|v|v|v u|v s|v k r0|md p|xa ya|la|lb|vs|ds g args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe];
      try (intros m b F x y L St S B Hb HL; cbn [walk_s walk_s_L]; apply Bad; assumption).
    - intros Ka Kb m b F x y L St S B Hb HL. cbn [walk_s walk_s_L]. cbv zeta.
      assert (Sa : Forall sites xa) by (apply Sub; [|exact St]; change (tl (st_all (SIf xa ya))) with (body_all xa ++ body_all ya); apply incl_appl, incl_refl).
      assert (Sb : Forall sites ya) by (apply Sub; [|exact St]; change (tl (st_all (SIf xa ya))) with (body_all xa ++ body_all ya); apply incl_appr, incl_refl).
      pose proof (@sub_sim c1 c2 _ _ K xa Ka false m b F x y L Sa S B Hb HL) as C. cbv zeta in C.
      destruct (walk_list P dt c1 (walk_s P dt c1) xa (fnblk x) [] F _) as [F1 x2].
      destruct (walk_list_L P dt c2 (walk_s_L P dt c2) xa (fnblk y) [] (rF m F) _ L) as [[F2 y2] L2].
      destruct C as (m' & A & E & S2 & B2 & H2). cbn [fst snd] in *. rewrite E.
      assert (Eb : beta m' b = beta m b) by (apply A; exact Hb). rewrite <- Eb.
      assert (Hb2 : b < fnblk (close_blk (fnblk x) x2)) by (destruct A as [(_ & Q & _) _]; lia).
      pose proof (@sub_sim c1 c2 _ _ K ya Kb false m' b F1 _ _ L2 Sb S2 B2 Hb2 H2) as D. cbv zeta in D.
      set (X1 := close_blk (fnblk x) x2) in *. set (Y1 := close_blk (fnblk y) y2) in *.
      destruct (walk_list P dt c1 (walk_s P dt c1) ya (fnblk X1) [] _ _) as [F3 x3].
      destruct (walk_list_L P dt c2 (walk_s_L P dt c2) ya (fnblk Y1) [] _ _ L2) as [[F4 y4] L4].
      destruct D as (m'' & A2 & E2 & S4 & B4 & H4). cbn [fst snd] in *.
      set (X2 := close_blk (fnblk X1) x3) in *. set (Y2 := close_blk (fnblk Y1) y4) in *.
      assert (A12 : adv 1 x X2 m m'') by (eapply adv_trans; [exact A|exact A2]).
      assert (M1 : fpos x <= fpos X1) by (destruct A as [(Q & _) _]; exact Q).
      assert (M2 : fpos X1 <= fpos X2) by (destruct A2 as [(Q & _) _]; exact Q).
      exists m''. cbn [fst snd]. split; [exact A12|]. split; [exact E2|]. split; [|split; [exact B4|exact H4]].
      assert (R0 : fpos y = phi m'' (fpos x)).
      { rewrite (s_pos S). destruct A12 as [_ (Ag & _)]. symmetry. apply Ag. lia. }
      assert (R1 : fpos Y1 = phi m'' (fpos X1)).
      { rewrite (s_pos S2). destruct A2 as [_ (Ag & _)]. symmetry. apply Ag. lia. }
      rewrite R0, R1, (s_pos S4).
      assert (R2 : Init.Nat.pred (phi m'' (fpos X1)) = phi m'' (Init.Nat.pred (fpos X1))).
      { destruct A2 as [_ (Ag & _)]. rewrite (Ag (fpos X1)), (Ag (Init.Nat.pred (fpos X1))) by lia. rewrite <- (s_pos S2). unfold X1, Y1. cbn [close_blk fpos Init.Nat.pred].
        exact (f_equal (fun l => match l with q :: _ => be (snd q) | [] => 0 end) (s_blk S2)). }
      rewrite R2. assert (S5 : sim 1 m'' (with_alt (Goto (Init.Nat.pred (fpos X1)) (fpos X2)) X2) (with_alt (Goto (phi m'' (Init.Nat.pred (fpos X1))) (phi m'' (fpos X2))) Y2)).
      { apply (sim_alt (Goto (Init.Nat.pred (fpos X1)) (fpos X2)) S4). cbn [wbnd]. lia. }
      apply (sim_alt (Also (fpos x) (fpos X1)) S5). cbn [wbnd with_alt fpos]. lia.
    - intros Kl m b F x y L St S B Hb HL. cbn [walk_s walk_s_L].
      assert (Sa : Forall sites la) by (apply Sub; [|exact St]; change (tl (st_all (SLoop la))) with (body_all la); apply incl_refl).
      cbv zeta. pose proof (@sub_sim c1 c2 _ _ K _ Kl true m b F x y L Sa S B Hb HL) as C. cbv zeta in C.
      destruct (walk_list P dt c1 (walk_s P dt c1) la (fnblk x) [] F _) as [F1 x2].
      destruct (walk_list_L P dt c2 (walk_s_L P dt c2) la (fnblk y) [] (rF m F) _ L) as [[F2 y2] L2].
      destruct C as (m' & A & E & S2 & B2 & H2). cbn [fst snd] in *. exists m'. cbn [fst snd]. split; [exact A|]. split; [exact E|]. split; [|split; [exact B2|exact H2]].
      assert (R0 : fpos y = phi m' (fpos x)) by (rewrite (s_pos S); destruct A as [_ (Ag & _)]; symmetry; apply Ag; lia).
      rewrite R0, (s_pos S2). apply (sim_alt (Also (fpos x) (fpos (close_blk (fnblk x) x2))) S2). destruct A as [(Q & _) _]. cbn in *. lia.
    - intros Kl m b F x y L St S B Hb HL. cbn [walk_s walk_s_L].
      assert (Sa : Forall sites lb) by (apply Sub; [|exact St]; change (tl (st_all (SBlk lb))) with (body_all lb); apply incl_refl).
      exact (@sub_sim c1 c2 _ _ K _ Kl false m b F x y L Sa S B Hb HL).
    - intros Kl m b F x y L St S B Hb HL. cbn [walk_s walk_s_L].
      assert (Sa : Forall sites xb) by (apply Sub; [|exact St]; change (tl (st_all (SBlk xb))) with (body_all xb); apply incl_refl).
      cbv zeta. pose proof (@sub_sim c1 c2 _ _ K _ Kl false m b F x y L Sa S B Hb HL) as C. cbv zeta in C.
      destruct (walk_list P dt c1 (walk_s P dt c1) xb (fnblk x) [] F _) as [F1 x2].
      destruct (walk_list_L P dt c2 (walk_s_L P dt c2) xb (fnblk y) [] (rF m F) _ L) as [[F2 y2] L2].
      destruct C as (m' & A & E & S2 & B2 & H2). cbn [fst snd] in *. rewrite E.
      set (X1 := close_blk (fnblk x) x2) in *. set (Y1 := close_blk (fnblk y) y2) in *.
      assert (Hx : fnblk x < fnblk X1).
      { assert (Q : has X1 (fnblk x)) by (unfold X1; apply has_new). unfold has in Q. destruct (alook_ (fblk X1) (fnblk x)) as [bl|] eqn:Eq; [|congruence].
        exact (proj1 (b_blk S2 _ _ (alook_In _ _ Eq))). }
      assert (Ey : fnblk y = beta m' (fnblk x)).
      { pose proof (f_equal (fun l => match l with q :: _ => fst q | [] => 0 end) (s_blk S2)) as Q. exact Q. }
      exists m'. cbn [fst snd]. split; [exact A|]. split; [reflexivity|]. rewrite Ey, (s_pos S2). change (ffid (rF m' F1)) with (rf (ffid F1)).
      split; [apply (sim_alt (Catch (fnblk x) (ffid F1) (Some xl) (fpos X1)) S2); split; [exact Hx|cbn; lia]|]. split; [exact B2|exact H2]. Qed.

  Lemma body_sim : forall c1 c2, callS c1 c2 -> forall l m b decls F x y L, Forall sites l -> sim 1 m x y -> fbnd 1 x F -> b < fnblk x -> LP m L ->
    post m x (walk_body P dt c1 l b decls F x) (walk_list_L P dt c2 (walk_s_L P dt c2) l (beta m b) decls (rF m F) y L).
  Proof. intros c1 c2 K l m b decls F x y L St S B Hb HL. unfold walk_body. apply walk_list_sim; try assumption.
    apply Forall_forall. intros s _. apply walk_sim. exact K. Qed.
  End Walk.

  (* ----- the parts of a call ----- *)
  Lemma sim_pre : forall m F x y h args b, sim 0 m x y -> fbnd 0 x F -> b < fnblk x ->
    stp 0 m x (call_pre F x h args b) (call_pre (rF m F) y h args (beta m b)) /\ fpos (call_pre F x h args b) = fpos x.
  Proof. intros m F x y h args b S B Hb. unfold call_pre. cbv zeta.
    change (isx (rF m F)) with (isx F). set (nd_ := nodup_b (map snd _)).
    assert (H1 : stp 0 m x (if nd_ then x else with_bad x) (if nd_ then y else with_bad y)).
    { destruct nd_; [split; [exact S|apply mono_refl]|split; [apply sim_bad; exact S|apply mono_bad]]. }
    assert (P1 : fpos (if nd_ then x else with_bad x) = fpos x) by (destruct nd_; reflexivity).
    rewrite (s_pos S). set (t := fpos x) in *. change (fcall (rF m F)) with (fcall F). change (ffid (rF m F)) with (rf (ffid F)).
    revert H1 P1. generalize (if nd_ then x else with_bad x) (if nd_ then y else with_bad y). intros x1 y1.
    revert x1 y1. generalize (combine (params h) args). intro l.
    induction l as [|[[p pt] a] r IH]; intros x1 y1 H1 P1; [split; assumption|]. cbn [fold_left].
    pose proof (stp_trans H1 (sim_moveread F a (Some pt) (proj1 H1))) as H2.
    set (x2 := s9_moveread F x1 a (Some pt)) in *. set (y2 := s9_moveread (rF m F) y1 a (Some pt)) in *.
    assert (P2 : fpos x2 = t) by exact P1.
    set (ha := HArg (ffid F) (fcall F) p).
    assert (Ha : HArg (rf (ffid F)) (fcall F) p = rh ha) by (symmetry; apply rh_arg; apply B).
    rewrite Ha.
    change (mkC (rh ha) (phi m t) (inr (Some (phi m t))) None) with (rcv m (mkC ha t (inr (Some t)) None)).
    assert (C : cbnd 0 x2 (mkC ha t (inr (Some t)) None)).
    { unfold cbnd. cbn [clo chi_blk cseq]. rewrite P2. split; [lia|]. split; [intros q Q; injection Q as <-; lia|intros q Q; discriminate Q]. }
    pose proof (stp_trans H2 (conj (sim_C (proj1 H2) C) (mono_C _ x2))) as H3.
    set (x3 := with_C (mkC ha t (inr (Some t)) None) x2) in *.
    assert (B3 : fbnd 0 x3 F) by (eapply fbnd_mono; [exact (proj2 H3)|exact B]).
    assert (Hb3 : b < fnblk x3) by (destruct (proj2 H3) as (_ & Q & _); lia).
    change (V (rh ha) 0) with (rn (V ha 0)).
    pose proof (stp_trans H3 (sim_put a (Some pt) (V ha 0) (proj1 H3) B3 Hb3)) as H4.
    apply IH; [exact H4|].
    unfold s3_put, s1_decay. destruct (vtype F a) as [[| |[] ?]|]; try exact P2; destruct pt as [| |[] ?]; exact P2. Qed.
  Lemma sim_recvs : forall m R l F x y, sim 1 m x y -> fbnd 1 x F ->
    let '(G,x2) := fold_left (recv_one R) l (F,x) in let '(G',y2) := fold_left (recv_one (rh R)) l (rF m F, y) in
    G' = rF m G /\ sim 1 m x2 y2 /\ fbnd 1 x2 G /\ mono x x2.
  Proof. intros m R. induction l as [|v r IH]; intros F x y S1 B1; [split; [reflexivity|split; [exact S1|split; [exact B1|apply mono_refl]]]|].
    cbn [fold_left]. unfold recv_one at 2 4. pose proof (@sim_define 1 m _ _ F v S1) as D.
    destruct (s1_define F x v) as [G x2], (s1_define (rF m F) y v) as [G' y2].
    destruct D as (-> & S2 & K).
    assert (B2 : fbnd 1 x2 G) by (apply K; eapply fbnd_mono; [exact (proj2 S2)|exact B1]).
    change (vtype (rF m G) v) with (vtype G v). rewrite (vnodes_rF m G v), (@nodes_nat rh), (@copy_nat rh rh_inj), (@of_value_nat _ rh).
    set (e := of_value (vtype G v) (s3_copy (nodes R) (vnodes G v))).
    assert (B3 : fbnd 1 (with_E e x2) G) by (eapply fbnd_mono; [apply (mono_E e x2)|exact B2]).
    specialize (IH G (with_E e x2) (with_E (map re e) y2) (sim_E e (proj1 S2)) B3).
    destruct (fold_left (recv_one R) r (G, with_E e x2)) as [G3 x3], (fold_left (recv_one (rh R)) r (rF m G, with_E (map re e) y2)) as [G4 y3].
    destruct IH as (E & S4 & B4 & M4). split; [exact E|]. split; [exact S4|]. split; [exact B4|].
    eapply mono_trans; [exact (proj2 S2)|]. eapply mono_trans; [apply (mono_E e x2)|exact M4]. Qed.

  Lemma sim_post : forall m F x0 y0 t h v, sim 0 m (tickw x0) (tickw y0) -> fbnd 0 (tickw x0) F -> t <= fpos x0 ->
    let '(G,x') := call_post F x0 t (call_R F x0) h v in
    let '(G',y') := call_post (rF m F) y0 (phi m t) (call_R (rF m F) y0) h v in
    G' = rF m G /\ stp 1 m (tickw x0) x' y' /\ fbnd 1 x' G.
  Proof. intros m F x0 y0 t h v S B Ht. unfold call_post. cbv zeta. unfold call_R.
    set (x := tickw x0) in *. set (y := tickw y0) in *.
    set (R := HRes (ffid F) (fcall F)).
    assert (ER : HRes (ffid (rF m F)) (fcall (rF m F)) = rh R) by (symmetry; apply rh_res; apply B). rewrite ER.
    rewrite (s_pos S).
    change (mkC (rh R) (phi m t) (inr (Some (phi m (fpos x)))) None) with (rcv m (mkC R t (inr (Some (fpos x))) None)).
    set (c := mkC R t (inr (Some (fpos x))) None).
    assert (C : cbnd 0 x c).
    { unfold cbnd, c. cbn [clo chi_blk cseq]. unfold x. cbn [tickw fpos]. split; [lia|]. split; [intros q Q; injection Q as <-; lia|intros q Q; discriminate Q]. }
    pose proof (sim_C S C) as S1.
    assert (B1 : fbnd 0 (with_C c x) (fr_call F)).
    { apply (fbnd_mono (mono_C c x)) in B. destruct B as (A1 & A2 & A3 & A4 & A5).
      split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [cbn; lia|exact A5]. }
    change (fr_call (rF m F)) with (rF m (fr_call F)).
    assert (L01 : 0 <= 1) by lia.
    apply (weaken L01) in S1. apply (fbnd_weaken L01) in B1.
    match goal with |- context [fold_left (recv_one ?R1) ?l (rF m (fr_call F), ?u)] =>
      pose proof (@sim_recvs m R l (fr_call F) (with_C c x) u S1 B1) as D end.
    match type of D with let '(_,_) := ?a in let '(_,_) := ?c0 in _ => destruct a as [G x2], c0 as [G' y2] end.
    destruct D as (-> & S2 & B2 & M2). split; [reflexivity|]. cbn [fst snd]. split; [split; [exact S2|]|exact B2].
    eapply mono_trans; [apply (mono_C c x)|exact M2]. Qed.

  (* ----- the second walk runs ahead: what a pasted callee takes of the counters ----- *)
  Lemma rF_agree0 : forall x m m' F, agree 0 x m m' -> fbnd 0 x F -> rF m' F = rF m F.
  Proof. intros x m m' F (A & B & _) (V_ & O_ & D_ & _ & _).
    assert (R : forall o, bbnd 0 x o -> rbv m' o = rbv m o).
    { intros [b s] [Hb Hs]. cbn [fst snd] in Hb, Hs. unfold rbv, Renaming.rbs. cbn [fst snd]. rewrite (B b Hb), (A s Hs). reflexivity. }
    unfold rF. f_equal; [| |apply R; exact D_].
    - apply map_ext_in. intros [v o] H. cbn [fst snd]. rewrite (R o); [reflexivity|eauto].
    - apply map_ext_in. intros [o [b s]] H. cbn [fst snd]. destruct (O_ _ _ _ H) as [Hb Hs]. cbn [fst snd] in Hb, Hs.
      unfold robj. cbn [fst snd]. rewrite (B b Hb), (A s Hs). reflexivity. Qed.
  Lemma sim_jump : forall m x y wp, sim 0 m x y -> fpos y <= fpos wp -> fnblk y <= fnblk wp -> length (fA y) <= length (fA wp) ->
    Fn (fnf x) (fnf wp) -> exists m', agree 0 x m m' /\ sim 0 m' (tickw x) (tickw (skip y wp)).
  Proof. intros m x y wp S Lp Lb Li Hf.
    assert (W : sim 1 m x y) by (apply (@weaken 0); [lia|exact S]). pose proof (sim_tick W) as T.
    set (dp := fpos wp - fpos y). set (db := fnblk wp - fnblk y). set (di := length (fA wp) - length (fA y)).
    set (m' := mkM ((Datatypes.S (fpos x), dp) :: jp m) ((fnblk x, db) :: jb m) ((length (fA x), di) :: ji m)).
    exists m'.
    assert (Ap : forall t, t <= fpos x -> phi m' t = phi m t) by (intros t Ht; unfold phi, m'; cbn [jp]; apply jmp_old; lia).
    assert (Ab : forall b, b < fnblk x -> beta m' b = beta m b) by (intros b Hb; unfold beta, m'; cbn [jb]; apply jmp_old; exact Hb).
    assert (Ai : forall i, i < length (fA x) -> iota m' i = iota m i) by (intros i Hi; unfold iota, m'; cbn [ji]; apply jmp_old; exact Hi).
    split; [split; [intros t Ht; apply Ap; lia|split; assumption]|].
    assert (Np : phi m' (Datatypes.S (fpos x)) = Datatypes.S (fpos wp)).
    { unfold phi, m'. cbn [jp]. rewrite jmp_new by lia. rewrite jmp_S by apply (s_jp S). fold (phi m (fpos x)). rewrite <- (s_pos S). unfold dp. lia. }
    assert (Nb : beta m' (fnblk x) = fnblk wp).
    { unfold beta, m'. cbn [jb]. rewrite jmp_new by lia. fold (beta m (fnblk x)). rewrite <- (s_nblk S). unfold db. lia. }
    assert (Ni : iota m' (length (fA x)) = length (fA wp)).
    { unfold iota, m'. cbn [ji]. rewrite jmp_new by lia. fold (iota m (length (fA x))). rewrite <- (s_len S). unfold di. lia. }
    assert (Rb : forall o, bbnd 0 x o -> rbv m' o = rbv m o).
    { intros [b s] [Hb Hs]. cbn [fst snd] in Hb, Hs. unfold rbv, Renaming.rbs. cbn [fst snd]. rewrite (Ab b Hb), (Ap s) by lia. reflexivity. }
    assert (Rc : forall c, cbnd 0 x c -> rcv m' c = rcv m c).
    { intros c (A & B & C). unfold rcv, Renaming.rcov. f_equal.
      - apply Ap. lia.
      - destruct (chi_blk c) as [i|[e|]]; [rewrite (Ab i B); reflexivity| |reflexivity]. cbn. rewrite Ap; [reflexivity|]. specialize (B e eq_refl). lia.
      - destruct (cseq c) as [q|]; [|reflexivity]. cbn. rewrite Ap; [reflexivity|]. specialize (C q eq_refl). lia. }
    assert (Rh : forall h, hbnd 0 x h -> rhd m' h = rhd m h).
    { intros h (A & B & C & D & E). unfold rhd, Renaming.rhold. f_equal.
      - apply Ap. lia.
      - apply Ab. exact B.
      - destruct (hborn h) as [o|] eqn:Q; [|reflexivity]. cbn [option_map]. f_equal. apply (Rb o). apply C. reflexivity.
      - apply Ai. exact D. }
    assert (Rk : forall i bl, In (i,bl) (fblk x) -> (beta m' i, bmap m' bl) = (beta m i, bmap m bl)).
    { intros i bl I. destruct (b_blk S _ _ I) as (A & B & C & D & _). rewrite (Ab i A). unfold bmap. rewrite !Ap by lia.
      destruct (bpar bl) as [q|]; [|reflexivity]. specialize (B q eq_refl). rewrite Ab by lia. reflexivity. }
    destruct T. constructor; cbn [tickw skip fpos fnf fnblk fblk fE_ fC fA fH fend fbad] in *; try assumption.
    - rewrite Np. reflexivity.
    - symmetry. exact Nb.
    - rewrite length_app, repeat_length, Ni. lia.
    - constructor; [cbn; lia|]. eapply Forall_impl; [|exact (s_jp S)]. cbn. intros. lia.
    - constructor; [cbn; lia|]. exact (s_jb S).
    - constructor; [cbn; lia|]. exact (s_ji S).
    - intros c I. destruct (s_C_ S _ I) as (c0 & I0 & E). exists c0. split; [exact I0|]. rewrite (Rc _ (b_cov S _ I0)). exact E.
    - rewrite (s_H_ S). apply map_ext_in. intros h I. symmetry. apply Rh. apply (b_hold S). exact I.
    - intros i a Ha. assert (Li0 : i < length (fA x)) by (apply nth_error_Some; congruence). rewrite (Ai i Li0).
      pose proof (s_A_ S _ Ha) as Q. rewrite nth_error_app1; [|apply nth_error_Some; congruence]. rewrite Q. f_equal. unfold rac, Renaming.racc. f_equal.
      symmetry. apply Ap. pose proof (b_acc S a (nth_error_In _ _ Ha)). lia.
    - intros j b Hj. destruct (Nat.lt_ge_cases j (length (fA y))) as [L|G].
      + rewrite nth_error_app1 in Hj by exact L. destruct (s_D S _ Hj) as [D|(i & a & -> & Q)]; [left; exact D|right]. exists i, a. split; [|exact Q].
        symmetry. apply Ai. apply nth_error_Some. congruence.
      + left. rewrite nth_error_app2 in Hj by exact G. apply nth_error_In, repeat_spec in Hj. subst b. eexists. reflexivity.
    - rewrite (s_blk S). unfold mblk. apply map_ext_in. intros [i bl] I. cbn [fst snd]. symmetry. apply Rk. exact I.
    - rewrite (s_end_ S). unfold mend. apply map_ext_in. intros [i o] I. cbn [fst snd]. destruct (b_end S _ _ I) as [A B]. rewrite (Ai i A), (Rb o B). reflexivity.
    - intros i bl I. destruct (b_blk S _ _ I) as (A & B & C & D & E & F). destruct (b_blk0 _ _ I) as (A' & B' & C' & D' & E' & _).
      repeat split; try assumption. rewrite !Ap by lia. exact F.
    - change (falt y = map (rway (phi m') (beta m') rf) (falt x)). rewrite (s_alt S). apply map_ext_in. intros r I. pose proof (b_way S _ I) as Q. destruct r; cbn [wbnd rway] in *; rewrite ?Ap, ?Ab by lia; reflexivity. Qed.

  (* ====================================================================================================================================
     the second walk is the first one as a whole, shifted: every counter by a constant, every frame number by [k]
     ==================================================================================================================================== *)
  Section Paste.
    Variable stop : stop_t.
    Variable k : nat.
    Hypothesis rf_k : forall f, rf f = f + k.
    Hypothesis Fn_k : forall a b, Fn a b <-> b = a + k.
    Hypothesis FI_all : forall a s, FI a s.
    Let LP0 (m:maps) (L:list inst) : Prop := m = m0.
    Let Site0 (g:nat) (args:list nat) : Prop := True.
    Lemma phi0 : forall t, phi m0 t = t + cp. Proof. intro t. unfold phi, jmp. cbn. lia. Qed.
    Lemma sites0 : forall st, sites Site0 st.
    Proof. intro st. apply Forall_forall. intros q _. destruct q; exact I. Qed.
    Lemma sites0_l : forall l, Forall (sites Site0) l.
    Proof. intro l. apply Forall_forall. intros q _. apply sites0. Qed.

    Lemma paste_sim : forall d, callS LP0 Site0 (call_s P dt stop d) (plain (call_s P dt stop d)) ->
      forall F A R h g b x y, sim 0 m0 x y -> b < fnblk x ->
      stp 1 m0 x (call_paste P dt stop d F A R h g b x) (call_paste P dt stop d (rF m0 F) (ren_A rh A) (rh R) h g (beta m0 b) y).
    Proof. intros d K F A R h g b x y S Hb. unfold call_paste. cbv zeta.
      change (fstack (rF m0 F)) with (fstack F).
      pose proof (sim_new S) as S1. set (xn := new_frame x) in *. set (yn := new_frame y) in *.
      assert (S1' : sim 0 m0 xn yn) by exact S1.
      change (fnf (open_blk (Some b) false (fpos xn) xn)) with (fnf xn).
      change (fnf (open_blk (Some (beta m0 b)) false (fpos yn) yn)) with (fnf yn).
      change (fpos (open_blk (Some b) false (fpos xn) xn)) with (fpos xn).
      change (fpos (open_blk (Some (beta m0 b)) false (fpos yn) yn)) with (fpos yn).
      assert (O1 : 1 <= fpos xn) by exact (s_one S1').
      assert (Ey : fpos yn = phi m0 (fpos xn)) by exact (s_pos S1').
      assert (Ei : fnblk yn = beta m0 (fnblk xn)) by exact (s_nblk S1').
      assert (So : sim 0 m0 (open_blk (Some b) false (fpos xn) xn) (open_blk (Some (beta m0 b)) false (fpos yn) yn)).
      { rewrite Ey. apply sim_open; try assumption; try lia. rewrite !phi0. lia. }
      set (i := fnblk xn) in *. set (x1 := open_blk (Some b) false (fpos xn) xn) in *. set (y1 := open_blk _ false _ yn) in *.
      set (G := new_fr P h (fnf xn) (Some R) (g :: fstack F) (i, Init.Nat.pred (fpos xn))).
      assert (EG : new_fr P h (fnf yn) (Some (rh R)) (g :: fstack F) (fnblk yn, Init.Nat.pred (fpos yn)) = rF m0 G).
      { unfold new_fr, rF, G, rbv, Renaming.rbs. cbn [ffid fty fret fvar fdefd fobj fR fstack fcall fdflt fst snd map option_map new_fr].
        rewrite rf_k, !phi0, Ei, Ey, phi0. assert (Q : fnf yn = fnf xn + k) by (apply Fn_k; exact (s_nf S1')). rewrite Q.
        replace (Init.Nat.pred (fpos xn + cp)) with (Init.Nat.pred (fpos xn) + cp) by lia. reflexivity. }
      rewrite EG, Ei.
      assert (Hi : i < fnblk x1) by (unfold i, x1; cbn; lia).
      assert (BG : fbnd 0 x1 G).
      { split; [intros ? ? []|]. split; [intros ? ? ? []|]. split; [split; [exact Hi|cbn; lia]|]. split; [cbn; lia|apply FI_all]. }
      assert (L01 : 0 <= 1) by lia.
      assert (Mx : mono x x1) by (unfold x1, xn; repeat split; cbn; try lia; apply incl_refl).
      pose proof (@sim_params m0 h i G x1 y1 (weaken L01 So) (fbnd_weaken L01 BG) Hi) as D.
      destruct (declare_params P h i G x1) as [G1 x3], (declare_params P h (beta m0 i) (rF m0 G) y1) as [G2 y3].
      destruct D as (-> & S3 & B3).
      pose proof (@sim_bind m0 A G1 (params h) x3 y3 (proj1 S3)) as S4.
      match type of S4 with stp _ _ _ ?xa ?ya => set (x4 := xa) in *; set (y4 := ya) in * end.
      assert (M4 : mono x1 x4) by (eapply mono_trans; [exact (proj2 S3)|exact (proj2 S4)]).
      assert (B4 : fbnd 1 x4 G1) by (eapply fbnd_mono; [exact (proj2 S4)|exact B3]).
      assert (Hi4 : i < fnblk x4) by (destruct M4 as (_ & Q & _); lia).
      pose proof (@body_sim LP0 Site0 _ _ K (body h) m0 i (map fst (params h)) G1 x4 y4 [] (sites0_l _) (proj1 S4) B4 Hi4 eq_refl) as C.
      destruct (walk_body P dt (call_s P dt stop d) (body h) i (map fst (params h)) G1 x4) as [G5 x5].
      rewrite (walk_plain P dt (call_s P dt stop d)) in C.
      destruct (walk_body P dt (call_s P dt stop d) (body h) (beta m0 i) (map fst (params h)) (rF m0 G1) y4) as [G6 y5].
      destruct C as (m' & Av & E & S5 & B5 & Em). cbn [fst snd] in *. unfold LP0 in Em. subst m' G6.
      assert (Hi5 : i < fnblk x5) by (destruct Av as [(_ & Q & _) _]; lia).
      pose proof (@sim_close 1 m0 x5 y5 i (le_n 1) S5 Hi5) as Sc. apply (weaken L01) in Sc.
      rewrite (s_pos Sc). change (ffid (rF m0 G5)) with (rf (ffid G5)).
      split; [apply (sim_alt (Catch i (ffid G5) None (fpos (close_blk i x5))) Sc); split; [exact Hi5|cbn; lia]|].
      eapply mono_trans; [exact Mx|]. eapply mono_trans; [exact M4|]. eapply mono_trans; [exact (proj1 Av)|]. eapply mono_trans; [apply (close_mono i)|]. repeat split; cbn; try lia; apply incl_refl. Qed.

    Lemma call_sim : forall d, callS LP0 Site0 (call_s P dt stop d) (plain (call_s P dt stop d)).
    Proof. induction d as [|d IH]; intros m F x y L v g args b _ S B Hb E; unfold LP0 in E; subst m; unfold plain;
      (destruct (find_fn P g) as [h|] eqn:Eg;
        [|cbn [call_s]; rewrite Eg; exists m0; split; [split; [apply mono_bad|repeat split]|]; split; [reflexivity|];
          split; [apply (@weaken 0); [lia|apply sim_bad; exact S]|]; split; [apply (@fbnd_weaken 0); [lia|eapply fbnd_mono; [apply mono_bad|exact B]]|reflexivity]]).
      all: assert (N : 1 <= fcall F) by apply B.
      all: destruct (@sim_pre m0 F x y h args b S B Hb) as [[Sp Mp] Pp].
      all: set (x1 := call_pre F x h args b) in *; set (y1 := call_pre (rF m0 F) y h args (beta m0 b)) in *.
      all: assert (Routes : sim 0 m0 (with_E (call_routes h (call_A F x h args) (call_R F x)) x1)
             (with_E (call_routes h (call_A (rF m0 F) y h args) (call_R (rF m0 F) y)) y1))
           by (rewrite (@call_A_rF m0 F x y h args N), (@call_R_rF m0 F x y N), (@routes_nat _ rh rh_inj rh_stat); apply sim_E; exact Sp).
      all: assert (Fin : forall xm ym, stp 1 m0 x1 xm ym ->
             let '(G1,x') := call_post F xm (fpos x) (call_R F x) h v in
             let '((G2,y'),L1) := (call_post (rF m0 F) ym (fpos y) (call_R (rF m0 F) y) h v, []) in
             exists m', adv 0 x x' m0 m' /\ G2 = rF m' G1 /\ sim 1 m' x' y' /\ fbnd 1 x' G1 /\ LP0 m' (L ++ L1)) by
           (intros xm ym [Sm Mm];
            assert (Mt : mono x (tickw xm)) by (eapply mono_trans; [exact Mp|eapply mono_trans; [exact Mm|apply mono_tick]]);
            assert (Ex : call_post F xm (fpos x) (call_R F x) h v = call_post F xm (fpos x) (call_R F xm) h v) by reflexivity;
            assert (Ey : call_post (rF m0 F) ym (fpos y) (call_R (rF m0 F) y) h v
                         = call_post (rF m0 F) ym (phi m0 (fpos x)) (call_R (rF m0 F) ym) h v) by (rewrite (s_pos S); reflexivity);
            rewrite Ex, Ey;
            assert (Pm : fpos x <= fpos xm) by (destruct Mm as (Q & _); destruct Mp as (Q' & _); lia);
            pose proof (@sim_post m0 F xm ym (fpos x) h v (sim_tick Sm)
                          (fbnd_tick (fbnd_mono (mono_trans Mp Mm) (fbnd_weaken (le_S _ _ (le_n 0)) B))) Pm) as D;
            destruct (call_post F xm (fpos x) (call_R F xm) h v) as [G1 x']; destruct (call_post (rF m0 F) ym (phi m0 (fpos x)) (call_R (rF m0 F) ym) h v) as [G2 y'];
            destruct D as (-> & Sq & Bq);
            exists m0; split; [split; [exact (mono_trans Mt (proj2 Sq))|repeat split]|];
            split; [reflexivity|]; split; [exact (proj1 Sq)|]; split; [exact Bq|reflexivity]).
      - rewrite !(@call_depth0 _ P dt stop 0), (@call_f_sig _ P dt 0 F _ v g args b h Eg), (@call_f_sig _ P dt 0 (rF m0 F) _ v g args (beta m0 b) h Eg).
        fold x1 y1. apply Fin. split; [apply (@weaken 0); [lia|exact Routes]|apply mono_E].
      - rewrite (@call_f_unf _ P dt stop d F _ v g args b h Eg), (@call_f_unf _ P dt stop d (rF m0 F) _ v g args (beta m0 b) h Eg).
        fold x1 y1. change (fstack (rF m0 F)) with (fstack F). apply Fin. destruct (stop g (fstack F)).
        + split; [apply (@weaken 0); [lia|exact Routes]|apply mono_E].
        + rewrite (@call_A_rF m0 F x y h args N), (@call_R_rF m0 F x y N).
          assert (Hb1 : b < fnblk x1) by (destruct Mp as (_ & Q & _); lia).
          exact (@paste_sim d IH F (call_A F x h args) (call_R F x) h g b x1 y1 Sp Hb1). Qed.
  End Paste.
End Sim.
End WithTable.
