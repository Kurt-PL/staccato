(** RunKinds.v -- K1, K2: the kinds of the values of a run against the static types, and their preservation by every
    statement of [Sem.exec_s] ([kinds_exec]). *)
(** K1: every holder (variable, hidden binding, cell, result) of [VRef k ..] has the static type [TRef k s].
    K2: the referent has the type [s], and the cells have the types of the leaves of their objects.
    The types of the objects are a table [O] (object -> type) that only grows.  The static types of a frame are [I] = [infer] of its body
    (the programme is the resolved one: every binding has a number of its own, so [eti] agrees with [I] throughout). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Lower Rule Wf Resolve.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Definition oty := nat -> option ty.
Definition ref_ty (s:nat) : ty := if Nat.eqb s sInt then TInt else TSt s.
(** the object part at [p] has the type that a reference to [s] is to ([sInt] is the code of the referent of a reference to an int) *)
(** ... or the reference is to an int and the part holds no reference (bytes without a reference may be seen as integers: [Sem.fits]) *)
Definition tyfits (s:nat) (t:ty) : Prop := t = ref_ty s \/ t = TSt s \/ (s = sInt /\ is_ref t = false).
Definition refers (O:oty) (l:loc) (s:nat) : Prop :=
  exists T t, O (fst l) = Some T /\ walk_path T (snd l) = Some t /\ tyfits s t.
(** a value in a holder of the static type [t].  A `%` value is typed by its kind alone: a reinterpreting cast copies it to another type; whoever
    makes a managed reference from it vouches for the type then ([Sem.vouches]) *)
Definition krefers (O:oty) (k:kd) (l:loc) (s:nat) : Prop := match k with KR => True | _ => refers O l s end.
Definition kinded (O:oty) (t:option ty) (x:val) : Prop :=
  match x with VDead => True | VRef k l _ _ => exists s, t = Some (TRef k s) /\ krefers O k l s end.
Definition ext (O O':oty) : Prop := forall o t, O o = Some t -> O' o = Some t.

(** a declaration entry: what it hides is well kinded *)
Definition dent_ok (O:oty) (I:tinfo) (d:dent) : Prop :=
  isstatn (dn d) = false /\ dtv d = tlookup (vars I) (dn d) /\ dto d = tlookup (objs I) (dn d)
  /\ (forall x, dsv d = Some x -> kinded O (tlookup (vars I) (dn d)) x)
  /\ (forall o, dso d = Some o -> exists t, tlookup (objs I) (dn d) = Some t /\ O o = Some t)
  /\ (forall t, dts d = Some t -> tlookup (sres I) (dn d) = Some t).
(** the frame *)
Record TyE (O:oty) (I:tinfo) (rt:option ty) (e:env) : Prop := {
  te_vars : forall v, tlookup (vars (eti e)) v = tlookup (vars I) v;
  te_objs : forall v, tlookup (objs (eti e)) v = tlookup (objs I) v;
  te_ert : ert e = rt;
  te_static : forall v, isstatn v = true -> in_force e v = false;
  te_ev : forall v x, In (v,x) (ev e) -> kinded O (tlookup (vars I) v) x;
  te_eo : forall v o, In (v,o) (eo e) -> exists t, tlookup (objs I) v = Some t /\ O o = Some t;
  te_decl : forall d, In d (decl e) -> dent_ok O I d;
  te_ret : forall xs i x, eret e = Some xs -> nth_error xs i = Some x -> kinded O (ret_ty rt i) x;
  (* a variable in force whose type is a struct holds no reference leaf (a declared one has the type of its first leaf; a parameter was passed a value) *)
  te_force : forall v n, in_force e v = true -> tlookup (vars I) v = Some (TSt n) -> refl_tys (TSt n) = [];
  te_sres : forall v t, tlookup (sres (eti e)) v = Some t -> tlookup (sres I) v = Some t }.
(** the heap *)
Record TyH (O:oty) (s:st) : Prop := {
  th_static : forall k, 2 + k < litid s -> O (2+k) = Some (stat_ty k);
  th_gid : O (gid s) = Some global_ty;
  th_lit : O (litid s) = Some (TSt sN);
  th_bound : forall o t, O o = Some t -> o <= nid s;
  th_ids : forall o ob, alook (objt s) o = Some ob -> o <= nid s;
  th_cell : forall o ob q x, alook (objt s) o = Some ob -> In (q,x) (cells ob) -> exists T, O o = Some T /\ kinded O (walk_path T q) x;
  th_oty : forall o t, alook (otys s) o = Some t -> O o = Some t }.

#[global] Arguments th_cell {O s} _ {o ob q x}.

(* ---------- what a declaration of the body says about [I] ---------- *)
Definition decl_ok (I:tinfo) (x:stmt) : Prop :=
  match x with
  | SDecl v t => isstatn v = false /\ tlookup (vars I) v = Some (res_ty t) /\ tlookup (objs I) v = None
  | SObj v t => isstatn v = false /\ tlookup (objs I) v = Some t /\ tlookup (vars I) v = None
  | _ => True end.
Definition body_ok (P:prog) (I:tinfo) (rt:option ty) (x:stmt) : Prop :=
  forall y, In y (st_all x) -> wf_stmt P I rt y = true /\ decl_ok I y.
Record fn_ok (P:prog) (h:fn) : Prop := {
  fo_body : forall x, In x (body h) -> body_ok P (infer P h) (ret h) x;
  fo_param : forall p, In p (params h) -> tlookup (vars (infer P h)) (fst p) = Some (snd p) /\ tlookup (objs (infer P h)) (fst p) = None
                                          /\ isstatn (fst p) = false;
  fo_sres : forall v t, tlookup (sres (frame_ti P h)) v = Some t -> tlookup (sres (infer P h)) v = Some t;
  fo_vars : forall v, tlookup (vars (frame_ti P h)) v = tlookup (vars (infer P h)) v;
  fo_objs : forall v, tlookup (objs (frame_ti P h)) v = tlookup (objs (infer P h)) v }.
Definition prog_ok (P:prog) : Prop := forall n h, find_fn P n = Some h -> fn_ok P h.

(* ====================== lists ====================== *)
Lemma alook_In : forall (A:Type) (l:list (nat*A)) k x, alook l k = Some x -> In (k,x) l.
Proof. induction l as [|[a y] r IH]; intros k x H; cbn in H; [discriminate|]. destruct (Nat.eqb_spec a k) as [->|N].
  - injection H as ->. left. reflexivity.
  - right. apply IH, H. Qed.
#[global] Arguments alook_In {A} l k {x}.
Lemma In_aset : forall (A:Type) (l:list (nat*A)) k x j y, In (j,y) (aset l k x) -> (j = k /\ y = x) \/ In (j,y) l.
Proof. induction l as [|[a z] r IH]; intros k x j y H; cbn in H.
  - destruct H as [H|[]]. injection H as <- <-. auto.
  - destruct (Nat.eqb_spec a k) as [->|N]; destruct H as [H|H].
    + injection H as <- <-. auto.
    + right. right. exact H.
    + right. left. exact H.
    + destruct (IH _ _ _ _ H) as [?|?]; [auto|right; right; assumption]. Qed.
Lemma In_adel : forall (A:Type) (l:list (nat*A)) k x, In x (adel l k) -> In x l.
Proof. induction l as [|[a z] r IH]; intros k x H; cbn in H; [exact H|]. destruct (Nat.eqb a k).
  - right. exact H.
  - destruct H as [H|H]; [left; exact H|right; exact (IH _ _ H)]. Qed.
#[global] Arguments In_adel {A} l k x.
Lemma plook_In : forall (A:Type) (l:list (fpath*A)) k x, plook l k = Some x -> In (k,x) l.
Proof. induction l as [|[a y] r IH]; intros k x H; cbn in H; [discriminate|]. destruct (peq a k) eqn:Q.
  - injection H as ->. assert (a = k). { clear - Q. revert k Q. induction a as [|n a IH]; intros [|m k] H; cbn in H; try discriminate; auto.
      apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. rewrite H1, (IH _ H2). reflexivity. }
    subst. left. reflexivity.
  - right. apply IH, H. Qed.
#[global] Arguments plook_In {A} l k {x}.
Lemma In_pset : forall (A:Type) (l:list (fpath*A)) k x j y, In (j,y) (pset l k x) -> (j = k /\ y = x) \/ In (j,y) l.
Proof. induction l as [|[a z] r IH]; intros k x j y H; cbn [pset] in H.
  - destruct H as [H|[]]. injection H as <- <-. auto.
  - destruct (peq a k) eqn:Q; destruct H as [H|H].
    + injection H as <- <-. left. split; [|reflexivity].
      clear - Q. revert k Q. induction a as [|n a IH]; intros [|m k] H; cbn in H; try discriminate; auto.
      apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. rewrite H1, (IH _ H2). reflexivity.
    + right. right. exact H.
    + right. left. exact H.
    + destruct (IH _ _ _ _ H) as [?|?]; [auto|right; right; assumption]. Qed.
Lemma In_pdel : forall (A:Type) (l:list (fpath*A)) k x, In x (pdel l k) -> In x l.
Proof. induction l as [|[a z] r IH]; intros k x H; cbn [pdel] in H; [exact H|]. destruct (peq a k).
  - right. exact H.
  - destruct H as [H|H]; [left; exact H|right; exact (IH _ _ H)]. Qed.
#[global] Arguments In_pdel {A} l k x.

(* ====================== types ====================== *)
Lemma ext_refl : forall O, ext O O. Proof. intros O o t H. exact H. Qed.
Lemma ext_trans : forall a b c, ext a b -> ext b c -> ext a c. Proof. intros a b c H K o t X. apply K, H, X. Qed.
Lemma refers_ext : forall O O' l s, ext O O' -> refers O l s -> refers O' l s.
Proof. intros O O' l s E (T & t & A & B & C). exists T, t. split; [apply E, A|]. auto. Qed.
#[global] Arguments refers_ext {O O' l s}.
Lemma kinded_ext : forall O O' t x, ext O O' -> kinded O t x -> kinded O' t x.
Proof. intros O O' t [|k l lam f] E H; [exact Logic.I|]. destruct H as (s & A & B). exists s. split; [exact A|]. destruct k; try exact Logic.I; exact (refers_ext E B). Qed.
#[global] Arguments kinded_ext {O O' t x}.
Lemma dent_ext : forall O O' I d, ext O O' -> dent_ok O I d -> dent_ok O' I d.
Proof. intros O O' I d E (A & B & C & D & F & G). repeat split; auto.
  - intros x H. exact (kinded_ext E (D _ H)).
  - intros o H. destruct (F _ H) as (t & P & Q). exists t. split; [exact P|apply E, Q]. Qed.
#[global] Arguments dent_ext {O O' I d}.
Lemma TyE_ext : forall O O' I rt e, ext O O' -> TyE O I rt e -> TyE O' I rt e.
Proof. intros O O' I rt e E [A B C D F G H J W Sr]. constructor; auto.
  - intros v x K. exact (kinded_ext E (F _ _ K)).
  - intros v o K. destruct (G _ _ K) as (t & P & Q). exists t. split; [exact P|apply E, Q].
  - intros d K. exact (dent_ext E (H _ K)).
  - intros xs i x K N. exact (kinded_ext E (J _ _ _ K N)). Qed.
#[global] Arguments TyE_ext {O O' I rt e}.

Lemma ty_eqb_eq : forall a b, ty_eqb a b = true -> a = b.
Proof. intros [|s|k s] [|s'|k' s'] H; cbn in H; try discriminate; auto.
  - apply Nat.eqb_eq in H. congruence.
  - apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H2. destruct k, k'; try discriminate; congruence. Qed.
Lemma ty_eqb_refl : forall a, ty_eqb a a = true.
Proof. intros [|s|k s]; cbn; auto using Nat.eqb_refl. rewrite Nat.eqb_refl. destruct k; reflexivity. Qed.
Lemma asg_some : forall a b, asg a b = true -> exists x y, a = Some x /\ b = Some y /\ ty_assignable x y = true.
Proof. intros [x|] [y|] H; try discriminate. exists x, y. auto. Qed.
(** a value moves to a holder that may take it *)
Lemma conv_kinded : forall O a b x, kinded O (Some a) x -> ty_assignable a b = true -> kinded O (Some b) (conv (tkind (Some b)) x).
Proof. intros O a b [|k l lam f] H A.
  - destruct b; cbn; exact Logic.I.
  - destruct H as (s & Q & R). injection Q as ->. unfold ty_assignable in A. apply orb_prop in A as [A|A].
    + apply ty_eqb_eq in A. subst b. cbn [tkind conv].
      replace (kd_decays k k) with false by (destruct k; reflexivity). exists s. auto.
    + destruct b as [|n|k' t]; try discriminate. apply andb_prop in A as [A1 A2]. apply Nat.eqb_eq in A1. subst t.
      cbn [tkind conv]. rewrite A2. exists s. split; [reflexivity|]. destruct k, k'; try discriminate A2; try exact Logic.I; exact R. Qed.
#[global] Arguments conv_kinded {O a b x}.
Lemma conv_same : forall O b x, kinded O (Some b) x -> kinded O (Some b) (conv (tkind (Some b)) x).
Proof. intros. apply (@conv_kinded O b b x); [assumption|]. unfold ty_assignable. rewrite ty_eqb_refl. reflexivity. Qed.
#[global] Arguments conv_same {O b x}.

(* ---------- typing tables ---------- *)
Lemma tlookup_tput : forall l v o u, tlookup (tput l v o) u = if Nat.eqb v u then o else tlookup l u.
Proof. induction l as [|[a t] r IH]; intros v o u.
  - destruct o as [t|]; cbn [tput tlookup]; destruct (Nat.eqb v u); reflexivity.
  - cbn [tput]. destruct (Nat.eqb_spec a v) as [->|N].
    + destruct o as [t'|]; [|rewrite IH]; cbn [tlookup]; destruct (Nat.eqb v u); reflexivity.
    + cbn [tlookup]. rewrite IH. destruct (Nat.eqb_spec a u) as [->|M]; [|reflexivity].
      destruct (Nat.eqb_spec v u); [congruence|reflexivity]. Qed.

(* ====================== places ====================== *)
Definition hsame (s s':st) : Prop := objt s' = objt s /\ nid s' = nid s /\ gid s' = gid s /\ litid s' = litid s /\ otys s' = otys s.
Lemma hsame_refl : forall s, hsame s s. Proof. repeat split. Qed.
Lemma hsame_trans : forall a b c, hsame a b -> hsame b c -> hsame a c.
Proof. intros a b c (A & B & C & D & D') (E & F & G & H & H'). repeat split; congruence. Qed.
(** cells only go away, objects stay *)
Definition csub (s s':st) : Prop :=
  nid s' = nid s /\ gid s' = gid s /\ litid s' = litid s /\ otys s' = otys s /\
  forall o ob', alook (objt s') o = Some ob' -> exists ob, alook (objt s) o = Some ob /\ incl (cells ob') (cells ob).
Lemma hsame_csub : forall s s', hsame s s' -> csub s s'.
Proof. intros s s' (A & B & C & D & D'). repeat split; auto. intros o ob H. rewrite A in H. exists ob. split; [exact H|apply incl_refl]. Qed.
#[global] Arguments hsame_csub {s s'}.
Lemma csub_trans : forall a b c, csub a b -> csub b c -> csub a c.
Proof. intros a b c (A & B & C & D' & D) (E & F & G & H' & H). split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
  intros o ob K. destruct (H _ _ K) as (ob1 & K1 & I1). destruct (D _ _ K1) as (ob0 & K0 & I0). exists ob0. split; [exact K0|exact (incl_tran I1 I0)]. Qed.
Lemma TyH_csub : forall O s s', csub s s' -> TyH O s -> TyH O s'.
Proof. intros O s s' (A & B & C & D' & D) [S G L Bd Id Ce Ot]. constructor; rewrite ?A, ?B, ?C, ?D'; auto.
  - intros o ob H. destruct (D _ _ H) as (ob0 & K & _). exact (Id _ _ K).
  - intros o ob q x H J. destruct (D _ _ H) as (ob0 & K & Ic). exact (Ce _ _ _ _ K (Ic _ J)). Qed.
#[global] Arguments TyH_csub {O s s'}.
Lemma TyH_hsame : forall O s s', hsame s s' -> TyH O s -> TyH O s'.
Proof. intros O s s' H. apply TyH_csub, hsame_csub, H. Qed.
#[global] Arguments TyH_hsame {O s s'}.

Lemma alook_aset_ : forall (A:Type) (l:list (nat*A)) k x j, alook (aset l k x) j = if Nat.eqb k j then Some x else alook l j.
Proof. intros A l k x j. induction l as [|[a y] r IH]; cbn [aset alook].
  - destruct (Nat.eqb k j); reflexivity.
  - destruct (Nat.eqb_spec a k) as [->|N]; cbn [alook].
    + destruct (Nat.eqb k j); reflexivity.
    + rewrite IH. destruct (Nat.eqb_spec a j) as [->|M]; [|reflexivity].
      destruct (Nat.eqb_spec k j); [congruence|reflexivity]. Qed.
(** an object is changed *)
Lemma csub_modobj : forall i f s s', modobj i f s = (Some tt, s') -> (forall ob, incl (cells (f ob)) (cells ob)) -> csub s s'.
Proof. intros i f s s' H F. unfold modobj in H. destruct (alook (objt s) i) as [ob|] eqn:E; [|discriminate]. injection H as <-.
  repeat split. intros o ob' K. cbn [objt] in K. rewrite alook_aset_ in K. destruct (Nat.eqb_spec i o) as [<-|N].
  - injection K as <-. exists ob. split; [exact E|apply F].
  - exists ob'. split; [exact K|apply incl_refl]. Qed.
Lemma csub_kill : forall i s u s', kill i s = (Some u, s') -> csub s s'.
Proof. intros i s [] s' H. eapply csub_modobj; [exact H|]. intro ob. apply incl_refl. Qed.
#[global] Arguments csub_kill i s {u s'}.

(** the dereference *)
Lemma walk_app : forall p q t, walk_path t (p ++ q) = match walk_path t p with Some a => walk_path a q | None => None end.
Proof. induction p as [|f r IH]; intros q t; [reflexivity|]. cbn [app walk_path]. destruct t as [|n|k n]; try reflexivity.
  destruct (field_ty n f); [apply IH|reflexivity]. Qed.
(** the type found is the static one, except that a whole int may be held in an object of the int's code *)
Definition tsim (t t':ty) : Prop := t' = t \/ (t = TInt /\ is_ref t' = false).
Definition at_ty (O:oty) (l:loc) (t:ty) : Prop := exists T t', O (fst l) = Some T /\ walk_path T (snd l) = Some t' /\ tsim t t'.
Lemma thru_typed : forall O k0 s0 x p s r s' t,
  kinded O (Some (TRef k0 s0)) x -> thru x p s = (Some r, s') ->
  (if Nat.eqb s0 sInt then match p with [] => Some TInt | _ => None end else walk_path (TSt s0) p) = Some t ->
  s' = s /\ at_ty O (fst (fst r)) t /\ exists k o p0 lam f, x = VRef k (o,p0) lam f /\ k <> KR /\ r = ((o, p0 ++ p), lam, f).
Proof. intros O k0 s0 x p s r s' t K H W. destruct x as [|k [o p0] lam f]; cbn [thru] in H; [discriminate|].
  assert (Nk : k <> KR) by (destruct k; [discriminate..|unfold mabort in H; discriminate]).
  assert (H' : (ob <- getobj o ;; if alive ob then mret ((o, p0 ++ p), lam, f) else deadderef) s = (Some r, s')) by (destruct k; try exact H; contradiction).
  clear H. unfold mbind, getobj, mret, deadderef in H'. destruct (alook (objt s) o) as [ob|]; [|discriminate].
  destruct (alive ob); [|discriminate]. injection H' as <- <-. split; [reflexivity|]. split.
  - destruct K as (s1 & Q & R). injection Q as -> ->.
    assert (R' : refers O (o,p0) s1) by (destruct k; try exact R; contradiction). destruct R' as (T & t0 & A & B & C). cbn [fst snd] in *.
    unfold at_ty. cbn [fst snd]. exists T. unfold tyfits, ref_ty in C. destruct (Nat.eqb_spec s1 sInt) as [->|Ns].
    + destruct p; [|discriminate]. injection W as <-. rewrite app_nil_r. exists t0. split; [exact A|]. split; [exact B|].
      destruct C as [->|[->|[_ C]]]; [left; reflexivity|right; split; [reflexivity|exact is_ref_int]|right; auto].
    + assert (t0 = TSt s1) by (destruct C as [C|[C|[C _]]]; [exact C|exact C|contradiction]). subst t0. exists t. rewrite walk_app, B. split; [exact A|]. split; [exact W|left; reflexivity].
  - exists k, o, p0, lam, f. auto. Qed.
#[global] Arguments thru_typed {O k0 s0 x p s r s' t}.

Lemma rd_spec_ : forall e v s x e' s', rd e v false s = (Some (x,e'), s') -> alook (ev e) v = Some x /\ x <> VDead /\ e' = e /\ hsame s s'.
Proof. intros e v s x e' s' H. unfold rd in H. destruct (alook (ev e) v) as [[|k l lam f]|]; try (unfold mabort in H; discriminate).
  unfold mbind, tick, add_use, mmod, mret in H. cbn beta iota zeta in H. injection H as <- <- <-. split; [reflexivity|]. split; [discriminate|].
  split; [reflexivity|]. repeat split. Qed.
(** resolving a place changes no object *)
Lemma res_old_hsame : forall e pl s r s', res_old e pl s = (Some r, s') -> hsame s s'.
Proof. intros e. induction pl as [n p|v p|c IH p]; intros s r s' H; cbn [res_old] in H.
  - destruct (in_force e n).
    + destruct (alook (eo e) n); [unfold mret in H; injection H as _ <-; apply hsame_refl|unfold mabort in H; discriminate].
    + destruct (isstatn n); [|unfold mabort in H; discriminate]. unfold mbind, mget, mret, mabort in H.
      destruct (Nat.ltb (stid n) (litid s)); [injection H as _ <-; apply hsame_refl|discriminate].
  - unfold mbind in H. destruct (rd e v false s) as [[[x e1]|] s1] eqn:R; [|discriminate]. apply rd_spec_ in R as (_ & _ & _ & K).
    cbn [fst] in H. destruct x as [|k [o p0] lam f]; cbn [thru] in H; [discriminate|].
    destruct k; try (unfold mabort in H; discriminate); unfold mbind, getobj, deadderef, mret in H;
      destruct (alook (objt s1) o) as [ob|]; try discriminate; destruct (alive ob); try discriminate; injection H as _ <-; exact K.
  - unfold mbind at 1 in H. destruct (res_old e c s) as [[r1|] s1] eqn:R; [|discriminate]. pose proof (IH _ _ _ R) as K.
    unfold mbind at 1, getobj in H. destruct (alook (objt s1) (fst (fst (fst r1)))) as [ob|]; [|discriminate].
    destruct (negb (alive ob)); [unfold deadderef in H; discriminate|]. destruct (plook (cells ob) (snd (fst (fst r1)))) as [[|k [o p0] lam f]|];
      try (unfold mabort in H; discriminate).
    unfold mbind, tick, add_use, mmod, mret in H. cbn beta iota zeta in H. cbn [thru vkind vlam isX] in H.
    destruct k; try (unfold mabort in H; discriminate); unfold mbind, getobj, deadderef, mret in H; cbn [objt] in H;
      destruct (alook (objt s1) o) as [ob'|]; try discriminate; destruct (alive ob'); try discriminate; injection H as _ <-;
      (eapply hsame_trans; [exact K|repeat split]). Qed.
#[global] Arguments res_old_hsame {e} pl s r {s'}.

(** the place typing lemma: a place that resolves designates a part of the type [place_ty] *)
Lemma res_typed : forall O I rt e, TyE O I rt e -> forall pl s r s' t,
  TyH O s -> res_old e pl s = (Some r, s') -> place_ty I pl = Some t -> at_ty O (fst (fst r)) t.
Proof. intros O I rt e E. induction pl as [n p|v p|c IH p]; intros s r s' t Hp H W.
  - cbn [res_old] in H. cbn [place_ty] in W. destruct (in_force e n) eqn:F.
    + destruct (alook (eo e) n) as [oid|] eqn:Q; [|unfold mabort in H; discriminate]. unfold mret in H. injection H as <- _.
      assert (Ns : isstatn n = false). { destruct (isstatn n) eqn:Z; [|reflexivity]. rewrite (te_static E _ Z) in F. discriminate. }
      rewrite Ns in W. destruct (te_eo E _ _ (alook_In _ _ Q)) as (T & A & B). rewrite A in W.
      exists T, t. cbn [fst snd]. split; [exact B|]. split; [exact W|left; reflexivity].
    + destruct (isstatn n) eqn:Z; [|unfold mabort in H; discriminate]. unfold mbind, mget, mret, mabort in H.
      destruct (Nat.ltb_spec (stid n) (litid s)) as [L|L]; [|discriminate]. injection H as <- _.
      exists (stat_ty (statk n)), t. cbn [fst snd]. split; [exact (th_static Hp L)|]. split; [exact W|left; reflexivity].
  - cbn [res_old] in H. unfold mbind in H. destruct (rd e v false s) as [[[x e1]|] s1] eqn:R; [|discriminate]. apply rd_spec_ in R as (Hv & _ & _ & _).
    cbn [fst] in H. cbn [place_ty] in W. destruct (tlookup (vars I) v) as [[|n|k0 s0]|] eqn:Tv; try discriminate.
    pose proof (te_ev E _ _ (alook_In _ _ Hv)) as K. rewrite Tv in K.
    exact (proj1 (proj2 (thru_typed K H W))).
  - cbn [res_old] in H. unfold mbind at 1 in H. destruct (res_old e c s) as [[r1|] s1] eqn:R; [|discriminate].
    cbn [place_ty] in W. destruct (place_ty I c) as [[|n|k0 s0]|] eqn:Tc; try discriminate.
    pose proof (res_old_hsame _ _ _ R) as K1. destruct (IH _ _ _ _ Hp R eq_refl) as (T1 & t1 & A1 & B1 & C1).
    assert (t1 = TRef k0 s0) by (destruct C1 as [C1|[C1 _]]; [exact C1|discriminate]). subst t1.
    unfold mbind at 1, getobj in H. destruct (alook (objt s1) (fst (fst (fst r1)))) as [ob|] eqn:Ob; [|discriminate].
    destruct (negb (alive ob)); [unfold deadderef in H; discriminate|]. destruct (plook (cells ob) (snd (fst (fst r1)))) as [x|] eqn:Pl; [|unfold mabort in H; discriminate].
    destruct x as [|k l lam f]; [unfold mabort in H; discriminate|].
    unfold mbind, tick, add_use, mmod, mret in H. cbn beta iota zeta in H.
    match type of H with context [thru ?x ?q ?st] => destruct (thru x q st) as [[r2|] s2] eqn:Th; [|discriminate] end.
    injection H as <- _. cbn [fst].
    assert (Ob0 : alook (objt s) (fst (fst (fst r1))) = Some ob) by (destruct K1 as (Q & _); rewrite <- Q; exact Ob).
    destruct (th_cell Hp Ob0 (plook_In _ _ Pl)) as (T2 & A2 & B2). assert (T2 = T1) by congruence. subst T2. rewrite B1 in B2.
    exact (proj1 (proj2 (thru_typed B2 Th W))). Qed.
#[global] Arguments res_typed {O I rt e} _ {pl s r s' t}.

(** the choices of elements change neither the heap nor the type *)
Lemma elems_hsame : forall p s q s1, elems p s = (Some q, s1) -> hsame s s1 /\ psim p q.
Proof. intros p s q s1 H. split; [|exact (elems_psim _ _ H)]. revert s q s1 H. induction p as [|f r IH]; intros s q s1 H; cbn [elems] in H.
  - unfold mret in H. injection H as _ <-. apply hsame_refl.
  - destruct (Nat.eqb f fE).
    + unfold mbind in H. destruct (choose_any s) as [[i|] s2] eqn:C; [|discriminate]. destruct (elems r s2) as [[r'|] s3] eqn:R; [|discriminate].
      unfold mret in H. injection H as _ <-. apply (hsame_trans (b:=s2)); [|exact (IH _ _ _ R)].
      unfold choose_any in C. destruct (ch s); injection C as _ <-; repeat split.
    + unfold mbind in H. destruct (elems r s) as [[r'|] s2] eqn:R; [|discriminate]. unfold mret in H. injection H as _ <-. exact (IH _ _ _ R). Qed.
#[global] Arguments elems_hsame p s {q s1}.
Lemma place_ty_elems : forall I pl s q s1, elems_pl pl s = (Some q, s1) -> hsame s s1 /\ place_ty I q = place_ty I pl.
Proof. intros I. induction pl as [n p|v p|c IH p]; intros s q s1 H; cbn [elems_pl] in H; unfold mbind in H.
  - destruct (elems p s) as [[p'|] s2] eqn:R; [|discriminate]. unfold mret in H. injection H as <- <-.
    destruct (elems_hsame _ _ R) as (K & S). split; [exact K|]. cbn [place_ty]. destruct (isstatn n); [symmetry; apply walk_path_psim, S|].
    destruct (tlookup (objs I) n); [symmetry; apply walk_path_psim, S|reflexivity].
  - destruct (elems p s) as [[p'|] s2] eqn:R; [|discriminate]. unfold mret in H. injection H as <- <-.
    destruct (elems_hsame _ _ R) as (K & S). split; [exact K|]. cbn [place_ty]. destruct (tlookup (vars I) v) as [[|n|k n]|]; try reflexivity.
    destruct (Nat.eqb n sInt); [destruct p, p'; cbn in S; try contradiction; reflexivity|symmetry; apply walk_path_psim, S].
  - destruct (elems_pl c s) as [[c'|] s2] eqn:Rc; [|discriminate]. destruct (elems p s2) as [[p'|] s3] eqn:R; [|discriminate].
    unfold mret in H. injection H as <- <-. destruct (IH _ _ _ Rc) as (K & Ec). destruct (elems_hsame _ _ R) as (K' & S).
    split; [exact (hsame_trans K K')|]. cbn [place_ty]. rewrite Ec. destruct (place_ty I c) as [[|n|k n]|]; try reflexivity.
    destruct (Nat.eqb n sInt); [destruct p, p'; cbn in S; try contradiction; reflexivity|symmetry; apply walk_path_psim, S]. Qed.
#[global] Arguments place_ty_elems I pl s {q s1}.
Lemma res_full : forall O I rt e pl s r s' t, TyE O I rt e -> TyH O s -> res e pl s = (Some r, s') -> place_ty I pl = Some t ->
  hsame s s' /\ at_ty O (fst (fst r)) t.
Proof. intros O I rt e pl s r s' t E Hp H W. unfold res, mbind in H. destruct (elems_pl pl s) as [[q|] s1] eqn:El; [|discriminate].
  destruct (place_ty_elems I _ _ El) as (K1 & Q). rewrite <- Q in W.
  split; [exact (hsame_trans K1 (res_old_hsame _ _ _ H))|]. exact (res_typed E (TyH_hsame K1 Hp) H W). Qed.
#[global] Arguments res_full {O I rt e pl s r s' t}.
Lemma res_hsame : forall e pl s r s', res e pl s = (Some r, s') -> hsame s s'.
Proof. intros e pl s r s' H. unfold res, mbind in H. destruct (elems_pl pl s) as [[q|] s1] eqn:El; [|discriminate].
  destruct (place_ty_elems (mkTI [] [] []) _ _ El) as (K1 & _). exact (hsame_trans K1 (res_old_hsame _ _ _ H)). Qed.
#[global] Arguments res_hsame {e} pl s r {s'}.
Lemma ety_place : forall O I rt e, TyE O I rt e -> forall pl, ety e pl = place_ty I pl.
Proof. intros O I rt e E.
  assert (P : forall pl, place_ty (eti e) pl = place_ty I pl).
  { induction pl as [n p|v p|c IH p]; cbn [place_ty]; rewrite ?(te_objs E), ?(te_vars E), ?IH; reflexivity. }
  induction pl as [n p|v p|c IH p]; cbn [ety].
  - destruct (in_force e n) eqn:F; [|apply P]. cbn [place_ty]. destruct (isstatn n) eqn:Z; [rewrite (te_static E _ Z) in F; discriminate|].
    rewrite (te_objs E). reflexivity.
  - apply P.
  - rewrite IH. reflexivity. Qed.
#[global] Arguments ety_place {O I rt e}.

(* ====================== the frame ====================== *)
Lemma in_force_set_ : forall e v x o, in_force e v = true -> in_force (env_set e v x) o = in_force e o.
Proof. intros e v x o F. unfold in_force, env_set, in_decl in *. cbn [ev eo decl]. rewrite alook_aset_.
  destruct (Nat.eqb_spec v o) as [->|]; [|reflexivity].
  destruct (existsb (fun d => Nat.eqb (dn d) o) (decl e)); [reflexivity|]. cbn [orb] in *. symmetry. exact F. Qed.
Lemma bound_force : forall e v x, alook (ev e) v = Some x -> in_force e v = true.
Proof. intros e v x H. unfold in_force. rewrite H. destruct (in_decl e v); reflexivity. Qed.
Lemma TyE_set : forall O I rt e v x, TyE O I rt e -> in_force e v = true -> kinded O (tlookup (vars I) v) x -> TyE O I rt (env_set e v x).
Proof. intros O I rt e v x [A B C D F G H J W Sr] Fc K. constructor; auto.
  3: { intros u n U. rewrite (@in_force_set_ e v x u Fc) in U. exact (W u n U). }
  - intros u U. rewrite (@in_force_set_ e v x u Fc). auto.
  - intros u y In_. cbn [env_set ev] in In_. apply In_aset in In_ as [[-> ->]|In_]; [exact K|exact (F _ _ In_)]. Qed.
Lemma define_typed : forall O I rt e v x s e' s' b, TyE O I rt e -> define e v x s = (Some e', s') ->
  tlookup (vars I) v = Some b -> kinded O (Some b) (conv (tkind (Some b)) x) -> s' = s /\ TyE O I rt e'.
Proof. intros O I rt e v x s e' s' b E H V K. unfold define in H. destruct (in_force e v) eqn:F; [|unfold mabort in H; discriminate].
  unfold mret in H. injection H as <- <-. split; [reflexivity|]. apply TyE_set; [exact E|exact F|].
  unfold vtk. rewrite (te_vars E), V. exact K. Qed.
#[global] Arguments define_typed {O I rt e v x s e' s' b}.
(** reading a variable, the value converted to the kind [tk] *)
Lemma rdt_typed : forall O I rt e w tk s xe s', TyE O I rt e -> rdt e w tk s = (Some xe, s') ->
  exists x, alook (ev e) w = Some x /\ x <> VDead /\ kinded O (tlookup (vars I) w) x /\ fst xe = conv tk x
    /\ TyE O I rt (snd xe) /\ hsame s s'.
Proof. intros O I rt e w tk s xe s' E H. unfold rdt in H. destruct (alook (ev e) w) as [x|] eqn:Hw; [|unfold mabort in H; discriminate].
  destruct x as [|k l lam f]; [unfold mabort in H; discriminate|]. exists (VRef k l lam f).
  unfold mbind, tick, add_use, mmod, mret in H. cbn beta iota zeta in H. injection H as <- <-.
  split; [reflexivity|]. split; [discriminate|]. split; [exact (te_ev E _ _ (alook_In _ _ Hw))|]. split; [reflexivity|].
  split; [|repeat split]. cbn [snd]. change (is_transfer k tk) with (xfer tk (VRef k l lam f)). destruct (xfer tk (VRef k l lam f)); [|exact E].
  exact (@TyE_set O I rt e w VDead E (bound_force _ _ Hw) Logic.I). Qed.
#[global] Arguments rdt_typed {O I rt e w tk s xe s'}.
Lemma forallb_nth : forall (f:nat*ty->bool) vs ts j v, length vs <= length ts -> forallb f (combine vs ts) = true -> nth_error vs j = Some v ->
  exists t, nth_error ts j = Some t /\ f (v,t) = true.
Proof. intros f vs. induction vs as [|a r IH]; intros [|t ts] j v L F N; try (destruct j; discriminate N); [cbn in L; lia|].
  cbn [combine forallb] in F. apply andb_prop in F as [F0 F]. destruct j as [|j]; cbn [nth_error] in *.
  - injection N as <-. exists t. auto.
  - apply (IH ts j v); [cbn in L; lia|exact F|exact N]. Qed.
(** [return]: every leaf is read and has the type of its leaf of the result *)
Lemma rdrets_typed : forall O I rt vs i e s ys s', TyE O I rt e ->
  (forall j u, nth_error vs j = Some u -> exists t, ret_ty rt (i+j) = Some t /\ asg (tlookup (vars I) u) (Some t) = true) ->
  rdrets e i vs s = (Some ys, s') ->
  TyE O I rt (snd ys) /\ hsame s s' /\ (forall j x, nth_error (fst ys) j = Some x -> kinded O (ret_ty rt (i+j)) x).
Proof. intros O I rt. induction vs as [|v r IH]; intros i e s ys s' E W H; cbn [rdrets] in H.
  - unfold mret in H. injection H as <- <-. cbn [fst snd]. split; [exact E|]. split; [repeat split|]. intros [|j] x N; discriminate N.
  - unfold mbind at 1 in H. destruct (rdt e v (tkind (ret_ty (ert e) i)) s) as [[xe|] s1] eqn:R; [|discriminate].
    destruct (rdt_typed E R) as (x & _ & Nd & Kx & Fx & E1 & K1).
    destruct (W 0 v eq_refl) as (t & Rt & As). rewrite Nat.add_0_r in Rt. destruct (asg_some _ _ As) as (a & b & Va & Tb & Ab). injection Tb as <-.
    rewrite Va in Kx. rewrite (te_ert E), Rt in Fx. pose proof (conv_kinded Kx Ab) as Kr. rewrite <- Fx in Kr.
    unfold mbind at 1 in H. destruct (rdrets (snd xe) (S i) r s1) as [[yr|] s2] eqn:R2; [|discriminate].
    unfold mret in H. injection H as <- <-. cbn [fst snd].
    destruct (IH (S i) (snd xe) s1 yr s2 E1) as (E2 & K2 & Ks); [|exact R2|].
    { intros j u N. destruct (W (S j) u N) as (t' & Q). rewrite Nat.add_succ_r in Q. exists t'. exact Q. }
    split; [exact E2|]. split; [exact (hsame_trans K1 K2)|]. intros [|j] y N; cbn [nth_error] in N.
    + injection N as <-. rewrite Nat.add_0_r, Rt. exact Kr.
    + rewrite Nat.add_succ_r. exact (Ks j y N). Qed.
(** the receivers of a call take the leaves *)
Lemma recvs_typed : forall O I rt rl xs rs i e s e' s', TyE O I rt e ->
  (forall j u, nth_error xs j = Some u -> exists t, ret_ty rl (i+j) = Some t /\ asg (Some t) (tlookup (vars I) u) = true) ->
  (forall j x, nth_error rs j = Some x -> kinded O (ret_ty rl (i+j)) x) ->
  recvs e xs rs s = (Some e', s') -> s' = s /\ TyE O I rt e'.
Proof. intros O I rt rl. induction xs as [|v r IH]; intros rs i e s e' s' E W K H.
  - cbn [recvs] in H. unfold mret in H. injection H as <- <-. auto.
  - destruct rs as [|y rr]; cbn [recvs] in H; [unfold mret in H; injection H as <- <-; auto|].
    unfold mbind in H. destruct (define e v y s) as [[e2|] s1] eqn:D; [|discriminate].
    destruct (W 0 v eq_refl) as (t & Rt & As). rewrite Nat.add_0_r in Rt. destruct (asg_some _ _ As) as (a & b & Ra & Vv & Ab). injection Ra as <-.
    pose proof (K 0 y eq_refl) as Ky. rewrite Nat.add_0_r, Rt in Ky. pose proof (conv_kinded Ky Ab) as Kd.
    destruct (define_typed E D Vv Kd) as (-> & E2).
    apply (IH rr (S i) e2 s e' s' E2); [| |exact H].
    + intros j u N. destruct (W (S j) u N) as (t' & Q). rewrite Nat.add_succ_r in Q. exists t'. exact Q.
    + intros j x N. pose proof (K (S j) x N) as Q. rewrite Nat.add_succ_r in Q. exact Q. Qed.

(* ---------- leaving a scope ---------- *)
Lemma restore_In : forall (A:Type) (l:list (nat*A)) k o j y, In (j,y) (restore l k o) -> (j = k /\ o = Some y) \/ In (j,y) l.
Proof. intros A l k [x|] j y H; cbn [restore] in H.
  - apply In_aset in H as [[-> ->]|H]; auto.
  - right. exact (In_adel _ _ _ H). Qed.
Lemma existsb_dn : forall l o, existsb (fun d => Nat.eqb (dn d) o) l = true -> exists d, In d l /\ dn d = o.
Proof. intros l o H. apply existsb_exists in H as (d & A & B). apply Nat.eqb_eq in B. eauto. Qed.
Lemma alook_adel_ne : forall (A:Type) (l:list (nat*A)) k j, k <> j -> alook (adel l k) j = alook l j.
Proof. intros A l k j N. induction l as [|[a z] r IH]; [reflexivity|]. cbn [adel alook]. destruct (Nat.eqb_spec a k) as [->|M].
  - destruct (Nat.eqb_spec k j); [contradiction|reflexivity].
  - cbn [alook]. destruct (Nat.eqb a j); [reflexivity|exact IH]. Qed.
Lemma restore_look : forall (A:Type) (l:list (nat*A)) k o j, k <> j -> alook (restore l k o) j = alook l j.
Proof. intros A l k [x|] j N; cbn [restore]; [rewrite alook_aset_; destruct (Nat.eqb_spec k j); [contradiction|reflexivity]|apply alook_adel_ne, N]. Qed.
Lemma static_false : forall (e e':env) n, (forall v, isstatn v = true -> in_force e v = false) -> isstatn n = false ->
  (forall v, v <> n -> in_force e' v = true -> in_force e v = true) -> forall v, isstatn v = true -> in_force e' v = false.
Proof. intros e e' n S N H v V. destruct (in_force e' v) eqn:F; [|reflexivity]. assert (v <> n) by (intro; subst; congruence).
  pose proof (H v H0 F) as Q. rewrite (S v V) in Q. discriminate Q. Qed.
Lemma unbind_force : forall e d v, In d (decl e) -> in_force (unbind e d) v = true -> in_force e v = true.
Proof. intros e d v Id H. destruct (Nat.eq_dec (dn d) v) as [<-|N].
  - unfold in_force, in_decl. replace (existsb (fun d0 => Nat.eqb (dn d0) (dn d)) (decl e)) with true; [reflexivity|].
    symmetry. apply existsb_exists. exists d. split; [exact Id|apply Nat.eqb_refl].
  - unfold in_force, in_decl, unbind in *. cbn [ev eo decl] in H. rewrite !restore_look in H by exact N. exact H. Qed.
Lemma TyE_unbind : forall O I rt e d, In d (decl e) -> TyE O I rt e -> dent_ok O I d -> TyE O I rt (unbind e d).
Proof. intros O I rt e d Id [A B C D F G H J W Sr] (Ns & Tv & To & Sv & So & Ss). constructor; unfold unbind; cbn [eti ert ev eo decl eret ewhy ti_put vars objs sres]; auto.
  - intro v. rewrite tlookup_tput. destruct (Nat.eqb_spec (dn d) v) as [<-|]; [exact Tv|apply A].
  - intro v. rewrite tlookup_tput. destruct (Nat.eqb_spec (dn d) v) as [<-|]; [exact To|apply B].
  - apply static_false with (e:=e) (n:=dn d); [exact D|exact Ns|]. intros v N. unfold in_force, in_decl. cbn [ev eo decl].
    rewrite !restore_look by auto. auto.
  - intros v x K. apply restore_In in K as [[-> K]|K]; [exact (Sv _ K)|exact (F _ _ K)].
  - intros v o K. apply restore_In in K as [[-> K]|K]; [exact (So _ K)|exact (G _ _ K)].
  - intros v n U. exact (W v n (unbind_force _ _ _ Id U)).
  - intros v t. rewrite tlookup_tput. destruct (Nat.eqb_spec (dn d) v) as [<-|]; [apply Ss|apply Sr]. Qed.
#[global] Arguments TyE_unbind {O I rt e d}.
Lemma kill_fold : forall O I rt ents e s e' s', (forall d, In d ents -> In d (decl e)) -> (forall d, In d ents -> dent_ok O I d) -> TyE O I rt e -> TyH O s ->
  mfold (fun d e => match alook (eo e) (dn d) with
                    | Some oid => _ <- kill oid ;; mret (unbind e d)
                    | None => mret (unbind e d) end) ents e s = (Some e', s') -> TyE O I rt e' /\ TyH O s'.
Proof. intros O I rt. induction ents as [|d r IH]; intros e s e' s' Sub Ok E Hp H; cbn [mfold] in H.
  - unfold mret in H. injection H as <- <-. auto.
  - unfold mbind at 1 in H.
    assert (Od : dent_ok O I d) by (apply Ok; left; reflexivity).
    destruct (alook (eo e) (dn d)) as [oid|].
    + unfold mbind at 1 in H. destruct (kill oid s) as [[u|] s1] eqn:K; [|discriminate]. unfold mret at 1 in H.
      apply (IH (unbind e d) s1 e' s' (fun d0 I0 => Sub d0 (or_intror I0)) (fun d0 I0 => Ok d0 (or_intror I0))
               (TyE_unbind (Sub d (or_introl eq_refl)) E Od) (TyH_csub (csub_kill _ _ K) Hp) H).
    + unfold mret at 1 in H. apply (IH (unbind e d) s e' s' (fun d0 I0 => Sub d0 (or_intror I0)) (fun d0 I0 => Ok d0 (or_intror I0))
               (TyE_unbind (Sub d (or_introl eq_refl)) E Od) Hp H). Qed.
#[global] Arguments kill_fold {O I rt} ents {e s e' s'}.
Lemma In_firstn : forall (A:Type) n (l:list A) x, In x (firstn n l) -> In x l.
Proof. induction n as [|n IH]; intros [|a r] x H; cbn in H; try contradiction. destruct H as [H|H]; [left; exact H|right; apply IH, H]. Qed.
#[global] Arguments In_firstn {A} n l x.
Lemma In_skipn : forall (A:Type) n (l:list A) x, In x (skipn n l) -> In x l.
Proof. induction n as [|n IH]; intros [|a r] x H; cbn in H; try contradiction; try exact H. right. apply IH, H. Qed.
#[global] Arguments In_skipn {A} n l x.
Lemma kill_decl_typed : forall O I rt e n0 s e' s', TyE O I rt e -> TyH O s -> kill_decl e n0 s = (Some e', s') -> TyE O I rt e' /\ TyH O s'.
Proof. intros O I rt e n0 s e' s' E Hp H. unfold kill_decl, mbind in H.
  match type of H with context [mfold ?f ?l e s] => destruct (mfold f l e s) as [[e1|] s1] eqn:F; [|discriminate] end.
  unfold mret in H. injection H as <- <-.
  assert (Ok : forall d, In d (rev (skipn n0 (decl e))) -> dent_ok O I d).
  { intros d K. apply in_rev in K. apply (te_decl E). exact (In_skipn _ _ _ K). }
  assert (Sub : forall d, In d (rev (skipn n0 (decl e))) -> In d (decl e)) by (intros d K; apply in_rev in K; exact (In_skipn _ _ _ K)).
  destruct (kill_fold _ Sub Ok E Hp F) as ([A B C D G J K L W Sr] & Hp'). split; [|exact Hp'].
  constructor; cbn [eti ert ev eo decl eret ewhy]; auto.
  - intros v V. specialize (D v V). unfold in_force, in_decl in *. cbn [ev eo decl].
    apply orb_false_iff in D as [D D2]. apply orb_false_iff in D as [D D1]. rewrite D1, D2.
    destruct (existsb (fun d => Nat.eqb (dn d) v) (firstn n0 (decl e1))) eqn:X; [|reflexivity].
    apply existsb_dn in X as (d & In_ & <-). apply In_firstn in In_.
    assert (T : existsb (fun d0 => Nat.eqb (dn d0) (dn d)) (decl e1) = true) by (apply existsb_exists; exists d; split; [exact In_|apply Nat.eqb_refl]).
    congruence.
  - intros d In_. exact (K _ (In_firstn _ _ _ In_)).
  - intros v n U. apply (W v n). unfold in_force, in_decl in *. cbn [ev eo decl] in U.
    destruct (existsb (fun d => Nat.eqb (dn d) v) (firstn n0 (decl e1))) eqn:X; [|cbn [orb] in U; rewrite <- orb_assoc; rewrite U; apply orb_true_r].
    apply existsb_dn in X as (d & In_ & <-). apply In_firstn in In_.
    replace (existsb (fun d0 => Nat.eqb (dn d0) (dn d)) (decl e1)) with true; [reflexivity|].
    symmetry. apply existsb_exists. exists d. split; [exact In_|apply Nat.eqb_refl]. Qed.
#[global] Arguments kill_decl_typed {O I rt e n0 s e' s'}.

(* ====================== a declaration ====================== *)
Lemma hidden_ok : forall O I rt e v, TyE O I rt e -> isstatn v = false -> dent_ok O I (hidden_of e v).
Proof. intros O I rt e v E N. unfold dent_ok, hidden_of. cbn [dn dsv dso dtv dto dts].
  split; [exact N|]. split; [apply (te_vars E)|]. split; [apply (te_objs E)|]. split.
  - intros x H. exact (te_ev E _ _ (alook_In _ _ H)).
  - split; [intros o H; exact (te_eo E _ _ (alook_In _ _ H))|intros t H; exact (te_sres E _ H)]. Qed.
#[global] Arguments hidden_ok {O I rt e v}.
Lemma TyE_declare : forall O I rt e v tv to ts ev' eo', TyE O I rt e -> isstatn v = false ->
  tv = tlookup (vars I) v -> to = tlookup (objs I) v ->
  (forall u x, In (u,x) ev' -> In (u,x) (ev e)) -> (forall u o, In (u,o) eo' -> In (u,o) (eo e) \/ exists t, tlookup (objs I) u = Some t /\ O o = Some t) ->
  (forall u, u <> v -> alook ev' u = alook (ev e) u) -> (forall u, u <> v -> alook eo' u = alook (eo e) u) ->
  (forall n, tlookup (vars I) v = Some (TSt n) -> refl_tys (TSt n) = []) ->
  (forall t, ts = Some t -> tlookup (sres I) v = Some t) ->
  TyE O I rt (mkEnv7 ev' eo' (decl e ++ [hidden_of e v]) (ewhy e) (ti_put (eti e) v tv to ts) (ert e)).
Proof. intros O I rt e v tv to ts ev' eo' E N Tv To Iv Io Lv Lo Sv Sts. pose proof (hidden_ok E N) as Hd. destruct E as [A B C D F G H J W Sr].
  constructor; cbn [eti ert ev eo decl eret ewhy ti_put vars objs sres]; auto.
  - intro u. rewrite tlookup_tput. destruct (Nat.eqb_spec v u) as [<-|]; [exact Tv|apply A].
  - intro u. rewrite tlookup_tput. destruct (Nat.eqb_spec v u) as [<-|]; [exact To|apply B].
  - apply static_false with (e:=e) (n:=v); [exact D|exact N|]. intros u Nu. unfold in_force, in_decl. cbn [ev eo decl].
    rewrite existsb_app, Lv, Lo by auto. cbn [existsb hidden_of dn]. destruct (Nat.eqb_spec v u); [congruence|]. cbn [orb]. rewrite orb_false_r. auto.
  - intros u o K. destruct (Io _ _ K) as [K'|K']; [exact (G _ _ K')|exact K'].
  - intros d K. apply in_app_iff in K as [K|[<-|[]]]; [exact (H _ K)|exact Hd].
  - intros u n U. destruct (Nat.eq_dec v u) as [<-|Nu]; [exact (Sv n)|]. apply (W u n). unfold in_force, in_decl in *. cbn [ev eo decl] in U.
    rewrite existsb_app, Lv, Lo in U by auto. cbn [existsb hidden_of dn] in U. destruct (Nat.eqb_spec v u); [congruence|]. cbn [orb] in U. rewrite orb_false_r in U. exact U.
  - intros u t. rewrite tlookup_tput. destruct (Nat.eqb_spec v u) as [<-|]; [apply Sts|apply Sr]. Qed.

(* ====================== the new object ====================== *)
Definition oset (O:oty) (i:nat) (t:ty) : oty := fun o => if Nat.eqb i o then Some t else O o.
Lemma new_obj : forall O s nmd i s' t, TyH O s -> mkobj nmd t s = (Some i, s') ->
  ext O (oset O i t) /\ TyH (oset O i t) s' /\ oset O i t i = Some t.
Proof. intros O s nmd i s' t H M. unfold mkobj in M. injection M as <- <-.
  assert (F : O (S (nid s)) = None). { destruct (O (S (nid s))) eqn:Q; [|reflexivity]. pose proof (th_bound H _ Q). lia. }
  assert (E : ext O (oset O (S (nid s)) t)).
  { intros o u Q. unfold oset. destruct (Nat.eqb_spec (S (nid s)) o) as [<-|]; [congruence|exact Q]. }
  split; [exact E|]. split.
  - destruct H as [A B C Bd Id Ce Ot]. constructor; cbn [objt nid gid litid otys].
    + intros k L. apply E, A, L.
    + apply E, B.
    + apply E, C.
    + intros o u Q. unfold oset in Q. destruct (Nat.eqb_spec (S (nid s)) o) as [<-|]; [lia|]. specialize (Bd _ _ Q). lia.
    + intros o ob Q. rewrite alook_aset_ in Q. destruct (Nat.eqb_spec (S (nid s)) o) as [<-|]; [lia|]. specialize (Id _ _ Q). lia.
    + intros o ob q x Q J. rewrite alook_aset_ in Q. destruct (Nat.eqb_spec (S (nid s)) o) as [<-|No].
      * injection Q as <-. destruct J.
      * destruct (Ce _ _ _ _ Q J) as (T & P1 & P2). exists T. split; [apply E, P1|exact (kinded_ext E P2)].
    + intros o u Q. rewrite alook_aset_ in Q. unfold oset. destruct (Nat.eqb_spec (S (nid s)) o) as [<-|]; [exact Q|exact (Ot _ _ Q)].
  - unfold oset. rewrite Nat.eqb_refl. reflexivity. Qed.
#[global] Arguments new_obj {O s nmd i s' t}.

(** a cell is written *)
Lemma raw_loc_hsame : forall e r q b s l s1, raw_loc_ e r q b s = (Some l, s1) -> hsame s s1 /\ exists l0 q', b = Some l0 /\ psim q q' /\ l = (fst l0, snd l0 ++ q').
Proof. intros e r q b s l s1 H. unfold raw_loc_ in H. destruct b as [l0|]; [|unfold mabort in H; discriminate H]. unfold mbind in H.
  destruct (elems q s) as [[q'|] s2] eqn:R; [|discriminate]. unfold mret in H. injection H as <- <-.
  destruct (elems_hsame _ _ R) as (K & S). split; [exact K|]. exists l0, q'. auto. Qed.
Lemma store_typed : forall O s i key x f s' T, TyH O s -> store_cell i key x f s = (Some tt, s') ->
  O i = Some T -> kinded O (walk_path T key) x -> TyH O s'.
Proof. intros O s i key x f s' T [A B C Bd Id Ce Ot] H Oi K. unfold store_cell, modobj in H.
  destruct (alook (objt s) i) as [ob|] eqn:E; [|discriminate]. injection H as <-. constructor; cbn [objt nid gid litid otys]; auto.
  - intros o ob' Q. rewrite alook_aset_ in Q. destruct (Nat.eqb_spec i o) as [<-|]; [exact (Id _ _ E)|exact (Id _ _ Q)].
  - intros o ob' q y Q J. rewrite alook_aset_ in Q. destruct (Nat.eqb_spec i o) as [<-|No].
    + injection Q as <-. cbn [cells] in J. apply In_pset in J as [[-> ->]|J]; [exists T; auto|exact (Ce _ _ _ _ E J)].
    + exact (Ce _ _ _ _ Q J). Qed.

(* ====================== one statement that is not compound and no call ====================== *)
Definition keeps_ty (O:oty) (I:tinfo) (rt:option ty) (e':env) (s':st) : Prop :=
  exists O', ext O O' /\ TyE O' I rt e' /\ TyH O' s'.
Lemma same_keeps : forall O I rt e' s', TyE O I rt e' -> TyH O s' -> keeps_ty O I rt e' s'.
Proof. intros. exists O. split; [apply ext_refl|auto]. Qed.
#[global] Arguments same_keeps {O I rt e' s'}.

Definition leaf (x:stmt) : bool := match x with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ | SCall _ _ _ => false | _ => true end.

Lemma wf_place_ty : forall ti pl t, wf_place ti pl = Some t -> place_ty ti pl = Some t.
Proof. intros ti pl t H. unfold wf_place in H. destruct (managed_path ti pl && x_cells ti pl && x_seen ti pl); [exact H|discriminate H]. Qed.

Theorem kinds_leaf : forall P f x O I rt e s e' s', leaf x = true -> wf_stmt P I rt x = true -> decl_ok I x ->
  TyE O I rt e -> TyH O s -> exec_s P (S f) x e s = (Some e', s') -> keeps_ty O I rt e' s'.
Proof.
  intros P f x O I rt e s e' s' L Wx Dx E Hp H.
  destruct x as [v t|pl|pl|v k pl|v w|v pl|pl w|w|v|v|v w|v n|v k r|md pl|a b|b|b|vs|cv g args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe];
    try discriminate L; cbn [wf_stmt] in Wx; try discriminate Wx; cbn [exec_s] in H.
  - (* SObj *)
    destruct Dx as (Ns & To & Tv). unfold mbind in H. destruct (mkobj true t s) as [[i|] s1] eqn:M; [|discriminate].
    unfold mret in H. injection H as <- <-. destruct (new_obj Hp M) as (Ex & Hp' & Oi). exists (oset O i t).
    split; [exact Ex|]. split; [|exact Hp']. unfold decl_obj. pose proof (TyE_ext Ex E) as E'.
    apply TyE_declare; auto; try congruence.
    + intros u x K. exact (In_adel _ _ _ K).
    + intros u o K. apply In_aset in K as [[-> ->]|K]; [right; exists t; auto|left; exact K].
    + intros u N. apply alook_adel_ne. auto.
    + intros u N. rewrite alook_aset_. destruct (Nat.eqb_spec v u); [congruence|reflexivity].
  - (* SSetk *)
    unfold mbind in H. destruct (res e pl s) as [[r|] s1] eqn:R; [|discriminate].
    unfold tick, add_write, mmod, mret in H. cbn beta iota zeta in H. injection H as <- <-. apply same_keeps; [exact E|].
    apply (TyH_hsame (s:=s)); [|exact Hp]. apply (hsame_trans (res_hsame _ _ _ R)). repeat split.
  - (* SRead *)
    unfold mbind in H. destruct (res e pl s) as [[r|] s1] eqn:R; [|discriminate].
    unfold mret in H. injection H as <- <-. apply same_keeps; [exact E|]. exact (TyH_hsame (res_hsame _ _ _ R) Hp).
  - (* SRef *)
    destruct (wf_place I pl) as [t|] eqn:W; [|discriminate]. apply wf_place_ty in W.
    apply andb_prop in Wx as [As _].
    destruct (asg_some _ _ As) as (a & b & Ra & Vv & Ab).
    unfold mbind at 1 in H. destruct (res e pl s) as [[r|] s1] eqn:R; [|discriminate].
    destruct (res_full E Hp R W) as (K1 & At).
    unfold mbind at 1, getobj in H. destruct (alook (objt s1) (fst (fst (fst r)))) as [ob|]; [|discriminate].
    destruct (negb (alive ob)); [unfold deadderef in H; discriminate|].
    unfold mbind at 1 in H.
    match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[lam|] s2] eqn:Lm; [|discriminate] end.
    assert (K2 : hsame s1 s2).
    { destruct k; unfold newlease in Lm; unfold mbind, tick, mret in Lm; cbv beta iota in Lm; injection Lm as _ <-; repeat split. }
    assert (Kd : kinded O (Some a) (VRef k (fst (fst r)) lam (snd r))).
    { destruct At as (T & t' & At1 & At2 & At3). destruct t as [|n|? ?]; [| |discriminate Ra].
      - injection Ra as <-. exists sInt. split; [reflexivity|]. destruct k; try exact Logic.I; exists T, t'; (split; [exact At1|]); (split; [exact At2|]);
          (destruct At3 as [->|[_ Nr]]; [left; reflexivity|right; right; auto]).
      - injection Ra as <-. destruct At3 as [->|[Q _]]; [|discriminate]. exists n. split; [reflexivity|]. destruct k; try exact Logic.I; exists T, (TSt n);
        (split; [exact At1|]); (split; [exact At2|right; left; reflexivity]). }
    destruct (define_typed E H Vv (conv_kinded Kd Ab)) as (-> & E').
    apply same_keeps; [exact E'|]. exact (TyH_hsame (hsame_trans K1 K2) Hp).
  - (* SCopy *)
    destruct (asg_some _ _ Wx) as (a & b & Va & Vv & Ab). unfold mbind at 1 in H.
    destruct (rdt e w (vtk e v) s) as [[xe|] s1] eqn:R; [|discriminate].
    destruct (rdt_typed E R) as (x & _ & _ & Kx & Fx & E1 & K1). rewrite Va in Kx.
    assert (Vk : vtk e v = tkind (Some b)) by (unfold vtk; rewrite (te_vars E), Vv; reflexivity).
    rewrite Vk in Fx.
    assert (Kc : kinded O (Some b) (conv (tkind (Some b)) (fst xe))) by (rewrite Fx; apply conv_same, (conv_kinded Kx Ab)).
    destruct (define_typed E1 H Vv Kc) as (-> & E'). apply same_keeps; [exact E'|exact (TyH_hsame K1 Hp)].
  - (* SLoad *)
    destruct (wf_place I pl) as [t|] eqn:W; [|discriminate]. apply wf_place_ty in W.
    apply andb_prop in Wx as [Wx _]. apply andb_prop in Wx as [As _].
    destruct (asg_some _ _ As) as (a & b & Ra & Vv & Ab). injection Ra as <-.
    unfold mbind at 1 in H. destruct (res e pl s) as [[r|] s1] eqn:R; [|discriminate].
    destruct (res_full E Hp R W) as (K1 & At).
    unfold mbind at 1, getobj in H. destruct (alook (objt s1) (fst (fst (fst r)))) as [ob|] eqn:Ob; [|discriminate].
    destruct (negb (alive ob)); [unfold deadderef in H; discriminate|].
    destruct (plook (cells ob) (snd (fst (fst r)))) as [c0|] eqn:Pl; [|unfold mabort in H; discriminate].
    destruct c0 as [|k l lam f0]; [unfold mabort in H; discriminate|].
    pose proof (TyH_hsame K1 Hp) as Hp1.
    assert (Kc : kinded O (Some t) (VRef k l lam f0)).
    { destruct (th_cell Hp1 Ob (plook_In _ _ Pl)) as (T & P1 & P2). destruct At as (T' & t' & At1 & At2 & At3).
      assert (T' = T) by congruence. subst T'. rewrite At2 in P2. destruct At3 as [->|[_ Nr]]; [exact P2|].
      destruct P2 as (s0 & Q & _). injection Q as ->. discriminate Nr. }
    assert (Vk : vtk e v = tkind (Some b)) by (unfold vtk; rewrite (te_vars E), Vv; reflexivity).
    pose proof (conv_kinded Kc Ab) as Kc'. rewrite <- Vk in Kc'.
    unfold mbind at 1, tick in H. cbn beta iota zeta in H. unfold mbind at 1 in H.
    match type of H with context [match ?m ?st with _ => _ end] => destruct (m st) as [[cell'|] s2] eqn:Mc; [|discriminate] end.
    assert (K2 : csub s1 s2 /\ kinded O (Some b) (conv (tkind (Some b)) cell')).
    { rewrite <- Vk. destruct (conv (vtk e v) (VRef k l lam f0)) as [|k' cl lam' cf] eqn:Cv.
      - unfold mret in Mc. injection Mc as <- <-. split; [apply hsame_csub; repeat split|destruct (vtk e v); exact Logic.I].
      - assert (Kn : forall lm, kinded O (Some b) (conv (vtk e v) (VRef k' cl lm cf))).
        { intro lm. rewrite Vk. apply conv_same. exact Kc'. }
        destruct (xfer (vtk e v) (VRef k l lam f0)).
        + unfold mbind at 1 in Mc. unfold del_cell in Mc at 1.
          match type of Mc with context [modobj ?i ?g ?st] => destruct (modobj i g st) as [[[]|] s3] eqn:Md; [|discriminate] end.
          unfold mbind, add_write, mmod, mret in Mc. injection Mc as <- <-. split; [|apply Kn].
          apply (csub_trans (b:=s3)); [|apply hsame_csub; repeat split].
          match type of Md with modobj _ _ ?st = _ => apply (csub_trans (b:=st)); [apply hsame_csub; repeat split|] end.
          eapply csub_modobj; [exact Md|]. intros o0 q K. exact (In_pdel _ _ _ K).
        + unfold mret in Mc. injection Mc as <- <-. split; [apply hsame_csub; repeat split|apply Kn]. }
    destruct K2 as (K2 & Kd). destruct (define_typed E H Vv Kd) as (-> & E').
    apply same_keeps; [exact E'|exact (TyH_csub K2 Hp1)].
  - (* SStore *)
    apply andb_prop in Wx as [As _]. destruct (asg_some _ _ As) as (a & b & Va & Wb & Ab).
    destruct (wf_place I pl) as [t|] eqn:W; [|discriminate]. injection Wb as <-. apply wf_place_ty in W.
    unfold mbind at 1 in H. destruct (rdt e w (ptk e pl) s) as [[xe|] s1] eqn:R; [|discriminate].
    destruct (rdt_typed E R) as (x & _ & Nd & Kx & Fx & E1 & K1). rewrite Va in Kx.
    assert (Pk : ptk e pl = tkind (Some t)) by (unfold ptk; rewrite (ety_place E), W; reflexivity).
    rewrite Pk in Fx. pose proof (conv_kinded Kx Ab) as Kc. rewrite <- Fx in Kc.
    unfold mbind at 1 in H. destruct (res (snd xe) pl s1) as [[r|] s2] eqn:Rs; [|discriminate].
    pose proof (TyH_hsame K1 Hp) as Hp1. destruct (res_full E1 Hp1 Rs W) as (K2 & At).
    pose proof (TyH_hsame K2 Hp1) as Hp2.
    unfold mbind at 1, tick in H. cbn beta iota zeta in H. unfold mbind at 1, add_write, mmod in H. cbn beta iota zeta in H.
    unfold mbind in H.
    match type of H with context [store_cell ?i ?k ?y ?g ?st] => destruct (store_cell i k y g st) as [[[]|] s3] eqn:Sc; [|discriminate];
      assert (Hp3 : TyH O st) by (apply (TyH_hsame (s:=s2)); [repeat split|exact Hp2]) end.
    unfold mret in H. injection H as <- <-. apply same_keeps; [exact E1|].
    destruct At as (T & t' & At1 & At2 & At3).
    assert (Nx : fst xe <> VDead). { rewrite Fx. destruct x; [contradiction|]. unfold conv. destruct (tkind (Some t)); [|discriminate]. destruct (kd_decays _ _); discriminate. }
    assert (t' = t).
    { destruct At3 as [Q|[Q _]]; [exact Q|]. subst t. destruct (fst xe); [contradiction|]. destruct Kc as (s0 & Z & _). discriminate Z. }
    subst t'. eapply store_typed; [exact Hp3|exact Sc|exact At1|]. rewrite At2. exact Kc.
  - (* SGst *)
    destruct (asg_some _ _ Wx) as (a & b & Va & Gb & Ab). injection Gb as <-.
    unfold mbind at 1 in H. destruct (rdt e w (tkind (Some global_ty)) s) as [[xe|] s1] eqn:R; [|discriminate].
    destruct (rdt_typed E R) as (x & _ & _ & Kx & Fx & E1 & K1). rewrite Va in Kx.
    pose proof (conv_kinded Kx Ab) as Kc. rewrite <- Fx in Kc. pose proof (TyH_hsame K1 Hp) as Hp1.
    unfold mbind at 1, mget in H. unfold mbind at 1, tick in H. cbn beta iota zeta in H. unfold mbind at 1, add_write, mmod in H. cbn beta iota zeta in H.
    unfold mbind in H.
    match type of H with context [store_cell ?i ?k ?y ?g ?st] => destruct (store_cell i k y g st) as [[[]|] s3] eqn:Sc; [|discriminate];
      assert (Hp3 : TyH O st) by (apply (TyH_hsame (s:=s1)); [repeat split|exact Hp1]) end.
    unfold mret in H. injection H as <- <-. apply same_keeps; [exact E1|].
    eapply store_typed; [exact Hp3|exact Sc|exact (th_gid Hp1)|exact Kc].
  - (* SGld *)
    destruct (asg_some _ _ Wx) as (a & b & Ga & Vv & Ab). injection Ga as <-.
    unfold mbind, mget, getobj in H. destruct (alook (objt s) (gid s)) as [ob|] eqn:Ob; [|discriminate].
    destruct (negb (alive ob)); [unfold deadderef in H; discriminate|]. destruct (plook (cells ob) []) as [c0|] eqn:Pl; [|unfold mabort in H; discriminate].
    destruct c0 as [|k l lam f0]; [unfold mabort in H; discriminate|].
    destruct (th_cell Hp Ob (plook_In _ _ Pl)) as (T & P1 & P2). rewrite (th_gid Hp) in P1. injection P1 as <-.
    destruct (define_typed E H Vv (conv_kinded P2 Ab)) as (-> & E'). apply same_keeps; assumption.
  - (* SLit *)
    destruct (asg_some _ _ Wx) as (a & b & La & Vv & Ab). injection La as <-. unfold mbind, mget in H.
    assert (Kd : kinded O (Some (TRef KS sN)) (VRef KS (litid s, []) [] (FN (litid s)))).
    { exists sN. split; [reflexivity|]. exists (TSt sN), (TSt sN). cbn [fst snd]. split; [exact (th_lit Hp)|]. split; [reflexivity|left; reflexivity]. }
    destruct (define_typed E H Vv (conv_kinded Kd Ab)) as (-> & E'). apply same_keeps; assumption.
  - (* SUnm *)
    destruct (tlookup (vars I) w) as [[|n|k0 s0]|] eqn:Tw; try discriminate. destruct (tlookup (vars I) v) as [[|n|[] s1']|] eqn:Tv; try discriminate.
    unfold mbind at 1 in H. destruct (rd e w false s) as [[[x e1]|] s1] eqn:R; [|discriminate]. apply rd_spec_ in R as (Hw & Nd & -> & K1).
    destruct (any_place_run (vloc x) s1) as (pl0 & c0 & Ap). unfold mbind in H. cbn [fst snd] in H. rewrite Ap in H. unfold freshM in H.
    match type of H with define e v ?y ?st = _ => assert (Kd : kinded O (Some (TRef KR s1')) (conv (tkind (Some (TRef KR s1'))) y))
      by (cbn; exists s1'; split; [reflexivity|exact Logic.I]) end.
    destruct (define_typed E H Tv Kd) as (-> & E'). apply same_keeps; [exact E'|]. apply (TyH_hsame (s:=s)); [|exact Hp].
    apply (hsame_trans K1). repeat split.
  - (* SRaw *)
    destruct (tlookup (vars I) v) as [[|m|[] s1']|] eqn:Tv; try discriminate. apply Nat.eqb_eq in Wx. subst s1'.
    destruct (choose_any_run s) as (t0 & c0 & Ec). unfold mbind in H. rewrite Ec in H.
    assert (Hp0 : TyH O (set_ch s c0)) by (apply (TyH_hsame (s:=s)); [repeat split|exact Hp]).
    destruct (mkobj false (raw_new n t0) (set_ch s c0)) as [[i|] s1] eqn:M; [|discriminate].
    destruct (new_obj Hp0 M) as (Ex & Hp' & Oi). exists (oset O i (raw_new n t0)). pose proof (TyE_ext Ex E) as E'.
    assert (Kd : kinded (oset O i (raw_new n t0)) (Some (TRef KR n)) (conv (tkind (Some (TRef KR n))) (VRef KR (i, []) [] (FN i)))).
    { cbn. exists n. split; [reflexivity|exact Logic.I]. }
    destruct (define_typed E' H Tv Kd) as (-> & E2). auto.
  - (* SMng *)
    destruct (tlookup (vars I) r) as [[|m|[] s0]|] eqn:Tr; try discriminate. destruct (tlookup (vars I) v) as [[|m|k' s1']|] eqn:Tv; try discriminate.
    apply andb_prop in Wx as [Kk Ss]. apply Nat.eqb_eq in Ss. subst s1'.
    assert (k' = k) by (destruct k, k'; try discriminate Kk; reflexivity). subst k'.
    destruct (alook (ev e) r) as [x|] eqn:Hr; [|unfold mabort in H; discriminate]. destruct x as [|k1 l lam f0]; [unfold mabort in H; discriminate|].
    cbn [vloc] in H.
    unfold mbind at 1, getobj in H. destruct (alook (objt s) (fst l)) as [ob|]; [|discriminate].
    unfold mbind at 1 in H.
    match type of H with context [match ?m s with _ => _ end] => destruct (m s) as [[u|] s1] eqn:Sp; [|discriminate] end.
    assert (K1 : hsame s s1). { destruct (negb (alive ob)); unfold set_prem, mmod, mret in Sp; injection Sp as _ <-; repeat split. }
    unfold mbind at 1, mget in H. unfold mbind at 1 in H.
    match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[u2|] s1b] eqn:Sv; [|discriminate] end.
    (* whoever makes the reference vouches for the type *)
    assert (V : s1b = s1 /\ krefers O k l s0).
    { destruct k; try (destruct (vouches e r s1 l) eqn:Vc;
        [|unfold mbind, set_prem, mmod, mabort in Sv; discriminate Sv]; unfold mret in Sv; injection Sv as _ <-; split; [reflexivity|];
         unfold vouches in Vc; rewrite (te_vars E), Tr in Vc;
         destruct (alook (otys s1) (fst l)) as [T|] eqn:Ot; [|discriminate Vc]; destruct (walk_path T (snd l)) as [t|] eqn:Wp; [|discriminate Vc];
         exists T, t; split; [exact (th_oty (TyH_hsame K1 Hp) _ Ot)|]; split; [exact Wp|];
         apply andb_prop in Vc as [Vc _]; unfold fits in Vc; apply orb_prop in Vc as [Vc|Vc];
         [apply orb_prop in Vc as [Vc|Vc]; apply ty_eqb_eq in Vc; [left; exact Vc|right; left; exact Vc]
         |apply andb_prop in Vc as [C1 C2]; apply Nat.eqb_eq in C1; apply negb_true_iff in C2; right; right; split; [exact C1|exact C2]]).
      unfold mret in Sv. injection Sv as _ <-. split; [reflexivity|exact Logic.I]. }
    destruct V as (-> & Rf).
    unfold mbind at 1 in H. destruct (bump_mng (fst l) s1) as [[[]|] s3] eqn:B; [|discriminate].
    assert (K2 : csub s1 s3) by (eapply csub_modobj; [exact B|intros o0; apply incl_refl]).
    unfold mbind at 1, freshM in H. unfold mbind at 1 in H.
    match type of H with context [match ?m ?st with _ => _ end] => destruct (m st) as [[lm|] s4] eqn:Lm; [|discriminate];
      assert (K3 : hsame s3 st) by (repeat split) end.
    assert (K4 : hsame s3 s4).
    { apply (hsame_trans K3). destruct k; unfold newlease in Lm; unfold mbind, tick, mret in Lm; cbv beta iota in Lm; injection Lm as _ <-; repeat split. }
    assert (Kd : kinded O (Some (TRef k s0)) (conv (tkind (Some (TRef k s0))) (VRef k l lm (FM (S (nm s3)))))).
    { apply conv_same. exists s0. auto. }
    destruct (define_typed E H Tv Kd) as (-> & E'). apply same_keeps; [exact E'|].
    apply (TyH_hsame K4). apply (TyH_csub K2). exact (TyH_hsame K1 Hp).
  - (* SAcc *)
    unfold mbind in H. destruct (res e pl s) as [[r|] s1] eqn:R; [|discriminate].
    apply res_hsame in R. destruct md; unfold tick, add_write, mmod, mret in H; cbn beta iota zeta in H; injection H as <- <-;
      (apply same_keeps; [exact E|]); apply (TyH_hsame (s:=s)); try exact Hp; apply (hsame_trans R); repeat split.
  - (* SRet *)
    apply andb_prop in Wx as [Ln Wa]. apply Nat.eqb_eq in Ln.
    unfold mbind in H. destruct (rdrets e 0 vs s) as [[ye|] s1] eqn:R; [|discriminate].
    assert (Wj : forall j u, nth_error vs j = Some u -> exists t, ret_ty rt (0+j) = Some t /\ asg (tlookup (vars I) u) (Some t) = true).
    { intros j u N. exact (@forallb_nth (fun p => asg (tlookup (vars I) (fst p)) (Some (snd p))) vs (ret_tys rt) j u (Nat.eq_le_incl _ _ Ln) Wa N). }
    destruct (@rdrets_typed _ _ _ vs 0 _ _ _ _ E Wj R) as (E1 & K1 & Ks).
    unfold mret in H. injection H as <- <-. apply same_keeps; [|exact (TyH_hsame K1 Hp)].
    destruct E1 as [A B C D F G J K W Sr]. constructor; cbn [eti ert ev eo decl eret ewhy]; auto.
    intros xs i x Q N. injection Q as <-. exact (Ks i x N).
  - (* SRSet *)
    unfold mbind at 1 in H. destruct (raw_loc_ e rsr rsq (raw_base e rsr) s) as [[lc|] s1] eqn:Lc0; [|discriminate].
    destruct (@raw_loc_hsame _ _ _ _ _ _ _ Lc0) as (K1 & _). unfold mbind at 1, getobj in H. destruct (alook (objt s1) (fst lc)) as [ob|]; [|discriminate].
    destruct (alive ob && negb (hits_ref (fst lc) (cells ob) (snd lc))); [|unfold mbind, set_prem, mmod, mabort in H; discriminate H].
    unfold mret in H. injection H as <- <-. apply same_keeps; [exact E|exact (TyH_hsame K1 Hp)].
  - (* SRPut *)
    destruct (tlookup (vars I) rpr) as [[|n|[] s0]|] eqn:Tr; try discriminate.
    destruct (walk_path (TSt s0) rpq) as [[|n|k s2]|] eqn:Wq; try discriminate. apply andb_prop in Wx as [Mg As]. apply put_ty in As.
    destruct (asg_some _ _ As) as (a & b & Va & Wb & Ab). injection Wb as <-.
    unfold mbind at 1 in H. destruct (raw_loc_ e rpr rpq (raw_base e rpr) s) as [[lc|] s1] eqn:Lc0; [|discriminate].
    destruct (@raw_loc_hsame _ _ _ _ _ _ _ Lc0) as (K1 & _).
    assert (Rt : raw_ty e rpr rpq = Some (TRef k s2)) by (unfold raw_ty; rewrite (te_vars E), Tr; exact Wq).
    assert (Rk : raw_tk e rpr rpq = Some k) by (unfold raw_tk; rewrite Rt; reflexivity). rewrite Rt, Rk in H.
    unfold mbind at 1 in H. destruct (rdt e rpw (Some k) s1) as [[xe|] s2'] eqn:R; [|discriminate].
    destruct (rdt_typed E R) as (x & _ & Nd & Kx & Fx & E1 & K2). rewrite Va in Kx.
    pose proof (conv_kinded Kx Ab) as Kc. cbn [tkind] in Kc. rewrite <- Fx in Kc.
    unfold mbind at 1, getobj in H. destruct (alook (objt s2') (fst lc)) as [ob|]; [|discriminate].
    unfold mbind at 1, mget in H.
    destruct (alive ob && typed_cell s2' lc (Some (TRef k s2)) && Trace.viewfree (snd lc)) eqn:Tc; [|unfold mbind, set_prem, mmod, mabort in H; discriminate H].
    apply andb_prop in Tc as [Tc _]. apply andb_prop in Tc as [_ Tc]. unfold typed_cell in Tc.
    destruct (alook (otys s2') (fst lc)) as [T|] eqn:Ot; [|discriminate Tc]. destruct (walk_path T (snd lc)) as [u|] eqn:Wp; [|discriminate Tc].
    apply ty_eqb_eq in Tc. subst u.
    unfold mbind at 1, freshM in H. unfold mbind in H.
    pose proof (TyH_hsame K1 Hp) as Hp1. pose proof (TyH_hsame K2 Hp1) as Hp2.
    match type of H with context [store_cell ?i ?q ?y ?g ?st] => destruct (store_cell i q y g st) as [[[]|] s3] eqn:Sc; [|discriminate];
      assert (Hp3 : TyH O st) by (apply (TyH_hsame (s:=s2')); [repeat split|exact Hp2]) end.
    unfold mret in H. injection H as <- <-. apply same_keeps; [exact E1|].
    eapply store_typed; [exact Hp3|exact Sc|exact (th_oty Hp2 _ Ot)|]. rewrite Wp.
    destruct (fst xe) as [|k1 cl lam cf]; [exact Logic.I|]. exact Kc.
  - (* SRTake *)
    destruct (tlookup (vars I) rtr) as [[|m|[] s0]|] eqn:Tr; try discriminate.
    destruct (tlookup (vars I) rtv) as [[|m|kv sv]|] eqn:Tv; try discriminate.
    destruct (walk_path (TSt s0) rtq) as [[|m|k0 s2]|] eqn:Wq; try discriminate.
    apply andb_prop in Wx as [Wx Ss]. apply andb_prop in Wx as [Wx Kk]. apply andb_prop in Wx as [_ Mk].
    apply Nat.eqb_eq in Ss. subst sv. assert (kv = rtk) by (destruct rtk, kv; try discriminate Kk; reflexivity). subst kv.
    assert (Ab : ty_assignable (TRef rtk s2) (TRef rtk s2) = true).
    { unfold ty_assignable, ty_eqb. cbn. destruct rtk; cbn; rewrite ?Nat.eqb_refl; reflexivity. }
    unfold mbind at 1 in H. destruct (raw_loc_ e rtr rtq (raw_base e rtr) s) as [[lc|] s1] eqn:Lc0; [|discriminate].
    destruct (@raw_loc_hsame _ _ _ _ _ _ _ Lc0) as (K1 & _). unfold mbind at 1, getobj in H. destruct (alook (objt s1) (fst lc)) as [ob|]; [|discriminate].
    destruct (negb (alive ob)); [unfold mbind, set_prem, mmod, mabort in H; discriminate H|].
    destruct (plook (cells ob) (snd lc)) as [[|k1 cl lam cf]|]; [unfold mabort in H; discriminate H| |unfold mabort in H; discriminate H].
    destruct (match k1 with KR => true | _ => false end); [unfold mabort in H; discriminate H|].
    unfold mbind at 1, getobj in H. destruct (alook (objt s1) (fst cl)) as [ob2|]; [|discriminate].
    unfold mbind at 1 in H.
    match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[u|] s1a] eqn:Sp; [|discriminate] end.
    assert (K5 : hsame s1 s1a). { destruct (negb (alive ob2)); unfold set_prem, mmod, mret in Sp; injection Sp as _ <-; repeat split. }
    unfold mbind at 1, mget in H. unfold mbind at 1 in H.
    match type of H with context [match ?m s1a with _ => _ end] => destruct (m s1a) as [[u2|] s1b] eqn:Sv; [|discriminate] end.
    assert (Nk : rtk <> KR) by (intro E9; rewrite E9 in Mk; unfold managed in Mk; discriminate Mk).
    assert (V : s1b = s1a /\ krefers O rtk cl s2).
    { destruct (vouches e rtv s1a cl) eqn:Vc; [|unfold mbind, set_prem, mmod, mabort in Sv; discriminate Sv].
      unfold mret in Sv. injection Sv as _ <-. split; [reflexivity|].
      unfold vouches in Vc. rewrite (te_vars E), Tv in Vc.
      destruct (alook (otys s1a) (fst cl)) as [T|] eqn:Ot; [|discriminate Vc]. destruct (walk_path T (snd cl)) as [t|] eqn:Wp; [|discriminate Vc].
      assert (R : refers O cl s2).
      { exists T, t. split; [exact (th_oty (TyH_hsame K5 (TyH_hsame K1 Hp)) _ Ot)|]. split; [exact Wp|].
        apply andb_prop in Vc as [Vc _]. unfold fits in Vc. apply orb_prop in Vc as [Vc|Vc].
        - apply orb_prop in Vc as [Vc|Vc]; apply ty_eqb_eq in Vc; [left; exact Vc|right; left; exact Vc].
        - apply andb_prop in Vc as [C1 C2]. apply Nat.eqb_eq in C1. apply negb_true_iff in C2. right; right. split; [exact C1|exact C2]. }
      destruct rtk; try exact R. contradiction. }
    destruct V as (-> & Rf).
    unfold mbind at 1 in H. destruct (bump_mng (fst cl) s1a) as [[[]|] s4] eqn:B; [|discriminate].
    assert (K6 : csub s1a s4) by (eapply csub_modobj; [exact B|intros o0; apply incl_refl]).
    unfold mbind at 1, freshM in H.
    assert (Kd : kinded O (Some (TRef rtk s2)) (conv (tkind (Some (TRef rtk s2))) (VRef rtk cl [] (FM (S (nm s4)))))).
    { apply (@conv_kinded O (TRef rtk s2)); [|exact Ab]. exists s2. auto. }
    destruct (define_typed E H Tv Kd) as (-> & E'). apply same_keeps; [exact E'|].
    apply (TyH_hsame (s:=s4)); [repeat split|]. apply (TyH_csub K6). apply (TyH_hsame K5). exact (TyH_hsame K1 Hp).
  - (* SKill *)
    destruct (alook (ev e) v) as [x|] eqn:Hv; unfold mret in H; injection H as <- <-; apply same_keeps; auto.
    apply TyE_set; [exact E|exact (bound_force _ _ Hv)|exact Logic.I].
  - (* SDecl *)
    destruct Dx as (Ns & Tv & To). unfold mret in H. injection H as <- <-. apply same_keeps; [|exact Hp]. unfold decl_var.
    apply TyE_declare; auto; try congruence.
    + intros u x K. exact (In_adel _ _ _ K).
    + intros u o K. left. exact (In_adel _ _ _ K).
    + intros u N. apply alook_adel_ne. auto.
    + intros u N. apply alook_adel_ne. auto.
    + intros n Q. rewrite Tv in Q. injection Q as Q. destruct t as [|m|k m]; try discriminate Q. unfold res_ty in Q.
      destruct (refl_tys (TSt m)) as [|t0 l0] eqn:Rt; [injection Q as <-; exact Rt|]. subst t0.
      assert (X : In (TSt n) (refl_tys (TSt m))) by (rewrite Rt; left; reflexivity).
      unfold refl_tys in X. apply in_map_iff in X as (y & Y & X). apply filter_In in X as (_ & X). rewrite Y in X. discriminate X.
    + intros t0 Q. destruct t as [|m|k m]; try discriminate Q. injection Q as <-.
      destruct (tlookup (sres I) v) as [u|]; [|discriminate Wx]. apply ty_eqb_eq in Wx. subst u. reflexivity.
  - (* SExit *)
    destruct (Nat.eqb _ never_lab); [discriminate H|]. unfold mret in H. injection H as <- <-. apply same_keeps; [|exact Hp]. destruct E as [A B C D F G H J W Sr]. constructor; cbn [eti ert ev eo decl ewhy]; auto. discriminate.
Qed.

(* ====================== all statements ====================== *)
Lemma st_all_go : forall l, (fix go (l:list stmt) : list stmt := match l with [] => [] | x::r => st_all x ++ go r end) l = flat_map st_all l.
Proof. induction l as [|x r IH]; [reflexivity|]. cbn [flat_map]. rewrite IH. reflexivity. Qed.
Lemma st_self : forall x, In x (st_all x).
Proof. intro x. destruct x; cbn [st_all]; left; reflexivity. Qed.
Lemma body_ok_list : forall P I rt l, (forall z, In z (flat_map st_all l) -> wf_stmt P I rt z = true /\ decl_ok I z) -> Forall (body_ok P I rt) l.
Proof. intros P I rt l H. apply Forall_forall. intros x Ix z Iz. apply H. apply in_flat_map. eauto. Qed.
Lemma body_ok_if : forall P I rt a b, body_ok P I rt (SIf a b) -> Forall (body_ok P I rt) a /\ Forall (body_ok P I rt) b.
Proof. intros P I rt a b H. split; apply body_ok_list; intros z Iz; apply H; cbn [st_all]; rewrite !st_all_go; right; apply in_or_app; auto. Qed.
#[global] Arguments body_ok_if {P I rt a b}.
Lemma body_ok_blk : forall P I rt b, body_ok P I rt (SBlk b) -> Forall (body_ok P I rt) b.
Proof. intros P I rt b H. apply body_ok_list; intros z Iz; apply H; cbn [st_all]; rewrite st_all_go; right; exact Iz. Qed.
#[global] Arguments body_ok_blk {P I rt b}.
Lemma body_ok_loop : forall P I rt b, body_ok P I rt (SLoop b) -> Forall (body_ok P I rt) b /\ body_ok P I rt (SBlk b).
Proof. intros P I rt b H.
  assert (F : Forall (body_ok P I rt) b).
  { apply body_ok_list; intros z Iz; apply H; cbn [st_all]; rewrite st_all_go; right; exact Iz. }
  split; [exact F|]. intros z Iz. cbn [st_all] in Iz. rewrite st_all_go in Iz. destruct Iz as [<-|Iz].
  - split; [reflexivity|exact Logic.I].
  - apply H. cbn [st_all]. rewrite st_all_go. right. exact Iz. Qed.
#[global] Arguments body_ok_loop {P I rt b}.

(** an exit, or the end of a block with a label, changes no value and no type *)
Lemma TyE_why : forall O I rt e w, (forall vs, w = Some (WRet vs) -> eret e = Some vs) -> TyE O I rt e -> TyE O I rt (mkEnv7 (ev e) (eo e) (decl e) w (eti e) (ert e)).
Proof. intros O I rt e w Hw [A B C D F G H J W Sr]. constructor; cbn [eti ert ev eo decl ewhy]; auto.
  intros xs i x E. unfold eret in E. cbn [ewhy] in E. destruct w as [[vs|k]|]; try discriminate E. injection E as ->. eauto. Qed.
Lemma TyE_label : forall O I rt e l, TyE O I rt e -> TyE O I rt (at_label l e).
Proof. intros O I rt e l E. apply TyE_why; [apply caught_ret|exact E]. Qed.
Lemma body_ok_lab : forall P I rt l b, body_ok P I rt (SLab l b) -> body_ok P I rt (SBlk b).
Proof. intros P I rt l b H z Iz. destruct Iz as [<-|Iz]; [split; [reflexivity|exact Logic.I]|]. apply H. right. exact Iz. Qed.
#[global] Arguments body_ok_lab {P I rt l b}.

(** what a statement keeps *)
Definition Keeps (P:prog) (fu:nat) (x:stmt) : Prop :=
  forall O I rt e s e' s', body_ok P I rt x -> TyE O I rt e -> TyH O s -> exec_s P fu x e s = (Some e', s') -> keeps_ty O I rt e' s'.
Definition execl (P:prog) (f:nat) :=
  fix go (l:list stmt) (e:env) {struct l} : M env :=
    match l with [] => mret e | s::r => e' <- exec_s P f s e ;; if retstop s e' then mret e' else go r e' end.
Lemma keeps_list : forall P f, (forall x, Keeps P f x) -> forall l O I rt e s e' s', Forall (body_ok P I rt) l -> TyE O I rt e -> TyH O s ->
  execl P f l e s = (Some e', s') -> keeps_ty O I rt e' s'.
Proof. intros P f K. induction l as [|x r IH]; intros O I rt e s e' s' F E Hp H; cbn [execl] in H.
  - unfold mret in H. injection H as <- <-. apply same_keeps; assumption.
  - unfold mbind in H. destruct (exec_s P f x e s) as [[e1|] s1] eqn:X; [|discriminate]. inversion F; subst.
    destruct (K x _ _ _ _ _ _ _ ltac:(eassumption) E Hp X) as (O1 & X1 & E1 & Hp1). destruct (retstop x e1).
    + unfold mret in H. injection H as <- <-. exists O1. auto.
    + destruct (IH _ _ _ _ _ _ _ ltac:(eassumption) E1 Hp1 H) as (O2 & X2 & E2 & Hp2). exists O2. split; [exact (ext_trans X1 X2)|auto]. Qed.
#[global] Arguments keeps_list {P f} K l {O I rt e s e' s'}.

(* ---------- the arguments of a call ---------- *)
Definition rdargs : list nat -> list (nat*ty) -> env -> M (list val * env) :=
  fix rdargs (l:list nat) (ps:list (nat*ty)) (e:env) : M (list val * env) :=
    match l with [] => mret ([],e)
    | a::r => xe <- rdt e a (tkind (option_map snd (hd_error ps))) ;; yr <- rdargs r (tl ps) (snd xe) ;; mret (fst xe::fst yr, snd yr) end.
Definition param_val (O:oty) (p:nat*ty) (x:val) : Prop := kinded O (Some (snd p)) x /\ x <> VDead.
Lemma rdargs_typed : forall O I rt args ps e s r s', length args = length ps ->
  forallb (fun p => asg (tlookup (vars I) (fst p)) (Some (snd (snd p)))) (combine args ps) = true ->
  TyE O I rt e -> TyH O s -> rdargs args ps e s = (Some r, s') ->
  TyE O I rt (snd r) /\ hsame s s' /\ Forall2 (param_val O) ps (fst r).
Proof. intros O I rt. induction args as [|a args IH]; intros ps e s r s' L F E Hp H.
  - destruct ps; [|discriminate]. cbn [rdargs] in H. unfold mret in H. injection H as <- <-. split; [exact E|]. split; [apply hsame_refl|constructor].
  - destruct ps as [|p ps]; [discriminate|]. cbn [length] in L. injection L as L. cbn [combine forallb fst snd] in F.
    apply andb_prop in F as [As F]. destruct (asg_some _ _ As) as (x1 & y1 & Xa & Yb & Ab). injection Yb as <-.
    cbn [rdargs hd_error option_map tl] in H. unfold mbind in H.
    destruct (rdt e a (tkind (Some (snd p))) s) as [[xe|] s1] eqn:R; [|discriminate].
    destruct (rdt_typed E R) as (x & _ & Nd & Kx & Fx & E1 & K1). rewrite Xa in Kx.
    destruct (rdargs args ps (snd xe) s1) as [[yr|] s2] eqn:Rr; [|discriminate]. unfold mret in H. injection H as <- <-.
    destruct (IH _ _ _ _ _ L F E1 (TyH_hsame K1 Hp) Rr) as (E2 & K2 & V). cbn [fst snd].
    split; [exact E2|]. split; [exact (hsame_trans K1 K2)|]. constructor; [|exact V]. unfold param_val. rewrite Fx. split; [exact (conv_kinded Kx Ab)|].
    destruct x; [contradiction|]. unfold conv. destruct (tkind (Some (snd p))); [|discriminate]. destruct (kd_decays _ _); discriminate. Qed.
#[global] Arguments rdargs_typed {O I rt args ps e s r s'}.
Lemma bind_In : forall (l:list ((nat*ty)*val)) acc u y, In (u,y) (bind_params l acc) -> In (u,y) acc \/ exists t, In ((u,t),y) l.
Proof. unfold bind_params. induction l as [|[[p t] x] r IH]; intros acc u y H; cbn [fold_left fst snd] in H; [left; exact H|].
  destruct (IH _ _ _ H) as [K|(t' & K)].
  - apply In_aset in K as [[-> ->]|K]; [right; exists t; left; reflexivity|left; exact K].
  - right. exists t'. right. exact K. Qed.
Lemma F2_combine : forall (A B:Type) (R:A->B->Prop) a b x y, Forall2 R a b -> In (x,y) (combine a b) -> In x a /\ R x y.
Proof. intros A B R a b x y H. induction H as [|x0 y0 a b Hxy H IH]; cbn [combine]; intros [].
  - injection H0 as <- <-. split; [left; reflexivity|exact Hxy].
  - destruct (IH H0). split; [right; assumption|assumption]. Qed.

Lemma callee_typed : forall P g h O vs, fn_ok P h -> find_fn P g = Some h -> Forall2 (param_val O) (params h) vs ->
  TyE O (infer P h) (ret h) (mkEnv (bind_params (combine (params h) vs) []) [] [] None (frame_ti P h) (ret h)).
Proof. intros P g h O vs Fo _ V. constructor; cbn [eti ert ev eo decl eret ewhy].
  - apply (fo_vars Fo).
  - apply (fo_objs Fo).
  - reflexivity.
  - intros v Sv. unfold in_force, in_decl. cbn [ev eo decl existsb alook orb]. destruct (alook (bind_params _ _) v) as [x|] eqn:Q; [|reflexivity].
    apply alook_In, bind_In in Q as [[]|(t & Q)]. destruct (F2_combine _ _ V Q) as [In_ _]. destruct (fo_param Fo _ In_) as (_ & _ & Ns). cbn [fst] in Ns. congruence.
  - intros v x K. apply bind_In in K as [[]|(t & K)]. destruct (F2_combine _ _ V K) as [In_ Kx]. destruct (fo_param Fo _ In_) as (Tv & _). cbn [fst snd] in Tv.
    rewrite Tv. exact (proj1 Kx).
  - intros v o [].
  - intros d [].
  - intros xs i x K. discriminate K.
  - intros v n U Q. unfold in_force, in_decl in U. cbn [ev eo decl existsb alook orb] in U. rewrite orb_false_r in U.
    destruct (alook (bind_params _ _) v) as [x|] eqn:A; [|discriminate U].
    apply alook_In, bind_In in A as [[]|(t & A)]. destruct (F2_combine _ _ V A) as [In_ [Kx Nd]]. destruct (fo_param Fo _ In_) as (Tv & _). cbn [fst snd] in Tv, Kx.
    rewrite Tv in Q. injection Q as ->. destruct x as [|k l lam f0]; [contradiction|]. destruct Kx as (s0 & Z & _). discriminate Z.
  - exact (fo_sres Fo). Qed.
#[global] Arguments callee_typed {P g h O vs}.

Lemma kill_all_csub : forall (l:list (nat*nat)) s u s', mfold (fun po (_:unit) => kill (snd po)) l tt s = (Some u, s') -> csub s s'.
Proof. induction l as [|[a o] r IH]; intros s u s' H; cbn [mfold] in H.
  - unfold mret in H. injection H as _ <-. apply hsame_csub, hsame_refl.
  - unfold mbind in H. cbn [snd] in H. destruct (kill o s) as [[u1|] s1] eqn:K; [|discriminate]. destruct u1.
    exact (csub_trans (csub_kill _ _ K) (IH _ _ _ H)). Qed.
#[global] Arguments kill_all_csub l {s u s'}.

Theorem kinds_exec : forall P, prog_ok P -> forall fu x, Keeps P fu x.
Proof.
  intros P Po. induction fu as [|f IH]; intros x O I rt e s e' s' Bo E Hp H; [discriminate H|].
  destruct (leaf x) eqn:L.
  { destruct (Bo x (st_self x)) as (Wx & Dx). exact (kinds_leaf P f x L Wx Dx E Hp H). }
  destruct x as [v t|pl|pl|v k pl|v w|v pl|pl w|w|v|v|v w|v n|v k r|md pl|a b|b|b|vs|dsts g args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe];
    try discriminate L.
  - (* SIf *)
    destruct (body_ok_if Bo) as (Fa & Fb). cbn [exec_s] in H. fold (execl P f) in H. unfold mbind at 1 in H.
    destruct (choose 2 s) as [[c|] s0] eqn:Ch; [|discriminate].
    assert (K0 : hsame s s0). { unfold choose in Ch. destruct (ch s); injection Ch as _ <-; repeat split. }
    unfold mbind in H. destruct (Nat.eqb c 0);
      (match type of H with context [execl P f ?l e s0] => destruct (execl P f l e s0) as [[e1|] s1] eqn:X; [|discriminate];
        assert (F : Forall (body_ok P I rt) l) by assumption end;
       destruct (keeps_list IH _ F E (TyH_hsame K0 Hp) X) as (O1 & X1 & E1 & Hp1);
       destruct (kill_decl_typed E1 Hp1 H) as (E2 & Hp2); exists O1; auto).
  - (* SLoop *)
    destruct (body_ok_loop Bo) as (Fb & Bb). cbn [exec_s] in H. unfold mbind at 1 in H.
    destruct (choose 2 s) as [[c|] s0] eqn:Ch; [|discriminate].
    assert (K0 : hsame s s0). { unfold choose in Ch. destruct (ch s); injection Ch as _ <-; repeat split. }
    destruct (Nat.eqb c 1).
    + unfold mbind in H. destruct (exec_s P f (SBlk b) e s0) as [[e1|] s1] eqn:X; [|discriminate].
      destruct (IH (SBlk b) _ _ _ _ _ _ _ Bb E (TyH_hsame K0 Hp) X) as (O1 & X1 & E1 & Hp1).
      destruct (retstop (SBlk b) e1).
      * unfold mret in H. injection H as <- <-. exists O1. auto.
      * destruct (IH (SLoop b) _ _ _ _ _ _ _ Bo E1 Hp1 H) as (O2 & X2 & E2 & Hp2). exists O2. split; [exact (ext_trans X1 X2)|auto].
    + unfold mret in H. injection H as <- <-. apply same_keeps; [exact E|exact (TyH_hsame K0 Hp)].
  - (* SBlk *)
    pose proof (body_ok_blk Bo) as F. cbn [exec_s] in H. fold (execl P f) in H. unfold mbind in H.
    destruct (execl P f b e s) as [[e1|] s1] eqn:X; [|discriminate].
    destruct (keeps_list IH _ F E Hp X) as (O1 & X1 & E1 & Hp1). destruct (kill_decl_typed E1 Hp1 H) as (E2 & Hp2). exists O1. auto.
  - (* SCall *)
    destruct (Bo _ (st_self _)) as (Wx & _). cbn [wf_stmt] in Wx. cbn [exec_s] in H. fold (execl P f) rdargs in H.
    destruct (find_fn P g) as [h|] eqn:Fg; [|discriminate].
    apply andb_prop in Wx as [NdR Wx]. apply andb_prop in Wx as [Wx Wr]. apply andb_prop in Wx as [Wx Ld]. apply andb_prop in Wx as [Ln Wa]. apply Nat.eqb_eq in Ln.
    unfold mbind at 1 in H. destruct (rdargs args (params h) e s) as [[ae|] s1] eqn:R; [|discriminate].
    destruct (rdargs_typed Ln Wa E Hp R) as (E1 & K1 & V).
    pose proof (Po _ _ Fg) as Fo. pose proof (callee_typed Fo Fg V) as En. pose proof (TyH_hsame K1 Hp) as Hp1.
    cbv zeta in H. unfold mbind at 1 in H.
    match type of H with context [execl P f (body h) ?en s1] => destruct (execl P f (body h) en s1) as [[ne|] s2] eqn:X; [|discriminate] end.
    assert (F : Forall (body_ok P (infer P h) (ret h)) (body h)) by (apply Forall_forall; exact (fo_body Fo)).
    destruct (keeps_list IH _ F En Hp1 X) as (O1 & X1 & Ne & Hp2).
    unfold mbind at 1 in H. match type of H with context [mfold ?fn ?l tt s2] => destruct (mfold fn l tt s2) as [[u|] s3] eqn:Kl; [|discriminate] end.
    pose proof (TyH_csub (kill_all_csub _ Kl) Hp2) as Hp3. pose proof (TyE_ext X1 E1) as E2.
    assert (Plain : mret (snd ae) s3 = (Some e', s') -> keeps_ty O I rt e' s').
    { intro Q. unfold mret in Q. injection Q as <- <-. exists O1. auto. }
    destruct dsts as [|d0 dr]; [exact (Plain H)|]. clear Plain.
    destruct (eret ne) as [rv|] eqn:Er; [|unfold mabort in H; discriminate].
    assert (Wj : forall j w, nth_error (d0::dr) j = Some w -> exists t, ret_ty (ret h) (0+j) = Some t /\ asg (Some t) (tlookup (vars I) w) = true).
    { intros j w N. apply Nat.leb_le in Ld. exact (@forallb_nth (fun p => asg (Some (snd p)) (tlookup (vars I) (fst p))) (d0::dr) (ret_tys (ret h)) j w Ld Wr N). }
    assert (Kr : forall j x, nth_error rv j = Some x -> kinded O1 (ret_ty (ret h) (0+j)) x) by (intros j x N; exact (@te_ret _ _ _ _ Ne rv j x Er N)).
    destruct (@recvs_typed _ _ _ _ (d0::dr) rv 0 _ _ _ _ E2 Wj Kr H) as (-> & E3). exists O1. auto.
  - (* SLab *)
    cbn [exec_s] in H. unfold mbind in H. destruct (exec_s P f (SBlk xb) e s) as [[e1|] s1] eqn:X; [|discriminate]. unfold mret in H. injection H as <- <-.
    destruct (IH (SBlk xb) _ _ _ _ _ _ _ (body_ok_lab Bo) E Hp X) as (O1 & X1 & E1 & Hp1). exists O1. split; [exact X1|]. split; [exact (TyE_label xl E1)|exact Hp1]. Qed.

(* ====================== what [wf] says ====================== *)
Definition sobj (y:stmt) : list (nat*ty) := match y with SObj v t => [(v,t)] | _ => [] end.
Definition sobjs (x:stmt) : list (nat*ty) := flat_map sobj (st_all x).
Definition tadds (o:tenv) (l:list (nat*ty)) : tenv := fold_left (fun o vt => tadd o (fst vt) (snd vt)) l o.
Lemma tadds_app : forall o a b, tadds o (a ++ b) = tadds (tadds o a) b.
Proof. intros. unfold tadds. apply fold_left_app. Qed.
Lemma st_all_if : forall a b, st_all (SIf a b) = SIf a b :: flat_map st_all a ++ flat_map st_all b.
Proof. intros. cbn [st_all]. rewrite !st_all_go. reflexivity. Qed.
Lemma st_all_loop : forall b, st_all (SLoop b) = SLoop b :: flat_map st_all b.
Proof. intros. cbn [st_all]. rewrite st_all_go. reflexivity. Qed.
Lemma st_all_blk : forall b, st_all (SBlk b) = SBlk b :: flat_map st_all b.
Proof. intros. cbn [st_all]. rewrite st_all_go. reflexivity. Qed.
Lemma st_all_leaf : forall x, (match x with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => False | _ => True end) -> st_all x = [x].
Proof. intros x H. destruct x; try contradiction; reflexivity. Qed.
Lemma dnums_go : forall l, (fix go (l:list stmt) : list nat := match l with [] => [] | x :: r => dnums x ++ go r end) l = flat_map dnums l.
Proof. induction l as [|x r IH]; [reflexivity|]. cbn [flat_map]. rewrite IH. reflexivity. Qed.

(** the types of the objects of [infer] are those of the [SObj]s; its variables only grow *)
Lemma infer_go : forall P l ti,
  (fix go (l:list stmt) (ti:tinfo) {struct l} : tinfo := match l with [] => ti | s::r => go r (infer_s P s ti) end) l ti = infer_b P l ti.
Proof. intros P. induction l as [|x r IH]; intro ti; [reflexivity|]. apply IH. Qed.
Definition inf_ok (P:prog) (x:stmt) : Prop := forall ti, objs (infer_s P x ti) = tadds (objs ti) (sobjs x)
  /\ (forall v t, tlookup (vars ti) v = Some t -> tlookup (vars (infer_s P x ti)) v = Some t).
Lemma inf_list : forall P l, Forall (inf_ok P) l -> forall ti, objs (infer_b P l ti) = tadds (objs ti) (flat_map sobj (flat_map st_all l))
  /\ (forall v t, tlookup (vars ti) v = Some t -> tlookup (vars (infer_b P l ti)) v = Some t).
Proof. intros P l F. induction F as [|x r Hx Hr IH]; intro ti; [split; [reflexivity|auto]|]. cbn [infer_b flat_map].
  destruct (Hx ti) as (A & B). destruct (IH (infer_s P x ti)) as (C & D). split; [|auto].
  rewrite C, A, flat_map_app, tadds_app. reflexivity. Qed.
Lemma tlookup_tadd : forall e v t u w, tlookup e u = Some w -> tlookup (tadd e v t) u = Some w.
Proof. intros e v t u w H. unfold tadd. destruct (tlookup e v); [exact H|]. induction e as [|[a x] r IH]; [discriminate H|].
  cbn [app tlookup] in *. destruct (Nat.eqb a u); auto. Qed.
Lemma tlookup_fold_tadd : forall (l:list (nat*ty)) e u w, tlookup e u = Some w -> tlookup (fold_left (fun e (xt:nat*ty) => tadd e (fst xt) (snd xt)) l e) u = Some w.
Proof. induction l as [|x r IH]; intros e u w H; [exact H|]. cbn [fold_left]. apply IH, tlookup_tadd, H. Qed.
Lemma infer_leaf_ok : forall P x ti, (match x with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => False | _ => True end) ->
  objs (infer_leaf P x ti) = tadds (objs ti) (sobj x) /\ (forall v t, tlookup (vars ti) v = Some t -> tlookup (vars (infer_leaf P x ti)) v = Some t).
Proof. intros P x ti L. destruct x; try contradiction; cbn [infer_leaf sobj tadds fold_left];
    repeat match goal with |- context [match ?m with _ => _ end] => destruct m end; cbn [vars objs fst snd];
    (split; [reflexivity|intros; auto using tlookup_tadd, tlookup_fold_tadd]). Qed.
Lemma infer_ok : forall P x, inf_ok P x.
Proof. intros P. refine (stmt_ind2 (inf_ok P) _ _ _ _ _).
  - intros a b Ha Hb ti. cbn [infer_s]. rewrite !infer_go. unfold sobjs. rewrite st_all_if. cbn [flat_map sobj app]. rewrite flat_map_app, tadds_app.
    destruct (inf_list Ha ti) as (A & B). destruct (inf_list Hb (infer_b P a ti)) as (C & D). split; [rewrite C, A; reflexivity|auto].
  - intros b Hb ti. cbn [infer_s]. rewrite infer_go. unfold sobjs. rewrite st_all_loop. cbn [flat_map sobj app]. apply (inf_list Hb).
  - intros b Hb ti. cbn [infer_s]. rewrite infer_go. unfold sobjs. rewrite st_all_blk. cbn [flat_map sobj app]. apply (inf_list Hb).
  - intros x Hx ti. destruct x; try contradiction; cbn [infer_s]; unfold sobjs; cbn [st_all flat_map]; rewrite app_nil_r; apply infer_leaf_ok; exact Logic.I.
  - intros l b Hb. exact Hb. Qed.

Definition dn_ok (x:stmt) : Prop :=
  (forall v t, In (SObj v t) (st_all x) \/ In (SDecl v t) (st_all x) -> In v (dnums x))
  /\ incl (map fst (sobjs x)) (dnums x) /\ (NoDup (dnums x) -> NoDup (map fst (sobjs x))).
Lemma dn_list : forall l, Forall dn_ok l ->
  (forall v t, In (SObj v t) (flat_map st_all l) \/ In (SDecl v t) (flat_map st_all l) -> In v (flat_map dnums l))
  /\ incl (map fst (flat_map sobj (flat_map st_all l))) (flat_map dnums l)
  /\ (NoDup (flat_map dnums l) -> NoDup (map fst (flat_map sobj (flat_map st_all l)))).
Proof. intros l F. induction F as [|x r (A & B & C) Hr (IA & IB & IC)].
  - split; [intros v t [[]|[]]|]. split; [intros v []|intros _; constructor].
  - cbn [flat_map]. rewrite flat_map_app, map_app. split; [|split].
    + intros v t H. rewrite !in_app_iff in H. apply in_app_iff. destruct H as [[H|H]|[H|H]].
      * left. apply (A v t). auto.
      * right. apply (IA v t). auto.
      * left. apply (A v t). auto.
      * right. apply (IA v t). auto.
    + intros v H. apply in_app_iff in H. apply in_app_iff. destruct H as [H|H]; [left; apply B, H|right; apply IB, H].
    + intro N. assert (N1 : NoDup (dnums x)) by (exact (NoDup_app_remove_r _ _ N)).
      assert (N2 : NoDup (flat_map dnums r)) by (exact (NoDup_app_remove_l _ _ N)).
      apply nodup_app; [exact (C N1)|exact (IC N2)|]. intros v H1 H2. apply B in H1. apply IB in H2.
      clear - N H1 H2. induction (dnums x) as [|a d IHd]; [contradiction|]. cbn [app] in N. inversion N; subst. destruct H1 as [->|H1]; [|auto].
      apply H3. apply in_app_iff. right. exact H2. Qed.
Lemma dn_ok_all : forall x, dn_ok x.
Proof. refine (stmt_ind2 dn_ok _ _ _ _ _).
  - intros a b Ha Hb. unfold dn_ok, sobjs. rewrite st_all_if. cbn [dnums flat_map sobj app]. rewrite !dnums_go, <- !flat_map_app.
    assert (F : Forall dn_ok (a ++ b)) by (apply Forall_app; auto). destruct (dn_list F) as (A & B & C).
    split; [|auto]. intros v t H. apply (A v t). destruct H as [[H|H]|[H|H]]; try discriminate H; auto.
  - intros b Hb. unfold dn_ok, sobjs. rewrite st_all_loop. cbn [dnums flat_map sobj app]. rewrite !dnums_go. destruct (dn_list Hb) as (A & B & C).
    split; [|auto]. intros v t H. apply (A v t). destruct H as [[H|H]|[H|H]]; try discriminate H; auto.
  - intros b Hb. unfold dn_ok, sobjs. rewrite st_all_blk. cbn [dnums flat_map sobj app]. rewrite !dnums_go. destruct (dn_list Hb) as (A & B & C).
    split; [|auto]. intros v t H. apply (A v t). destruct H as [[H|H]|[H|H]]; try discriminate H; auto.
  - intros x Hx. unfold dn_ok, sobjs. rewrite (st_all_leaf x) by (destruct x; contradiction || exact Logic.I). cbn [flat_map]. rewrite app_nil_r.
    split; [|split].
    + intros v t [[H|[]]|[H|[]]]; subst x; left; reflexivity.
    + intros z Hz. destruct x; cbn [sobj map fst] in Hz; try (destruct Hz; fail). exact Hz.
    + intros _. destruct x; cbn [sobj map fst]; try constructor; [intros []|constructor].
  - intros l b (A & B & C). split; [|split; [exact B|exact C]]. intros v t H. apply (A v t). destruct H as [[H|H]|[H|H]]; try discriminate H; [left|right]; right; exact H. Qed.

Lemma tadds_look : forall l o v t, NoDup (map fst l) -> (forall u, In u (map fst l) -> tlookup o u = None) -> In (v,t) l -> tlookup (tadds o l) v = Some t.
Proof. induction l as [|[a x] r IH]; intros o v t N F H; [destruct H|]. cbn [map fst] in N. inversion N; subst. cbn [tadds fold_left fst snd].
  fold (tadds (tadd o a x) r). destruct H as [H|H].
  - injection H as -> ->. assert (K : tlookup (tadd o v t) v = Some t).
    { unfold tadd. rewrite (F v (or_introl eq_refl)). pose proof (F v (or_introl eq_refl)) as Z. clear - Z. induction o as [|[b y] o IHo]; cbn [app tlookup] in *.
      - rewrite Nat.eqb_refl. reflexivity.
      - destruct (Nat.eqb b v); [discriminate|auto]. }
    clear - K. revert K. generalize (tadd o v t). induction r as [|[b y] r IHr]; intros o' K; [exact K|]. apply IHr. apply tlookup_tadd, K.
  - apply IH; auto. intros u Iu. unfold tadd. destruct (tlookup o a) eqn:Q; [apply F; right; exact Iu|].
    assert (u <> a) by (intros ->; contradiction). pose proof (F u (or_intror Iu)) as Z. clear - Z H0. induction o as [|[b y] o IHo]; cbn [app tlookup] in *.
    + destruct (Nat.eqb_spec a u); [congruence|reflexivity].
    + destruct (Nat.eqb b u); [discriminate|auto]. Qed.
Lemma tlookup_some_in : forall e v t, tlookup e v = Some t -> exists p, In p e /\ fst p = v.
Proof. induction e as [|[a x] r IH]; intros v t H; [discriminate H|]. cbn [tlookup] in H. destruct (Nat.eqb_spec a v) as [<-|].
  - exists (a,x). split; [left; reflexivity|reflexivity].
  - destruct (IH _ _ H) as (p & A & B). exists p. split; [right; exact A|exact B]. Qed.
Lemma tlookup_nodup : forall e p, NoDup (map fst e) -> In p e -> tlookup e (fst p) = Some (snd p).
Proof. induction e as [|[a x] r IH]; intros p N H; [destruct H|]. cbn [map fst] in N. inversion N; subst. cbn [tlookup]. destruct H as [<-|H].
  - cbn [fst snd]. rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb_spec a (fst p)) as [->|]; [|apply IH; assumption]. exfalso. apply H2. apply in_map, H. Qed.
Lemma frame_put_look : forall I ids ti, (forall v, tlookup (vars ti) v = tlookup (vars I) v) -> (forall v, tlookup (objs ti) v = tlookup (objs I) v) ->
  (forall v, tlookup (sres ti) v = tlookup (sres I) v) ->
  (forall v, tlookup (vars (frame_put I ti ids ids)) v = tlookup (vars I) v) /\ (forall v, tlookup (objs (frame_put I ti ids ids)) v = tlookup (objs I) v)
  /\ (forall v, tlookup (sres (frame_put I ti ids ids)) v = tlookup (sres I) v).
Proof. intros I. induction ids as [|p r IH]; intros ti A B C; [repeat split; assumption|]. cbn [frame_put]. apply IH; intro v; unfold ti_put; cbn [vars objs sres];
    rewrite tlookup_tput; destruct (Nat.eqb_spec p v) as [<-|]; auto. Qed.

(** the facts of a well-formed programme *)
Theorem wf_prog_ok : forall P entry, wf P entry = true -> prog_ok (map resolve_fn P).
Proof.
  intros P entry W n h F. set (Q := map resolve_fn P). unfold wf in W. fold Q in W.
  do 4 (apply andb_prop in W as [W _]). apply andb_prop in W as [Lo Wq].
  unfold lowered in Lo. apply andb_prop in Lo as [_ Lf]. fold Q in F. assert (Ih : In h Q). { unfold find_fn in F. apply find_some in F. exact (proj1 F). }
  assert (Wh : wf_fn Q h = true) by (rewrite forallb_forall in Wq; exact (Wq _ Ih)).
  unfold Q in Ih. apply in_map_iff in Ih as (g & <- & Ig). rewrite forallb_forall in Lf. specialize (Lf _ Ig). unfold lower_fn in Lf.
  apply andb_prop in Lf as [Lf _]. apply andb_prop in Lf as [Sp Dt].
  destruct (resolve_body_idem g) as (Bi & Pi & _).
  set (I := infer Q (resolve_fn g)). assert (Ig0 : infer P (resolve_fn g) = I) by (unfold I, infer; symmetry; apply infer_b_res).
  assert (Ib : I = infer_b Q (resolve_body g) (mkTI (rparams g) [] [])).
  { unfold I, infer. rewrite Bi. reflexivity. }
  destruct (resolve_facts g) as (rout & rc & _ & Eo & _ & Rp & Np & _ & Rb & Nd & _). rewrite <- Eo in Rb, Nd. unfold dnl in Rb, Nd.
  assert (IL : Forall (inf_ok Q) (resolve_body g)) by (apply Forall_forall; intros x _; apply infer_ok).
  assert (DL : Forall dn_ok (resolve_body g)) by (apply Forall_forall; intros x _; apply dn_ok_all).
  destruct (inf_list IL (mkTI (rparams g) [] [])) as (Ob & Vm). rewrite <- Ib in Ob, Vm. cbn [vars objs] in Ob, Vm.
  destruct (dn_list DL) as (Din & _ & Dnd).
  assert (Sep : forall v t, tlookup (objs I) v = Some t -> tlookup (vars I) v = None).
  { intros v t H. unfold sep_fn in Sp. rewrite Ig0 in Sp. rewrite forallb_forall in Sp. destruct (tlookup_some_in _ _ H) as (p & Ip & <-).
    specialize (Sp _ Ip). destruct (tlookup (vars I) (fst p)); [discriminate|reflexivity]. }
  assert (Ns : forall v t, In (SObj v t) (body_all (resolve_body g)) \/ In (SDecl v t) (body_all (resolve_body g)) -> isstatn v = false).
  { intros v t H. apply Din in H. destruct (Rb v H) as (u & k & _ & _ & _ & S). exact S. }
  assert (Fp : forall p, In p (rparams g) -> tlookup (vars I) (fst p) = Some (snd p) /\ tlookup (objs I) (fst p) = None /\ isstatn (fst p) = false).
  { intros p Ip. assert (A : tlookup (vars I) (fst p) = Some (snd p)) by (apply Vm, tlookup_nodup; [exact Np|exact Ip]).
    split; [exact A|]. split.
    - destruct (tlookup (objs I) (fst p)) eqn:Z; [|reflexivity]. rewrite (Sep _ _ Z) in A. discriminate A.
    - destruct (Rp (fst p) (in_map fst _ _ Ip)) as (u & k & _ & _ & _ & S). exact S. }
  assert (Pm : params (resolve_fn g) = rparams g) by reflexivity.
  constructor; rewrite ?Pm; fold I.
  - intros x Ix y Iy. change (body (resolve_fn g)) with (resolve_body g) in Ix.
    assert (Ia : In y (body_all (resolve_body g))) by (unfold body_all; apply in_flat_map; eauto).
    split.
    + unfold wf_fn in Wh. fold I in Wh. change (body (resolve_fn g)) with (resolve_body g) in Wh.
      change (ret (resolve_fn g)) with (ret g) in Wh |- *. rewrite forallb_forall in Wh. exact (Wh _ Ia).
    + destruct y; try exact Logic.I.
      * (* SObj *)
        split; [exact (Ns v t (or_introl Ia))|]. assert (L : tlookup (objs I) v = Some t).
        { rewrite Ob. apply tadds_look; [exact (Dnd Nd)|intros; reflexivity|]. apply in_flat_map. exists (SObj v t). split; [exact Ia|left; reflexivity]. }
        split; [exact L|exact (Sep _ _ L)].
      * (* SDecl *)
        split; [exact (Ns v t (or_intror Ia))|]. unfold declty_fn in Dt. rewrite Ig0 in Dt. rewrite forallb_forall in Dt. specialize (Dt _ Ia). cbv beta iota in Dt.
        destruct (tlookup (vars I) v) as [tv|] eqn:Tv; [|discriminate Dt]. apply andb_prop in Dt as [Dt _]. apply ty_eqb_eq in Dt. subst tv.
        split; [reflexivity|]. destruct (tlookup (objs I) v) eqn:Z; [|reflexivity]. rewrite (Sep _ _ Z) in Tv. discriminate Tv.
  - exact Fp.
  - intros v t. unfold frame_ti. rewrite resolve_fn_idem. fold Q. fold I. change (params (resolve_fn g)) with (rparams g). rewrite Pi.
    rewrite (proj2 (proj2 (frame_put_look I (map fst (rparams g)) I (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl))) v). exact (fun K => K).
  - intro v. unfold frame_ti. rewrite resolve_fn_idem. fold Q. fold I. change (params (resolve_fn g)) with (rparams g). rewrite Pi.
    apply (frame_put_look I (map fst (rparams g)) I); reflexivity.
  - intro v. unfold frame_ti. rewrite resolve_fn_idem. fold Q. fold I. change (params (resolve_fn g)) with (rparams g). rewrite Pi.
    apply (frame_put_look I (map fst (rparams g)) I); reflexivity.
Qed.

(* ====================== the run ====================== *)
Definition init_oty_n (n:nat) : oty := fun o =>
  if Nat.eqb o 1 then Some global_ty else if Nat.eqb o (2+n) then Some (TSt sN)
  else if Nat.ltb o (2+n) then Some (stat_ty (o - 2)) else None.
Lemma TyH_init : forall n chs, TyH (init_oty_n n) (init_stn n chs).
Proof. intros n chs. assert (C : forall o ob, alook (objt (init_stn n chs)) o = Some ob -> o <= 2+n /\ cells ob = []).
  { intros o ob H. apply alook_In in H. cbn [init_stn objt] in H. destruct H as [H|H]; [injection H as <- <-; split; [lia|reflexivity]|].
    apply in_app_iff in H as [H|[H|[]]].
    - unfold static_objs in H. apply in_map_iff in H as (k & H & K). injection H as <- <-. apply in_seq in K. split; [lia|reflexivity].
    - injection H as <- <-. split; [lia|reflexivity]. }
  assert (G : forall k, k < n -> init_oty_n n (2+k) = Some (stat_ty k)).
  { intros k L. unfold init_oty_n. assert (A : Nat.eqb (2+k) 1 = false) by (apply Nat.eqb_neq; lia).
    assert (B : Nat.eqb (2+k) (2+n) = false) by (apply Nat.eqb_neq; lia). assert (C0 : Nat.ltb (2+k) (2+n) = true) by (apply Nat.ltb_lt; lia).
    rewrite A, B, C0. replace (2+k-2) with k by lia. reflexivity. }
  assert (G2 : init_oty_n n (2+n) = Some (TSt sN)).
  { unfold init_oty_n. assert (A : Nat.eqb (2+n) 1 = false) by (apply Nat.eqb_neq; lia). rewrite A, Nat.eqb_refl. reflexivity. }
  constructor; cbn [init_stn litid gid nid otys].
  7:{ intros o t H. apply alook_In in H. destruct H as [H|H]; [injection H as <- <-; reflexivity|]. apply in_app_iff in H as [H|[H|[]]].
      - apply in_map_iff in H as (k & H & K). injection H as <- <-. apply in_seq in K. apply G. lia.
      - injection H as <- <-. exact G2. }
  - intros k L. apply G. lia.
  - reflexivity.
  - exact G2.
  - intros o t H. unfold init_oty_n in H. destruct (Nat.eqb_spec o 1); [lia|]. destruct (Nat.eqb_spec o (2+n)); [lia|].
    destruct (Nat.ltb_spec o (2+n)); [lia|discriminate H].
  - intros o ob H. exact (proj1 (C _ _ H)).
  - intros o ob q x H K. rewrite (proj2 (C _ _ H)) in K. destruct K. Qed.

(** the state in which the evaluation root starts *)
Lemma root_typed : forall P entry m, wf P entry = true -> find_fn (map resolve_fn P) entry = Some m ->
  TyE (init_oty_n (snum_prog (map resolve_fn P))) (infer (map resolve_fn P) m) (ret m) (env_for (map resolve_fn P) m)
  /\ body_ok (map resolve_fn P) (infer (map resolve_fn P) m) (ret m) (SBlk (body m))
  /\ params m = [].
Proof. intros P entry m W F. pose proof (@wf_prog_ok P entry W _ _ F) as Fo.
  assert (Pn : params m = []).
  { unfold wf in W. do 3 (apply andb_prop in W as [W _]). apply andb_prop in W as [_ W].
    rewrite find_fn_res in F. destruct (find_fn P entry) as [g|]; [|discriminate F]. cbn [option_map] in F. injection F as <-.
    destruct (params g) eqn:Z; [|discriminate W]. change (params (resolve_fn g)) with (rparams g). unfold rparams. rewrite Z. reflexivity. }
  split; [|split; [|exact Pn]].
  - unfold env_for. rewrite Pn. cbn [map]. constructor; cbn [eti ert ev eo decl eret ewhy].
    + apply (fo_vars Fo).
    + apply (fo_objs Fo).
    + reflexivity.
    + intros v _. reflexivity.
    + intros v x [].
    + intros v o [].
    + intros d [].
    + intros xs i x K. discriminate K.
    + intros v n U. discriminate U.
    + exact (fo_sres Fo).
  - intros y Iy. rewrite st_all_blk in Iy. destruct Iy as [<-|Iy]; [split; [reflexivity|exact Logic.I]|].
    apply in_flat_map in Iy as (x & Ix & Iy). exact (fo_body Fo _ Ix _ Iy). Qed.

(* ====================== instances ====================== *)
Example kinded_pos : kinded (init_oty_n 0) (Some (TRef KM sN)) (VRef KM (2,[]) [] (FN 2)).
Proof. exists sN. split; [reflexivity|]. exists (TSt sN), (TSt sN). repeat split; try reflexivity. left. reflexivity. Qed.
Example kinded_neg : ~ kinded (init_oty_n 0) (Some (TRef KM sN)) (VRef KS (2,[]) [] (FN 2)).
Proof. intros (s & Q & _). discriminate Q. Qed.
End WithTable.
