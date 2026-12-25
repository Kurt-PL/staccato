(** KurtInstances.v -- every instance of a programme of generic subroutines whose bodies are accepted is written from them ([instance_written]), so
    [InstanceWritten.written_accepted] and [Whole.whole_safe] speak of it.  A generic subroutine has parameters, a result and routes over its type
    parameters, and each of its calls names a signature over type parameters and the types written for these, which may contain its own ([gsub]).
    An instance of it is the types written for its parameters.  Its calls go to subroutines that have the signature with the types composed
    ([meets]): the instance of a generic subroutine ([instance_meets]), the subroutine of the implantation that the types select, for a method of
    a protocol ([implantation_meets]), or the dispatcher of a pointer type ([pointer_meets]).  Which one it is can differ from instance to instance. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule Check Wf ModuleInline Resolve CrossRoutes InstanceFrame InstanceWalkRel InstanceWalk InstanceAccept CallContract Trace TraceSem Honest InstanceWrite InstanceWritten KurtTypes.
Import ListNotations.

(* ---------- the condition on a generic body does not depend on what is written ---------- *)
Section Same.
Context {TB:Table}.
Variables N1 N2 : targs.
Hypothesis Si : forall t, isp N1 t = isp N2 t.
Hypothesis Ss : forall t, std N1 t = std N2 t.
Lemma fb_ext : forall (A:Type) (p q:A -> bool) l, (forall a, In a l -> p a = q a) -> forallb p l = forallb q l.
Proof. intros A p q l H. induction l as [|a l IH]; [reflexivity|]. cbn [forallb]. rewrite (H a (or_introl eq_refl)), IH; [reflexivity|]. intros b I. apply H. right. exact I. Qed.
Lemma agree_same : forall a b, agree N1 a b = agree N2 a b. Proof. intros. unfold agree. rewrite !Si, !Ss. reflexivity. Qed.
Lemma nonop_same : forall T vok v, nonop N1 T vok v = nonop N2 T vok v. Proof. intros. unfold nonop. rewrite Si. reflexivity. Qed.
Lemma pok_same : forall T ti vok p, pok N1 T ti vok p = pok N2 T ti vok p.
Proof. intros T ti vok. induction p as [o q|v q|c IH q]; cbn [pok]; [reflexivity|apply nonop_same|]. rewrite IH. destruct (place_ty ti c); [rewrite Si|]; reflexivity. Qed.
Lemma leaf_same : forall T ti vok P rt s, leaf_ok N1 T ti vok P rt s = leaf_ok N2 T ti vok P rt s.
Proof. intros T ti vok P rt s. destruct s; cbn [leaf_ok]; try reflexivity; rewrite ?pok_same, ?nonop_same, ?agree_same, ?Ss; try reflexivity.
  - destruct (place_ty ti p); rewrite ?agree_same; reflexivity.
  - destruct (place_ty ti p); rewrite ?agree_same; reflexivity.
  - apply fb_ext. intros iu _. destruct (ret_ty rt (fst iu)); rewrite ?agree_same; reflexivity.
  - destruct (find_fn P f); [|reflexivity]. do 2 f_equal. apply fb_ext. intros. apply agree_same.
  - unfold cpy. rewrite Si. reflexivity. Qed.
Lemma body_same : forall T ti vok P rt s, body_ok N1 T ti vok P rt s = body_ok N2 T ti vok P rt s.
Proof. intros T ti vok P rt.
  assert (L : forall l, Forall (fun s => body_ok N1 T ti vok P rt s = body_ok N2 T ti vok P rt s) l -> forallb (body_ok N1 T ti vok P rt) l = forallb (body_ok N2 T ti vok P rt) l).
  { intros l H. apply fb_ext. apply Forall_forall. exact H. }
  apply (stmt_ind_l (fun s => body_ok N1 T ti vok P rt s = body_ok N2 T ti vok P rt s)). intro s. destruct s; try apply leaf_same.
  - intros Ha Hb. cbn [body_ok]. rewrite (L a Ha), (L b Hb). reflexivity.
  - intros Ha. cbn [body_ok]. exact (L b Ha).
  - intros Ha. cbn [body_ok]. exact (L b Ha).
  - intros Ha. cbn [body_ok]. exact (L b Ha). Qed.
Lemma gen_ok_same : forall P g, gen_ok N1 P g = gen_ok N2 P g.
Proof. intros P g. unfold gen_ok. f_equal. f_equal; [f_equal; f_equal; apply fb_ext; intros; rewrite Ss; reflexivity|]. apply fb_ext. intros. apply body_same. Qed.
End Same.

Section Programme.
Context {TB:Table}.
Variable fld : nat -> list (nat*kty).
Variables (cell : kty -> nat) (str : nat -> list kty -> nat) (pst : nat -> nat).
Variable cp : nat -> bool.   (* the copyable type parameters: those of the whole programme are numbered apart *)
Variable d0 : nat.
Variable what : nat -> option code.
Variable Has : kty -> Prop.
Abbreviation LT := (lty cell str pst cp d0).

(** a generic subroutine, or a signature alone: a method of a protocol, with a type parameter for [selftype], or the type of a subroutine pointer.  A
    call of the body names a callee [c]; [g_calls] gives the signature that it is judged by, by number, and what is written for the type parameters of
    that one *)
Record gsub := mkG {
  g_ps : list (nat*kty); g_ret : option kty; g_rs : list (slot*slot);
  g_body : list stmt;
  g_calls : list (nat * (nat * (nat -> kty))) }.
Variable G : nat -> option gsub.
(** the names: the [i]th constituent of a parameter, and that of a variable of a generic body *)
Variables (pn enc : nat -> nat -> nat) (mv ix : nat -> nat).
Hypothesis pn_inj : forall p i q j, pn p i = pn q j -> p = q /\ i = j.
Hypothesis enc_mv : forall v i, mv (enc v i) = v.
Hypothesis enc_ix : forall v i, ix (enc v i) = i.
Hypothesis enc_st : forall v i, isstatn (enc v i) = false.
Variables (lw sw : Syntax.place -> bool).
Hypothesis RP : represents fld cell str pst cp d0 what Has.
Abbreviation TY := (fun t => types_of (LT t)).

(** what the parameter [p] of the type [t] is, the types [r] written for the type parameters of the signature *)
Definition par_names (r:nat -> kty) (p:nat) (t:kty) : list nat := map (pn p) (seq 0 (length (TY (psub r t)))).
Definition sig_ps (r:nat -> kty) (ps:list (nat*kty)) : list (nat*ty) :=
  flat_map (fun pt => map (fun i => (pn (fst pt) i, nth i (TY (psub r (snd pt))) TInt)) (seq 0 (length (TY (psub r (snd pt)))))) ps.
Definition names_in (r:nat -> kty) (ps:list (nat*kty)) (p:nat) : list nat := flat_map (fun pt => if Nat.eqb (fst pt) p then par_names r p (snd pt) else []) ps.
(** the heading of [g] at [r] *)
Definition head_at (r:nat -> kty) (c:nat) (g:gsub) (b:list stmt) : fn :=
  mkFn c (sig_ps r (g_ps g)) (option_map (fun t => LT (psub r t)) (g_ret g)) (Some (prod_routes (names_in r (g_ps g)) (g_rs g))) b.
Definition own (k:nat) (g:gsub) : fn := head_at KPar k g (g_body g).
(** the headings that the body of [g] is judged with: each callee at the types that the call writes *)
Definition headings (g:gsub) : prog :=
  flat_map (fun c => match G (fst (snd c)) with Some g' => [head_at (snd (snd c)) (fst c) g' []] | None => [] end) (g_calls g).
Lemma psub_id : forall t, psub KPar t = t.
Proof. apply kty_all; try reflexivity.
  - intros k t H. cbn [psub]. rewrite H. reflexivity.
  - intros d l H. cbn [psub]. f_equal. rewrite <- (map_id l) at 2. apply map_ext_Forall, H. Qed.

(** what is written for the type parameters of [g]; the calls go by [fn_], and [cm] says of what parameter of the heading each parameter is *)
Definition targs_at (f:nat -> kty) (fn_:nat -> nat) (cm:nat -> nat -> nat) : targs := sub_targs cell str pst cp d0 what f enc mv ix fn_ cm lw sw.
(** the types that are written for the parameters of [g] can be: the programme has the types that come of them, and what is copyable has no exclusive
    constituent *)
Record fits (f:nat -> kty) : Prop := {
  ft_has : forall t, Has t -> Has (psub f t);
  ft_copy : forall i, Has (KPar i) -> cp i = true -> no_excl cell str pst cp d0 (f i) }.

Section One.
Variables (f:nat -> kty) (fn_:nat -> nat) (cm:nat -> nat -> nat).
Hypothesis Ft : fits f.
Lemma at_ok : targs_ok (targs_at f fn_ cm).
Proof. destruct Ft as [A C]. exact (subst_ok fld cell str pst cp d0 what Has RP f A C enc mv ix fn_ cm lw sw enc_mv enc_ix enc_st). Qed.
Lemma at_vcs : forall t, Has t -> flat_map (vcs (targs_at f fn_ cm)) (TY t) = TY (psub f t).
Proof. destruct Ft as [A C]. exact (vcs_sub fld cell str pst cp d0 what Has RP f A enc mv ix fn_ cm lw sw). Qed.
End One.
(** the condition on a body, at whatever is written *)
Lemma gen_once : forall f f' fn_ fn' cm cm' P h, gen_ok (targs_at f fn_ cm) P h = gen_ok (targs_at f' fn' cm') P h.
Proof. intros f f' fn_ fn' cm cm' P h. apply gen_ok_same.
  - intros [| |k s]; try reflexivity. unfold isp, par. cbn [targs_at sub_targs i_arg]. unfold sub_arg. destruct (what s) as [[| |]|]; reflexivity.
  - intros [| |k s]; try reflexivity. unfold std. cbn [targs_at sub_targs i_arg i_cp]. unfold sub_arg, sub_cp. destruct (what s) as [[| |]|]; reflexivity. Qed.

(* ---------- the parameters of an instance ---------- *)
Lemma in_sig : forall r ps x u, In (x,u) (sig_ps r ps) -> exists p t i, In (p,t) ps /\ i < length (TY (psub r t)) /\ x = pn p i /\ u = nth i (TY (psub r t)) TInt.
Proof. intros r ps x u I. unfold sig_ps in I. apply in_flat_map in I as ([p t] & Ip & I). apply in_map_iff in I as (i & E & I). injection E as <- <-. apply in_seq in I. exists p, t, i. cbn [fst snd] in *. repeat split; [exact Ip|lia]. Qed.
Lemma sig_nodup : forall r ps, NoDup (map fst ps) -> NoDup (map fst (sig_ps r ps)).
Proof. intros r ps. induction ps as [|[p t] ps IH]; intro D; [constructor|]. cbn [map fst] in D. apply NoDup_cons_iff in D as [D1 D2]. unfold sig_ps. cbn [flat_map fst snd]. rewrite map_app, map_map. cbn [fst]. apply NoDup_app; [|exact (IH D2)|].
  - apply NoDup_map_NoDup_ForallPairs; [|apply seq_NoDup]. intros i j _ _ E. exact (proj2 (pn_inj _ _ _ _ E)).
  - intros x I J. apply in_map_iff in I as (i & <- & _). apply in_map_iff in J as ([y u] & E & J). cbn [fst] in E. subst y. destruct (in_sig _ _ _ _ J) as (q & t' & j & Iq & _ & E & _). destruct (pn_inj _ _ _ _ E) as [-> _]. apply D1. exact (in_map fst _ _ Iq). Qed.
Lemma map_nth_all : forall l:list ty, map (fun i => nth i l TInt) (seq 0 (length l)) = l.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn [length seq map nth]. f_equal. rewrite <- seq_shift, map_map. exact IH. Qed.
Lemma sig_types : forall r ps, map snd (sig_ps r ps) = flat_map (fun pt => TY (psub r (snd pt))) ps.
Proof. intros r ps. unfold sig_ps. rewrite map_flat. apply flat_map_ext. intros [p t]. rewrite map_map. cbn [snd]. apply map_nth_all. Qed.
Lemma look_params : forall (ps:list (nat*ty)) e x u, NoDup (map fst ps) -> In (x,u) ps -> tlookup (ps ++ e) x = Some u.
Proof. intros ps e x u. induction ps as [|[y w] ps IH]; intros D I; [destruct I|]. cbn [map fst] in D. apply NoDup_cons_iff in D as [D1 D2]. cbn [app tlookup]. destruct (Nat.eqb_spec y x) as [->|Ne].
  - destruct I as [I|I]; [injection I as ->; reflexivity|]. exfalso. apply D1. exact (in_map fst _ _ I).
  - destruct I as [I|I]; [injection I as -> _; congruence|exact (IH D2 I)]. Qed.
Section Callee.
Variables (N:targs) (H:prog) (nm:nat) (h0:fn).
Hypothesis OK : targs_ok N.
Hypothesis Nd : NoDup (map fst (params h0)).
Lemma w_names : map fst (params (write N H nm h0)) = flat_map (vs N (gty h0)) (map fst (params h0)).
Proof. cbn [write params]. rewrite map_flat, InstanceWrite.flat_map_map. apply flat_map_ext. intros [x u]. rewrite map_map. cbn [fst]. apply map_id. Qed.
Lemma w_nodup : NoDup (map fst (params (write N H nm h0))).
Proof. rewrite w_names. exact (flat_nodup N OK (gty h0) _ Nd). Qed.
Lemma w_gty : forall x u, In (x,u) (params h0) -> gty h0 x = u.
Proof. intros x u I. unfold gty, gtypes. rewrite (look_params _ _ x u Nd I). reflexivity. Qed.
Lemma w_types : map snd (params (write N H nm h0)) = flat_map (vcs N) (map snd (params h0)).
Proof. cbn [write params]. rewrite map_flat, InstanceWrite.flat_map_map. apply flat_map_ext_in. intros [x u] I. rewrite map_map. cbn [fst snd]. rewrite <- (w_gty x u I). unfold vs. rewrite map_map.
  rewrite <- (map_nth_all (vcs N (gty h0 x))) at 2. apply map_ext. intro i. apply (vty_enc N OK). Qed.
End Callee.
Lemma further_prod : forall lf rs, (forall a b, In (a,b) rs -> lifts lf a <> []) -> further_ret (prod_routes lf rs) = further_ret rs.
Proof. intros lf rs. unfold prod_routes, further_ret. induction rs as [|[a b] rs IH]; intro H; [reflexivity|]. cbn [flat_map existsb fst snd]. rewrite existsb_app, IH by (intros; apply (H a0 b0); right; assumption). f_equal.
  pose proof (H a b (or_introl eq_refl)) as Na. destruct (lifts lf a) as [|x A]; [congruence|]. clear H Na IH.
  assert (Y : forall a0 c, existsb (fun r:slot*slot => match snd r with SlRet l => Nat.eqb l 3 | _ => false end) (map (fun y => (a0,y)) c) = existsb (fun s => match s with SlRet l => Nat.eqb l 3 | _ => false end) c).
  { intros a0 c. induction c as [|y c IHc]; [reflexivity|]. cbn [map existsb snd]. rewrite IHc. reflexivity. }
  assert (Zb : existsb (fun s => match s with SlRet l => Nat.eqb l 3 | _ => false end) (lifts lf b) = match b with SlRet l => Nat.eqb l 3 | _ => false end).
  { destruct b as [p l|l|]; cbn [lifts existsb]; [|apply orb_false_r|reflexivity]. induction (lf p) as [|q r IH]; [reflexivity|exact IH]. }
  assert (Lp : forall (x0:slot) (A0 c:list slot), list_prod (x0 :: A0) c = map (fun y => (x0,y)) c ++ list_prod A0 c) by reflexivity.
  revert x. induction A as [|y A IHA]; intro x; rewrite Lp, existsb_app, Y, Zb; [apply orb_false_r|]. rewrite IHA. apply orb_diag. Qed.

(* ====================== the instances ====================== *)
(** what is asked of a signature *)
Record sound_sig (g:gsub) : Prop := {
  ss_names : NoDup (map fst (g_ps g));
  ss_types : (forall p t, In (p,t) (g_ps g) -> Has t) /\ (forall t, g_ret g = Some t -> Has t);
  (* a route names parameters of its signature *)
  ss_routes : forall a b p l, In (a,b) (g_rs g) -> a = SlP p l \/ b = SlP p l -> In p (map fst (g_ps g)) }.
(** what is asked of a generic subroutine that has a body, once *)
Record sound_sub (k:nat) (g:gsub) : Prop := {
  (* each call names a signature of the programme, and the types that it writes give the parameters types that the programme has *)
  ss_calls : NoDup (map fst (g_calls g)) /\ (forall c, In c (fn_calls (own k g)) -> In c (map fst (g_calls g))) /\
    (forall c k' r, In (c,(k',r)) (g_calls g) -> exists g', G k' = Some g' /\ forall p t, In (p,t) (g_ps g') -> Has (psub r t));
  (* no object of the body has the name of a constituent of a variable *)
  ss_apart : forall v i, ~ In (enc v i) (keys (flat_map obs (g_body g)));
  ss_ok : gen_ok (targs_at KPar (fun c => c) (fun _ _ => 0)) (headings g) (own k g) = true;
  ss_accepted : frame_ok (headings g) no_dtor false false (own k g) }.
(** the signatures that have a body *)
Variable judged : nat -> Prop.
Hypothesis Sig : forall k g, G k = Some g -> sound_sig g.
Hypothesis Sound : forall k g, G k = Some g -> judged k -> sound_sub k g.
Definition no_cm : nat -> nat -> nat := fun _ _ => 0.
(** [h] is the instance [n] of the subroutine [k] at the types [f] *)
Definition is_instance (n k:nat) (f:nat -> kty) (fn_:nat -> nat) (h:fn) : Prop := exists g, G k = Some g /\ judged k /\ fits f /\ h = write (targs_at f fn_ no_cm) (headings g) n (own k g).
(** [h] has the signature [g] with the types [f] written in: [nm p] are the constituents of the parameter [p]; the routes are those of [g] *)
Definition meets (f:nat -> kty) (g:gsub) (h:fn) : Prop := exists nm:nat -> list nat,
  map fst (params h) = flat_map (fun pt => nm (fst pt)) (g_ps g) /\ NoDup (map fst (params h)) /\
  (forall p t, In (p,t) (g_ps g) -> length (nm p) = length (TY (psub f t))) /\
  map snd (params h) = flat_map (fun pt => TY (psub f (snd pt))) (g_ps g) /\
  ret h = option_map (fun t => LT (psub f t)) (g_ret g) /\
  (forall a b, In (a,b) (s12_routes h) -> In (a,b) (prod_routes nm (g_rs g))) /\
  further_ret (s12_routes h) = further_ret (g_rs g).
(** each call of an instance goes in [Q] to a subroutine that has the signature that the call names, at the types that the call writes, with [f] written
    into them *)
Definition linked (Q:prog) (k:nat) (f:nat -> kty) (fn_:nat -> nat) : Prop := forall g c k' r g', G k = Some g -> In (c,(k',r)) (g_calls g) -> G k' = Some g' ->
  exists h', find_fn Q (fn_ c) = Some h' /\ meets (fun i => psub f (r i)) g' h'.
(** the subroutine [a] of an implantation, at the types [fa], provides the method [m] of the protocol, at the types [fm]: the same parameters and result,
    and the same routes (specification 9.4) *)
Definition provides (fa:nat -> kty) (a:gsub) (fm:nat -> kty) (m:gsub) : Prop :=
  Forall2 (fun x y => fst x = fst y /\ psub fa (snd x) = psub fm (snd y)) (g_ps a) (g_ps m) /\
  option_map (psub fa) (g_ret a) = option_map (psub fm) (g_ret m) /\ g_rs a = g_rs m.

Lemma find_heading : forall g c k' r g', NoDup (map fst (g_calls g)) -> (forall c0 k0 r0, In (c0,(k0,r0)) (g_calls g) -> exists g0, G k0 = Some g0) -> In (c,(k',r)) (g_calls g) -> G k' = Some g' ->
  find_fn (headings g) c = Some (head_at r c g' []).
Proof. intros g c k' r g' D Ex I Eg. unfold headings. revert D Ex I. induction (g_calls g) as [|[c0 [k0 r0]] l IH]; intros D Ex I; [destruct I|]. cbn [map fst] in D. apply NoDup_cons_iff in D as [D1 D2]. cbn [flat_map fst snd].
  destruct (Ex c0 k0 r0 (or_introl eq_refl)) as (g0 & E0). rewrite E0. cbn [app]. unfold find_fn. cbn [find head_at mkFn fname]. destruct (Nat.eqb_spec c0 c) as [->|Ne].
  - destruct I as [I|I]; [injection I as -> ->; rewrite E0 in Eg; injection Eg as ->; reflexivity|]. exfalso. apply D1. exact (in_map fst _ _ I).
  - destruct I as [I|I]; [injection I as -> _ _; congruence|]. apply (IH D2); [|exact I]. intros c1 k1 r1 J. exact (Ex c1 k1 r1 (or_intror J)). Qed.
Lemma ty_leaf : forall t, Has t -> 0 < length (TY t).
Proof. intros t Ht. pose proof (has_leaf fld cell str pst cp d0 what Has RP (S (match LT t with TSt c => trank c | _ => 0 end)) t Ht) as L.
  assert (N : leaves (LT t) <> []) by (apply L; destruct (LT t); try exact Logic.I; lia). unfold types_of. rewrite length_map. destruct (leaves (LT t)); [congruence|cbn; lia]. Qed.
Lemma in_names : forall r ps p t i, In (p,t) ps -> i < length (TY (psub r t)) -> In (pn p i) (names_in r ps p).
Proof. intros r ps p t i I L. unfold names_in. apply in_flat_map. exists (p,t). split; [exact I|]. cbn [fst snd]. rewrite Nat.eqb_refl. unfold par_names. apply in_map, in_seq. lia. Qed.
Lemma names_inv : forall r ps p x, In x (names_in r ps p) -> exists t i, In (p,t) ps /\ i < length (TY (psub r t)) /\ x = pn p i.
Proof. intros r ps p x I. unfold names_in in I. apply in_flat_map in I as ([q t] & Ip & I). cbn [fst snd] in I. destruct (Nat.eqb_spec q p) as [->|]; [|destruct I]. unfold par_names in I. apply in_map_iff in I as (i & <- & I). apply in_seq in I. exists t, i. repeat split; [exact Ip|lia]. Qed.
Lemma lifts_ne : forall r ps, (forall p t, In (p,t) ps -> Has (psub r t)) -> forall a, (forall p l, a = SlP p l -> In p (map fst ps)) -> lifts (names_in r ps) a <> [].
Proof. intros r ps H a A. destruct a as [p l|l|]; try discriminate. cbn [lifts]. specialize (A p l eq_refl). apply in_map_iff in A as ([q t] & E & I). cbn [fst] in E. subst q.
  pose proof (in_names r ps p t 0 I (ty_leaf _ (H p t I))) as J. destruct (names_in r ps p); [destruct J|discriminate]. Qed.
Lemma combine_flat : forall (A B C:Type) (F:A -> list B) (H:A -> list C) l x y, (forall a, In a l -> length (F a) = length (H a)) -> In (x,y) (combine (flat_map F l) (flat_map H l)) -> exists a, In a l /\ In (x,y) (combine (F a) (H a)).
Proof. intros A B C F H l x y L I. induction l as [|a l IH]; [destruct I|]. cbn [flat_map] in I. rewrite combine_split in I by (apply L; left; reflexivity). apply in_app_iff in I as [I|I]; [exists a; split; [left; reflexivity|exact I]|].
  destruct IH as (b & Ib & J); [intros; apply L; right; assumption|exact I|]. exists b. split; [right; exact Ib|exact J]. Qed.

Lemma nodup_same : forall (A B:Type) (F:A -> list B) l a b y, NoDup (flat_map F l) -> In a l -> In b l -> In y (F a) -> In y (F b) -> a = b.
Proof. intros A B F l a b y. induction l as [|x l IH]; intros D Ia Ib Ja Jb; [destruct Ia|]. cbn [flat_map] in D.
  assert (X : forall z, In z l -> In y (F z) -> In y (F x) -> False).
  { intros z Iz Jz Jx. clear - D Iz Jz Jx. induction (F x) as [|w v IHv]; [destruct Jx|]. cbn [app] in D. apply NoDup_cons_iff in D as [D1 D2]. destruct Jx as [->|Jx]; [|exact (IHv D2 Jx)].
    apply D1. apply in_or_app. right. apply in_flat_map. exists z. auto. }
  destruct Ia as [->|Ia], Ib as [->|Ib]; [reflexivity|destruct (X b Ib Jb Ja)|destruct (X a Ia Ja Jb)|]. apply IH; auto. clear - D. induction (F x) as [|w v IHv]; [exact D|]. cbn [app] in D. apply NoDup_cons_iff in D as [_ D]. exact (IHv D). Qed.

Section Call.
(** the call [c] of an instance at [f] of a body: the signature [gs] at the types [r] that the call writes; [h'] has it, with [f] written in *)
Variables (f r:nat -> kty) (fn_:nat -> nat) (c k':nat) (gs:gsub) (h':fn).
Hypotheses (Ff : fits f) (Eg : G k' = Some gs) (M : meets (fun i => psub f (r i)) gs h').
Hypothesis At : forall p t, In (p,t) (g_ps gs) -> Has (psub r t).
Abbreviation N0 := (targs_at f fn_ no_cm).
Abbreviation hc := (head_at r c gs []).
Abbreviation f' := (fun i => psub f (r i)).
Lemma call_nodup : NoDup (map fst (params h')). Proof. destruct M as (nm & _ & D & _). exact D. Qed.
Lemma call_types : map snd (params h') = flat_map (vcs N0) (map snd (params hc)).
Proof. destruct M as (nm & _ & _ & _ & T & _). rewrite T. cbn [head_at mkFn params]. rewrite sig_types, flat_map_flat. apply flat_map_ext_in. intros [p t] I. cbn [snd].
  rewrite (at_vcs f fn_ no_cm Ff _ (At p t I)), psub_psub. reflexivity. Qed.
Lemma call_owner : forall nm, map fst (params h') = flat_map (fun pt => nm (fst pt)) (g_ps gs) -> (forall p t, In (p,t) (g_ps gs) -> length (nm p) = length (TY (psub f' t))) ->
  forall p y, In p (map fst (g_ps gs)) -> In y (nm p) -> In (owner_of N0 hc h' y) (names_in r (g_ps gs) p).
Proof. intros nm Nm Ln p y Ip Iy. apply in_map_iff in Ip as ([p0 t] & E & I). cbn [fst] in E. subst p0. pose proof call_nodup as D'.
  set (F := fun pt:nat*kty => nm (fst pt)).
  set (B := fun pt:nat*kty => flat_map (fun xu:nat*ty => repeat (fst xu) (length (vcs N0 (snd xu)))) (map (fun j => (pn (fst pt) j, nth j (TY (psub r (snd pt))) TInt)) (seq 0 (length (TY (psub r (snd pt))))))).
  assert (Tb : flat_map (fun xu => repeat (fst xu) (length (vcs N0 (snd xu)))) (params hc) = flat_map B (g_ps gs)).
  { unfold B. cbn [head_at mkFn params]. unfold sig_ps. rewrite flat_map_flat. reflexivity. }
  assert (Ow : owners N0 hc h' = combine (flat_map F (g_ps gs)) (flat_map B (g_ps gs))) by (unfold owners; rewrite Tb, Nm; reflexivity).
  assert (Le : forall pt, In pt (g_ps gs) -> length (F pt) = length (B pt)).
  { intros [q u] Iq. unfold F, B. cbn [fst snd]. rewrite (Ln q u Iq).
    assert (L2 : forall l, length (flat_map (fun xu:nat*ty => repeat (fst xu) (length (vcs N0 (snd xu)))) l) = length (flat_map (vcs N0) (map snd l))).
    { induction l as [|x l IHl]; [reflexivity|]. cbn [flat_map map]. rewrite !length_app, repeat_length, IHl. reflexivity. }
    rewrite L2, map_map. cbn [snd]. rewrite map_nth_all, (at_vcs f fn_ no_cm Ff _ (At q u Iq)), psub_psub. reflexivity. }
  assert (Yn : In y (flat_map F (g_ps gs))) by (apply in_flat_map; exists (p,t); auto).
  assert (Lb : length (flat_map F (g_ps gs)) = length (flat_map B (g_ps gs))).
  { clear - Le. induction (g_ps gs) as [|x l IHl]; [reflexivity|]. cbn [flat_map]. rewrite !length_app, (Le x (or_introl eq_refl)), IHl; [reflexivity|]. intros; apply Le; right; assumption. }
  pose proof Yn as Yn'. apply In_nth_error in Yn as (m & Em). assert (Lm : m < length (flat_map B (g_ps gs))) by (rewrite <- Lb; apply nth_error_Some; congruence).
  destruct (nth_error (flat_map B (g_ps gs)) m) as [o|] eqn:Eo; [|apply nth_error_None in Eo; lia].
  assert (Io : In (y,o) (owners N0 hc h')) by (rewrite Ow; apply in_combine_nth; exists m; auto).
  unfold owner_of. rewrite (alook_in _ y o); [| |exact Io].
  - rewrite Ow in Io. destruct (combine_flat _ _ _ F B (g_ps gs) y o Le Io) as ([q u] & Iq & J). pose proof (in_combine_l _ _ _ _ J) as J1. pose proof (in_combine_r _ _ _ _ J) as J2.
    assert (Eq : (q,u) = (p,t)). { apply (nodup_same _ _ F (g_ps gs)) with (y := y); [change (flat_map F (g_ps gs)) with (flat_map (fun pt => nm (fst pt)) (g_ps gs)); rewrite <- Nm; exact D'|exact Iq|exact I|exact J1|exact Iy]. }
    injection Eq as -> ->. unfold B in J2. apply in_flat_map in J2 as ([x w] & Ix & J2). apply repeat_spec in J2. cbn [fst] in J2. subst o. apply in_map_iff in Ix as (j' & E & Ij). injection E as <- _. apply in_seq in Ij. cbn [fst snd] in Ij.
    exact (in_names r (g_ps gs) p t j' I ltac:(lia)).
  - unfold owners. clear - D'. revert D'. generalize (map fst (params h')) (flat_map (fun xu => repeat (fst xu) (length (vcs N0 (snd xu)))) (params hc)). intro a. induction a as [|z a IHa]; intros b D; [constructor|]. destruct b as [|w b]; [constructor|].
    apply NoDup_cons_iff in D as [D1 D2]. cbn. constructor; [|exact (IHa b D2)]. intro J. apply D1. apply in_map_iff in J as ([u v] & <- & J). exact (in_combine_l _ _ _ _ J). Qed.
Lemma call_routes : forall a b, In (a,b) (s12_routes h') -> In (ksl (owner_of N0 hc h') a, ksl (owner_of N0 hc h') b) (s12_routes hc).
Proof. intros a b I. destruct M as (nm & Nm & _ & Ln & _ & _ & Rt & _). apply Rt in I. unfold prod_routes in I. apply in_flat_map in I as ([a0 b0] & I0 & I). cbn [fst snd] in I. apply in_prod_iff in I as [Ia Ib].
  unfold s12_routes. cbn [head_at mkFn routes]. unfold prod_routes. apply in_flat_map. exists (a0,b0). split; [exact I0|]. cbn [fst snd].
  assert (K : forall s0 s, (forall p l, s0 = SlP p l -> In p (map fst (g_ps gs))) -> In s (lifts nm s0) -> In (ksl (owner_of N0 hc h') s) (lifts (names_in r (g_ps gs)) s0)).
  { intros s0 s P J. destruct s0 as [p l|l|]; cbn [lifts] in *; [|destruct J as [<-|[]]; left; reflexivity|destruct J as [<-|[]]; left; reflexivity].
    apply in_map_iff in J as (y & <- & J). cbn [ksl]. apply (in_map (fun q => SlP q l)). exact (call_owner nm Nm Ln p y (P p l eq_refl) J). }
  pose proof (ss_routes _ (Sig _ _ Eg)) as Rn. apply in_prod; [exact (K _ _ (fun p l E => Rn _ _ p l I0 (or_introl E)) Ia)|exact (K _ _ (fun p l E => Rn _ _ p l I0 (or_intror E)) Ib)]. Qed.
Lemma call_further : further_ret (s12_routes h') = further_ret (s12_routes hc).
Proof. destruct M as (nm & _ & _ & _ & _ & _ & _ & Fu). rewrite Fu. unfold s12_routes. cbn [head_at mkFn routes]. rewrite further_prod; [reflexivity|].
  intros a b I. apply lifts_ne; [exact At|]. intros p l ->. exact (ss_routes _ (Sig _ _ Eg) _ _ p l I (or_introl eq_refl)). Qed.
End Call.

(* ---------- who has a signature ---------- *)
Lemma names_one : forall r ps p t, NoDup (map fst ps) -> In (p,t) ps -> names_in r ps p = par_names r p t.
Proof. intros r ps p t. unfold names_in. induction ps as [|[q u] ps IH]; intros D I; [destruct I|]. cbn [map fst] in D. apply NoDup_cons_iff in D as [D1 D2]. cbn [flat_map fst snd].
  assert (Z : forall l, ~ In p (map fst l) -> flat_map (fun pt => if Nat.eqb (fst pt) p then par_names r p (snd pt) else []) l = []).
  { induction l as [|[x w] l IHl]; intro N; [reflexivity|]. cbn [flat_map fst snd map] in *. destruct (Nat.eqb_spec x p) as [->|_]; [destruct N; left; reflexivity|]. apply IHl. intro J. apply N. right. exact J. }
  destruct I as [I|I]; [injection I as -> ->; rewrite Nat.eqb_refl, (Z ps D1); apply app_nil_r|]. destruct (Nat.eqb_spec q p) as [->|_]; [destruct D1; exact (in_map fst _ _ I)|exact (IH D2 I)]. Qed.
Lemma prov_in : forall fa a fm m p t, provides fa a fm m -> In (p,t) (g_ps m) -> exists u, In (p,u) (g_ps a) /\ psub fa u = psub fm t.
Proof. intros fa a fm m p t (F & _) I. induction F as [|[q u] [q' w] l l' [E1 E2] _ IH]; [destruct I|]. cbn [fst snd] in *. destruct I as [I|I]; [injection I as -> ->; subst; exists u; split; [left; reflexivity|exact E2]|].
  destruct (IH I) as (v & J & E). exists v. split; [right; exact J|exact E]. Qed.
Lemma prov_keys : forall fa a fm m, provides fa a fm m -> map fst (g_ps a) = map fst (g_ps m).
Proof. intros fa a fm m (F & _). induction F as [|x y l l' [E _] _ IH]; [reflexivity|]. cbn [map]. rewrite E, IH. reflexivity. Qed.
(** the subroutine of an implantation, itself an instance of a generic one or written once, has the signature of the method *)
Theorem implantation_meets : forall n k fa fn_ h a fm m, is_instance n k fa fn_ h -> G k = Some a -> provides fa a fm m -> meets fm m h.
Proof. intros n k fa fn_ h a fm m (g & Eg & Ju & Fa & ->) Ea Pr. rewrite Ea in Eg. injection Eg as <-. pose proof (Sig _ _ Ea) as S. destruct (ss_types _ S) as [Hp Hr].
  set (N := targs_at fa fn_ no_cm) in *. pose proof (at_ok fa fn_ no_cm Fa) as OK. fold N in OK. set (T := gty (own k a)).
  assert (Nd : NoDup (map fst (params (own k a)))) by (apply sig_nodup, (ss_names _ S)).
  exists (fun p => flat_map (vs N T) (names_in KPar (g_ps a) p)).
  assert (Ks : forall X (F:nat -> list X), flat_map (fun pt => F (fst pt)) (g_ps m) = flat_map (fun pt => F (fst pt)) (g_ps a)).
  { intros X F. pose proof (prov_keys _ _ _ _ Pr) as E. revert E. generalize (g_ps m) (g_ps a). intros l0 l1. revert l0. induction l1 as [|x l IH]; intros [|y l'] E; try discriminate E; [reflexivity|]. cbn [map] in E. injection E as E1 E2. cbn [flat_map]. rewrite E1, (IH l' E2). reflexivity. }
  split; [|split; [|split; [|split; [|split; [|split]]]]].
  - rewrite (w_names N (headings a) n (own k a)), (Ks _ (fun p => flat_map (vs N T) (names_in KPar (g_ps a) p))). cbn [own head_at mkFn params]. unfold sig_ps. rewrite map_flat, flat_map_flat. apply flat_map_ext_in. intros [p t] I. cbn [fst snd].
    rewrite (names_one _ _ _ _ (ss_names _ S) I), map_map. reflexivity.
  - exact (w_nodup N (headings a) n (own k a) OK Nd).
  - intros p t I. destruct (prov_in _ _ _ _ _ _ Pr I) as (u & Iu & Eu). rewrite (names_one _ _ _ _ (ss_names _ S) Iu), <- Eu, <- (at_vcs fa fn_ no_cm Fa u (Hp p u Iu)). fold N. unfold par_names. rewrite psub_id.
    assert (L1 : forall l, (forall j, In j l -> j < length (TY u)) -> length (flat_map (vs N T) (map (pn p) l)) = length (flat_map (vcs N) (map (fun j => nth j (TY u) TInt) l))).
    { induction l as [|j l IHl]; intro Hl; [reflexivity|]. cbn [flat_map map]. rewrite !length_app, vs_len, IHl by (intros; apply Hl; right; assumption). f_equal. f_equal. f_equal. unfold T. apply w_gty; [exact Nd|].
      cbn [own head_at mkFn params]. unfold sig_ps. apply in_flat_map. exists (p,u). split; [exact Iu|]. cbn [fst snd]. rewrite psub_id. apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. pose proof (Hl j (or_introl eq_refl)). lia. }
    rewrite L1, map_nth_all by (intros j J; apply in_seq in J; lia). reflexivity.
  - rewrite (w_types N (headings a) n (own k a) OK Nd). cbn [own head_at mkFn params]. rewrite sig_types, flat_map_flat. destruct Pr as (F & _). unfold N. clear - F Hp Fa RP.
    assert (Z : forall x, In x (g_ps a) -> Has (snd x)) by (intros [p t] I; exact (Hp p t I)). clear Hp. induction F as [|[p u] [q w] l l' [_ E] _ IH]; [reflexivity|]. cbn [flat_map fst snd] in *. rewrite psub_id, (at_vcs fa fn_ no_cm Fa u (Z (p,u) (or_introl eq_refl))), E, IH; [reflexivity|]. intros x I. apply Z. right. exact I.
  - cbn [write ret own head_at mkFn]. destruct Pr as (_ & E & _). destruct (g_ret a) as [u|] eqn:Er, (g_ret m) as [w|]; try discriminate E; [|reflexivity]. injection E as E. cbn [option_map]. rewrite psub_id, <- E. f_equal.
    destruct Fa as [Fh _]. exact (lty_sub fld cell str pst cp d0 what Has RP fa enc mv ix fn_ no_cm lw sw u (Hr u eq_refl)).
  - destruct Pr as (_ & _ & <-). intros x y I. unfold s12_routes in I. cbn [write routes own head_at mkFn] in I. unfold prod_routes in I at 1. apply in_flat_map in I as ([a1 b1] & I1 & I). cbn [fst snd] in I. apply in_prod_iff in I as [Ia Ib].
    unfold s12_routes in I1. cbn [own head_at mkFn routes] in I1. unfold prod_routes in I1. apply in_flat_map in I1 as ([a0 b0] & I0 & I1). cbn [fst snd] in I1. apply in_prod_iff in I1 as [Ia1 Ib1].
    assert (K : forall s0 s1 s, In s1 (lifts (names_in KPar (g_ps a)) s0) -> In s (lifts (vs N T) s1) -> In s (lifts (fun p => flat_map (vs N T) (names_in KPar (g_ps a) p)) s0)).
    { intros s0 s1 s A B. destruct s0 as [p l|l|]; cbn [lifts] in A.
      - apply in_map_iff in A as (z & <- & A). cbn [lifts] in B. apply in_map_iff in B as (w & <- & B). cbn [lifts]. apply (in_map (fun q => SlP q l)). apply in_flat_map. exists z. auto.
      - destruct A as [<-|[]]. exact B.
      - destruct A as [<-|[]]. exact B. }
    unfold prod_routes. apply in_flat_map. exists (a0,b0). split; [exact I0|]. cbn [fst snd]. apply in_prod; [exact (K _ _ _ Ia1 Ia)|exact (K _ _ _ Ib1 Ib)].
  - destruct Pr as (_ & _ & <-). unfold s12_routes. cbn [write routes own head_at mkFn]. rewrite further_prod.
    + unfold s12_routes. cbn [own head_at mkFn routes]. apply further_prod. intros x y I. apply lifts_ne; [intros p t J; rewrite psub_id; exact (Hp p t J)|]. intros p l ->. exact (ss_routes _ S _ _ p l I (or_introl eq_refl)).
    + intros x y _. destruct x as [p l|l|]; try discriminate. cbn [lifts]. pose proof (vs_ne N OK (gty (own k a)) p) as V. destruct (vs N (gty (own k a)) p); [congruence|discriminate]. Qed.
(** the instance of a generic subroutine has its signature *)
Theorem instance_meets : forall n k f fn_ h g, is_instance n k f fn_ h -> G k = Some g -> meets f g h.
Proof. intros n k f fn_ h g I E. apply (implantation_meets n k f fn_ h g f g I E). split; [|split; reflexivity]. induction (g_ps g); constructor; auto. Qed.
(** the dispatcher of a pointer type whose parameters, result and routes are those of the signature with the types written in *)
Theorem pointer_meets : forall k f g h, G k = Some g -> (forall p t, In (p,t) (g_ps g) -> Has (psub f t)) ->
  params h = sig_ps f (g_ps g) -> ret h = option_map (fun t => LT (psub f t)) (g_ret g) -> s12_routes h = prod_routes (names_in f (g_ps g)) (g_rs g) -> meets f g h.
Proof. intros k f g h E Hf Ps Rt Rs. pose proof (Sig _ _ E) as S. exists (names_in f (g_ps g)). rewrite Ps, Rs. split; [|split; [exact (sig_nodup f _ (ss_names _ S))|split; [|split; [apply sig_types|split; [exact Rt|split; [auto|]]]]]].
  - unfold sig_ps. rewrite map_flat. apply flat_map_ext_in. intros [p t] I. cbn [fst snd]. rewrite (names_one _ _ _ _ (ss_names _ S) I), map_map. reflexivity.
  - intros p t I. rewrite (names_one _ _ _ _ (ss_names _ S) I). unfold par_names. rewrite length_map, length_seq. reflexivity.
  - apply further_prod. intros a b I. apply lifts_ne; [exact Hf|]. intros p l ->. exact (ss_routes _ S _ _ p l I (or_introl eq_refl)). Qed.

Theorem instance_written : forall Q n k f fn_ h, is_instance n k f fn_ h -> linked Q k f fn_ -> written Q h.
Proof. intros Q n k f fn_ h (g & Eg & Ju & Ff & ->) Lk. pose proof (Sig _ _ Eg) as S0. pose proof (Sound _ _ Eg Ju) as S. destruct (ss_calls _ _ S) as (Dc & Cn & Cg).
  set (cm := fun c => match find_fn (headings g) c, find_fn Q (fn_ c) with Some a, Some b => owner_of (targs_at f fn_ no_cm) a b | _, _ => fun _ => 0 end).
  exists (targs_at f fn_ cm), (headings g), (own k g), n. split; [exact (at_ok f fn_ cm Ff)|]. split; [rewrite <- (ss_ok _ _ S); apply gen_once|]. split; [exact (ss_apart _ _ S)|].
  split; [|split; [|split; [exact (ss_accepted _ _ S)|reflexivity]]].
  - destruct Ff as [A C]. apply (subst_ret fld cell str pst cp d0 what Has RP f A enc mv ix fn_ cm lw sw). cbn [own head_at mkFn ret]. destruct (g_ret g) as [t|] eqn:Et; [|exact I]. cbn [option_map]. exists t. split; [exact (proj2 (ss_types _ S0) t Et)|]. rewrite psub_id. reflexivity.
  - intros c Ic. specialize (Cn c Ic). apply in_map_iff in Cn as ([c0 [k' r]] & E & Ic'). cbn [fst] in E. subst c0. destruct (Cg c k' r Ic') as (gs & Eg' & At).
    destruct (Lk g c k' r gs Eg Ic' Eg') as (h' & Eh' & M).
    pose proof (find_heading g c k' r gs Dc (fun c0 k0 r0 I => match Cg c0 k0 r0 I with ex_intro _ x (conj A _) => ex_intro _ x A end) Ic' Eg') as Eh.
    apply (head_types (targs_at f fn_ cm) (headings g) Q c _ _ Eh Eh').
    + intro x. cbn [targs_at sub_targs i_cm]. unfold cm. rewrite Eh, Eh'. reflexivity.
    + cbn [head_at mkFn params]. apply sig_nodup. exact (ss_names _ (Sig _ _ Eg')).
    + exact (call_nodup f r gs h' M).
    + exact (call_types f r fn_ c gs h' Ff M At).
    + exact (call_routes f r fn_ c k' gs h' Ff Eg' M At).
    + exact (call_further f r c k' gs h' Eg' M At). Qed.

(** the programme written out: each subroutine that is reached is accepted as it stands, or is an instance whose calls go to instances *)
Definition instances_of (Q:prog) (entry:nat) : Prop := forall n, In n (reachable (res_prog Q) entry) -> exists h, find_fn (res_prog Q) n = Some h /\
  (frame_ok (res_prog Q) no_dtor false (Nat.eqb n entry) h \/ (n <> entry /\ exists k f fn_, is_instance n k f fn_ h /\ linked (res_prog Q) k f fn_)).
Theorem instances_written : forall Q entry, instances_of Q entry -> written_out Q entry.
Proof. intros Q entry H n I. destruct (H n I) as (h & E & [F|(Ne & k & f & fn_ & Is & Lk)]); exists h; (split; [exact E|]); [left; exact F|right]. split; [exact Ne|]. exact (instance_written _ n k f fn_ h Is Lk). Qed.
Theorem instances_accepted : forall Q entry, instances_of Q entry -> check_module Q no_dtor entry = None.
Proof. intros Q entry H. exact (written_accepted Q entry (instances_written Q entry H)). Qed.
End Programme.
