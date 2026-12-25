(** NoDangling.v -- [run_S1_from]: nothing dangles at a dereference before an event [bnd].  A dangling trace dereferences, after the end of an object
    [o], a token whose referent lies in [o].  Up its ancestors there is a root of [o]: a making from `%` (or a vouched load) of a place in [o], or a
    reference expression by the name of [o] ([root_of_referent]).  Honesty (a premise of [run_S1_from]) excludes a `%` root.  A named root is
    excluded at the moment at which [o] ends: a usable holder of a descendant of it survives that end ([end_moment]), and then J1, J2 and clause (8)
    contradict ([no_survivor]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule OriginGhost OriginInvEdges OriginInv Trace Honest Custody.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(* ====================== the static side, at one state of the ghost ====================== *)
(** clause (8), as a door: a cover of what depends on the node of a direct hold ends no later than the object the hold starts at *)
Lemma outlives : forall w h c bo so, s7_s8_ok w -> In h (fH w) -> hborn h = Some (bo,so) -> ~ In Rule.star (hpath h) ->
  ~ In (stay_mark (bo,so)) (falt w) ->
  dep_cover w (hnode h) c -> later (cov_end w c) (Some (be (blook w bo)), Some so) = false.
Proof. intros w h c bo so [_ Ok] Ih Hb Ns Nk Dc. destruct (Ok h Ih) as [Nd _].
  destruct (later (cov_end w c) (Some (be (blook w bo)), Some so)) eqn:L; [|reflexivity].
  exfalso. apply Nd. unfold dangles. rewrite Hb. split; [exact Ns|]. split; [exact Nk|]. exists c. split; assumption. Qed.

(** the making [r] is a reference expression by the name of the object declared at [(bo,so)] *)
Definition named (w:facts) (g:OriginGhost.ghost) (r:nat) (bo so:nat) : Prop :=
  exists T h, alook (OriginGhost.gt g) r = Some T /\ In h (fH w) /\ hnode h = tsig T /\ hborn h = Some (bo,so) /\ ~ In Rule.star (hpath h) /\ ~ In (stay_mark (bo,so)) (falt w).
(** the holder [b] survives the end of the object declared at [(bo,so)]: its lifetime in the facts ends after that object's ([ends_after]) *)
Definition ends_after (w:facts) (b:hid) (bo so:nat) : Prop :=
  exists c, In c (fC w) /\ chid c = b /\ later (cov_end w c) (Some (be (blook w bo)), Some so) = true.

(** usable holders.  [sv]: the bindings and objects that survive.  A holder node is usable where it is a node of a survivor, or where it is the
    slot of the origin of a token held by a usable holder (a cell stored through a reference, loaded again by the same origin) *)
Inductive usable (E:list edge) (g:OriginGhost.ghost) (sv:hid -> Prop) : node -> Prop :=
  | us_base n : sv (nh n) -> nd n <= 2 -> ng n = TV -> usable E g sv n
  | us_origin p u x l : usable E g sv p -> good E g p (Some u) x -> managedv x = Some l ->
      marked (alpha_w g (torig_of g (Some u))) = false -> usable E g sv (al g u).

(** what reaches a usable holder reaches a survivor *)
Lemma usable_reaches : forall E g sv n, usable E g sv n -> forall a k, depends E a (OriginInvEdges.lev k n) ->
  exists b j, sv b /\ j <= 2 /\ depends E a (V b j).
Proof. intros E g sv n H. induction H as [n S L T|p u x l U IH G M Um]; intros a k D.
  - exists (nh n), (Nat.min (nd n + k) 2). split; [exact S|]. split; [lia|exact D].
  - destruct (G l M) as (i & Q & _ & _ & J). injection Q as <-. rewrite Um in J. apply (IH a (S k)).
    eapply dep_trans; [exact D|]. exact (below_dep (J k)). Qed.

(** no usable holder holds a descendant of a named making of an object that ends before every survivor *)
Theorem no_survivor : forall w fr R e s g sv n t x l i r bo so,
  s7_s8_ok w -> Inv (fE_ w) fr R e s g -> usable (fE_ w) g sv n -> depth_ok n ->
  good (fE_ w) g n t x -> managedv x = Some l -> t = Some i -> In r (anc_of g i) ->
  named w g r bo so -> (forall b, sv b -> ends_after w b bo so) -> False.
Proof.
  intros w fr R e s g sv n t x l i r bo so Ok I U Dn G M Ti Ir (T & h & Q & Ih & Hn & Hb & Ns & Nk) Sv.
  destruct (G l M) as (j & Tj & _ & C & _). assert (j = i) by congruence. subst j.
  destruct (C r Ir) as (T' & Q' & D). assert (T' = T) by congruence. subst T'.
  assert (D0 : depends (fE_ w) (tsig T) (OriginInvEdges.lev 0 n)) by (rewrite lev0 by exact Dn; exact D).
  destruct (@usable_reaches _ _ _ _ U (tsig T) 0 D0) as (b & k & Sb & Lk & Db). destruct (Sv b Sb) as (c & Ic & Hc & Lt).
  assert (Dc : dep_cover w (hnode h) c).
  { split; [exact Ic|]. exists (V b k). rewrite Hn, Hc. split; [exact Db|]. unfold nodes, V.
    destruct k as [|[|[|k]]]; [left; reflexivity|right; left; reflexivity|right; right; left; reflexivity|lia]. }
  rewrite (@outlives w h c bo so Ok Ih Hb Ns Nk Dc) in Lt. discriminate Lt. Qed.

(* ====================== facts about traces ====================== *)

Lemma mem_old : forall (tr:trace) i q v, In (q,v) (sm (st tr i)) -> v < i /\ tok tr v = true.
Proof. intros tr. induction i as [|i IH]; intros q v H.
  - unfold st in H. cbn in H. destruct H.
  - destruct (nth_error tr i) as [e|] eqn:Ne.
    2: { rewrite (st_past _ _ Ne) in H. destruct (IH _ _ H). split; [lia|assumption]. }
    rewrite (st_S _ _ _ Ne) in H. destruct (exec1_In _ _ _ _ _ H) as [K|[->|(q1 & q2 & _ & _ & K)]].
    + destruct (IH _ _ K). split; [lia|assumption].
    + split; [lia|]. unfold tok. rewrite Ne.
      (* only a making writes its own token *)
      assert (Own : forall m dst o, In (q,i) (put m dst o) -> (forall z, In (z,i) m -> False) -> o = Some i).
      { intros m dst o K Nm. apply put_In in K as [K|[_ K]]; [destruct (Nm _ K)|exact K]. }
      assert (Old : forall z, In (z,i) (sm (st tr i)) -> False) by (intros z Z; destruct (IH _ _ Z); lia).
      destruct e; try reflexivity; exfalso; cbn [exec1 sm] in H.
      * apply put_In in H as [H|[_ H]]; [exact (Old _ H)|]. destruct (look_In _ _ _ H) as (z & Z & _). exact (Old _ Z).
      * apply put_In in H as [H|[_ H]]; [exact (Old _ (del_In _ _ _ H))|]. destruct (look_In _ _ _ H) as (z & Z & _). exact (Old _ Z).
      * exact (Old _ (del_In _ _ _ H)).
      * exact (Old _ H).
      * exact (Old _ H).
      * unfold wipe in H. apply filter_In in H as [H _]. exact (Old _ H).
    + destruct (IH _ _ K). split; [lia|assumption]. Qed.
Lemma dsm_stable : forall (tr:trace) i u, u < i -> dsm (st tr i) u = des tr u.
Proof. intros tr. induction i as [|i IH]; intros u L; [lia|]. destruct (Nat.eq_dec u i) as [->|N]; [reflexivity|].
  assert (Lu : u < i) by lia. rewrite <- (IH u Lu). destruct (nth_error tr i) as [e|] eqn:Ne; [|rewrite (st_past _ _ Ne); reflexivity].
  rewrite (st_S _ _ _ Ne). destruct e; cbn [exec1 dsm]; try reflexivity; unfold upd; destruct (Nat.eqb_spec u i); try contradiction; reflexivity. Qed.

(** the object of the place reached: the name's, or the referent's of the last reference read *)
Lemma eval_obj : forall s sp p ds q ds', eval s sp p ds = Some (q,ds') ->
  (names sp = true /\ fst q = fst p /\ ds' = ds) \/
  (exists u r, ds' = u :: r /\ fst q = fst (dsm s u) /\ (exists z, In (z,u) (sm s))) \/
  (names sp = false /\ False).
Proof. intros s. induction sp as [|[f|] r IH]; intros p ds q ds' H; cbn [eval] in H.
  - injection H as <- <-. left. auto.
  - destruct (IH _ _ _ _ H) as [(A & B & C)|[A|(A & [])]]; [left; split; [exact A|]; split; [exact B|exact C]|right; left; exact A].
  - destruct (look (sm s) p) as [t|] eqn:L; [|discriminate H]. right. left.
    destruct (look_In _ _ _ L) as (z & Z & _).
    destruct (IH _ _ _ _ H) as [(_ & B & C)|[A|(_ & [])]]; [|exact A]. exists t, ds. split; [exact C|]. split; [exact B|eauto]. Qed.

(** the root of the object of a token *)
Definition by_name (tr:trace) (r:nat) : Prop := exists l, lc tr r = Some l /\ names (snd l) = true /\ fst l = fst (des tr r).
Theorem root_of_referent : forall tr, Valid tr -> forall t, tok tr t = true ->
  exists r, anc tr r t /\ tok tr r = true /\ fst (des tr r) = fst (des tr t) /\ (wild tr r = true \/ by_name tr r).
Proof.
  intros tr Va t. induction t as [t IH] using lt_wf_ind. intro Tk.
  unfold tok in Tk. destruct (nth_error tr t) as [e|] eqn:Ne; [|discriminate Tk].
  destruct e as [dst src b|dst b p| | | | |q b p|epq epx epp| |]; try discriminate Tk.
  2: { exists t. split; [apply anc_refl|]. split; [unfold tok; rewrite Ne; reflexivity|]. split; [reflexivity|]. left. unfold wild. rewrite Ne. reflexivity. }
  2: { exists t. split; [apply anc_refl|]. split; [unfold tok; rewrite Ne; reflexivity|]. split; [reflexivity|]. left. unfold wild. rewrite Ne. reflexivity. }
  2: { exists t. split; [apply anc_refl|]. split; [unfold tok; rewrite Ne; reflexivity|]. split; [reflexivity|]. left. unfold wild. rewrite Ne. reflexivity. }
  assert (Lc : lc tr t = Some src) by (unfold lc; rewrite Ne; reflexivity).
  assert (Il : In src (loci tr t)). { unfold loci. rewrite Ne. left. reflexivity. }
  assert (Ds : des tr t = plc (st tr t) src).
  { unfold des. rewrite (st_S _ _ _ Ne). cbn [exec1 dsm]. unfold upd. rewrite Nat.eqb_refl. reflexivity. }
  pose proof (Va t src Il) as Ev. destruct (evl (st tr t) src) as [[q ds]|] eqn:E; [|contradiction].
  assert (Dq : des tr t = q) by (rewrite Ds; unfold plc; rewrite E; reflexivity).
  destruct (eval_obj _ _ _ _ E) as [(Nm & Fq & _)|[(u & r0 & Hd & Fq & (z & Z))|(_ & [])]].
  - exists t. split; [apply anc_refl|]. split; [unfold tok; rewrite Ne; reflexivity|]. split; [reflexivity|]. right. exists src.
    split; [exact Lc|]. split; [exact Nm|]. rewrite Dq. symmetry. exact Fq.
  - destruct (mem_old _ _ _ _ Z) as (Lu & Tu). destruct (IH u Lu Tu) as (r & A & Tr & Fr & K).
    exists r. split.
    + apply anc_via with (u:=u); [|exact A]. unfold made, via. rewrite Lc. unfold derefs_l. rewrite E, Hd. left. reflexivity.
    + split; [exact Tr|]. split; [|exact K]. rewrite Fr, Dq, Fq. rewrite (@dsm_stable tr t u Lu). reflexivity. Qed.

(* ====================== the assembly ====================== *)
(** the hypothesis on the run (the one moment, the end of [o]).  A named making [r] of [o]
    with a descendant dereferenced before [bnd]: the ghost at that end has a usable holder of a descendant of [r]'s ghost token, and every survivor ends
    after [o] *)
Definition end_moment (P:prog) (entry fuel:nat) (chs:list nat) (bnd:nat) (w:facts) : Prop :=
  let tr := tr_of P entry fuel chs in
  forall i j t o r, nth_error tr i = Some (EEnd o) -> i < j -> j < bnd -> j < length tr -> In t (derefs tr j) -> anc tr r t -> by_name tr r ->
    fst (des tr r) = o ->
    exists fr R e s g sv n tk x l k rk bo so,
      Inv (fE_ w) fr R e s g /\ usable (fE_ w) g sv n /\ depth_ok n /\ good (fE_ w) g n tk x /\ managedv x = Some l /\ tk = Some k /\
      In rk (anc_of g k) /\ named w g rk bo so /\ (forall b, sv b -> ends_after w b bo so).

(** [run_S1_from]: nothing dangles at a dereference before the event [bnd]; of honesty, only that no making from `%` is wanted before [bnd]
    after the end of its object *)
Theorem run_S1_from : forall P entry fuel chs bnd w, s7_s8_ok w ->
  (forall r i, wild (tr_of P entry fuel chs) r = true -> nth_error (tr_of P entry fuel chs) i = Some (EEnd (fst (des (tr_of P entry fuel chs) r))) ->
     (exists j u, i <= j /\ j < bnd /\ j < length (tr_of P entry fuel chs) /\ In u (derefs (tr_of P entry fuel chs) j) /\ anc (tr_of P entry fuel chs) r u) -> False) ->
  Valid (tr_of P entry fuel chs) -> end_moment P entry fuel chs bnd w ->
  forall i j t o, i < j -> j < bnd -> j < length (tr_of P entry fuel chs) -> nth_error (tr_of P entry fuel chs) i = Some (EEnd o) ->
    In t (derefs (tr_of P entry fuel chs) j) -> Trace.tok (tr_of P entry fuel chs) t = true -> fst (des (tr_of P entry fuel chs) t) = o -> False.
Proof.
  intros P entry fuel chs bnd w Ok Hl Va H2 i j t o Lij Jb Lj Ne Dr Tk Ob.
  set (tr := tr_of P entry fuel chs) in *.
  destruct (root_of_referent Va t Tk) as (r & A & _ & Fr & [Wr|Nm]).
  - assert (Ne' : nth_error tr i = Some (EEnd (fst (des tr r)))) by (rewrite Fr, Ob; exact Ne).
    apply (Hl r i Wr Ne'). exists j, t. split; [lia|]. split; [exact Jb|]. split; [exact Lj|]. split; [exact Dr|exact A].
  - destruct (H2 i j t o r Ne Lij Jb Lj Dr A Nm (eq_trans Fr Ob)) as (fr & R & e & s & g & sv & n & tk & x & l & k & rk & bo & so & I & U & Dn & G & M & Tk' & Ir & Nd & Sv).
    exact (no_survivor Ok I U Dn G M Tk' Ir Nd Sv). Qed.
End WithTable.
