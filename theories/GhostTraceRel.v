(** GhostTraceRel.v -- the relation between the two ghost runs, [OriginGhost.ghost] and the trace of [TraceSem]:
    1. the relation ([Tab]: tokens; [Cells]: holders);  2. the event lemmas of the table (both sides make, or neither does);
    3. the numbering of the makings.  That every run keeps the relation is proved in [Lockstep.B1]. *)

From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Trace TraceSem Custody.
From Staccato Require OriginGhost RunKinds SimInv.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(* ====================== the books are a function of the events ====================== *)
Definition books_of (tr:trace) : books := fold_left book tr b0.
(** the makings, in order; the k-th one (from 1) *)
Definition mks (tr:trace) : list nat := filter (tok tr) (seq 0 (length tr)).
Definition mk (tr:trace) (k:nat) : nat := nth (pred k) (mks tr) 0.
Definition image (tr:trace) (w:OriginGhost.orig) : option origin :=
  match w with OriginGhost.ON o => Some (ON (oobj o)) | OriginGhost.OW j => alook (torig (books_of tr)) (mk tr j) end.

Lemma books_snoc : forall tr e, books_of (tr ++ [e]) = book (books_of tr) e.
Proof. intros. unfold books_of. rewrite fold_left_app. reflexivity. Qed.
Lemma tn_books : forall tr, tn (books_of tr) = length tr.
Proof. induction tr as [|e tr IH] using rev_ind; [reflexivity|]. rewrite books_snoc, length_app. cbn [length].
  assert (B : tn (book (books_of tr) e) = S (tn (books_of tr))) by (destruct e; reflexivity). rewrite B, IH. lia. Qed.

Lemma nth_old_ : forall (tr l:trace) t, t < length tr -> nth_error (tr ++ l) t = nth_error tr t.
Proof. intros. apply nth_error_app1. assumption. Qed.
Lemma tok_app : forall tr l t, t < length tr -> tok (tr ++ l) t = tok tr t.
Proof. intros. unfold tok. rewrite nth_old_ by assumption. reflexivity. Qed.
Lemma excl_app : forall tr l t, t < length tr -> excl (tr ++ l) t = excl tr t.
Proof. intros. unfold excl. rewrite nth_old_ by assumption. reflexivity. Qed.
Lemma tok_lt : forall tr t, tok tr t = true -> t < length tr.
Proof. intros tr t H. unfold tok in H. apply nth_error_Some. destruct (nth_error tr t); [discriminate|discriminate H]. Qed.

(** the origin of an old token does not change *)
Lemma torig_snoc : forall tr e t, t < length tr -> alook (torig (books_of (tr ++ [e]))) t = alook (torig (books_of tr)) t.
Proof. intros tr e t L. rewrite books_snoc. assert (N : Nat.eqb (tn (books_of tr)) t = false) by (rewrite tn_books; apply Nat.eqb_neq; lia).
  destruct e; cbn [book torig]; try reflexivity; cbn [alook]; rewrite N; reflexivity. Qed.
Lemma torig_app : forall l tr t, t < length tr -> alook (torig (books_of (tr ++ l))) t = alook (torig (books_of tr)) t.
Proof. induction l as [|e l IH] using rev_ind; intros tr t L; [rewrite app_nil_r; reflexivity|].
  rewrite app_assoc, torig_snoc; [apply IH, L|rewrite length_app; lia]. Qed.

(* ---------- the ancestors of an old token do not change ---------- *)
Lemma via_app : forall tr l t, t < length tr -> via (tr ++ l) t = via tr t.
Proof. intros. unfold via, lc. rewrite nth_old_ by assumption. destruct (nth_error tr t) as [[]|]; try reflexivity. rewrite SimInv.st_app by lia. reflexivity. Qed.
Lemma mem_older : forall tr i q v, In (q,v) (sm (st tr i)) -> v < i /\ tok tr v = true.
Proof. intros tr. induction i as [|i IH]; intros q v I; [unfold st in I; cbn in I; destruct I|].
  destruct (nth_error tr i) as [e|] eqn:Ne.
  2: { rewrite (st_past _ _ Ne) in I. destruct (IH _ _ I). split; [lia|assumption]. }
  rewrite (st_S _ _ _ Ne) in I. destruct (exec1_In _ _ _ _ _ I) as [J|[->|(q1 & q2 & _ & _ & J)]].
  - destruct (IH _ _ J). split; [lia|assumption].
  - split; [lia|]. unfold tok. rewrite Ne.
    assert (Old : forall z, In (z,i) (sm (st tr i)) -> False) by (intros z Z; destruct (IH _ _ Z); lia).
    destruct e; try reflexivity; exfalso; cbn [exec1 sm] in I.
    + apply put_In in I as [I|[_ I]]; [exact (Old _ I)|]. destruct (look_In _ _ _ I) as (z & Z & _). exact (Old _ Z).
    + apply put_In in I as [I|[_ I]]; [exact (Old _ (del_In _ _ _ I))|]. destruct (look_In _ _ _ I) as (z & Z & _). exact (Old _ Z).
    + exact (Old _ (del_In _ _ _ I)).
    + exact (Old _ I).
    + exact (Old _ I).
    + unfold wipe in I. apply filter_In in I as [I _]. exact (Old _ I).
  - destruct (IH _ _ J). split; [lia|assumption]. Qed.
Lemma derefs_older : forall tr i l u, In u (derefs_l (st tr i) l) -> u < i /\ tok tr u = true.
Proof. intros tr i l u H. destruct (derefs_held _ _ _ H) as (c & K). exact (mem_older _ _ _ _ K). Qed.
Lemma via_older : forall tr t u, In u (via tr t) -> u < t /\ tok tr u = true.
Proof. intros tr t u H. unfold via in H. destruct (lc tr t); [|destruct H]. exact (derefs_older _ _ _ _ H). Qed.
Lemma before_older : forall tr n l i u, In u (before tr n l i) -> u < i /\ tok tr u = true.
Proof. intros tr. induction n as [|n IH]; intros l i u H; [destruct H|]. cbn [before] in H. destruct (on_own l); [|destruct H].
  destruct (look (sm (st tr i)) (fst l, [0])) as [v|] eqn:L; [|destruct H]. destruct (excl tr v); [|destruct H].
  destruct (look_In _ _ _ L) as (z & Z & _). destruct (mem_older _ _ _ _ Z) as [Lv _].
  destruct (nth_error tr (v - 2)) as [[]|]; try destruct H. apply in_app_or in H as [H|H].
  - destruct (derefs_older _ _ _ _ H). split; [lia|assumption].
  - destruct (IH _ _ _ H). split; [lia|assumption]. Qed.
Lemma before_app : forall tr l' n l i, i <= length tr -> before (tr ++ l') n l i = before tr n l i.
Proof. intros tr l'. induction n as [|n IH]; intros l i L; [reflexivity|]. cbn [before]. rewrite SimInv.st_app by exact L. destruct (on_own l); [|reflexivity].
  destruct (look (sm (st tr i)) (fst l, [0])) as [v|] eqn:Lk; [|reflexivity].
  destruct (look_In _ _ _ Lk) as (z & Z & _). destruct (mem_older _ _ _ _ Z) as [Lv _].
  rewrite excl_app by lia. destruct (excl tr v); [|reflexivity]. rewrite nth_old_ by lia. destruct (nth_error tr (v - 2)) as [[]|]; try reflexivity.
  rewrite SimInv.st_app, IH by lia. reflexivity. Qed.
(** the references before the way of [l] depend on the cell that [l] starts at only *)
Lemma before_off : forall tr n l i, on_own l = false -> before tr n l i = [].
Proof. intros tr n l i H. destruct n; cbn [before]; [reflexivity|]. rewrite H. reflexivity. Qed.
Lemma before_at : forall tr n l i i', look (sm (st tr i)) (fst l, [0]) = look (sm (st tr i')) (fst l, [0]) -> before tr n l i = before tr n l i'.
Proof. intros tr n l i i' H. destruct n; cbn [before]; [reflexivity|]. rewrite H. reflexivity. Qed.
Lemma on_own_deref : forall d sp r, on_own (d, sp ++ Dr :: r) = on_own (d, sp).
Proof. intros d [|[] sp] r; reflexivity. Qed.
Lemma on_own_nil : forall d, on_own (d, []) = false.
Proof. intro d. unfold on_own. cbn [fst snd]. apply andb_false_r. Qed.
Lemma on_own_dr : forall d r, on_own (d, Dr :: r) = false.
Proof. intros d r. unfold on_own. cbn [fst snd]. apply andb_false_r. Qed.
Lemma before_deref : forall tr n d sp r i, before tr n (d, sp ++ Dr :: r) i = before tr n (d, sp) i.
Proof. intros. destruct n; cbn [before fst]; [reflexivity|]. rewrite on_own_deref. reflexivity. Qed.
Lemma made_app : forall tr l t, t < length tr -> made (tr ++ l) t = made tr t.
Proof. intros tr l t L. unfold made. rewrite via_app by exact L. f_equal. unfold lc. rewrite nth_old_ by exact L.
  destruct (nth_error tr t) as [[]|]; try reflexivity. apply before_app. lia. Qed.
Lemma made_older : forall tr t u, In u (made tr t) -> u < t /\ tok tr u = true.
Proof. intros tr t u H. unfold made in H. apply in_app_or in H as [H|H]; [exact (via_older _ _ _ H)|]. destruct (lc tr t); [|destruct H].
  exact (before_older _ _ _ _ _ H). Qed.
Lemma anc_le : forall tr a t, anc tr a t -> a <= t.
Proof. intros tr a t H. induction H as [t|a t u I _ IH]; [lia|]. destruct (made_older _ _ _ I). lia. Qed.
Lemma anc_app : forall tr l a t, t < length tr -> (anc (tr ++ l) a t <-> anc tr a t).
Proof. intros tr l a t. induction t as [t IH] using lt_wf_ind. intro L. split; intro H.
  - inversion H as [x X Y|x y u I An X Y]; subst; [apply anc_refl|]. rewrite made_app in I by exact L. destruct (made_older _ _ _ I) as [U _].
    apply anc_via with u; [exact I|]. apply IH; [lia|lia|exact An].
  - inversion H as [x X Y|x y u I An X Y]; subst; [apply anc_refl|]. destruct (made_older _ _ _ I) as [U _].
    apply anc_via with u; [rewrite made_app by exact L; exact I|]. apply IH; [lia|lia|exact An]. Qed.

(* ---------- the k-th making ---------- *)
Lemma mks_snoc : forall tr e, mks (tr ++ [e]) = mks tr ++ (if tok (tr ++ [e]) (length tr) then [length tr] else []).
Proof. intros. unfold mks. rewrite length_app, Nat.add_comm. cbn [length Nat.add]. rewrite seq_S, filter_app. cbn [Nat.add filter]. f_equal.
  apply filter_ext_in. intros t I. apply in_seq in I. apply tok_app. lia. Qed.
Lemma mks_in : forall tr u, In u (mks tr) <-> u < length tr /\ tok tr u = true.
Proof. intros. unfold mks. rewrite filter_In, in_seq. intuition lia. Qed.
Lemma mk_in : forall tr k, 1 <= k <= length (mks tr) -> mk tr k < length tr /\ tok tr (mk tr k) = true.
Proof. intros. apply mks_in. unfold mk. apply nth_In. lia. Qed.
Lemma mk_app : forall tr e k, 1 <= k <= length (mks tr) -> mk (tr ++ [e]) k = mk tr k.
Proof. intros. unfold mk. rewrite mks_snoc. apply app_nth1. lia. Qed.

End WithTable.
Notation Trace_OW := TraceSem.OW.
Section WithTable.
Context {TB:Table}.
(* ====================== 1. the table ====================== *)
(** the entry of one token *)
Record Entry (tr:trace) (g:OriginGhost.ghost) (k:nat) (T:OriginGhost.tok) : Prop := {
  e_x : OriginGhost.tx T = excl tr (mk tr k);
  (* inclusion only, not equality: after a vouched load that copies a [&mut]/[&] the trace goes on from the copy and forgets the references
     gone through before it, [OriginGhost.way] keeps them *)
  e_down : forall j, In j (OriginGhost.tanc T) -> 1 <= j <= OriginGhost.gn g;
  e_up : forall a, tok tr a = true -> anc tr a (mk tr k) -> exists j, In j (OriginGhost.tanc T) /\ a = mk tr j;
  e_orig : image tr (OriginGhost.torig T) = alook (torig (books_of tr)) (mk tr k);
  e_w : forall j, OriginGhost.torig T = OriginGhost.OW j -> 1 <= j <= OriginGhost.gn g }.
Record Tab (tr:trace) (g:OriginGhost.ghost) : Prop := {
  tb_n : length (mks tr) = OriginGhost.gn g;
  tb_tok : forall k, 1 <= k <= OriginGhost.gn g -> exists T, alook (OriginGhost.gt g) k = Some T /\ Entry tr g k T }.

(* ====================== 2. the events of the table ====================== *)
Definition not_making (e:event) : bool := match e with EMake _ _ _ | EWild _ _ _ | EAdopt _ _ _ _ | EPut _ _ _ => false | _ => true end.
(** the ghost's tokens are the same *)
Definition gkeep (g g':OriginGhost.ghost) : Prop := OriginGhost.gn g' = OriginGhost.gn g /\ OriginGhost.gt g' = OriginGhost.gt g.

Lemma entry_snoc : forall tr e g g' k T, length (mks tr) = OriginGhost.gn g -> OriginGhost.gn g <= OriginGhost.gn g' -> 1 <= k <= OriginGhost.gn g ->
  Entry tr g k T -> Entry (tr ++ [e]) g' k T.
Proof.
  intros tr e g g' k T N Le Rk [X D U O W].
  assert (M : forall j, 1 <= j <= OriginGhost.gn g -> mk (tr ++ [e]) j = mk tr j) by (intros j Rj; apply mk_app; lia).
  destruct (@mk_in tr k) as [Lk Tk]; [lia|]. constructor.
  - rewrite M, excl_app by assumption. exact X.
  - intros j I. specialize (D j I). lia.
  - intros a Ta A. rewrite (M k Rk) in A. apply anc_app in A; [|exact Lk].
    assert (La : a < length tr) by (apply anc_le in A; lia). rewrite tok_app in Ta by exact La.
    destruct (U a Ta A) as (j & I & Q). exists j. split; [exact I|]. rewrite M; [exact Q|]. apply D, I.
  - rewrite (M k Rk), torig_snoc by exact Lk. rewrite <- O. unfold image. destruct (OriginGhost.torig T) as [o|j] eqn:Q; [reflexivity|].
    rewrite (M j (W j eq_refl)), torig_snoc; [reflexivity|]. apply mk_in. rewrite N. exact (W j eq_refl).
  - intros j Q. specialize (W j Q). lia. Qed.

(** an event that makes no token, on the trace side alone *)
Theorem tab_quiet : forall tr e g g', not_making e = true -> gkeep g g' -> Tab tr g -> Tab (tr ++ [e]) g'.
Proof.
  intros tr e g g' Q [Kn Kt] [N E].
  assert (Tk : tok (tr ++ [e]) (length tr) = false).
  { unfold tok. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. destruct e; try reflexivity; discriminate Q. }
  constructor.
  - rewrite mks_snoc, Tk, app_nil_r. congruence.
  - intros k Rk. rewrite Kn in Rk. destruct (E k Rk) as (T & L & En). exists T. rewrite Kt. split; [exact L|].
    apply entry_snoc with g; auto. lia. Qed.

(** both sides make a token: the trace by [e], the ghost by [new_tok].  [via] (ghost) and [via] (trace) are the same makings *)
Theorem tab_make : forall tr e g sig via_ x c w g' i,
  Tab tr g -> OriginGhost.new_tok sig via_ x c w g = (g', i) ->
  not_making e = false ->
  x = excl (tr ++ [e]) (length tr) ->
  (forall j, In j via_ -> 1 <= j <= OriginGhost.gn g) ->
  (forall u, In u (made (tr ++ [e]) (length tr)) -> exists j, In j via_ /\ u = mk tr j) ->
  image (tr ++ [e]) (w i) = alook (torig (books_of (tr ++ [e]))) (length tr) ->
  (forall j, w i = OriginGhost.OW j -> 1 <= j <= i) ->
  Tab (tr ++ [e]) g' /\ i = S (OriginGhost.gn g) /\ mk (tr ++ [e]) i = length tr.
Proof.
  intros tr e g sig via_ x c w g' i [N E] New Q Xx Down Up Ow Wj. unfold OriginGhost.new_tok in New. injection New as <- <-.
  set (i := S (OriginGhost.gn g)) in *. cbn [fst].
  assert (Tk : tok (tr ++ [e]) (length tr) = true).
  { unfold tok. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. destruct e; try reflexivity; discriminate Q. }
  assert (Mi : mk (tr ++ [e]) i = length tr).
  { unfold mk, i. cbn [pred]. rewrite mks_snoc, Tk, <- N, app_nth2, Nat.sub_diag by lia. reflexivity. }
  set (g' := OriginGhost.mkG i _ _ _ _ _ _ _).
  assert (M : forall j, 1 <= j <= OriginGhost.gn g -> mk (tr ++ [e]) j = mk tr j) by (intros j Rj; apply mk_app; lia).
  split; [|split; [reflexivity|exact Mi]]. constructor.
  - rewrite mks_snoc, Tk, length_app. cbn. unfold i. lia.
  - intros k Rk. unfold g' in Rk; cbn [OriginGhost.gn] in Rk. unfold g'. cbn [OriginGhost.gt]. 
    destruct (Nat.eq_dec k i) as [->|Nk].
    2: { assert (Rk' : 1 <= k <= OriginGhost.gn g) by (unfold i in *; lia). destruct (E k Rk') as (T & L & En). exists T. split.
         - rewrite RunKinds.alook_aset_. destruct (Nat.eqb_spec i k); [congruence|exact L].
         - apply entry_snoc with g; auto. cbn. unfold i. lia. }
    eexists. split; [rewrite RunKinds.alook_aset_, Nat.eqb_refl; reflexivity|]. constructor; cbn [OriginGhost.tx OriginGhost.tanc OriginGhost.torig OriginGhost.gn].
    + rewrite Mi. exact Xx.
    + intros j [<-|I]; [unfold i; lia|].
      apply in_flat_map in I as (z & Iz & I). pose proof (Down z Iz) as Rz. destruct (E z Rz) as (T & L & En).
      unfold OriginGhost.anc_of in I. rewrite L in I. pose proof (e_down En _ I). unfold i; lia.
    + intros a Ta A. rewrite Mi in A. inversion A as [y X Y|y z u Iu Au X Y]; subst.
      * exists i. split; [left; reflexivity|]. symmetry. exact Mi.
      * destruct (Up u Iu) as (z & Iz & ->). pose proof (Down z Iz) as Rz. destruct (E z Rz) as (T & L & En).
        destruct (@mk_in tr z) as [Lz _]; [lia|]. apply anc_app in Au; [|exact Lz].
        assert (La : a < length tr) by (apply anc_le in Au; lia). rewrite tok_app in Ta by exact La.
        destruct (e_up En Ta Au) as (j & Ij & ->). exists j. split.
        { right. apply in_flat_map. exists z. split; [exact Iz|]. unfold OriginGhost.anc_of. rewrite L. exact Ij. }
        { symmetry. apply M. exact (e_down En _ Ij). }
    + rewrite Mi. exact Ow.
    + exact Wj. Qed.

(* ====================== 1'. the origins ====================== *)
(** a sound origin: an object that is reached by name (the literals' object [L] has none), or a making that is its own origin *)
Definition osound (L:nat) (tr:trace) (g:OriginGhost.ghost) (w:OriginGhost.orig) : Prop :=
  match w with OriginGhost.ON o => o <> L | OriginGhost.OW j => 1 <= j <= OriginGhost.gn g /\ image tr (OriginGhost.OW j) = Some (Trace_OW (mk tr j)) end.
(** [L] is the literals' object.  A token: its origin is sound, or it is a reference of a literal (the trace takes [L] for its origin, the ghost
    gives it a making of its own, so that its slot in the graph is its own): it refers into [L] and permits no store.  A cell of a living object
    that holds a reference was stored by a sound origin *)
Definition inL (L:nat) (tr:trace) (t:nat) : Prop := fst (des tr t) = oobj L.
Definition lit_ok (L:nat) (tr:trace) (w:OriginGhost.orig) (t:nat) : Prop :=
  image tr w = Some (TraceSem.ON (oobj L)) /\ inL L tr t /\ wide tr t = false.
Definition Otok (L:nat) (tr:trace) (g:OriginGhost.ghost) : Prop :=
  forall k T, 1 <= k <= OriginGhost.gn g -> alook (OriginGhost.gt g) k = Some T ->
    osound L tr g (OriginGhost.torig T) \/ lit_ok L tr (OriginGhost.torig T) (mk tr k).
Definition Ocell (L:nat) (tr:trace) (g:OriginGhost.ghost) (s:Sem.st) : Prop :=
  forall o ob q x l, alook (objt s) o = Some ob -> alive ob = true -> plook (cells ob) q = Some x -> OriginGhost.managedv x = Some l ->
    osound L tr g (OriginGhost.corig g o q).
Record Origs (tr:trace) (g:OriginGhost.ghost) (e:env) (s:Sem.st) : Prop := {
  og_tok : Otok (litid s) tr g;
  og_cell : Ocell (litid s) tr g s;
  og_lit : litid s <= nid s;
  og_eo : forall v oid, In (v,oid) (eo e) -> litid s < oid }.

(* ====================== 1''. the holders ====================== *)
Definition tmem (tr:trace) : mem := sm (st tr (length tr)).
(** the trace's cell [q] holds the k-th making, and the ghost's holder holds the token k *)
Definition holds (tr:trace) (g:OriginGhost.ghost) (q:Trace.place) (t:option nat) : Prop :=
  exists k, t = Some k /\ 1 <= k <= OriginGhost.gn g /\ look (tmem tr) q = Some (mk tr k).
Record Rel (tr:trace) (vm:list (nat*nat)) (rs:nat) (g:OriginGhost.ghost) (e:env) (s:Sem.st) : Prop := {
  rl_tab : Tab tr g;
  rl_var : forall v x l, alook (ev e) v = Some x -> OriginGhost.managedv x = Some l ->
             exists c, alook vm v = Some c /\ holds tr g (vobj c, []) (alook (OriginGhost.gv g) v);
  rl_cell : forall o ob q x l, alook (objt s) o = Some ob -> alive ob = true -> plook (cells ob) q = Some x -> OriginGhost.managedv x = Some l ->
             holds tr g (oobj o, q) (OriginGhost.ctok g o q) /\ image tr (OriginGhost.corig g o q) = mlook (marks (books_of tr)) (oobj o, q) /\
             (forall j, OriginGhost.corig g o q = OriginGhost.OW j -> 1 <= j <= OriginGhost.gn g);
  rl_org : Origs tr g e s;
  rl_res : forall xs i x l, eret e = Some xs -> nth_error xs i = Some x -> OriginGhost.managedv x = Some l -> holds tr g (vobj (rs + i), []) (nth i (OriginGhost.gr g) None) }.

(* ---------- the numbering of the makings ---------- *)
Lemma nodup_mks : forall tr, NoDup (mks tr).
Proof. intro. apply NoDup_filter, seq_NoDup. Qed.
Lemma mk_inj : forall tr j k, 1 <= j <= length (mks tr) -> 1 <= k <= length (mks tr) -> mk tr j = mk tr k -> j = k.
Proof. intros tr j k Rj Rk H. unfold mk in H. pose proof (proj1 (NoDup_nth (mks tr) 0) (nodup_mks tr) (pred j) (pred k)) as N.
  assert (pred j = pred k) by (apply N; [lia|lia|exact H]). lia. Qed.
End WithTable.
