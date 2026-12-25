(** T5Run.v -- no locus of the trace of a run of a programme that names no view names one. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Lower Wf Trace TraceSem Honest.
Import ListNotations.
Section WithTable.
Context {TB:Table}.
Definition evf (e:event) : bool := forallb lfree (map fst (main_accs e)).
Definition EV (l:list event) : Prop := forallb evf l = true.
Definition GV (g:ghost) : Prop := EV (evs g).
Lemma emit_GV : forall g l, GV g -> EV l -> GV (emit g l).
Proof. unfold GV, EV, emit. intros g l G L. cbn [evs]. rewrite forallb_app. apply andb_true_iff. split; [|exact G].
  rewrite forallb_forall in *. intros x I. apply L. apply in_rev. exact I. Qed.
Lemma lfree_fields : forall n p, viewfree p = true -> lfree (n, fields p) = true.
Proof. intros n p. unfold lfree, fields, viewfree. cbn [snd]. induction p as [|f p IH]; cbn; [auto|]. intros H. apply andb_prop in H as [A B]. rewrite A, (IH B). reflexivity. Qed.
Lemma lfree_app : forall n a b, lfree (n, a ++ b) = lfree (n, a) && lfree (n, b).
Proof. intros. unfold lfree. cbn [snd]. apply forallb_app. Qed.
Lemma lfree_vloc : forall c, lfree (vloc_ c) = true. Proof. reflexivity. Qed.
Lemma lfree_name : forall n m a, lfree (n,a) = lfree (m,a). Proof. reflexivity. Qed.
Lemma move_EV : forall a b sk tk, lfree a = true -> lfree b = true -> EV (move_ev a b sk tk).
Proof. intros [ao a] b sk tk A B. unfold EV, move_ev.
  assert (A' : lfree (ao, a ++ [Dr]) = true) by (rewrite lfree_app, A; reflexivity).
  destruct sk, tk as [[]|]; cbn -[lfree]; unfold evf; cbn -[lfree]; cbn [fst snd]; rewrite ?A, ?B, ?A'; reflexivity. Qed.
Lemma mv_EV : forall e g w d tk, lfree d = true -> EV (mv_var e g w d tk).
Proof. intros. unfold mv_var. destruct (vkd e w); [|reflexivity]. apply move_EV; [reflexivity|assumption]. Qed.
Lemma elems_vf : forall p s q s1, viewfree p = true -> elems p s = (Some q, s1) -> viewfree q = true.
Proof. induction p as [|f r IH]; intros s q s1 V H; cbn [elems] in H.
  - unfold mret in H. injection H as <- <-. reflexivity.
  - cbn [viewfree forallb] in V. apply andb_prop in V as [Vf Vr]. destruct (Nat.eqb f fE) eqn:Ef.
    + unfold mbind in H. destruct (choose_any s) as [[i|] s2]; [|discriminate]. destruct (elems r s2) as [[r'|] s3] eqn:Er; [|discriminate].
      unfold mret in H. injection H as <- <-. cbn [viewfree forallb]. fold (viewfree r'). rewrite (IH _ _ _ Vr Er), andb_true_r.
      unfold isview. replace (Nat.even (elf i)) with false; [rewrite andb_false_r; reflexivity|]. symmetry. unfold elf, fE.
      rewrite Nat.even_add_mul_2. reflexivity.
    + unfold mbind in H. destruct (elems r s) as [[r'|] s2] eqn:Er; [|discriminate]. unfold mret in H. injection H as <- <-.
      cbn [viewfree forallb]. fold (viewfree r'). rewrite Vf, (IH _ _ _ Vr Er). reflexivity. Qed.
Lemma elems_pl_vf : forall pl s q s1, vf_place pl = true -> elems_pl pl s = (Some q, s1) -> vf_place q = true.
Proof. induction pl as [o p|v p|c IH p]; intros s q s1 V H; cbn [elems_pl vf_place] in *; unfold mbind, mret, vf_path in *.
  - destruct (elems p s) as [[p'|] s2] eqn:E; [|discriminate]. injection H as <- <-. exact (elems_vf _ _ _ _ V E).
  - destruct (elems p s) as [[p'|] s2] eqn:E; [|discriminate]. injection H as <- <-. exact (elems_vf _ _ _ _ V E).
  - apply andb_prop in V as [Vc Vp]. destruct (elems_pl c s) as [[c'|] s2] eqn:Ec; [|discriminate]. destruct (elems p s2) as [[p'|] s3] eqn:E; [|discriminate].
    injection H as <- <-. cbn [vf_place]. unfold vf_path. rewrite (IH _ _ _ Vc Ec), (elems_vf _ _ _ _ Vp E). reflexivity. Qed.
Lemma chosen_vf : forall pl s, vf_place pl = true -> vf_place (chosen pl s) = true.
Proof. intros pl s V. unfold chosen. destruct (elems_pl pl s) as [[q|] s1] eqn:E; [exact (elems_pl_vf _ _ _ _ V E)|exact V]. Qed.
Lemma adopt_GV : forall g q x p v, GV g -> GV (adopt g q x p v).
Proof. intros. unfold adopt. apply emit_GV; [assumption|reflexivity]. Qed.
Lemma cut_EV : forall lc q x p, lfree lc = true -> EV (cut_evs lc q x p).
Proof. intros lc q x p L. unfold cut_evs, EV. cbn [forallb]. unfold evf at 1. cbn -[lfree]. rewrite L. destruct (tx x); reflexivity. Qed.
Lemma tload_GV : forall g lc g2 lc2, GV g -> lfree lc = true -> tload g lc = (g2, lc2) -> GV g2 /\ lfree lc2 = true.
Proof. intros g lc g2 lc2 G L H. unfold tload in H. cbv zeta in H. cbn [gfresh] in H.
  destruct (evl (tst (bks g)) lc) as [[q ds]|]; [|injection H as <- <-; auto].
  destruct (look (sm (tst (bks g))) q) as [y|]; [|injection H as <- <-; auto].
  match type of H with (if ?c then _ else _) = _ => destruct c end; [injection H as <- <-; auto|].
  match type of H with (if ?c then _ else _) = _ => destruct c end; injection H as <- <-.
  - split; [apply adopt_GV; exact G|exact L].
  - split; [|reflexivity]. apply adopt_GV. apply emit_GV; [exact G|]. apply cut_EV. exact L. Qed.
Lemma tres_GV : forall e pl g sg g1 lc r sg1, GV g -> vf_place pl = true -> tres e g pl sg = (g1, lc, r, sg1) -> GV g1 /\ lfree lc = true.
Proof. intros e pl. induction pl as [o p|v p|c IH p]; intros g sg g1 lc r sg1 G V H; cbn [tres vf_place] in *.
  - injection H as <- <- <- <-. split; [exact G|]. apply lfree_fields. exact V.
  - injection H as <- <- <- <-. split; [exact G|]. destruct (match alook (ev e) v with Some (VRef KR _ _ _) => None | Some (VRef _ (o,p0) _ f) => Some ((o, p0++p), f) | _ => None end); [|reflexivity].
    exact (lfree_fields (vobj (vc g v)) p V).
  - apply andb_prop in V as [Vc Vp]. destruct (tres e g c sg) as [[[g2 lc0] r0] sg0] eqn:E. destruct (IH _ _ _ _ _ _ G Vc E) as [G2 L2].
    destruct r0 as [[l orig]|]; [|injection H as <- <- <- <-; auto].
    destruct (cellv sg0 l) as [[|[] [o p0] lam f]|]; try (injection H as <- <- <- <-; auto; fail).
    all: destruct (tload g2 lc0) as [g3 lc3] eqn:T; destruct (tload_GV _ _ _ _ G2 L2 T) as [G3 L3]; injection H as <- <- <- <-; split; [exact G3|];
      change (lfree (fst lc3, snd lc3 ++ Dr :: fields p) = true); rewrite lfree_app; destruct lc3 as [n3 s3]; cbn [fst snd]; rewrite L3; exact (lfree_fields n3 p Vp).
Qed.
Lemma tplace_GV : forall e pl g sg g1 lc r sg1, GV g -> vf_place pl = true -> tplace e g pl sg = (g1, lc, r, sg1) -> GV g1 /\ lfree lc = true.
Proof. intros. eapply tres_GV; [eassumption| |eassumption]. apply chosen_vf. assumption. Qed.
Lemma add_w_GV : forall g, GV g -> GV (add_w g). Proof. auto. Qed.
Ltac ev1 := unfold EV; cbn [forallb]; repeat (apply andb_true_iff; split); try reflexivity; unfold evf; cbn -[lfree]; cbn [fst snd]; rewrite ?andb_true_r; repeat (apply andb_true_iff; split); try reflexivity; try assumption.
Lemma def_new_GV : forall g v k tk mk, GV g -> (forall d, lfree d = true -> EV (mk d)) -> GV (def_new g v k tk mk).
Proof. intros g v k tk mk G M. unfold def_new. destruct tk as [k'|]; [destruct (kd_decays k k')|]; try (apply emit_GV; [exact G|apply M; reflexivity]).
  cbn [gfresh]. apply emit_GV; [exact G|]. unfold EV. rewrite forallb_app. apply andb_true_iff. split; [apply M; reflexivity|apply move_EV; reflexivity]. Qed.
Lemma load_ev_GV : forall g lc v k tk, GV g -> lfree lc = true -> GV (load_ev g lc v k tk).
Proof. intros g lc v k tk G L. unfold load_ev. assert (D : GV (emit g (move_ev lc (vloc_ (vc g v)) k tk))) by (apply emit_GV; [exact G|apply move_EV; [exact L|reflexivity]]).
  destruct k; try exact D. destruct tk as [[]|]; try exact D. cbn [gfresh]. apply emit_GV; [exact G|].
  unfold EV. cbn [forallb]. apply andb_true_iff. split; [ev1|apply move_EV; reflexivity]. Qed.
Lemma ret_evs_GV : forall vs e g i sg, GV g -> GV (ret_evs e g i vs sg).
Proof. induction vs as [|v r IH]; intros e g i sg G; cbn [ret_evs]; [exact G|]. cbv zeta.
  assert (G1 : GV (emit g (mv_var e g v (rloc (rslot g) i) (tkind (ret_ty (ert e) i))))) by (apply emit_GV; [exact G|apply mv_EV; reflexivity]).
  destruct (rdt e v (tkind (ret_ty (ert e) i)) sg) as [[xe|] sg1]; [apply IH; exact G1|exact G1]. Qed.
Lemma recv_evs_GV : forall xs vals back e1 rs i, GV back -> GV (recv_evs back e1 rs i xs vals).
Proof. induction xs as [|x xr IH]; intros vals back e1 rs i G; cbn [recv_evs]; [exact G|]. destruct vals as [|r rr]; [exact G|]. cbv zeta. apply IH.
  destruct r; [exact G|]. apply emit_GV; [exact G|apply move_EV; reflexivity]. Qed.
Lemma targs_GV : forall l ps e g sg acc g1 pm, GV g -> targs l ps e g sg acc = (g1, pm) -> GV g1.
Proof. induction l as [|a r IH]; intros ps e g sg acc g1 pm G H; destruct ps as [|p q]; cbn [targs] in H; try (injection H as <- <-; exact G).
  cbv zeta in H. cbn [gfresh] in H.
  match type of H with context [emit ?g0 (mv_var e g a ?c ?tk)] => assert (G2 : GV (emit g0 (mv_var e g a c tk))) by (apply emit_GV; [exact G|apply mv_EV; reflexivity]) end.
  destruct (rdt e a (tkind (Some (snd p))) sg) as [[xe|] sg1]; [exact (IH _ _ _ _ _ _ _ G2 H)|injection H as <- <-; exact G2]. Qed.
Lemma ends_EV : forall (A:Type) (f:A -> nat) l, EV (map (fun c => EEnd (f c)) l).
Proof. intros. unfold EV. induction l; [reflexivity|exact IHl]. Qed.
Lemma gtemps_GV : forall n g, GV g -> GV (gtemps n g).
Proof. intros. unfold gtemps. apply emit_GV; [assumption|apply (ends_EV nat vobj)]. Qed.
Lemma gkill_GV : forall e n g, GV g -> GV (gkill e n g).
Proof. intros e n g G. unfold gkill. cbv zeta. generalize (rev (skipn n (decl e))). intros l. revert e g G.
  induction l as [|d l IH]; intros e g G; cbn [fold_left]; [exact G|]. apply IH.
  unfold gunbind.
  match goal with |- GV (match rev (vstack ?h) with _ => _ end) => assert (Gh : GV h) end.
  2:{ match goal with |- GV (match ?x with _ => _ end) => destruct x end; exact Gh. }
  assert (G2 : GV (match alook (eo e) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end))
    by (destruct (alook (eo e) (dn d)); [apply emit_GV; [exact G|reflexivity]|exact G]).
  match goal with |- context [alook (vm ?x) (dn d)] => destruct (alook (vm x) (dn d)) end; [apply emit_GV; [exact G2|reflexivity]|exact G2]. Qed.
Lemma read_EV : forall s l, Forall (fun x => lfree x = true) l -> EV (map (read_of s) l).
Proof. intros s l H. induction H as [|[o sp] l Hx _ IH]; [reflexivity|]. unfold EV. cbn [map forallb]. apply andb_true_iff. split; [|exact IH].
  unfold read_of, evf. cbn -[lfree longest]. rewrite andb_true_r. cbn [fst snd].
  assert (P : forall k, lfree (longest s o sp k) = true).
  { induction k as [|k IHk]; cbn [longest]; [reflexivity|]. destruct (evl s (o, firstn (S k) sp)); [|exact IHk].
    unfold lfree in *. cbn [snd] in *. rewrite <- (firstn_skipn (S k) sp), forallb_app in Hx. apply andb_prop in Hx. exact (proj1 Hx). }
  apply P. Qed.
Lemma tstuck_GV : forall s e g sg, GV g -> vf_stmt s = true -> GV (tstuck s e g sg).
Proof. intros s e g sg G V. unfold tstuck. destruct (stuck_loci s e g sg) as [g1 l] eqn:E.
  assert (GV g1 /\ Forall (fun x => lfree x = true) l) as [A B]; [|apply emit_GV; [exact A|apply read_EV; exact B]].
  assert (M : forall (vs:list nat), Forall (fun x => lfree x = true) (map (fun w => vloc_ (vc g w)) vs)).
  { intros vs. induction vs; constructor; auto. }
  destruct s; cbn [stuck_loci vf_stmt] in E, V; try (injection E as <- <-; split; [exact G|]; auto; fail).
  all: destruct (tplace e g p sg) as [[[g2 lc] r] sg2] eqn:T; destruct (tplace_GV _ _ _ _ _ _ _ _ G V T) as [G2 L2]; injection E as <- <-; auto.
Qed.
Lemma atom_GV : forall P f s e g sg e1 sg1, GV g -> vf_stmt s = true -> exec_s P (S f) s e sg = (Some e1, sg1) -> GV (atom s e g sg e1 sg1).
Proof. intros P f s e g sg e1 sg1 G V X. destruct s; cbn [atom vf_stmt] in *; try exact G.
  all: try (apply emit_GV; [exact G|]; try apply mv_EV; try reflexivity; fail).
  all: try (destruct (tplace e g p sg) as [[[g1 lc] r] sg2] eqn:T; destruct (tplace_GV _ _ _ _ _ _ _ _ G V T) as [G1 L1]).
  - (* SSetk *) apply add_w_GV, emit_GV; [exact G1|ev1].
  - apply emit_GV; [exact G1|ev1].
  - (* SRef *) destruct k; try (apply def_new_GV; [exact G1|intros d Ld; ev1]). apply emit_GV; [exact G1|ev1].
  - (* SLoad *) destruct r as [[l orig]|]; [|exact G1]. destruct (tload g1 lc) as [g2 lc2] eqn:Tl. destruct (tload_GV _ _ _ _ G1 L1 Tl) as [G2 L2].
    destruct (cellv sg2 l) as [[|k l0 lam fm]|]; try exact G2. cbv zeta. destruct (is_transfer k (vtk e v)); [apply add_w_GV|]; apply load_ev_GV; assumption.
  - (* SStore *) destruct (rdt e w (ptk e p) sg) as [[xe|] s1]; [|exact G].
    destruct (tplace (snd xe) g p s1) as [[[g9 lc9] r9] sg9] eqn:T9. destruct (tplace_GV _ _ _ _ _ _ _ _ G V T9) as [G9 L9].
    apply add_w_GV, emit_GV; [exact G9|apply mv_EV; exact L9].
  - (* SGld *) destruct (tload g (oobj (gid sg), [])) as [g2 lc2] eqn:Tl. destruct (tload_GV g (oobj (gid sg), []) _ _ G eq_refl Tl) as [G2 L2].
    destruct (cellv sg (gid sg, [])) as [[|k l0 lam fm]|]; try exact G2. apply load_ev_GV; assumption.
  - (* SLit *) apply def_new_GV; [exact G|intros d Ld; ev1].
  - (* SMng *) match goal with |- context [alook (ev e) ?rr] => destruct (alook (ev e) rr) as [[|kk l lam fm]|] end; try exact G. destruct k; try (apply def_new_GV; [exact G|intros d Ld; ev1]).
    apply emit_GV; [exact G|reflexivity].
  - (* SAcc *) destruct m; [apply emit_GV; [exact G1|ev1]| |]; apply add_w_GV, emit_GV; try exact G1; ev1.
  - (* SRet *) apply ret_evs_GV. exact G.
  - (* SRPut *) cbn [exec_s] in X. unfold mbind in X.
    match goal with |- context [raw_loc_ e ?rr ?qq (raw_base e ?rr) sg] => destruct (raw_loc_ e rr qq (raw_base e rr) sg) as [[c|] s1]; [|exact G] end.
    match goal with |- context [rdt e ?ww ?tk s1] => destruct (rdt e ww tk s1) as [[xe|] s2]; [|exact G] end. destruct (fst xe) as [|k l lam fm]; [exact G|].
    assert (Vc : viewfree (snd c) = true).
    { destruct (getobj (fst c) s2) as [[ob|] s3]; [|discriminate]. unfold mget in X.
      match type of X with context [alive ob && ?tc] => destruct (alive ob && tc) eqn:A; cbn [andb] in X; [|discriminate] end. destruct (viewfree (snd c)); [reflexivity|discriminate]. }
    assert (Put : GV (emit (emit g [ERead (vloc_ (vc g w))]) [EPut (eloc c) (tribe_of k) (eloc l)])) by (apply emit_GV; [apply emit_GV; [exact G|reflexivity]|reflexivity]).
    destruct k; cbv zeta;
      try (match goal with |- GV (if ?b then _ else _) => destruct b end; [apply emit_GV; [exact Put|reflexivity]|exact Put]).
    apply emit_GV; [exact G|]. ev1. apply lfree_fields. exact Vc.
  - (* SRTake *) match goal with |- context [raw_loc_ e ?rr ?qq (raw_base e ?rr) sg] => destruct (raw_loc_ e rr qq (raw_base e rr) sg) as [[c|] s1]; [|exact G] end.
    destruct (cellv sg c) as [[|kk l lam fm]|]; try exact G. destruct k; try (apply def_new_GV; [exact G|intros d Ld; ev1]). apply emit_GV; [exact G|reflexivity].
  - (* SKill *) destruct (alook (ev e) v) as [[|]|]; first [exact G|apply emit_GV; [exact G|reflexivity]].
Qed.
Lemma texec_GV : forall P, (forall n h, find_fn P n = Some h -> vf_fn h = true) ->
  forall fu s e g sg, GV g -> vf_stmt s = true -> GV (snd (texec P fu s e g sg)).
Proof. intros P Fn. induction fu as [|f IH]; intros s e g sg G V; [exact G|].
  assert (Go : forall l e g sg, GV g -> forallb vf_stmt l = true ->
    GV (snd ((fix go (l:list stmt) (e:env) (g:ghost) (sg:Sem.st) {struct l} : (option env * Sem.st) * ghost :=
      match l with
      | [] => ((Some e, sg), g)
      | s :: r => match texec P f s e g sg with
                  | ((Some e1, sg1), g1) => if retstop s e1 then ((Some e1, sg1), g1) else go r e1 g1 sg1
                  | bad => bad end
      end) l e g sg))).
  { induction l as [|a r IHr]; intros e0 g0' sg0 G0 Vl; [exact G0|]. cbn [forallb] in Vl. apply andb_prop in Vl as [Va Vr].
    pose proof (IH a e0 g0' sg0 G0 Va) as H. destruct (texec P f a e0 g0' sg0) as [[[e1|] sg1] g1]; cbn [snd] in *; [|exact H].
    destruct (retstop a e1); [exact H|]. apply IHr; assumption. }
  assert (Atom : GV (snd (match exec_s P (S f) s e sg with
         | (Some e1, sg1) => ((Some e1, sg1), snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1)))
         | (None, sg1) => ((None, sg1), tstuck s e g sg) end))).
  { destruct (exec_s P (S f) s e sg) as [[e1|] sg1] eqn:X; cbn [snd].
    - change (GV (gtemps (nv g) (atom s e g sg e1 sg1))). apply gtemps_GV. exact (atom_GV _ _ _ _ _ _ _ _ G V X).
    - apply tstuck_GV; assumption. }
  destruct s; try exact Atom; clear Atom; cbn [texec vf_stmt] in *.
  - (* SIf *) apply andb_prop in V as [Va Vb]. destruct (choose 2 sg) as [[c|] sg0]; [|exact G]. destruct (Nat.eqb c 0).
    + pose proof (Go a e g sg0 G Va) as H. match goal with |- GV (snd (match ?x with _ => _ end)) => destruct x as [[[e1|] sg1] g1] end; cbn [snd] in *; [|exact H].
      destruct (kill_decl e1 (length (decl e)) sg1) as [[e2|] sg2]; repeat change (GV (snapshot ?a ?b ?c)) with (GV c); apply gkill_GV; exact H.
    + pose proof (Go b e g sg0 G Vb) as H. match goal with |- GV (snd (match ?x with _ => _ end)) => destruct x as [[[e1|] sg1] g1] end; cbn [snd] in *; [|exact H].
      destruct (kill_decl e1 (length (decl e)) sg1) as [[e2|] sg2]; repeat change (GV (snapshot ?a ?b ?c)) with (GV c); apply gkill_GV; exact H.
  - (* SLoop *) destruct (choose 2 sg) as [[c|] sg0]; [|exact G]. destruct (Nat.eqb c 1); [|exact G].
    pose proof (IH (SBlk b) e g sg0 G V) as H. destruct (texec P f (SBlk b) e g sg0) as [[[e1|] sg1] g1]; cbn [snd] in *; [|exact H].
    destruct (retstop (SBlk b) e1); [exact H|]. apply IH; assumption.
  - (* SBlk *) pose proof (Go b e g sg G V) as H. match goal with |- GV (snd (match ?x with _ => _ end)) => destruct x as [[[e1|] sg1] g1] end; cbn [snd] in *; [|exact H].
    destruct (kill_decl e1 (length (decl e)) sg1) as [[e2|] sg2]; repeat change (GV (snapshot ?a ?b ?c)) with (GV c); apply gkill_GV; exact H.
  - (* SCall *) destruct (find_fn P f0) as [callee|] eqn:F; [|exact G].
    destruct (targs args (params callee) e g sg []) as [g1 pm] eqn:T. pose proof (targs_GV _ _ _ _ _ _ _ _ G T) as G1.
    match goal with |- GV (snd (match ?x with _ => _ end)) => destruct x as [[ae|] sg1] end; [|apply tstuck_GV; assumption].
    cbv zeta. cbn [gfreshn].
    match goal with |- GV (snd (match ?go (body callee) ?en ?gi sg1 with _ => _ end)) => pose proof (Go (body callee) en gi sg1 G1 (Fn _ _ F)) as H end.
    match goal with |- GV (snd (match ?x with _ => _ end)) => destruct x as [[[ne|] sg2] g3] end; cbn [snd] in *; [|exact H].
    match goal with |- context [emit g3 ?l] => assert (G4 : GV (emit g3 l)) end.
    { apply emit_GV; [exact H|]. unfold EV. rewrite forallb_app. apply andb_true_iff. split.
      - apply (ends_EV _ (fun po => oobj (snd po))).
      - apply (ends_EV _ vobj). }
    match goal with |- GV (snd (match ?x with _ => _ end)) => destruct x as [[e3|] sg3] end; cbn [snd]; [|exact G4].
    repeat change (GV (snapshot ?a ?b ?c)) with (GV c). apply emit_GV; [|apply (ends_EV nat vobj)].
    destruct (eret ne); [apply recv_evs_GV|]; exact G4.
  - (* SLab *) pose proof (IH (SBlk b) e g sg G V) as H. destruct (texec P f (SBlk b) e g sg) as [[[e1|] sg1] g1]; exact H.
Qed.
Theorem tr_T5 : forall P entry fuel chs, wf P entry = true -> T5 (tr_of P entry fuel chs).
Proof.
  intros P entry fuel chs W i l I. set (Q := map resolve_fn P).
  assert (Vf : forallb vf_fn Q = true). { unfold wf in W. apply andb_prop in W as [_ W]. exact W. }
  assert (Fn : forall n h, find_fn Q n = Some h -> vf_fn h = true).
  { intros n h F. unfold find_fn in F. apply find_some in F. rewrite forallb_forall in Vf. exact (Vf _ (proj1 F)). }
  assert (All : EV (tr_of P entry fuel chs)).
  { unfold tr_of, trace_of, trun. fold Q. destruct (find_fn Q entry) as [m|] eqn:F; [|reflexivity].
    assert (H : GV (snd (texec Q fuel (SBlk (body m)) (env_for Q m) (groot m) (init_stn (snum_prog Q) chs)))).
    { apply texec_GV; [exact Fn|reflexivity|]. exact (Fn _ _ F). }
    unfold GV, EV in *. rewrite forallb_forall in *. intros x J. apply H. apply in_rev. exact J. }
  unfold loci in I. destruct (nth_error (tr_of P entry fuel chs) i) as [e|] eqn:E; [|destruct I].
  unfold EV in All. rewrite forallb_forall in All. specialize (All _ (nth_error_In _ _ E)). unfold evf in All. rewrite forallb_forall in All. exact (All _ I).
Qed.
End WithTable.
