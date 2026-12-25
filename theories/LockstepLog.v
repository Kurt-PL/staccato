(** LockstepLog.v -- the relation at every entry of the log ([LoggedRun]), with the invariant by origins for the running frame and J1, J2 for the holders
    of the stopped frames: bridge B. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Wf Resolve Trace TraceSem SimInv CoreInv PlaceLemma SimpleStmts TraceExec FrameWalk RunKinds TypedTrace VouchedEvents DanglingTrace TypedPlace TypedStmts RunWalk GhostTraceRel LockstepBase LockstepWay LockstepLeaves LockstepRun LockstepCalls RunToTrace Lockstep LoggedRun.
From Staccato Require OriginGhost OriginInvEdges OriginInv OriginInvRun GhostErasure RunEdges RunEdgesInFacts.
From Staccato Require GhostTraceRel NamedObjectsLive.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(* ====================== the stack of suspended frames is kept by every statement ====================== *)
Lemma stk_book : forall b ev_, stk (book b ev_) = stk b.
Proof. intros b []; reflexivity. Qed.
Lemma stk_emit : forall g l, stk (bks (emit g l)) = stk (bks g).
Proof. intros g l. cbn [emit bks]. generalize (bks g). induction l as [|a l IH]; intro b; [reflexivity|]. cbn [fold_left]. rewrite IH. apply stk_book. Qed.
Lemma stk_tload : forall g lc g2 lc2, tload g lc = (g2,lc2) -> stk (bks g2) = stk (bks g).
Proof. intros g lc g2 lc2 E. unfold tload in E. destruct (evl (tst (bks g)) lc) as [[q ?]|]; [|injection E as <- _; reflexivity].
  destruct (look (sm (tst (bks g))) q); [|injection E as <- _; reflexivity].
  destruct (match mlook (marks (bks g)) q with Some m => orig_eqb m (path_orig (bks g) lc) | None => false end); [injection E as <- _; reflexivity|].
  match type of E with (if ?c then _ else _) = _ => destruct c end; [injection E as <- _; unfold adopt; apply stk_emit|].
  unfold gfresh in E. injection E as <- _. unfold adopt. rewrite !stk_emit. reflexivity. Qed.
Lemma stk_tres : forall e pl g sg g' l r s, tres e g pl sg = (g', l, r, s) -> stk (bks g') = stk (bks g).
Proof. intros e pl. induction pl as [o p|v p|c IH p]; intros g sg g' l r s E; cbn [tres] in E.
  - injection E as <- _ _ _. reflexivity.
  - injection E as <- _ _ _. reflexivity.
  - destruct (tres e g c sg) as [[[g1 lc1] r1] s1] eqn:T. destruct r1 as [[l1 o1]|]; [|injection E as <- _ _ _; eapply IH; eauto].
    destruct (cellv s1 l1) as [[|k0 [o0 q0] lam0 f0]|]; try (injection E as <- _ _ _; eapply IH; eauto; fail).
    destruct k0; try (injection E as <- _ _ _; eapply IH; eauto; fail);
    (destruct (tload g1 lc1) as [g2 lc2] eqn:Tl; injection E as <- _ _ _; rewrite (stk_tload _ _ Tl); eapply IH; eauto). Qed.
Lemma stk_defnew : forall g v k tk mk, stk (bks (def_new g v k tk mk)) = stk (bks g).
Proof. intros. unfold def_new. destruct tk as [k'|]; [destruct (kd_decays k k')|]; unfold gfresh; rewrite stk_emit; reflexivity. Qed.
Lemma stk_ld : forall g a v k tk, stk (bks (load_ev g a v k tk)) = stk (bks g).
Proof. intros. rewrite load_ev_eq, stk_emit. unfold ld_g. destruct k, tk as [[]|]; reflexivity. Qed.
Lemma stk_rets : forall vs i e g sg, stk (bks (ret_evs e g i vs sg)) = stk (bks g).
Proof. induction vs as [|v r IH]; intros i e g sg; cbn [ret_evs]; [reflexivity|]. destruct (rdt e v (tkind (ret_ty (ert e) i)) sg) as [[xe|] s1]; [rewrite IH|]; apply stk_emit. Qed.
Lemma stk_recvs : forall xs i vals back e1 rs, stk (bks (recv_evs back e1 rs i xs vals)) = stk (bks back).
Proof. induction xs as [|x r IH]; intros i [|y rr] back e1 rs; cbn [recv_evs]; try reflexivity. rewrite IH. destruct y; [reflexivity|apply stk_emit]. Qed.
Lemma stk_atom : forall x e g sg e' sg', stk (bks (atom x e g sg e' sg')) = stk (bks g).
Proof.
  intros x e g sg e' sg'.
  assert (Tp : forall ee pl ss g1 lc r s1, tplace ee g pl ss = (g1,lc,r,s1) -> stk (bks g1) = stk (bks g)) by (intros ee pl ss g1 lc r s1 T; exact (stk_tres _ _ _ _ T)).
  destruct x as [v t|pl|pl|v k pl|v w|v pl|pl w|w|v|v|v w|v n|v k r|am pl|a b|b|b|vs|cv gn args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe]; cbn [atom]; unfold gfresh;
  repeat match goal with
  | |- context [stk (bks (emit ?a ?b))] => rewrite (@stk_emit a b)
  | |- context [stk (bks (def_new ?a ?b ?c ?d ?e0))] => rewrite (@stk_defnew a b c d e0)
  | |- context [stk (bks (load_ev ?a ?b ?c ?d ?e0))] => rewrite (@stk_ld a b c d e0)
  | |- context [stk (bks (add_w ?a))] => change (stk (bks (add_w a))) with (stk (bks a))
  | |- context [stk (bks (add_lease ?a ?b ?c))] => change (stk (bks (add_lease a b c))) with (stk (bks a))
  | |- context [match ?y with _ => _ end] => destruct y eqn:?
  end; try reflexivity;
  repeat match goal with
  | H : tplace _ g _ _ = (_,_,_,_) |- _ => apply Tp in H
  | H : tload _ _ = (_,_) |- _ => apply stk_tload in H
  end; cbn [bks gset stk]; try congruence.
  all: try exact (@stk_emit _ _).
  all: apply stk_rets.
Qed.
Lemma stk_gkill : forall e n0 g, stk (bks (gkill e n0 g)) = stk (bks g).
Proof. intros e n0 g. rewrite gkill_eq. generalize (rev (skipn n0 (decl e))). intro l. revert e g.
  induction l as [|d l IH]; intros e g; [reflexivity|]. cbn [fold_left].
  set (g2 := match alook (eo e) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end).
  set (g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end).
  change (FrameWalk.gstep (e,g) d) with (unbind e d, gunbind g3 (dn d)). rewrite IH.
  assert (Q : stk (bks (gunbind g3 (dn d))) = stk (bks g3)) by (unfold gunbind; destruct (rev (vstack g3)); reflexivity).
  rewrite Q. unfold g3. destruct (alook (vm g2) (dn d)); rewrite ?stk_emit; unfold g2; destruct (alook (eo e) (dn d)); rewrite ?stk_emit; reflexivity. Qed.

(** where the statement completes (a callee that gets stuck leaves its frames stacked) *)
Lemma stk_texec : forall P f x e g sg r sg' g', texec P f x e g sg = ((Some r,sg'),g') -> stk (bks g') = stk (bks g).
Proof.
  intros P. induction f as [|f IH]; intros x e g sg r sg' g' H; [discriminate H|].
  assert (Go : forall l e g sg r sg' g', tgo P f l e g sg = ((Some r,sg'),g') -> stk (bks g') = stk (bks g)).
  { induction l as [|y l IHl]; intros e0 g0' sg0 r0 s0 g1 Q; cbn [tgo] in Q; [injection Q as _ _ <-; reflexivity|].
    destruct (texec P f y e0 g0' sg0) as [[[e1|] s1] g2] eqn:T.
    - destruct (retstop y e1); [injection Q as _ _ <-; exact (IH _ _ _ _ _ _ _ T)|]. rewrite (IHl _ _ _ _ _ _ Q). exact (IH _ _ _ _ _ _ _ T).
    - discriminate Q. }
  assert (Scope : forall e0 n0 g1 s1 r0 s0 g2, (kill_decl e0 n0 s1,
       match kill_decl e0 n0 s1 with (Some e2, sg2) => snapshot e2 sg2 (gkill e0 n0 g1) | _ => gkill e0 n0 g1 end) = ((r0,s0),g2) -> stk (bks g2) = stk (bks g1)).
  { intros e0 n0 g1 s1 r0 s0 g2 Q. destruct (kill_decl e0 n0 s1) as [[e2|] s2]; injection Q as _ _ <-; [|apply stk_gkill].
    unfold snapshot, with_books. cbn [bks stk]. apply stk_gkill. }
  assert (Leaf : leaf x = true -> stk (bks g') = stk (bks g)).
  { intro Lf. assert (A : texec P (S f) x e g sg = match exec_s P (S f) x e sg with
                  | (Some e1, sg1) => ((Some e1, sg1), snapshot e1 sg1 (gtemps (nv g) (atom x e g sg e1 sg1)))
                  | (None, sg1) => ((None, sg1), tstuck x e g sg) end) by (destruct x; try discriminate Lf; reflexivity).
    rewrite A in H. destruct (exec_s P (S f) x e sg) as [[e1|] s1]; [|discriminate H]. injection H as _ _ <-.
    unfold snapshot, with_books. cbn [bks stk]. unfold gtemps. rewrite stk_emit. apply stk_atom. }
  destruct (leaf x) eqn:Lf; [exact (Leaf eq_refl)|]. clear Leaf.
  destruct x; try discriminate Lf; cbn [texec] in H; fold (tgo P f) in H.
  - destruct (choose 2 sg) as [[c|] s0]; [|discriminate H].
    destruct (if Nat.eqb c 0 then tgo P f a e g s0 else tgo P f b e g s0) as [[[e1|] s1] g1] eqn:T; [|discriminate H].
    rewrite (Scope _ _ _ _ _ _ _ H). destruct (Nat.eqb c 0); exact (Go _ _ _ _ _ _ _ T).
  - destruct (choose 2 sg) as [[c|] s0]; [|discriminate H].
    destruct (Nat.eqb c 1); [|injection H as _ _ <-; reflexivity].
    destruct (texec P f (SBlk b) e g s0) as [[[e1|] s1] g1] eqn:T; [|discriminate H].
    destruct (retstop (SBlk b) e1); [injection H as _ _ <-; exact (IH _ _ _ _ _ _ _ T)|]. rewrite (IH _ _ _ _ _ _ _ H). exact (IH _ _ _ _ _ _ _ T).
  - destruct (tgo P f b e g sg) as [[[e1|] s1] g1] eqn:T; [|discriminate H].
    rewrite (Scope _ _ _ _ _ _ _ H). exact (Go _ _ _ _ _ _ _ T).
  - fold RunKinds.rdargs in H. destruct (find_fn P f0) as [callee|]; [|discriminate H].
    destruct (targs args (params callee) e g sg []) as [g1 pm] eqn:Tg.
    destruct (RunKinds.rdargs args (params callee) e sg) as [[ae|] s1]; [|discriminate H].
    unfold gfreshn in H. cbv zeta in H. cbn [evs nv bks] in H.
    match type of H with context [tgo P f (body callee) ?en ?gin s1] => destruct (tgo P f (body callee) en gin s1) as [[[ne|] s2] g3] eqn:T end; [|discriminate H].
    match type of H with context [match ?m s2 with _ => _ end] => destruct (m s2) as [[e3|] s3] end; [|discriminate H]. injection H as _ _ <-.
    unfold snapshot, with_books. cbn [bks stk]. rewrite stk_emit. destruct (eret ne); [rewrite stk_recvs|]; reflexivity.
  - destruct (texec P f (SBlk b) e g sg) as [[[e1|] s1] g1] eqn:T; [|discriminate H]. injection H as _ _ <-. exact (IH _ _ _ _ _ _ _ T).
Qed.

(* ====================== the entries of the log ====================== *)
(** a stopped frame: its number, environment, the cells of its names, its result slot, the node of its result *)
Record sframe := mkSF { sfr : nat; sen : env; svm : list (nat*nat); srs : nat; sR : node }.
(** its holders have their tokens, and J1, J2 hold of them *)
Definition sholds (E:list edge) (gh:OriginGhost.ghost) (K:list (Trace.place * nat)) (q:Trace.place) (n:node) (y:val) : Prop :=
  forall l, OriginGhost.managedv y = Some l -> exists k, In (q,k) K /\ OriginInv.good E gh n (Some k) y.
Definition sgood (E:list edge) (gh:OriginGhost.ghost) (K:list (Trace.place * nat)) (F:sframe) : Prop :=
  (forall v y c, alook (ev (sen F)) v = Some y -> alook (svm F) v = Some c -> sholds E gh K (vobj c, []) (Rule.V (HVar (sfr F) v) 0) y) /\
  (forall ys i y, eret (sen F) = Some ys -> nth_error ys i = Some y -> sholds E gh K (vobj (srs F + i), []) (sR F) y).

(** an entry [x], seen from a later state (ghost [gend], the run's state [send]): the running frame's relation at the trace's prefix that the
    entry records, its invariant, and the holders of the stopped frames *)
(** the holdings of the live frames' variables and of the heap are all as the trace says *)
Definition Held (t:trace) (e:env) (vm0:list (nat*nat)) (s:Sem.st) (Fs:list sframe) : Prop :=
  exists H, CoreInv.Rep t H /\ (forall h, In h (SimInv.h_frame e vm0) -> In h H) /\ (forall h, In h (SimInv.h_cells s) -> In h H) /\
    Forall (fun F => (forall h, In h (SimInv.h_frame (sen F) (svm F)) -> In h H) /\ NoDup (map fst (svm F))) Fs /\
    NoDup (map fst vm0) /\ SimpleStmts.heap_ok s.

(** every living named or static object that has a slot is immortal, or its slot is that of a binding of a live frame *)
Definition Slots (fr:nat) (e:env) (s:Sem.st) (gh:OriginGhost.ghost) (Fs:list sframe) : Prop :=
  forall o ob nd, alook (objt s) o = Some ob -> alive ob = true -> alook (OriginGhost.ga gh) o = Some nd ->
    nd = Rule.V HStat 0 \/ (nd = OriginGhost.nowhere /\ (forall q y, plook (cells ob) q = Some y -> OriginGhost.managedv y = None)) \/ exists f e' v, In (f,e') ((fr,e) :: map (fun F => (sfr F, sen F)) Fs) /\ nd = Rule.V (HObj f v) 0 /\ alook (eo e') v = Some o.
Definition entry_ok (E:list edge) (full:trace) (gend:OriginGhost.ghost) (send:Sem.st) (Fs:list sframe) (x:lentry) : Prop :=
  (** [Fs1]: the frames stopped above those of [Fs] *)
  exists Fs1 fr R e s gh vm0 rs0 K,
    en x <= length full /\
    efr x = (fr, e) :: map (fun F => (sfr F, sen F)) (Fs1 ++ Fs) /\ evms x = vm0 :: map svm (Fs1 ++ Fs) /\ ers x = rs0 :: map srs (Fs1 ++ Fs) /\
    Rel (firstn (en x) full) vm0 rs0 gh e s /\ OriginInv.Inv E fr R e s gh /\ CoreInv.FullC (firstn (en x) full) s /\ Held (firstn (en x) full) e vm0 s (Fs1 ++ Fs) /\
    Kept (firstn (en x) full) gh K /\ Forall (sgood E gh K) (Fs1 ++ Fs) /\
    OriginInvRun.gpast (nid s) gh gend /\ nid s <= nid send /\ Slots fr e s gh (Fs1 ++ Fs).

(** entries seen from a state are seen from every later one *)
Lemma entry_later : forall E full more g1 s1 g2 s2 Fs x, entry_ok E full g1 s1 Fs x -> OriginInvRun.gpast (nid s1) g1 g2 -> nid s1 <= nid s2 ->
  entry_ok E (full ++ more) g2 s2 Fs x.
Proof. intros E full more g1 s1 g2 s2 Fs x (Fs1 & fr & R & e & s & gh & vm0 & rs0 & K & Le & A & B & C & Rl & Iv & Fc & Hd_ & Kp & Sg & P1 & N1 & Sl) P2 N2.
  exists Fs1, fr, R, e, s, gh, vm0, rs0, K. split; [rewrite length_app; lia|]. split; [exact A|]. split; [exact B|]. split; [exact C|].
  assert (Q : firstn (en x) (full ++ more) = firstn (en x) full).
  { rewrite firstn_app. replace (en x - length full) with 0 by lia. cbn [firstn]. apply app_nil_r. }
  rewrite Q. split; [exact Rl|]. split; [exact Iv|]. split; [exact Fc|]. split; [exact Hd_|]. split; [exact Kp|]. split; [exact Sg|].
  split; [exact (@OriginInvRun.gpast_trans (nid s) (nid s1) gh g1 g2 N1 P1 P2)|]. split; [lia|exact Sl]. Qed.
Definition entries (E:list edge) (full:trace) (gend:OriginGhost.ghost) (send:Sem.st) (Fs:list sframe) (l:ulog) : Prop :=
  Forall (entry_ok E full gend send Fs) l.
Lemma entries_later : forall E full more g1 s1 g2 s2 Fs l, entries E full g1 s1 Fs l -> OriginInvRun.gpast (nid s1) g1 g2 -> nid s1 <= nid s2 ->
  entries E (full ++ more) g2 s2 Fs l.
Proof. intros E full more g1 s1 g2 s2 Fs l H P N. eapply Forall_impl; [|exact H]. intros x X. eapply entry_later; eauto. Qed.

Lemma entry_push : forall E full g s F Fs x, entry_ok E full g s (F :: Fs) x -> entry_ok E full g s Fs x.
Proof. intros E full g s F Fs x (Fs1 & H). exists (Fs1 ++ [F]). rewrite <- app_assoc. exact H. Qed.
Lemma sgood_more : forall E gh K K' F, (forall q k, In (q,k) K -> In (q,k) K') -> sgood E gh K F -> sgood E gh K' F.
Proof. intros E gh K K' F Sub [A B].
  assert (H : forall q n y, sholds E gh K q n y -> sholds E gh K' q n y).
  { intros q n y S l M. destruct (S l M) as (k & I & Gd). exists k. auto. }
  split; [intros v y c Hv Hc; apply H; exact (A _ _ _ Hv Hc)|intros ys i y Hy Ni; apply H; exact (B _ _ _ Hy Ni)]. Qed.

(** the stopped holders through the run of the running frame *)
Lemma sgood_past : forall E K Fs e s gh gh', OriginInv.fresh_ok e s gh -> (forall o, OriginGhost.marked (OriginGhost.alpha_w gh (OriginGhost.ON o)) = true -> o <= nid s) -> OriginInvRun.gpast (nid s) gh gh' -> Forall (sgood E gh K) Fs -> Forall (sgood E gh' K) Fs.
Proof. intros E K Fs e s gh gh' Fr_ Mo P H. eapply Forall_impl; [|exact H]. intros F [A B].
  assert (H0 : forall q n y, sholds E gh K q n y -> sholds E gh' K q n y).
  { intros q n y S l M. destruct (S l M) as (k & I & Gd). exists k. split; [exact I|]. exact (@OriginInvRun.good_past E e s gh gh' n (Some k) y Fr_ Mo P Gd). }
  split; [intros v y c Hv Hc; apply H0; exact (A _ _ _ Hv Hc)|intros ys i y Hy Ni; apply H0; exact (B _ _ _ Hy Ni)]. Qed.

(** an entry made now *)
Lemma entry_now : forall E more g p lap fr R e s gh Fs K,
  Rel (rev (evs g)) (vm g) (rslot g) gh e s -> OriginInv.Inv E fr R e s gh -> CoreInv.FullC (rev (evs g)) s -> Held (rev (evs g)) e (vm g) s Fs -> Kept (rev (evs g)) gh K -> Forall (sgood E gh K) Fs -> Slots fr e s gh Fs ->
  map (fun x => snd x) (@nil (nat*env)) = [] ->
  map (fun x => f_vm (snd x)) (stk (bks g)) = map svm Fs -> map (fun x => f_rslot (snd x)) (stk (bks g)) = map srs Fs ->
  forall Kf, Kf = map (fun F => (sfr F, sen F)) Fs ->
  entries E (rev (evs g) ++ more) gh s Fs [mkE (length (evs g)) p lap ((fr,e) :: Kf) (vm g :: map (fun x => f_vm (snd x)) (stk (bks g)))
                                             (rslot g :: map (fun x => f_rslot (snd x)) (stk (bks g)))].
Proof. intros E more g p lap fr R e s gh Fs K Rl Iv Fc Hd_ Kp Sg Sl _ Vs Rs Kf ->. constructor; [|constructor].
  exists [], fr, R, e, s, gh, (vm g), (rslot g), K. cbn [en efr evms ers app]. rewrite <- (length_rev (evs g)). split; [rewrite length_app; lia|].
  split; [reflexivity|]. split; [rewrite Vs; reflexivity|]. split; [rewrite Rs; reflexivity|].
  rewrite firstn_app, Nat.sub_diag, firstn_all. cbn [firstn]. rewrite app_nil_r.
  split; [exact Rl|]. split; [exact Iv|]. split; [exact Fc|]. split; [exact Hd_|]. split; [exact Kp|]. split; [exact Sg|]. split; [apply OriginInvRun.gpast_refl|]. split; [apply le_n|exact Sl]. Qed.

(* ====================== the ghost run keeps what is old, however it ends ====================== *)
Definition later_ (J J':OriginGhost.ist) : Prop := nid (OriginGhost.is_ J) <= nid (OriginGhost.is_ J') /\ OriginInvRun.gpast (nid (OriginGhost.is_ J)) (OriginGhost.ig J) (OriginGhost.ig J').
Lemma later_refl : forall J, later_ J J. Proof. intro J. split; [apply le_n|apply OriginInvRun.gpast_refl]. Qed.
Lemma later_trans : forall a b c, later_ a b -> later_ b c -> later_ a c.
Proof. intros a b c (A & B) (C & D). split; [lia|]. exact (@OriginInvRun.gpast_trans _ _ _ _ _ A B D). Qed.
Lemma later_mk : forall J J', nid (OriginGhost.is_ J) <= nid (OriginGhost.is_ J') -> OriginInv.gext (OriginGhost.ig J) (OriginGhost.ig J') -> later_ J J'.
Proof. intros J J' N G. split; [exact N|]. exact (OriginInvRun.gext_past _ G). Qed.
Lemma later_same : forall J J', nid (OriginGhost.is_ J) <= nid (OriginGhost.is_ J') -> OriginGhost.ig J' = OriginGhost.ig J -> later_ J J'.
Proof. intros J J' N G. split; [exact N|]. rewrite G. apply OriginInvRun.gpast_refl. Qed.

Lemma ikill_later : forall J n, later_ J (OriginGhost.ikill J n).
Proof. intros J n. unfold OriginGhost.ikill. destruct (OriginGhost.iok J); [|apply later_refl].
  destruct (kill_decl (OriginGhost.ie J) n (OriginGhost.is_ J)) as [[e'|] s'] eqn:K; apply later_same; try reflexivity; cbn [OriginGhost.iput OriginGhost.is_];
  exact (@OriginInvRun.nm_kill_decl _ _ _ _ _ K). Qed.
Lemma ileaf_later : forall P chk fr R x J, leaf x = true -> later_ J (OriginGhost.ileaf P chk fr R x J).
Proof. intros P chk fr R x J Lf. unfold OriginGhost.ileaf.
  destruct (exec_s P 1 x (OriginGhost.ie J) (OriginGhost.is_ J)) as [[e'|] s'] eqn:X; pose proof (@OriginInvRun.nm_leaf _ _ _ _ Lf _ _ _ X) as N.
  - split; [exact N|]. cbn [OriginGhost.imark OriginGhost.ig]. apply OriginInvRun.gstep_past.
  - apply later_same; [exact N|reflexivity]. Qed.
Lemma iargs_later : forall fr cn args ps J gp, later_ J (snd (fst (OriginGhost.iargs fr cn args ps J gp))).
Proof. intros fr cn. induction args as [|a args IH]; intros ps J gp; [apply later_refl|]. destruct ps as [|q ps]; [apply later_refl|]. cbn [OriginGhost.iargs].
  destruct (rdt (OriginGhost.ie J) a (tkind (Some (snd q))) (OriginGhost.is_ J)) as [[xe|] s] eqn:Rd; pose proof (@OriginInvRun.nm_rdt _ _ _ _ _ _ Rd) as N.
  2:{ cbn [fst snd]. apply later_same; [exact N|reflexivity]. }
  destruct (OriginGhost.pass _ _ _ _ _ _) as [g9 t9] eqn:Ps.
  match goal with |- context [OriginGhost.iargs fr cn args ps ?J0 ?g0] => specialize (IH ps J0 g0); destruct (OriginGhost.iargs fr cn args ps J0 g0) as [[vs J'] gp'] end.
  cbn [fst snd] in IH |- *. eapply later_trans; [|exact IH]. apply later_mk; [exact N|]. exact (@OriginInvRun.pass_ext _ _ _ _ _ _ _ _ Ps). Qed.

Lemma irecv_later : forall fr gs xs vals i e s g o s' g', OriginGhost.irecv fr gs i xs vals e s g = ((o,s'),g') -> s' = s /\ OriginInvRun.gpast (nid s) g g'.
Proof. intros fr gs. induction xs as [|x r IH]; intros vals i e s g o s' g' H.
  - assert (Z : OriginGhost.irecv fr gs i [] vals e s g = ((Some e, s), g)) by (destruct vals; reflexivity). rewrite Z in H. injection H as _ <- <-. split; [reflexivity|apply OriginInvRun.gpast_refl].
  - destruct vals as [|y rr]; cbn [OriginGhost.irecv] in H; [injection H as _ <- <-; split; [reflexivity|apply OriginInvRun.gpast_refl]|].
    destruct (define e x y s) as [[e2|] s2] eqn:Df.
    + assert (E2 : s2 = s) by (unfold define in Df; destruct (in_force e x); [unfold mret in Df; injection Df as _ <-; reflexivity|discriminate Df]). subst s2.
      destruct (OriginGhost.pass g (nth i gs None) (vkind y) (vtk e x) (Rule.V (HVar fr x) 0) (clk s)) as [g3 t] eqn:Ps. destruct (IH _ _ _ _ _ _ _ _ H) as [-> P0]. split; [reflexivity|].
      apply (@OriginInvRun.gpast_trans (nid s) (nid s) g (OriginGhost.setv x t g3) g' (le_n _)); [|exact P0].
      apply OriginInvRun.gext_past. exact (OriginInv.gext_trans (@OriginInvRun.pass_ext _ _ _ _ _ _ _ _ Ps) (OriginInvRun.gsame_ext (OriginInvRun.gsame_setv _ _ _))).
    + injection H as _ <- <-. split; [|apply OriginInvRun.gpast_refl]. unfold define in Df. destruct (in_force e x); [discriminate Df|unfold mabort in Df; injection Df as <-; reflexivity].
Qed.

Lemma iexec_later : forall P chk fu fr base cn R dep x J, later_ J (OriginGhost.iexec P chk fu fr base cn R dep x J).
Proof.
  intros P chk. induction fu as [|f IH]; intros fr base cn R dep x J.
  { cbn [OriginGhost.iexec]. destruct (negb (OriginGhost.iok J)); [apply later_refl|]. apply later_same; [apply le_n|reflexivity]. }
  assert (Go : forall fr R dep l base cn J, later_ J (igo P chk f fr R dep tt l base cn J)).
  { intros fr0 R0 dep0. induction l as [|y l IHl]; intros base0 cn0 J0; cbn [igo]; [apply later_refl|].
    destruct (negb (OriginGhost.iok _)); [apply IH|]. destruct (retstop y _); [apply IH|]. eapply later_trans; [apply IH|apply IHl]. }
  destruct (OriginGhost.iok J) eqn:Ok. 2:{ cbn [OriginGhost.iexec]. rewrite Ok. apply later_refl. }
  assert (Stop : forall J', nid (OriginGhost.is_ J) <= nid (OriginGhost.is_ J') -> OriginGhost.ig J' = OriginGhost.ig J -> later_ J J') by (intros; apply later_same; assumption).
  destruct (leaf x) eqn:Lf.
  { assert (Q : OriginGhost.iexec P chk (S f) fr base cn R dep x J = OriginGhost.ileaf P chk fr R x J).
    { destruct x; try discriminate Lf; cbn [OriginGhost.iexec]; rewrite Ok; reflexivity. }
    rewrite Q. apply ileaf_later, Lf. }
  assert (Ch : forall n c J0, OriginGhost.ichoose J n = (c,J0) -> later_ J J0).
  { intros n c J0 H. unfold OriginGhost.ichoose in H. destruct (choose n (OriginGhost.is_ J)) as [[c0|] s] eqn:C; injection H as _ <-;
    apply Stop; try reflexivity; cbn [OriginGhost.iput OriginGhost.is_]; exact (@OriginInvRun.nm_choose _ _ _ _ C). }
  destruct x; try discriminate Lf; cbn [OriginGhost.iexec]; rewrite Ok; cbn [negb].
  - destruct (OriginGhost.ichoose J 2) as [c J0] eqn:C. eapply later_trans; [exact (Ch _ _ _ C)|]. eapply later_trans; [|apply ikill_later].
    destruct (Nat.eqb c 0); apply Go.
  - destruct (OriginGhost.ichoose J 2) as [c J0] eqn:C. eapply later_trans; [exact (Ch _ _ _ C)|]. destruct (Nat.eqb c 1); [|apply later_refl].
    destruct (negb (OriginGhost.iok _)); [apply IH|]. destruct (retstop _ _); [apply IH|]. eapply later_trans; [apply IH|apply IH].
  - eapply later_trans; [|apply ikill_later]. apply Go.
  - destruct (find_fn P f0) as [callee|]; [|apply Stop; [apply le_n|reflexivity]].
    destruct dep as [|d]; [apply Stop; [apply le_n|reflexivity]|].
    pose proof (iargs_later fr cn args (params callee) J []) as L1.
    destruct (OriginGhost.iargs fr cn args (params callee) J []) as [[vs J1] gp]. cbn [fst snd] in L1.
    destruct (negb (OriginGhost.iok J1)); [exact L1|]. cbv zeta.
    match goal with |- context [OriginGhost.imark chk (S base) ?R1 ?J0] => set (Jc := OriginGhost.imark chk (S base) R1 J0) end.
    match goal with |- context [if negb (OriginGhost.iok ?X) then _ else _] => set (J2 := X) end.
    assert (L2 : later_ Jc J2) by (exact (Go (S base) (Rule.V (HRes fr cn) 0) d (body callee) (S base) 1 Jc)).
    assert (L12 : later_ J1 J2).
    { destruct L2 as [N2 P2]. unfold Jc in N2, P2. cbn [OriginGhost.imark OriginGhost.is_ OriginGhost.ig] in N2, P2. split; [exact N2|].
      destruct P2 as (A & B & C). split; [exact A|]. split; [exact B|exact C]. }
    assert (L02 : later_ J J2) by (eapply later_trans; eassumption).
    destruct (negb (OriginGhost.iok J2)); [exact L02|].
    destruct (mfold _ (eo (OriginGhost.ie J2)) tt (OriginGhost.is_ J2)) as [[u|] s3] eqn:Kl; [|destruct L02 as [N P0]; split; [exact N|exact P0]].
    pose proof (@OriginInvRun.nm_kills _ _ _ _ _ Kl) as N3.
    assert (Lb : later_ J (OriginGhost.mkI (OriginGhost.ie J1) s3 (OriginGhost.gback (OriginGhost.ig J1) (OriginGhost.ig J2)) (OriginGhost.ibad J2) true (OriginGhost.isteps J2))).
    { destruct L02 as [N P0]. split; [cbn [OriginGhost.is_]; lia|]. destruct P0 as (A & B & C). split; [exact A|]. split; [exact B|exact C]. }
    assert (Fin : forall J', later_ (OriginGhost.mkI (OriginGhost.ie J1) s3 (OriginGhost.gback (OriginGhost.ig J1) (OriginGhost.ig J2)) (OriginGhost.ibad J2) true (OriginGhost.isteps J2)) J' -> later_ J J')
      by (intros J' H; exact (later_trans Lb H)).
    destruct dsts as [|vv vr]; [apply Fin, later_same; [apply le_n|reflexivity]|].
    destruct (eret (OriginGhost.ie J2)) as [rv|]; [|apply Fin, later_same; [apply le_n|reflexivity]].
    destruct (OriginGhost.irecv fr (OriginGhost.gr (OriginGhost.ig J2)) 0 (vv::vr) rv (OriginGhost.ie J1) s3 (OriginGhost.gback (OriginGhost.ig J1) (OriginGhost.ig J2))) as [[o9 s9] g9] eqn:Ir.
    destruct (irecv_later _ _ _ _ _ _ _ _ Ir) as [-> P9].
    destruct o9 as [e9|]; apply Fin; (split; [apply le_n|exact P9]).
  - cbv zeta. pose proof (IH fr base cn R dep (SBlk b) J) as L1. destruct (negb (OriginGhost.iok (OriginGhost.iexec P chk f fr base cn R dep (SBlk b) J))); [exact L1|].
    eapply later_trans; [exact L1|]. apply later_same; [apply le_n|reflexivity].
Qed.

(* ====================== the state between two statements ====================== *)
Definition chk0 : nat -> node -> env -> Sem.st -> OriginGhost.ghost -> nat := fun _ _ _ _ _ => 0.
Lemma passes0 : passes chk0. Proof. intros fr R e s gh _. reflexivity. Qed.

Section Log.
Variables (P:prog) (E:list edge).
Hypothesis (Po : prog_ok P) (Fx : facts P) (Na : names_ok P) (Ap : GhostErasure.arity_prog P).
Hypothesis (Nmx : forall f x Pm I rt e s e' s', body_ok P I rt x -> OriginInvRun.Sc Pm e -> OriginInvRun.ahead Pm e (Resolve.dnums x) -> NoDup (Resolve.dnums x) ->
  exec_s P f x e s = (Some e', s') -> NamedObjectsLive.NR s s' (NamedObjectsLive.ids e) (NamedObjectsLive.ids e')).

Record At (Pm:list nat) (fr:nat) (R:node) (I:tinfo) (rt:option ty) (e:env) (g:TraceSem.ghost) (sg:Sem.st) (gh:OriginGhost.ghost) (tr:trace)
          (Ot:oty) (O:list SimInv.holding) (Hh:list nat) (K:list (Trace.place * nat)) (Fs:list sframe) : Prop := {
  at_dj : disj I; at_dr : OriginInvEdges.depth_ok R;
  at_te : TyE Ot I rt e; at_th : TyH Ot sg;
  at_wr : Wr g tr e sg O; at_fr : Frc I e g; at_al : Alv tr sg e Hh; at_ty : TY g; at_bc : Bc g tr;
  at_sc : OriginInvRun.Sc Pm e;
  at_rl : grel tr g gh e sg; at_kp : Kept tr gh K; at_aw : Away g K;
  at_iv : OriginInv.Inv E fr R e sg gh;
  at_sg : Forall (sgood E gh K) Fs;
  at_vs : map (fun x => f_vm (snd x)) (stk (bks g)) = map svm Fs;
  at_rs : map (fun x => f_rslot (snd x)) (stk (bks g)) = map srs Fs;
  at_ho : Forall (fun F => (forall h, In h (SimInv.h_frame (sen F) (svm F)) -> In h O) /\ NoDup (map fst (svm F))) Fs;
  at_nm : NamedObjectsLive.Nm sg (NamedObjectsLive.ids e ++ Hh);
  at_hh : forall o, In o Hh -> exists F v, In F Fs /\ alook (eo (sen F)) v = Some o /\ alook (OriginGhost.ga gh) o = Some (Rule.V (HObj (sfr F) v) 0) }.

Record Stat (Pm:list nat) (dep fr base cn:nat) (R:node) (I:tinfo) (rt:option ty) (e:env) (x:stmt) : Prop := {
  sx_bo : body_ok P I rt x; sx_ah : OriginInvRun.ahead Pm e (Resolve.dnums x); sx_nd : NoDup (Resolve.dnums x);
  sx_ar : GhostErasure.arity P x; sx_ne : incl (RunEdges.needsT P dep fr R I rt base cn x) E }.

Definition ist0 (e:env) (sg:Sem.st) (gh:OriginGhost.ghost) (n:nat) : OriginGhost.ist := OriginGhost.mkI e sg gh None true n.

(** one statement that completes: the state after it, on both sides *)
Lemma step : forall f x Pm dep fr base cn R I rt e g sg gh tr Ot O Hh K Fs n e1 s1 g1,
  At Pm fr R I rt e g sg gh tr Ot O Hh K Fs -> Stat Pm dep fr base cn R I rt e x -> f <= dep ->
  texec P f x e g sg = ((Some e1,s1),g1) ->
  exists gh1 n1 tr1 Ot1,
    OriginGhost.iexec P chk0 f fr base cn R dep x (ist0 e sg gh n) = ist0 e1 s1 gh1 n1 /\
    At Pm fr R I rt e1 g1 s1 gh1 (tr ++ tr1) Ot1 O Hh K Fs /\ OriginInvRun.after Pm (Resolve.dnums x) e e1 /\ grow g g1.
Proof.
  intros f x Pm dep fr base cn R I rt e g sg gh tr Ot O Hh K Fs n e1 s1 g1 A S Fd T.
  destruct A as [Dj Dr Te Th Wr0 F Al Ty Cb Sc Rl Kp Aw Iv Sg Vs Rs Ho_ Anm Ahh], S as [Bo Ah Nd Ar Ne].
  pose proof (@lockstep _ P Po Fx Na f x Pm chk0 fr base cn R dep Ot I rt e g sg (Some e1) s1 g1 tr O Hh K gh None n Fd T Bo Te Th Dj Wr0 F Al Ty Cb Sc Ah Nd Rl Kp Aw passes0) as L.
  cbv zeta in L. destruct L as [(Ib & Is & Ie & Ok & Rl1 & Kp1 & Bc1 & Af) _]. fold (ist0 e sg gh n) in Ib, Is, Ie, Ok, Rl1, Kp1.
  set (J1 := OriginGhost.iexec P chk0 f fr base cn R dep x (ist0 e sg gh n)) in *.
  destruct (@walk2 _ P Po Fx f x Ot I rt e g sg _ _ _ tr O Hh T Bo Te Th Dj Wr0 F Al) as [[_ Ty1] [P1 Av1]].
  destruct (P1 e1 eq_refl) as (tr1 & a & oa & W1 & X1 & Gr1 & F1). cbn [DA] in Av1. rewrite (wr_trace _ _ _ _ _ W1) in Av1, Rl1, Kp1, Bc1.
  pose proof (texec_exec P f x e g sg) as Ex. rewrite T in Ex. cbn [fst] in Ex. symmetry in Ex.
  destruct (@kinds_exec _ P Po f x Ot I rt e sg e1 s1 Bo Te Th Ex) as (O1 & _ & Te1 & Th1).
  assert (Chk : forall fr0 R0 e0 s0 g0', OriginInv.Inv E fr0 R0 e0 s0 g0' -> chk0 fr0 R0 e0 s0 g0' = 0) by reflexivity.
  pose proof (@OriginInvRun.run_ok _ P E chk0 Chk Po Na Ap f x dep fr base cn R I rt Pm (ist0 e sg gh n) Dr Bo Ar Ne Nd
                ltac:(exists Ot; split; [exact Te|split; [exact Th|exact Iv]]) Sc Ah eq_refl eq_refl) as [_ Q].
  fold J1 in Q. destruct (Q Ok) as ((O2 & _ & _ & Iv1) & _ & _ & _). rewrite Ie, Is in Iv1.
  assert (Jq : J1 = ist0 e1 s1 (OriginGhost.ig J1) (OriginGhost.isteps J1)).
  { unfold ist0. destruct J1. cbn in Ib, Is, Ie, Ok. subst. reflexivity. }
  pose proof (iexec_later P chk0 f fr base cn R dep x (ist0 e sg gh n)) as [_ Pst]. fold J1 in Pst. cbn [ist0 OriginGhost.is_ OriginGhost.ig] in Pst.
  exists (OriginGhost.ig J1), (OriginGhost.isteps J1), tr1, O1. split; [exact Jq|]. split; [|split; [exact Af|exact Gr1]].
  pose proof (stk_texec _ _ _ _ _ _ T) as Sk.
  constructor; auto.
  - exact (proj1 Af).
  - exact (aside_grow Aw Gr1).
  - exact (@sgood_past E K Fs e sg gh _ (OriginInv.ifr Iv) (OriginInv.marked_old Iv) Pst Sg).
  - rewrite Sk. exact Vs.
  - rewrite Sk. exact Rs.
  - exact (@Nmx f x Pm I rt e sg e1 s1 Bo Sc Ah Nd Ex Hh Anm).
  - intros o Io. destruct (Ahh o Io) as (F9 & v & I9 & Q9 & G9). exists F9, v. split; [exact I9|]. split; [exact Q9|].
    destruct Pst as (_ & _ & Pa). rewrite (Pa o); [exact G9|]. exact (proj1 (proj2 (OriginInv.iga Iv _ G9))). Qed.

(** an entry made between two statements, seen from any later state *)
Lemma at_held : forall Pm fr R I rt e g sg gh tr Ot O Hh K Fs, At Pm fr R I rt e g sg gh tr Ot O Hh K Fs -> Held (rev (evs g)) e (vm g) sg Fs.
Proof.
  intros Pm fr R I rt e g sg gh tr Ot O Hh K Fs A. rewrite (wr_trace _ _ _ _ _ (at_wr A)).
  destruct (at_wr A) as [W _]. eexists. split; [exact (w_rep _ _ _ _ _ _ W)|]. split; [|split; [|split; [|split]]].
  - intros h J. apply in_or_app. left. exact J.
  - intros h J. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. exact J.
  - eapply Forall_impl; [|exact (at_ho A)]. intros F [H0 N]. split; [|exact N]. intros h J. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right.
    apply in_or_app. right. exact (H0 h J).
  - exact (w_vm _ _ _ _ _ _ W).
  - exact (w_heap _ _ _ _ _ _ W). Qed.
Lemma at_slots : forall Pm fr R I rt e g sg gh tr Ot O Hh K Fs, At Pm fr R I rt e g sg gh tr Ot O Hh K Fs -> Slots fr e sg gh Fs.
Proof.
  intros Pm fr R I rt e g sg gh tr Ot O Hh K Fs A o ob nd Ob Al_ Ga. destruct (OriginInv.iga (at_iv A) _ Ga) as (_ & _ & [Z|[(Lt & _ & Nm_)|(Kn & _)]]); [left; exact Z|right; right|right; left; split; [exact Kn|]].
  2: { intros q y Q. eapply (@OriginInv.plain_cell _ E fr R); [exact (at_iv A)|exact (at_th A)| |exact Ob|exact Q].
       cbn [OriginGhost.alpha_w]. rewrite Ga, Kn. reflexivity. }
  destruct (@at_nm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A o ob Ob Al_ (Nm_ _ Ob)) as [Y|Y]; [lia|]. apply in_app_or in Y as [Y|Y].
  - apply in_map_iff in Y as ([v o1] & Q & Y). cbn [snd] in Q. subst o1.
    pose proof (@NamedObjectsLive.alook_in _ _ _ (OriginInvRun.sc_eo (at_sc A)) Y) as Ev_. exists fr, e, v. split; [left; reflexivity|].
    pose proof (OriginInv.io (at_iv A) _ Ev_) as G. split; [congruence|]. congruence.
  - destruct (at_hh A _ Y) as (F & v & I9 & Q9 & G9). exists (sfr F), (sen F), v. split; [right; apply in_map_iff; exists F; auto|]. split; congruence. Qed.

Lemma at_entry : forall Pm fr R I rt e g sg gh tr Ot O Hh K Fs p lap more g2 s2 Kf,
  At Pm fr R I rt e g sg gh tr Ot O Hh K Fs -> Kf = map (fun F => (sfr F, sen F)) Fs ->
  OriginInvRun.gpast (nid sg) gh g2 -> nid sg <= nid s2 ->
  entries E (tr ++ more) g2 s2 Fs [mkE (length (evs g)) p lap ((fr,e) :: Kf) (vm g :: map (fun x => f_vm (snd x)) (stk (bks g)))
                                       (rslot g :: map (fun x => f_rslot (snd x)) (stk (bks g)))].
Proof. intros Pm fr R I rt e g sg gh tr Ot O Hh K Fs p lap more g2 s2 Kf A Q P1 N1.
  pose proof (wr_trace _ _ _ _ _ (at_wr A)) as Tr.
  refine (@entries_later E (tr) more gh sg g2 s2 Fs _ _ P1 N1). rewrite <- Tr. rewrite <- (app_nil_r (rev (evs g))).
  pose proof (at_held A) as Hh9. rewrite Tr in Hh9.
  eapply entry_now; rewrite ?Tr; eauto; first [exact Hh9|exact (at_rl A)|exact (at_iv A)|exact (w_full _ _ _ _ _ _ (proj1 (at_wr A)))|exact (at_kp A)|exact (at_sg A)|exact (at_slots A)|exact (at_vs A)|exact (at_rs A)]. Qed.

Arguments at_entry : clear implicits.

(** the loop over a list inside [uexec] *)
Definition ugo (f fr d:nat) (K:list (nat*env)) :=
  fix go (l:list stmt) (p base:nat) (e:env) (g:TraceSem.ghost) (sg:Sem.st) (L:ulog) {struct l} : res_ :=
    match l with
    | [] => ((Some e, sg), g, L)
    | s :: r => match uexec P f p fr base d K s e g sg L with
                | ((Some e1, sg1), g1, L1) => if retstop s e1 then ((Some e1, sg1), g1, L1)
                                              else go r (p + TokenGhost.npos P d s) (base + TokenGhost.nframes P d s) e1 g1 sg1 L1
                | bad => bad end
    end.
Lemma ugo_tgo : forall f fr d K l p base e g sg L, fst (ugo f fr d K l p base e g sg L) = tgo P f l e g sg.
Proof. intros f fr d K. induction l as [|x l IH]; intros p base e g sg L; [reflexivity|]. cbn [ugo tgo].
  rewrite <- (uexec_texec P f p fr base d K x e g sg L). destruct (uexec P f p fr base d K x e g sg L) as [[[[e1|] s1] g1] L1]; cbn [fst]; [|reflexivity].
  destruct (retstop x e1); [reflexivity|apply IH]. Qed.

Definition LG (f:nat) (x:stmt) : Prop :=
  forall Pm dep fr base cn R I rt e g sg gh tr Ot O Hh K Fs n p Kf r sg' g' L L',
    At Pm fr R I rt e g sg gh tr Ot O Hh K Fs -> Stat Pm dep fr base cn R I rt e x -> f <= dep ->
    Kf = map (fun F => (sfr F, sen F)) Fs ->
    uexec P f p fr base dep Kf x e g sg L = ((r,sg'),g',L') ->
    let J := OriginGhost.iexec P chk0 f fr base cn R dep x (ist0 e sg gh n) in
    exists news, L' = news ++ L /\ entries E (rev (evs g')) (OriginGhost.ig J) (OriginGhost.is_ J) Fs news.

Record StatL (Pm:list nat) (dep fr base cn:nat) (R:node) (I:tinfo) (rt:option ty) (e:env) (l:list stmt) : Prop := {
  sl_bo : Forall (body_ok P I rt) l; sl_ah : OriginInvRun.ahead Pm e (flat_map Resolve.dnums l); sl_nd : NoDup (flat_map Resolve.dnums l);
  sl_ar : forall y, In y l -> GhostErasure.arity P y; sl_ne : incl (RunEdges.needsL P dep fr R I rt l base cn) E }.

(** the head of a list, and its tail after it *)
Lemma statl_hd : forall Pm dep fr base cn R I rt e x l, StatL Pm dep fr base cn R I rt e (x::l) -> Stat Pm dep fr base cn R I rt e x.
Proof. intros Pm dep fr base cn R I rt e x l [Bo Ah Nd Ar Ne]. cbn [flat_map] in Ah, Nd. cbn [RunEdges.needsL] in Ne. apply OriginInvEdges.incl_app_inv2 in Ne as [Nx _].
  inversion Bo; subst. constructor; auto.
  - intros v I0. apply Ah, in_or_app. left. exact I0.
  - exact (NoDup_app_remove_r _ _ Nd).
  - apply Ar. left. reflexivity. Qed.
Lemma statl_tl : forall Pm dep fr base cn R I rt e e1 x l, StatL Pm dep fr base cn R I rt e (x::l) -> OriginInvRun.after Pm (Resolve.dnums x) e e1 ->
  StatL Pm dep fr (base + TokenGhost.nframes P dep x) (cn + TokenGhost.ncalls P x) R I rt e1 l.
Proof. intros Pm dep fr base cn R I rt e e1 x l [Bo Ah Nd Ar Ne] Af. cbn [flat_map] in Ah, Nd. cbn [RunEdges.needsL] in Ne. apply OriginInvEdges.incl_app_inv2 in Ne as [_ Nr].
  inversion Bo; subst. constructor; auto.
  - apply (@sc_ahead_step Pm (Resolve.dnums x) _ e e1 Af); [intros v I0; apply Ah, in_or_app; right; exact I0|].
    intros v I0 I1. exact (@nodup_disj _ _ v Nd I1 I0).
  - exact (NoDup_app_remove_l _ _ Nd).
  - intros y Iy. apply Ar. right. exact Iy. Qed.

Lemma ext_texec : forall f x e g sg r s1 g1 Pm fr R I rt gh tr Ot O Hh K Fs, At Pm fr R I rt e g sg gh tr Ot O Hh K Fs -> body_ok P I rt x ->
  texec P f x e g sg = ((r,s1),g1) -> exists more, rev (evs g1) = tr ++ more.
Proof. intros f x e g sg r s1 g1 Pm fr R I rt gh tr Ot O Hh K Fs A Bo T.
  destruct (@walk2 _ P Po Fx f x Ot I rt e g sg _ _ _ tr O Hh T Bo (at_te A) (at_th A) (at_dj A) (at_wr A) (at_fr A) (at_al A)) as [[(t & (B & _) & _) _] _].
  exists t. exact B. Qed.

Lemma igo_later : forall f fr R dep l base cn J, later_ J (igo P chk0 f fr R dep tt l base cn J).
Proof. intros f fr R dep. induction l as [|y r IHr]; intros b c J; cbn [igo]; [apply later_refl|].
  destruct (negb (OriginGhost.iok _)); [apply iexec_later|]. destruct (retstop y _); [apply iexec_later|]. eapply later_trans; [apply iexec_later|apply IHr]. Qed.
(** lists *)
Lemma lg_list : forall f, (forall x, LG f x) -> forall l Pm dep fr base cn R I rt e g sg gh tr Ot O Hh K Fs n p Kf r sg' g' L L',
  At Pm fr R I rt e g sg gh tr Ot O Hh K Fs -> StatL Pm dep fr base cn R I rt e l -> f <= dep ->
  Kf = map (fun F => (sfr F, sen F)) Fs ->
  ugo f fr dep Kf l p base e g sg L = ((r,sg'),g',L') ->
  let J := igo P chk0 f fr R dep tt l base cn (ist0 e sg gh n) in
  exists news, L' = news ++ L /\ entries E (rev (evs g')) (OriginGhost.ig J) (OriginGhost.is_ J) Fs news.
Proof.
  intros f IH. induction l as [|x l IHl]; intros Pm dep fr base cn R I rt e g sg gh tr Ot O Hh K Fs n p Kf r sg' g' L L' A S Fd Qk U J.
  - cbn [ugo] in U. injection U as _ _ _ <-. exists []. split; [reflexivity|constructor].
  - cbn [ugo] in U. pose proof (statl_hd S) as Sx.
    destruct (uexec P f p fr base dep Kf x e g sg L) as [[[r1 s1] g1] L1] eqn:U1.
    pose proof (uexec_texec P f p fr base dep Kf x e g sg L) as Tx. rewrite U1 in Tx. cbn [fst] in Tx. symmetry in Tx.
    destruct (IH x Pm dep fr base cn R I rt e g sg gh tr Ot O Hh K Fs n p Kf r1 s1 g1 L L1 A Sx Fd Qk U1) as (n1 & Q1 & En1).
    cbv zeta in En1. unfold J. cbn [igo]. set (J1 := OriginGhost.iexec P chk0 f fr base cn R dep x (ist0 e sg gh n)) in *.
    destruct r1 as [e1|].
    2:{ injection U as _ _ <- <-. exists n1. split; [exact Q1|].
        assert (Ok : OriginGhost.iok J1 = false).
        { pose proof (@lockstep _ P Po Fx Na f x Pm chk0 fr base cn R dep Ot I rt e g sg None s1 g1 tr O Hh K gh None n Fd Tx (sx_bo Sx) (at_te A) (at_th A) (at_dj A)
              (at_wr A) (at_fr A) (at_al A) (at_ty A) (at_bc A) (at_sc A) (sx_ah Sx) (sx_nd Sx) (at_rl A) (at_kp A) (at_aw A) passes0) as Ls.
          cbv zeta in Ls. exact (proj2 (proj1 Ls)). }
        rewrite Ok. cbn [negb]. exact En1. }
    destruct (step n A Sx Fd Tx) as (gh1 & m1 & tr1 & Ot1 & Jq & A1 & Af & Gr). fold J1 in Jq.
    assert (Ok : OriginGhost.iok J1 = true) by (rewrite Jq; reflexivity). rewrite Ok. cbn [negb].
    assert (Ie : OriginGhost.ie J1 = e1) by (rewrite Jq; reflexivity). rewrite Ie.
    destruct (retstop x e1).
    { injection U as _ _ <- <-. exists n1. split; [exact Q1|exact En1]. }
    destruct (IHl Pm dep fr (base + TokenGhost.nframes P dep x) (cn + TokenGhost.ncalls P x) R I rt e1 g1 s1 gh1 (tr ++ tr1) Ot1 O Hh K Fs m1
                (p + TokenGhost.npos P dep x) Kf r sg' g' L1 L' A1 (statl_tl S Af) Fd Qk U) as (n2 & Q2 & En2).
    cbv zeta in En2. rewrite Jq. exists (n2 ++ n1). split; [rewrite Q2, Q1, app_assoc; reflexivity|].
    apply Forall_app. split; [exact En2|].
    (* the entries of the head, seen from the end of the list *)
    pose proof (ugo_tgo f fr dep Kf l (p + TokenGhost.npos P dep x) (base + TokenGhost.nframes P dep x) e1 g1 s1 L1) as Tg. rewrite U in Tg. cbn [fst] in Tg. symmetry in Tg.
    destruct (@walk_list _ P Po f (@walk2 _ P Po Fx f) l Ot1 I rt e1 g1 s1 _ _ _ (tr ++ tr1) O Hh Tg (sl_bo (statl_tl S Af)) (at_te A1) (at_th A1) (at_dj A1)
                (at_wr A1) (at_fr A1) (at_al A1)) as [[(t & (B & _) & _) _] _].
    assert (Lt : later_ J1 (igo P chk0 f fr R dep tt l (base + TokenGhost.nframes P dep x) (cn + TokenGhost.ncalls P x) J1)).
    { apply igo_later. }
    rewrite Jq in Lt. destruct Lt as [N Pst]. cbn [ist0 OriginGhost.is_ OriginGhost.ig] in N, Pst.
    rewrite (wr_trace _ _ _ _ _ (at_wr A1)) in En1. rewrite B.
    rewrite Jq in En1. cbn [ist0 OriginGhost.is_ OriginGhost.ig] in En1. eapply entries_later; [exact En1|exact Pst|exact N]. Qed.

(** a statement that is not compound and no call: an entry before it, and one after it where it completes; [SDecl] makes none *)
Lemma lg_leaf : forall f x, leaf x = true -> LG (Datatypes.S f) x.
Proof.
  intros f x Lf Pm dep fr base cn R I rt e g sg gh tr Ot O Hh K Fs n p Kf r sg' g' L L' A S Fd Qk U J.
  pose proof (uexec_texec P (Datatypes.S f) p fr base dep Kf x e g sg L) as Tx. rewrite U in Tx. cbn [fst] in Tx. symmetry in Tx.
  assert (D : (exists v t, x = SDecl v t) \/
     uexec P (Datatypes.S f) p fr base dep Kf x e g sg L =
       (let q := Datatypes.S p in let L0 := note g q None ((fr,e)::Kf) L in
        match exec_s P (Datatypes.S f) x e sg with
        | (Some e1, sg1) => let g1 := snapshot e1 sg1 (gtemps (nv g) (atom x e g sg e1 sg1)) in ((Some e1, sg1), g1, note g1 q None ((fr,e1)::Kf) L0)
        | (None, sg1) => ((None, sg1), tstuck x e g sg, L0) end)).
  { destruct x; try discriminate Lf; try (right; reflexivity). left. eauto. }
  destruct D as [(v & t & ->)|D].
  { cbn [uexec] in U. destruct (exec_s P (Datatypes.S f) (SDecl v t) e sg) as [[e1|] s1]; injection U as _ _ _ <-; exists []; (split; [reflexivity|constructor]). }
  rewrite U in D. cbv zeta in D.
  assert (Ex : exists more, rev (evs g') = tr ++ more) by (eapply ext_texec; [exact A|exact (sx_bo S)|exact Tx]). destruct Ex as (more & Ex).
  pose proof (iexec_later P chk0 (Datatypes.S f) fr base cn R dep x (ist0 e sg gh n)) as Lt. fold J in Lt. destruct Lt as [N0 P0]. cbn [ist0 OriginGhost.is_ OriginGhost.ig] in N0, P0.
  pose proof (at_entry Pm fr R I rt e g sg gh tr Ot O Hh K Fs (Datatypes.S p) None more _ _ Kf A Qk P0 N0) as En0. rewrite <- Ex in En0.
  destruct (exec_s P (Datatypes.S f) x e sg) as [[e1|] s1].
  2:{ injection D as _ _ _ ->. unfold note. match goal with |- exists news, ?x0 :: L = news ++ L /\ _ => exists [x0] end. split; [reflexivity|]. exact En0. }
  injection D as -> -> Gq ->.
  destruct (step n A S Fd Tx) as (gh1 & m1 & tr1 & Ot1 & Jq & A1 & _ & _). fold J in Jq.
  rewrite <- Gq. rewrite Jq. cbn [ist0 OriginGhost.is_ OriginGhost.ig].
  pose proof (at_entry Pm fr R I rt e1 g' s1 gh1 (tr ++ tr1) Ot1 O Hh K Fs (Datatypes.S p) None [] gh1 s1 Kf A1 Qk (OriginInvRun.gpast_refl _ _) (le_n _)) as En1. rewrite app_nil_r in En1.
  rewrite Jq in En0. cbn [ist0 OriginGhost.is_ OriginGhost.ig] in En0.
  rewrite (wr_trace _ _ _ _ _ (at_wr A1)). rewrite (wr_trace _ _ _ _ _ (at_wr A1)) in En0.
  unfold note at 1 2.
  match goal with |- exists news, ?x1 :: ?x0 :: L = news ++ L /\ _ => exists [x1; x0] end. split; [reflexivity|].
  constructor; [exact (Forall_inv En1)|]. constructor; [|constructor]. exact (Forall_inv En0). Qed.

Lemma at_choose : forall Pm fr R I rt e g sg gh tr Ot O Hh K Fs c s0, At Pm fr R I rt e g sg gh tr Ot O Hh K Fs -> choose 2 sg = (Some c, s0) ->
  At Pm fr R I rt e g s0 gh tr Ot O Hh K Fs.
Proof. intros Pm fr R I rt e g sg gh tr Ot O Hh K Fs c s0 A Ch. destruct (choose_two _ Ch) as (c0 & _ & M0 & Ml & Mn & K0 & Rc).
  destruct A. constructor; auto.
  - exact (TyH_hsame K0 at_th0).
  - exact (wr_heap _ _ _ _ _ _ M0 at_wr0).
  - destruct at_al0 as [A N]. pose proof (al_Rl _ [] _ _ _ A Rc) as A0. rewrite app_nil_r in A0. split; [exact A0|exact N].
  - exact (@rel_state tr (vm g) (rslot g) gh e sg s0 M0 Ml Mn at_rl0).
  - assert (Sm : OriginInv.same sg s0). { unfold choose in Ch. destruct (Sem.ch sg); injection Ch as _ <-; repeat split. }
    exact (@OriginInv.inv_same _ E fr R e sg s0 gh Sm at_iv0).
  - exact (@NamedObjectsLive.NR_Rn sg s0 _ _ (NamedObjectsLive.pres_choose 2 sg Ch) (@incl_refl _ (NamedObjectsLive.ids e)) Hh at_nm0). Qed.

(** the end of a scope: the entries of the body, seen from after it *)
Lemma lg_scope : forall f, (forall x, LG f x) -> forall l Pm dep fr base cn R I rt e g sg gh tr Ot O Hh K Fs n p Kf r1 s1 g1 L L1 g2 gend send,
  At Pm fr R I rt e g sg gh tr Ot O Hh K Fs -> StatL Pm dep fr base cn R I rt e l -> f <= dep ->
  Kf = map (fun F => (sfr F, sen F)) Fs ->
  ugo f fr dep Kf l p base e g sg L = ((r1,s1),g1,L1) ->
  (forall more1, rev (evs g1) = tr ++ more1 -> Good (tr ++ more1) -> books g1 (tr ++ more1) -> exists more, rev (evs g2) = rev (evs g1) ++ more) ->
  later_ (igo P chk0 f fr R dep tt l base cn (ist0 e sg gh n)) (OriginGhost.mkI e send gend None true 0) ->
  exists news, L1 = news ++ L /\ entries E (rev (evs g2)) gend send Fs news.
Proof. intros f IH l Pm dep fr base cn R I rt e g sg gh tr Ot O Hh K Fs n p Kf r1 s1 g1 L L1 g2 gend send A S Fd Qk U Ex [N Pst].
  destruct (@lg_list f IH l Pm dep fr base cn R I rt e g sg gh tr Ot O Hh K Fs n p Kf r1 s1 g1 L L1 A S Fd Qk U) as (news & Q & En). cbv zeta in En. exists news. split; [exact Q|].
  pose proof (ugo_tgo f fr dep Kf l p base e g sg L) as Tg. rewrite U in Tg. cbn [fst] in Tg. symmetry in Tg.
  destruct (@walk_list _ P Po f (@walk2 _ P Po Fx f) l Ot I rt e g sg _ _ _ tr O Hh Tg (sl_bo S) (at_te A) (at_th A) (at_dj A)
              (at_wr A) (at_fr A) (at_al A)) as [[(t & B & Gd) _] _].
  destruct (Ex t (proj1 B) Gd B) as (more & Em). rewrite Em.
  cbn [OriginGhost.is_ OriginGhost.ig] in N, Pst. eapply entries_later; [exact En|exact Pst|exact N]. Qed.

(** what a scope exit appends *)
Lemma kill_ext : forall e1 n0 (r0:option env * Sem.st) g1 tr1, books g1 tr1 -> Good tr1 ->
  let g2 := match r0 with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 n0 g1) | _ => gkill e1 n0 g1 end in
  exists more, rev (evs g2) = tr1 ++ more.
Proof. intros e1 n0 [[e2|] s2] g1 tr1 B G g2; destruct (good_gkill e1 n0 g1 tr1 B G) as (t & (Ev & _) & _); exists t; exact Ev. Qed.

Lemma stat_blk : forall Pm dep fr base cn R I rt e b, Stat Pm dep fr base cn R I rt e (SBlk b) ->
  StatL Pm dep fr base cn R I rt e b.
Proof. intros Pm dep fr base cn R I rt e b [Bo Ah Nd Ar Ne]. cbn [Resolve.dnums] in Ah, Nd. rewrite !RunKinds.dnums_go in Ah, Nd.
  rewrite RunEdges.needsT_blk in Ne. constructor; auto.
  - exact (body_ok_blk Bo).
  - intros y Iy. eapply GhostErasure.arity_sub; [exact Ar|]. intros z Iz. rewrite st_all_blk. right. apply in_flat_map. eauto. Qed.

(** [if] and blocks: the body, its scope end, and the entry after it *)
Lemma lg_close : forall f x, (forall y, LG f y) -> forall l Pm dep fr cn baseS cnS R I rt e g sg gh sg0 tr Ot O Hh K Fs n p base_ Kf q r sg' g' L L',
  At Pm fr R I rt e g sg gh tr Ot O Hh K Fs -> Stat Pm dep fr baseS cnS R I rt e x -> Datatypes.S f <= dep ->
  At Pm fr R I rt e g sg0 gh tr Ot O Hh K Fs -> StatL Pm dep fr base_ cn R I rt e l ->
  Kf = map (fun F => (sfr F, sen F)) Fs ->
  texec P (Datatypes.S f) x e g sg = ((r,sg'),g') ->
  (match ugo f fr dep Kf l p base_ e g sg0 L with
   | ((Some e1, sg1), g1, L1) => let r0 := kill_decl e1 (length (decl e)) sg1 in
       let g2 := match r0 with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 (length (decl e)) g1) | _ => gkill e1 (length (decl e)) g1 end in
       (r0, g2, match r0 with (Some e2, _) => note g2 q None ((fr,e2)::Kf) L1 | _ => L1 end)
   | bad => bad end) = ((r,sg'),g',L') ->
  let J := OriginGhost.iexec P chk0 (Datatypes.S f) fr baseS cnS R dep x (ist0 e sg gh n) in
  J = OriginGhost.ikill (igo P chk0 f fr R dep tt l base_ cn (ist0 e sg0 gh n)) (length (decl e)) ->
  exists news, L' = news ++ L /\ entries E (rev (evs g')) (OriginGhost.ig J) (OriginGhost.is_ J) Fs news.
Proof.
  intros f x IH l Pm dep fr cn baseS cnS R I rt e g sg gh sg0 tr Ot O Hh K Fs n p base_ Kf q r sg' g' L L' A S Fd A0 Sl Qk Tx U J Jq.
  assert (Fd0 : f <= dep) by lia.
  destruct (ugo f fr dep Kf l p base_ e g sg0 L) as [[[r1 s1] g1] L1] eqn:U1.
  assert (Lt : forall e9, later_ (igo P chk0 f fr R dep tt l base_ cn (ist0 e sg0 gh n)) (OriginGhost.mkI e9 (OriginGhost.is_ J) (OriginGhost.ig J) None true 0)).
  { intro e9. rewrite Jq. exact (ikill_later _ _). }
  destruct r1 as [e1|].
  2:{ injection U as <- <- <- <-.
      exact (@lg_scope f IH l Pm dep fr base_ cn R I rt e g sg0 gh tr Ot O Hh K Fs n p Kf None s1 g1 L L1 g1 (OriginGhost.ig J) (OriginGhost.is_ J) A0 Sl Fd0 Qk U1
               (fun more1 _ _ _ => ex_intro _ [] (eq_sym (app_nil_r _))) (Lt e)). }
  cbv zeta in U. injection U as U2 U3 U4.
  destruct (@lg_scope f IH l Pm dep fr base_ cn R I rt e g sg0 gh tr Ot O Hh K Fs n p Kf (Some e1) s1 g1 L L1 g' (OriginGhost.ig J) (OriginGhost.is_ J) A0 Sl Fd0 Qk U1)
    as (news & Q & En).
  { intros more1 Ev Gd Bk. rewrite <- U3, Ev. exact (@kill_ext e1 (length (decl e)) (kill_decl e1 (length (decl e)) s1) g1 _ Bk Gd). }
  { apply Lt. }
  destruct (kill_decl e1 (length (decl e)) s1) as [[e2|] s2] eqn:Kl.
  2:{ subst L'. exists news. split; [exact Q|exact En]. }
  injection U2 as <- <-. rewrite U3 in U4. subst L'.
  destruct (step n A S Fd Tx) as (gh1 & m1 & tr1 & Ot1 & Jq1 & A1 & _ & _).
  fold J in Jq1.
  pose proof (at_entry Pm fr R I rt e2 g' s2 gh1 (tr ++ tr1) Ot1 O Hh K Fs q None [] gh1 s2 Kf A1 Qk (OriginInvRun.gpast_refl _ _) (le_n _)) as En1.
  rewrite app_nil_r, <- (wr_trace _ _ _ _ _ (at_wr A1)) in En1.
  unfold note. match goal with |- exists news0, ?x1 :: L1 = news0 ++ L /\ _ => exists (x1 :: news) end.
  split; [rewrite Q; reflexivity|]. constructor; [|exact En].
  rewrite Jq1. exact (Forall_inv En1). Qed.

Lemma lg_blk : forall f, (forall x, LG f x) -> forall b, LG (Datatypes.S f) (SBlk b).
Proof.
  intros f IH b Pm dep fr base cn R I rt e g sg gh tr Ot O Hh K Fs n p Kf r sg' g' L L' A S Fd Qk U J.
  pose proof (uexec_texec P (Datatypes.S f) p fr base dep Kf (SBlk b) e g sg L) as Tx. rewrite U in Tx. cbn [fst] in Tx. symmetry in Tx.
  eapply (@lg_close f (SBlk b) IH b Pm dep fr cn base cn R I rt e g sg gh sg tr Ot O Hh K Fs n p base Kf (p + pl_ P dep b + 1) r sg' g' L L' A S Fd A
            (stat_blk S) Qk Tx).
  - exact U.
  - reflexivity. Qed.

Lemma lg_if : forall f, (forall x, LG f x) -> forall a b, LG (Datatypes.S f) (SIf a b).
Proof.
  intros f IH a b Pm dep fr base cn R I rt e g sg gh tr Ot O Hh K Fs n p Kf r sg' g' L L' A S Fd Qk U J.
  pose proof (uexec_texec P (Datatypes.S f) p fr base dep Kf (SIf a b) e g sg L) as Tx. rewrite U in Tx. cbn [fst] in Tx. symmetry in Tx.
  destruct (choose 2 sg) as [o sg0] eqn:Ch. destruct (choose_two _ Ch) as (c & -> & _).
  pose proof (at_choose A Ch) as A0.
  set (tf := fix tf (l:list stmt) : nat := match l with [] => 0 | y::r0 => TokenGhost.nframes P dep y + tf r0 end).
  set (tc := fix tc (l:list stmt) : nat := match l with [] => 0 | y::r0 => TokenGhost.ncalls P y + tc r0 end).
  assert (Jq : J = OriginGhost.ikill (if Nat.eqb c 0 then igo P chk0 f fr R dep tt a base cn (ist0 e sg0 gh n)
                                else igo P chk0 f fr R dep tt b (base + tf a) (cn + tc a) (ist0 e sg0 gh n)) (length (decl e))).
  { unfold J.
    change (OriginGhost.iexec P chk0 (Datatypes.S f) fr base cn R dep (SIf a b) (ist0 e sg gh n)) with
      (let '(c0, J0) := OriginGhost.ichoose (ist0 e sg gh n) 2 in
       OriginGhost.ikill (if Nat.eqb c0 0 then igo P chk0 f fr R dep tt a base cn J0 else igo P chk0 f fr R dep tt b (base + tf a) (cn + tc a) J0) (length (decl e))).
    unfold OriginGhost.ichoose, ist0, OriginGhost.iput. cbn [OriginGhost.is_ OriginGhost.ie OriginGhost.ig OriginGhost.ibad OriginGhost.iok OriginGhost.isteps]. rewrite Ch. reflexivity. }
  destruct S as [Bo Ah Nd Ar Ne]. destruct (body_ok_if Bo) as (Fa & Fb). pose proof (@Build_Stat Pm dep fr base cn R I rt e (SIf a b) Bo Ah Nd Ar Ne) as S.
  cbn [Resolve.dnums] in Ah, Nd. rewrite !RunKinds.dnums_go in Ah, Nd. rewrite RunEdges.needsT_if in Ne. apply OriginInvEdges.incl_app_inv2 in Ne as [Na_ Nb].
  cbn [uexec] in U. rewrite Ch in U.
  destruct (Nat.eqb c 0).
  - assert (Sa : StatL Pm dep fr base cn R I rt e a).
    { constructor; auto.
      - intros v Iv. apply Ah, in_or_app. left. exact Iv.
      - exact (NoDup_app_remove_r _ _ Nd).
      - intros y Iy. eapply GhostErasure.arity_sub; [exact Ar|]. intros z Iz. rewrite st_all_if. right. apply in_or_app. left. apply in_flat_map. eauto. }
    exact (@lg_close f (SIf a b) IH a Pm dep fr cn base cn R I rt e g sg gh sg0 tr Ot O Hh K Fs n p base Kf _ r sg' g' L L' A S Fd A0 Sa Qk Tx U Jq).
  - assert (Sb : StatL Pm dep fr (base + tf a) (cn + tc a) R I rt e b).
    { constructor; auto.
      - intros v Iv. apply Ah, in_or_app. right. exact Iv.
      - exact (NoDup_app_remove_l _ _ Nd).
      - intros y Iy. eapply GhostErasure.arity_sub; [exact Ar|]. intros z Iz. rewrite st_all_if. right. apply in_or_app. right. apply in_flat_map. eauto. }
    exact (@lg_close f (SIf a b) IH b Pm dep fr (cn + tc a) base cn R I rt e g sg gh sg0 tr Ot O Hh K Fs n (p + pl_ P dep a + 1) (base + tf a) Kf _ r sg' g' L L'
             A S Fd A0 Sb Qk Tx U Jq). Qed.

Lemma lg_lab : forall f, (forall x, LG f x) -> forall l b, LG (Datatypes.S f) (SLab l b).
Proof.
  intros f IH l b Pm dep fr base cn R I rt e g sg gh tr Ot O Hh K Fs n p Kf r sg' g' L L' A S Fd Qk U J.
  destruct S as [Bo Ah Nd Ar Ne].
  assert (Sb : Stat Pm dep fr base cn R I rt e (SBlk b)).
  { constructor; [exact (body_ok_lab Bo)|exact Ah|exact Nd| |rewrite RunEdges.needsT_lab in Ne; exact Ne].
    intros v g0_ args h Iz Fg. apply (Ar v g0_ args h); [|exact Fg]. destruct Iz as [Iz|Iz]; [discriminate Iz|right; exact Iz]. }
  cbn [uexec] in U. destruct (uexec P f p fr base dep Kf (SBlk b) e g sg L) as [[[r1 s1] g1] L1] eqn:U1.
  destruct (IH (SBlk b) Pm dep fr base cn R I rt e g sg gh tr Ot O Hh K Fs n p Kf r1 s1 g1 L L1 A Sb ltac:(lia) Qk U1) as (n1 & Q1 & En1).
  cbv zeta in En1. set (J1 := OriginGhost.iexec P chk0 f fr base cn R dep (SBlk b) (ist0 e sg gh n)) in *.
  assert (Jq : OriginGhost.ig J = OriginGhost.ig J1 /\ OriginGhost.is_ J = OriginGhost.is_ J1).
  { change J with (if negb (OriginGhost.iok J1) then J1 else OriginGhost.iput J1 (at_label l (OriginGhost.ie J1)) (OriginGhost.is_ J1)).
    destruct (OriginGhost.iok J1); split; reflexivity. }
  destruct Jq as [-> ->]. exists n1. destruct r1 as [e1|]; injection U as _ _ <- <-; (split; [exact Q1|exact En1]). Qed.
Lemma lg_loop : forall f, (forall x, LG f x) -> forall b, LG (Datatypes.S f) (SLoop b).
Proof.
  intros f IH b Pm dep fr base cn R I rt e g sg gh tr Ot O Hh K Fs n p Kf r sg' g' L L' A S Fd Qk U J.
  assert (Fd0 : f <= dep) by lia.
  cbn [uexec] in U. destruct (choose 2 sg) as [o sg0] eqn:Ch. destruct (choose_two _ Ch) as (c & -> & _).
  pose proof (at_choose A Ch) as A0.
  assert (Jq : J = if Nat.eqb c 1 then let J1 := OriginGhost.iexec P chk0 f fr base cn R dep (SBlk b) (ist0 e sg0 gh n) in
                     if negb (OriginGhost.iok J1) then J1 else if retstop (SBlk b) (OriginGhost.ie J1) then J1 else OriginGhost.iexec P chk0 f fr base cn R dep (SLoop b) J1
                   else ist0 e sg0 gh n).
  { unfold J.
    change (OriginGhost.iexec P chk0 (Datatypes.S f) fr base cn R dep (SLoop b) (ist0 e sg gh n)) with
      (let '(c0, J0) := OriginGhost.ichoose (ist0 e sg gh n) 2 in
       if Nat.eqb c0 1 then let J1 := OriginGhost.iexec P chk0 f fr base cn R dep (SBlk b) J0 in
         if negb (OriginGhost.iok J1) then J1 else if retstop (SBlk b) (OriginGhost.ie J1) then J1 else OriginGhost.iexec P chk0 f fr base cn R dep (SLoop b) J1
       else J0).
    unfold OriginGhost.ichoose, ist0, OriginGhost.iput. cbn [OriginGhost.is_ OriginGhost.ie OriginGhost.ig OriginGhost.ibad OriginGhost.iok OriginGhost.isteps]. rewrite Ch. reflexivity. }
  destruct (Nat.eqb c 1). 2:{ injection U as _ _ _ <-. exists []. split; [reflexivity|constructor]. }
  destruct S as [Bo Ah Nd Ar Ne]. destruct (body_ok_loop Bo) as (_ & Bb). pose proof (@Build_Stat Pm dep fr base cn R I rt e (SLoop b) Bo Ah Nd Ar Ne) as S.
  assert (Sb : Stat Pm dep fr base cn R I rt e (SBlk b)).
  { constructor; auto.
    - intros v g0_ args h Iz Fg. apply (Ar v g0_ args h); [|exact Fg]. rewrite st_all_blk in Iz. rewrite st_all_loop.
      destruct Iz as [Iz|Iz]; [discriminate Iz|right; exact Iz].
    - rewrite RunEdges.needsT_blk. rewrite RunEdges.needsT_loop in Ne. exact Ne. }
  destruct (uexec P f p fr base dep Kf (SBlk b) e g sg0 L) as [[[r1 s1] g1] L1] eqn:U1.
  pose proof (uexec_texec P f p fr base dep Kf (SBlk b) e g sg0 L) as Tx1. rewrite U1 in Tx1. cbn [fst] in Tx1. symmetry in Tx1.
  destruct (IH (SBlk b) Pm dep fr base cn R I rt e g sg0 gh tr Ot O Hh K Fs n p Kf r1 s1 g1 L L1 A0 Sb Fd0 Qk U1) as (n1 & Q1 & En1).
  cbv zeta in En1. set (J1 := OriginGhost.iexec P chk0 f fr base cn R dep (SBlk b) (ist0 e sg0 gh n)) in *. cbv zeta in Jq.
  destruct r1 as [e1|].
  2:{ injection U as _ _ <- <-.
      assert (Ok : OriginGhost.iok J1 = false).
      { pose proof (@lockstep _ P Po Fx Na f (SBlk b) Pm chk0 fr base cn R dep Ot I rt e g sg0 None s1 g1 tr O Hh K gh None n Fd0 Tx1 Bb (at_te A0) (at_th A0) (at_dj A0)
            (at_wr A0) (at_fr A0) (at_al A0) (at_ty A0) (at_bc A0) (at_sc A0) (sx_ah Sb) (sx_nd Sb) (at_rl A0) (at_kp A0) (at_aw A0) passes0) as Ls.
        cbv zeta in Ls. exact (proj2 (proj1 Ls)). }
      rewrite Ok in Jq. cbn [negb] in Jq. rewrite Jq. exists n1. split; [exact Q1|exact En1]. }
  destruct (step n A0 Sb Fd0 Tx1) as (gh1 & m1 & tr1 & Ot1 & Jq1 & A1 & _ & _).
  fold J1 in Jq1.
  assert (Ok : OriginGhost.iok J1 = true) by (rewrite Jq1; reflexivity). rewrite Ok in Jq. cbn [negb] in Jq.
  assert (Ie : OriginGhost.ie J1 = e1) by (rewrite Jq1; reflexivity). rewrite Ie in Jq.
  destruct (retstop (SBlk b) e1).
  { injection U as _ _ <- <-. rewrite Jq. exists n1. split; [exact Q1|exact En1]. }
  set (L2 := note g1 (Datatypes.S p) (Some (Datatypes.S p, p + pl_ P dep b)) ((fr,e1)::Kf) L1) in *.
  assert (Dq : decl e1 = decl e) by exact (@blk_decl _ P Po Fx f b Ot I rt e g sg0 e1 s1 g1 tr O Hh Tx1 Bb (at_te A0) (at_th A0) (at_dj A0)
                                             (at_wr A0) (at_fr A0) (at_al A0)).
  assert (S1 : Stat Pm dep fr base cn R I rt e1 (SLoop b)).
  { constructor; auto. intros v Iv. unfold OriginInvRun.dns. rewrite Dq. exact (Ah v Iv). }
  destruct (IH (SLoop b) Pm dep fr base cn R I rt e1 g1 s1 gh1 (tr ++ tr1) Ot1 O Hh K Fs m1 p Kf r sg' g' L2 L' A1 S1 Fd0 Qk U) as (n2 & Q2 & En2).
  cbv zeta in En2.
  assert (Jq2 : J = OriginGhost.iexec P chk0 f fr base cn R dep (SLoop b) (ist0 e1 s1 gh1 m1)) by (rewrite Jq, Jq1; reflexivity).
  rewrite <- Jq2 in En2.
  pose proof (uexec_texec P f p fr base dep Kf (SLoop b) e1 g1 s1 L2) as Tx2. rewrite U in Tx2. cbn [fst] in Tx2. symmetry in Tx2.
  assert (Ex : exists more, rev (evs g') = (tr ++ tr1) ++ more) by (eapply ext_texec; [exact A1|exact Bo|exact Tx2]). destruct Ex as (more & Ex).
  pose proof (iexec_later P chk0 f fr base cn R dep (SLoop b) (ist0 e1 s1 gh1 m1)) as [N P0]. rewrite <- Jq2 in N, P0. cbn [ist0 OriginGhost.is_ OriginGhost.ig] in N, P0.
  pose proof (at_entry Pm fr R I rt e1 g1 s1 gh1 (tr ++ tr1) Ot1 O Hh K Fs (Datatypes.S p) (Some (Datatypes.S p, p + pl_ P dep b)) more (OriginGhost.ig J) (OriginGhost.is_ J) Kf A1 Qk P0 N) as En0.
  exists (n2 ++ match L2 with x0 :: _ => [x0] | [] => [] end ++ n1). split.
  { rewrite Q2. unfold L2, note. cbn [app]. rewrite Q1, <- app_assoc. reflexivity. }
  apply Forall_app. split; [exact En2|]. unfold L2, note. cbn [app]. constructor.
  - rewrite Ex. exact (Forall_inv En0).
  - rewrite Ex. rewrite (wr_trace _ _ _ _ _ (at_wr A1)) in En1. rewrite Jq1 in En1. cbn [ist0 OriginGhost.is_ OriginGhost.ig] in En1.
    eapply entries_later; [exact En1|exact P0|exact N]. Qed.

Definition grew (a b:TraceSem.ghost) : Prop := exists more, rev (evs b) = rev (evs a) ++ more.
Lemma grew_refl : forall a, grew a a. Proof. intro a. exists []. rewrite app_nil_r. reflexivity. Qed.
Lemma grew_evs : forall a b c, grew a b -> evs c = evs b -> grew a c.
Proof. intros a b c (m & E0) Q. exists m. rewrite Q. exact E0. Qed.

Lemma lg_call : forall f, (forall x, LG f x) -> forall v gn args, LG (Datatypes.S f) (SCall v gn args).
Proof.
  intros f IH v gn args Pm dep fr base cn R I rt e g sg gh tr Ot O Hh K Fs n p Kf r sg' g' Lg Lg' A S Fd Qk U J.
  destruct dep as [|d]; [lia|].
  pose proof (uexec_texec P (Datatypes.S f) p fr base (Datatypes.S d) Kf (SCall v gn args) e g sg Lg) as Tx. rewrite U in Tx. cbn [fst] in Tx. symmetry in Tx.
  pose proof (iexec_later P chk0 (Datatypes.S f) fr base cn R (Datatypes.S d) (SCall v gn args) (ist0 e sg gh n)) as Lt. fold J in Lt.
  assert (X0 : exists more, rev (evs g') = tr ++ more) by (eapply ext_texec; [exact A|exact (sx_bo S)|exact Tx]). destruct X0 as (more0 & Ex0). destruct Lt as [N0 P0]. cbn [ist0 OriginGhost.is_ OriginGhost.ig] in N0, P0.
  pose proof (at_entry Pm fr R I rt e g sg gh tr Ot O Hh K Fs (Datatypes.S p) None more0 (OriginGhost.ig J) (OriginGhost.is_ J) Kf A Qk P0 N0) as En0. rewrite <- Ex0 in En0.
  destruct A as [Dj Dr Te Th Wr0 F Av Ty Cb Sc Rl0 Kp Aw Iv Sg Vs Rs_ Ho_ Anm Ahh].
  pose proof (Build_At Dj Dr Te Th Wr0 F Av Ty Cb Sc Rl0 Kp Aw Iv Sg Vs Rs_ Ho_ Anm Ahh) as AT.
  destruct S as [Bo Ah Nd Ar Ne].
  pose proof (@Build_Stat Pm (Datatypes.S d) fr base cn R I rt e (SCall v gn args) Bo Ah Nd Ar Ne) as SS.
  pose proof Av as Av0. destruct Av as [Av Nav].
  destruct (Bo _ (st_self _)) as (Wx & _). cbn [wf_stmt] in Wx. cbn [uexec] in U. change (pred (Datatypes.S d)) with d in U.
  destruct (wr_books _ _ _ _ _ Wr0) as [B G].
  destruct (find_fn P gn) as [h|] eqn:Fg; [|discriminate Wx].
  apply andb_prop in Wx as [NdR Wx]. apply andb_prop in Wx as [Wx Wr_]. apply andb_prop in Wx as [Wx Ld]. apply andb_prop in Wx as [Ln Wa]. apply Nat.eqb_eq in Ln. apply Nat.leb_le in Ld.
  pose proof Wr0 as [W0 S0]. pose proof (fr_of_wr _ _ _ _ _ Wr0) as Fr0.
  set (L0 := note g (Datatypes.S p) None ((fr,e)::Kf) Lg) in *.
  fold RunKinds.rdargs in U. set (bad := @None nat) in *. set (chk := chk0).
  assert (Pa : passes chk) by exact passes0.
  destruct (targs args (params h) e g sg []) as [g1 pm] eqn:Tg.
  (* the arguments *)
  assert (Old0 : forall u c, alook (vm g) u = Some c -> c < nv g).
  { intros u c A. apply (w_lt _ _ _ _ _ _ W0). unfold objs. apply in_or_app. left. apply alook_some_in in A. apply in_map_iff. exists (u,c). auto. }
  assert (Kx0 : KXs (vm g) e tr).
  { intros u k l lam f0 c w Kk Hu Vc Lw. exact (@var_stor _ _ _ _ _ _ _ _ _ _ _ W0 Kk Hu Vc w Lw). }
  assert (Bd0 : Bnd [] [] [] (nv g) tr gh) by (split; intros; discriminate).
  destruct (RunKinds.rdargs args (params h) e sg) as [r0 s1] eqn:Rd.
  assert (Rn_ : forall i, i < RunWalk.nres e -> ~ In (rslot g + i) (objs g)) by (intros i Li; apply (rs_objs _ _ _ S0); lia).
  pose proof (@args_sim fr cn g K (w_vm _ _ _ _ _ _ W0) (w_objs_vm W0) (RunWalk.nres e) Rn_ (rs_lt _ _ _ S0) Old0 Aw
                args (params h) e sg gh bad n [] [] g tr [] r0 s1 Ln B Cb eq_refl eq_refl eq_refl (le_n _) Rl0 Kp Kx0 Bd0
                ltac:(intros; discriminate) (w_keys _ _ _ _ _ _ W0) Rd (fun xs Q => proj2 (rs_live _ _ _ S0 _ Q))) as As.
  pose proof (iargs_bad fr cn args (params h) (OriginGhost.mkI e sg gh bad true n) []) as Ib0. cbn [OriginGhost.ibad] in Ib0.
  destruct (OriginGhost.iargs fr cn args (params h) (OriginGhost.mkI e sg gh bad true n) []) as [[vs J1] gp] eqn:Ia. cbn [fst snd] in Ib0.
  destruct r0 as [ae|].
  2:{ injection U as _ _ _ <-. unfold L0, note. match goal with |- exists news, ?x0 :: Lg = news ++ Lg /\ _ => exists [x0] end. split; [reflexivity|exact En0]. }
  destruct As as (Ev_ & Ie1 & Is1 & Ok1 & g1' & pm' & tr1 & Tg' & B1 & C1 & V1 & Vs1 & Rs1 & Nv1 & Rl1 & Kp1 & Bd1 & Lo1 & Er1).
  rewrite Tg in Tg'. injection Tg' as <- <-.
  pose proof (@callee_entry _ P Po Fx Na gn h args g tr e sg O Hh Ot I rt ae s1 g1 pm tr1 K (OriginGhost.ig J1) gp Fg Ln Wa Wr0 Av0 Te Th Ty Aw Rd Tg B1 Rl1 Kp1 Bd1 Er1) as CE.
  cbv zeta in CE. destruct CE as (Fb & En & Hp1 & Djc & Wcin & Fin & Tyin & Avc & Sc0 & Ahb & Ndb & Rlc & Kpc & Awc & Obin & Pmk & Kc & E1 & K1 & D1 & Npar).
  set (e1 := snd ae) in *. set (nv0 := bind_params (combine (params h) (fst ae)) []) in *.
  unfold gfreshn in U. cbv zeta in U. cbn [evs nv bks] in U. set (rs := nv g1) in *. set (nb := Nat.max 1 (length (ret_tys (ret h)))) in *.
  assert (Nb1 : 1 <= nb) by (unfold nb; lia).
  set (gin := set_stk (mkG (evs g1) pm [] (nb + rs) rs (bks g1)) ((e1, frame_of g) :: stk (bks g))) in *.
  set (en := mkEnv nv0 [] [] None (frame_ti P h) (ret h)) in *.
  set (Oc := h_frame e1 (vm g) ++ h_hidden (decl e) (vstack g) ++ hret e g ++ O).
  set (H' := eids e (decl e) ++ Hh).
  set (gc_ := OriginGhost.ig J1) in *.
  set (gh0 := OriginGhost.genter gc_ gp).
  set (K' := K ++ held_vars (vm g) (OriginGhost.gv gc_) e1 ++ held_res (rslot g) (OriginGhost.gr gc_) e1).
  pose proof (vle_rdargs _ _ _ _ Rd) as Vle. fold e1 in Vle.
  (* the invariant at the callee's entry *)
  rewrite (@RunEdges.needsT_call _ P d fr R I rt base cn v gn args h Fg) in Ne. apply OriginInvEdges.incl_app_inv2 in Ne as [Na_args Ne]. apply OriginInvEdges.incl_app_inv2 in Ne as [Nbody Nres].
  destruct (@OriginInvRun.iargs_ok _ E fr R cn (Datatypes.S base) args (params h) (ist0 e sg gh n) [] vs J1 gp Ot I rt Ln Wa Npar Na_args Te Th Iv Ia eq_refl Ok1)
    as (I1 & Smm & _ & X1 & Gds & _).
  cbn [ist0 OriginGhost.ig OriginGhost.is_] in X1. rewrite Ie1, Is1 in I1. fold gc_ in I1, Gds, X1. rewrite Ev_ in Gds.
  set (R' := Rule.V (HRes fr cn) 0) in *.
  assert (Ie : OriginInv.Inv E (Datatypes.S base) R' en s1 gh0).
  { apply (@OriginInvRun.enter _ E P fr R cn (Datatypes.S base) R' h (fst ae) e1 s1 gc_ gp I1 Gds).
    intros pp Ip Cr z Z. apply Na_args. unfold RunEdges.argE. apply in_flat_map.
    assert (Ex : exists a0, In (pp, a0) (combine (params h) args)).
    { clear - Ln Ip. revert args Ln. induction (params h) as [|q qs IHq]; intros args Ln; [destruct Ip|]. destruct args as [|a0 rr]; [discriminate Ln|].
      injection Ln as Ln. destruct Ip as [->|Ip]; [exists a0; left; reflexivity|]. destruct (IHq Ip rr Ln) as (a1 & K0). exists a1. right. exact K0. }
    destruct Ex as (a0 & Ia0). exists (pp, a0). split; [exact Ia0|]. cbn [fst snd]. rewrite Cr. apply in_or_app. right. exact Z. }
  set (F0 := mkSF fr e1 (vm g) (rslot g) R).
  (* the holders of the caller, stopped now *)
  assert (Past1 : OriginInvRun.gpast (nid sg) gh gc_) by exact (OriginInvRun.gext_past _ X1).
  assert (Sg' : Forall (sgood E gh0 K') (F0 :: Fs)).
  { constructor.
    - split.
      + intros u y c Hu Vc l M. cbn [sen svm sfr F0] in Hu, Vc |- *. pose proof (OriginInv.iv I1 u Hu) as Gd.
        destruct (Gd l M) as (i0 & Qi & _). exists i0. split.
        * unfold K'. apply in_or_app. right. apply in_or_app. left. unfold held_vars. apply in_flat_map. exists (u,y).
          split; [apply alook_some_in; exact Hu|]. cbn [fst snd]. rewrite M, Vc, Qi. left. reflexivity.
        * rewrite <- Qi. exact Gd.
      + intros ys i y Hy Hn l M. cbn [sen srs sR F0] in Hy |- *. pose proof (OriginInv.ir I1 i Hy Hn) as Gd. destruct (Gd l M) as (i0 & Qi & _). exists i0. split.
        * unfold K'. apply in_or_app. right. apply in_or_app. right. exact (held_res_in _ _ _ _ Hy Hn M Qi).
        * rewrite <- Qi. exact Gd.
    - apply (Forall_impl _ (P:=sgood E gh K)).
      + intros F9 H9. apply (@sgood_more E gh0 K K'); [intros q k I0; unfold K'; apply in_or_app; left; exact I0|].
        assert (H10 : Forall (sgood E gc_ K) [F9]) by (apply (@sgood_past E K [F9] e sg gh gc_ (OriginInv.ifr Iv) (OriginInv.marked_old Iv) Past1); constructor; [exact H9|constructor]).
        exact (Forall_inv H10).
      + exact Sg. }
  assert (Atc : At (map fst (params h)) (Datatypes.S base) R' (infer P h) (ret h) en gin s1 gh0 (tr ++ tr1) Ot Oc H' K' (F0 :: Fs)).
  { constructor; auto.
    - split; [apply Nat.le_0_l|reflexivity].
    - cbn [gin set_stk with_books bks stk map snd f_vm frame_of F0 svm]. rewrite <- Vs. reflexivity.
    - cbn [gin set_stk with_books bks stk map snd f_rslot frame_of F0 srs]. rewrite <- Rs_. reflexivity.
    - constructor.
      + split; [|exact (w_vm _ _ _ _ _ _ W0)]. intros h0 J0. cbn [F0 sen svm] in J0. unfold Oc. apply in_or_app. left. exact J0.
      + eapply Forall_impl; [|exact Ho_]. intros F9 [H9 N9]. split; [|exact N9]. intros h0 J0. unfold Oc. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. exact (H9 h0 J0).
    - cbn [en]. unfold NamedObjectsLive.ids. cbn [eo map app]. assert (Rn9 : NamedObjectsLive.Rn sg s1).
      { assert (Gp9 : forall l ps e0, NamedObjectsLive.pres (RunKinds.rdargs l ps e0)).
        { induction l as [|a9 r9 IHr]; intros ps e0; cbn [RunKinds.rdargs]; [apply NamedObjectsLive.pres_ret|]. apply NamedObjectsLive.pres_bind; [apply NamedObjectsLive.pres_rdt|intros xe].
          apply NamedObjectsLive.pres_bind; [apply IHr|intros yr; apply NamedObjectsLive.pres_ret]. }
        exact (Gp9 _ _ _ _ _ _ Rd). }
      assert (In9 : incl (NamedObjectsLive.ids e ++ Hh) H').
      { intros z Iz. unfold H', eids. apply in_or_app. apply in_app_or in Iz as [Iz|Iz]; [left; apply in_or_app; left; exact Iz|right; exact Iz]. }
      pose proof (@NamedObjectsLive.NR_Rn sg s1 _ _ Rn9 In9 []) as N9. rewrite !app_nil_r in N9. exact (N9 Anm).
    - intros o Io. unfold H', eids in Io. apply in_app_or in Io as [Io|Io]; [apply in_app_or in Io as [Io|Io]|].
      + apply in_map_iff in Io as ([v9 o1] & Q9 & Io). cbn [snd] in Q9. subst o1.
        pose proof (@NamedObjectsLive.alook_in _ _ _ (OriginInvRun.sc_eo Sc) Io) as Ev9. exists F0, v9. split; [left; reflexivity|].
        split; [cbn [F0 sen]; rewrite (proj1 Vle); exact Ev9|]. cbn [F0 sfr]. pose proof (OriginInv.io Iv _ Ev9) as Gio.
        destruct Past1 as (_ & _ & Pa9). change (OriginGhost.ga gh0) with (OriginGhost.ga gc_). rewrite (Pa9 o); [exact Gio|]. exact (proj1 (proj2 (OriginInv.iga Iv _ Gio))).
      + apply in_somes in Io. apply in_map_iff in Io as (d9 & Q9 & Io). rewrite (proj2 (OriginInvRun.sc_hid Sc _ Io)) in Q9. discriminate Q9.
      + destruct (Ahh o Io) as (F9 & v9 & I9 & Q9 & G9). exists F9, v9. split; [right; exact I9|]. split; [exact Q9|].
        destruct Past1 as (_ & _ & Pa9). change (OriginGhost.ga gh0) with (OriginGhost.ga gc_). rewrite (Pa9 o); [exact G9|]. exact (proj1 (proj2 (OriginInv.iga Iv _ G9))). }
  assert (Stc : StatL (map fst (params h)) d (Datatypes.S base) (Datatypes.S base) 1 R' (infer P h) (ret h) en (body h)).
  { constructor; auto. intros y Iy. eapply Ap; [exact Fg|exact Iy]. }
  change (fix goc (l : list stmt) (p0 base0 : nat) (e0 : env) (g0_ : TraceSem.ghost) (sg0 : Sem.st) (L1 : ulog) {struct l} : res_ :=
            match l with
            | [] => (Some e0, sg0, g0_, L1)
            | s0 :: r0 =>
                let (p1, L2) := uexec P f p0 (Datatypes.S base) base0 d ((fr, e1) :: Kf) s0 e0 g0_ sg0 L1 in
                let (p2, g2) := p1 in
                let (o, sg2) := p2 in
                match o with
                | Some e2 => if retstop s0 e2 then (Some e2, sg2, g2, L2)
                             else goc r0 (p0 + TokenGhost.npos P d s0) (base0 + TokenGhost.nframes P d s0) e2 g2 sg2 L2
                | None => (None, sg2, g2, L2)
                end
            end) with (ugo f (Datatypes.S base) d ((fr, e1) :: Kf)) in U.
  match type of U with context [ugo f ?a ?b ?c (body h) ?p0 ?b0 ?e0 ?gg ?s0 ?LL] => change gg with gin in U; set (L1 := LL) in * end.
  change (mkEnv (bind_params (combine (params h) (fst ae)) []) [] [] None (frame_ti P h) (ret h)) with en in U.
  change (note gin (Datatypes.S p) None ((Datatypes.S base, en) :: (fr, e1) :: Kf) L0) with L1 in U.
  destruct (ugo f (Datatypes.S base) d ((fr, e1) :: Kf) (body h) (Datatypes.S p) (Datatypes.S base) en gin s1 L1) as [[[r2 s2] g3] L3] eqn:Ug.
  cbv beta iota in U.
  assert (Kf' : (fr, e1) :: Kf = map (fun F9 => (sfr F9, sen F9)) (F0 :: Fs)) by (cbn [map F0 sfr sen]; rewrite Qk; reflexivity).
  destruct (@lg_list f IH (body h) (map fst (params h)) d (Datatypes.S base) (Datatypes.S base) 1 R' (infer P h) (ret h) en gin s1 gh0 (tr ++ tr1) Ot Oc H' K' (F0 :: Fs)
              (Datatypes.S (OriginGhost.isteps J1)) (Datatypes.S p) ((fr, e1) :: Kf) r2 s2 g3 L1 L3 Atc Stc ltac:(lia) Kf' Ug) as (news3 & Q3 & En3).
  cbv zeta in En3.
  set (Jc := ist0 en s1 gh0 (Datatypes.S (OriginGhost.isteps J1))) in *.
  set (J2 := igo P chk0 f (Datatypes.S base) R' d tt (body h) (Datatypes.S base) 1 Jc) in *.
  (* the whole call's ghost run comes after the callee's *)
  assert (Ib1 : OriginGhost.ibad J1 = None) by exact Ib0.
  assert (Jq : J = if negb (OriginGhost.iok J2) then J2 else
      match mfold (fun po (_:unit) => kill (snd po)) (eo (OriginGhost.ie J2)) tt (OriginGhost.is_ J2) with
      | (Some _, s9) =>
          let g2 := OriginGhost.ig J2 in let back := OriginGhost.gback gc_ g2 in
          match v with
          | [] => OriginGhost.imark chk0 fr R (OriginGhost.mkI e1 s9 back (OriginGhost.ibad J2) true (OriginGhost.isteps J2))
          | _ :: _ =>
              match eret (OriginGhost.ie J2) with
              | None => OriginGhost.istop (OriginGhost.mkI e1 s9 back (OriginGhost.ibad J2) true (OriginGhost.isteps J2))
              | Some r9 =>
                  match OriginGhost.irecv fr (OriginGhost.gr g2) 0 v r9 e1 s9 back with
                  | ((Some e2, s10), g9) => OriginGhost.imark chk0 fr R (OriginGhost.mkI e2 s10 g9 (OriginGhost.ibad J2) true (OriginGhost.isteps J2))
                  | ((None, s10), g9) => OriginGhost.istop (OriginGhost.mkI e1 s10 g9 (OriginGhost.ibad J2) true (OriginGhost.isteps J2)) end
              end
          end
      | (None, s9) => OriginGhost.istop J2 end).
  { unfold J. rewrite iexec_call. cbn [ist0 OriginGhost.iok negb]. rewrite Fg. unfold ist0. change (@None nat) with bad. rewrite Ia, Ok1. cbn [negb].
    rewrite Ie1, Is1, Ev_, Ib1. reflexivity. }
  assert (L2J : later_ J2 J).
  { rewrite Jq. destruct (negb (OriginGhost.iok J2)); [apply later_refl|].
    destruct (mfold _ (eo (OriginGhost.ie J2)) tt (OriginGhost.is_ J2)) as [[u|] s9] eqn:Kl; [|split; [apply le_n|apply OriginInvRun.gpast_refl]].
    pose proof (@OriginInvRun.nm_kills _ _ _ _ _ Kl) as N3.
    assert (Lb : later_ J2 (OriginGhost.mkI e1 s9 (OriginGhost.gback gc_ (OriginGhost.ig J2)) (OriginGhost.ibad J2) true (OriginGhost.isteps J2))).
    { split; [exact N3|]. cbn [OriginGhost.ig]. split; [apply le_n|]. split; [intros i0 _; split; reflexivity|intros o0 _; reflexivity]. }
    assert (Fin9 : forall J', later_ (OriginGhost.mkI e1 s9 (OriginGhost.gback gc_ (OriginGhost.ig J2)) (OriginGhost.ibad J2) true (OriginGhost.isteps J2)) J' -> later_ J2 J')
      by (intros J' H9; exact (later_trans Lb H9)).
    cbv zeta. destruct v as [|vv vr]; [apply Fin9, later_same; [apply le_n|reflexivity]|].
    destruct (eret (OriginGhost.ie J2)) as [rv|]; [|apply Fin9, later_same; [apply le_n|reflexivity]].
    destruct (OriginGhost.irecv fr (OriginGhost.gr (OriginGhost.ig J2)) 0 (vv::vr) rv e1 s9 (OriginGhost.gback gc_ (OriginGhost.ig J2))) as [[o9 s10] g9] eqn:Ir.
    destruct (irecv_later _ _ _ _ _ _ _ _ Ir) as [-> P9].
    destruct o9 as [e9|]; apply Fin9; (split; [apply le_n|exact P9]). }
  assert (LcJ : later_ Jc J) by (eapply later_trans; [exact (igo_later f (Datatypes.S base) R' d (body h) (Datatypes.S base) 1 Jc)|exact L2J]).
  (* the traces *)
  assert (Tg3 : tgo P f (body h) en gin s1 = ((r2,s2),g3)).
  { pose proof (ugo_tgo f (Datatypes.S base) d ((fr, e1) :: Kf) (body h) (Datatypes.S p) (Datatypes.S base) en gin s1 L1) as Z. rewrite Ug in Z. cbn [fst] in Z. symmetry. exact Z. }
  destruct (@walk_list _ P Po f (@walk2 _ P Po Fx f) (body h) Ot (infer P h) (ret h) en gin s1 _ _ _ (tr ++ tr1) Oc H' Tg3 Fb En Hp1 Djc Wcin Fin Avc)
    as [[(t3 & Bk3 & Gd3) _] _].
  assert (E3 : rev (evs g3) = (tr ++ tr1) ++ t3) by exact (proj1 Bk3).
  assert (Ext : grew g3 g').
  { destruct r2 as [ne|].
    2:{ injection U as _ _ <- _. apply (@grew_evs g3 g3); [apply grew_refl|reflexivity]. }
    match type of U with context [match ?m s2 with _ => _ end] => destruct (m s2) as [[e3|] s3] end.
    - injection U as _ _ <- _.
      assert (T : forall l0:list event, exists more, rev l0 = more -> True) by (intro; exists []; auto). clear T.
      assert (Gr : forall xs i vals back e9 rs9, exists more, rev (evs (recv_evs back e9 rs9 i xs vals)) = rev (evs back) ++ more).
      { clear. induction xs as [|x r IHx]; intros i [|y rr] back e9 rs9; cbn [recv_evs]; try (exists []; rewrite app_nil_r; reflexivity).
        destruct (IHx (S i) rr (match y with VRef k _ _ _ => emit back (move_ev (rloc rs9 i) (vloc_ (vc back x)) k (vtk e9 x)) | _ => back end) e9 rs9) as (more & ->).
        destruct y as [|k l lam fm]; [exists more; reflexivity|]. eexists. unfold emit. cbn [evs]. rewrite rev_app_distr, rev_involutive, <- app_assoc. reflexivity. }
      set (bk9 := set_stk (mkG (evs (emit g3 (map (fun po => EEnd (oobj (snd po))) (eo ne) ++ map (fun c => EEnd (vobj c)) (frame_cells g3)))) (vm g) (vstack g)
                            (nv (emit g3 (map (fun po => EEnd (oobj (snd po))) (eo ne) ++ map (fun c => EEnd (vobj c)) (frame_cells g3)))) (rslot g)
                            (bks (emit g3 (map (fun po => EEnd (oobj (snd po))) (eo ne) ++ map (fun c => EEnd (vobj c)) (frame_cells g3))))) (stk (bks g))).
      assert (Gb : exists more, rev (evs bk9) = rev (evs g3) ++ more).
      { eexists. unfold bk9, set_stk, with_books, emit. cbn [evs]. rewrite rev_app_distr, rev_involutive. reflexivity. }
      destruct Gb as (mb & Gb).
      assert (G5 : exists more, rev (evs (match eret ne with Some vals => recv_evs bk9 e1 rs 0 v vals | None => bk9 end)) = rev (evs g3) ++ more).
      { destruct (eret ne) as [vals|]; [|exists mb; exact Gb]. destruct (Gr v 0 vals bk9 e1 rs) as (mr & ->). rewrite Gb, <- app_assoc. eexists. reflexivity. }
      destruct G5 as (m5 & G5). unfold grew, snapshot, with_books, emit. cbn [evs]. rewrite rev_app_distr, rev_involutive.
      match goal with |- context [rev (evs ?X) ++ _] => change (rev (evs X)) with (rev (evs (match eret ne with Some vals => recv_evs bk9 e1 rs 0 v vals | None => bk9 end))) end.
      rewrite G5, <- app_assoc. eexists. reflexivity.
    - injection U as _ _ <- _. unfold grew, set_stk; unfold with_books, emit; cbn [evs]. rewrite rev_app_distr, rev_involutive. eexists. reflexivity. }
  destruct Ext as (more3 & Ex3).
  (* the entry at the callee's entry, and those of its body, seen from the end of the call *)
  pose proof LcJ as [Nc Pc]. cbn [Jc ist0 OriginGhost.is_ OriginGhost.ig] in Nc, Pc.
  pose proof (at_entry (map fst (params h)) (Datatypes.S base) R' (infer P h) (ret h) en gin s1 gh0 (tr ++ tr1) Ot Oc H' K' (F0 :: Fs)
                (Datatypes.S p) None (t3 ++ more3) (OriginGhost.ig J) (OriginGhost.is_ J) ((fr, e1) :: Kf) Atc Kf' Pc Nc) as Enc.
  assert (Fx3 : rev (evs g') = (tr ++ tr1) ++ (t3 ++ more3)) by (rewrite Ex3, E3, <- app_assoc; reflexivity).
  rewrite <- Fx3 in Enc.
  assert (Eb : entries E (rev (evs g')) (OriginGhost.ig J) (OriginGhost.is_ J) Fs news3).
  { destruct L2J as [N2 P2]. rewrite Ex3. eapply Forall_impl; [|eapply entries_later; [exact En3|exact P2|exact N2]]. intros x9 H9. exact (entry_push H9). }
  assert (Ec : entries E (rev (evs g')) (OriginGhost.ig J) (OriginGhost.is_ J) Fs [mkE (length (evs gin)) (Datatypes.S p) None ((Datatypes.S base, en) :: (fr, e1) :: Kf)
                  (vm gin :: map (fun x => f_vm (snd x)) (stk (bks gin))) (rslot gin :: map (fun x => f_rslot (snd x)) (stk (bks gin)))]).
  { eapply Forall_impl; [|exact Enc]. intros x9 H9. exact (entry_push H9). }
  assert (Both : entries E (rev (evs g')) (OriginGhost.ig J) (OriginGhost.is_ J) Fs (news3 ++ L1) -> True) by auto. clear Both.
  set (x1 := mkE (length (evs gin)) (Datatypes.S p) None ((Datatypes.S base, en) :: (fr, e1) :: Kf)
                  (vm gin :: map (fun x => f_vm (snd x)) (stk (bks gin))) (rslot gin :: map (fun x => f_rslot (snd x)) (stk (bks gin)))) in *.
  assert (L1q : L1 = x1 :: L0) by reflexivity.
  set (x0 := mkE (length (evs g)) (Datatypes.S p) None ((fr, e) :: Kf) (vm g :: map (fun x => f_vm (snd x)) (stk (bks g)))
                  (rslot g :: map (fun x => f_rslot (snd x)) (stk (bks g)))) in *.
  assert (L0q : L0 = x0 :: Lg) by reflexivity.
  assert (Base : exists news, L3 = news ++ Lg /\ entries E (rev (evs g')) (OriginGhost.ig J) (OriginGhost.is_ J) Fs news).
  { exists (news3 ++ [x1; x0]). split; [rewrite Q3, L1q, L0q, <- app_assoc; reflexivity|].
    apply Forall_app. split; [exact Eb|]. constructor; [exact (Forall_inv Ec)|]. constructor; [exact (Forall_inv En0)|constructor]. }
  destruct r2 as [ne|].
  2:{ injection U as _ _ _ <-. exact Base. }
  match type of U with context [match ?m s2 with _ => _ end] => destruct (m s2) as [[e3|] s3] eqn:M9 end.
  2:{ injection U as _ _ _ <-. exact Base. }
  injection U as <- <- Gq <-.
  destruct Base as (news & Qn & En_).
  destruct (step n AT SS Fd Tx) as (gh1 & m1 & tr9 & Ot9 & Jq9 & A1 & _ & _). fold J in Jq9.
  pose proof (at_entry Pm fr R I rt e3 g' s3 gh1 (tr ++ tr9) Ot9 O Hh K Fs (Datatypes.S (p + pl_ P d (body h) + 2)) None [] gh1 s3 Kf A1 Qk (OriginInvRun.gpast_refl _ _) (le_n _)) as En1.
  rewrite app_nil_r, <- (wr_trace _ _ _ _ _ (at_wr A1)) in En1.
  unfold note. match goal with |- exists news0, ?x9 :: L3 = news0 ++ Lg /\ _ => exists (x9 :: news) end.
  split; [rewrite Qn; reflexivity|]. constructor; [|exact En_].
  rewrite Jq9. cbn [ist0 OriginGhost.is_ OriginGhost.ig].
  pose proof (Forall_inv En1) as F9. rewrite <- Gq in F9 |- *. exact F9. Qed.
End Log.

(* ====================== every statement ====================== *)
Theorem lg_all : forall P E, prog_ok P -> facts P -> names_ok P -> GhostErasure.arity_prog P -> (forall f x Pm I rt e s e' s', body_ok P I rt x -> OriginInvRun.Sc Pm e -> OriginInvRun.ahead Pm e (Resolve.dnums x) -> NoDup (Resolve.dnums x) ->
  exec_s P f x e s = (Some e', s') -> NamedObjectsLive.NR s s' (NamedObjectsLive.ids e) (NamedObjectsLive.ids e')) -> forall f x, LG P E f x.
Proof.
  intros P E Po Fx Na Ap Nmx. induction f as [|f IH]; intros x.
  - intros Pm dep fr base cn R I rt e g sg gh tr Ot O Hh K Fs n p Kf r sg' g' L L' A S Fd Qk U J.
    cbn [uexec] in U. injection U as _ _ _ <-. exists []. split; [reflexivity|constructor].
  - destruct (leaf x) eqn:Lf; [exact (@lg_leaf P E Po Fx Na Ap Nmx f x Lf)|]. destruct x; try discriminate Lf.
    + exact (@lg_if P E Po Fx Na Ap Nmx f IH _ _).
    + exact (@lg_loop P E Po Fx Na Ap Nmx f IH _).
    + exact (@lg_blk P E Po Fx Na Ap Nmx f IH _).
    + exact (@lg_call P E Po Fx Na Ap Nmx f IH _ _ _).
    + apply lg_lab; exact IH. Qed.

(* ====================== bridge B ====================== *)
(** the trace of the whole run, and the ghost by origins of the whole run (the one of [RecordDefs.sigs_of]) *)
Definition full_tr (Q:prog) (entry fuel:nat) (chs:list nat) : trace := rev (evs (snd (fst (urun Q entry fuel chs)))).
Definition ghost_of (Q:prog) (entry fuel:nat) (chs:list nat) (m:fn) : OriginGhost.ist :=
  let s := init_stn (snum_prog Q) chs in
  OriginGhost.iexec Q chk0 fuel 0 0 1 (Rule.V HRet 0) fuel (SBlk (body m)) (OriginGhost.mkI (env_for Q m) s (OriginGhost.g0 (OriginGhost.init_alpha s)) None true 0).

Theorem log_entries : forall P entry m fuel chs, wf P entry = true -> find_fn (map resolve_fn P) entry = Some m ->
  let Q := map resolve_fn P in
  entries (OriginGhost.body_edges Q entry fuel) (full_tr Q entry fuel chs) (OriginGhost.ig (ghost_of Q entry fuel chs m)) (OriginGhost.is_ (ghost_of Q entry fuel chs m)) []
          (log_of Q entry fuel chs).
Proof.
  intros P entry m fuel chs W F Q. fold Q in F. set (E := OriginGhost.body_edges Q entry fuel).
  set (n := snum_prog Q). set (s := init_stn n chs).
  destruct (@RunKinds.root_typed _ P entry m W F) as (Ty & Bo & Pn). fold Q in Ty, Bo.
  pose proof (@RunKinds.wf_prog_ok _ P entry W) as Po. fold Q in Po.
  pose proof (wf_facts P entry W) as Fx. fold Q in Fx. pose proof (Fx _ _ F) as Dj.
  pose proof (names_res P) as Na. fold Q in Na.
  assert (Ap : GhostErasure.arity_prog Q).
  { intros g h x Fg Ix v g1 args h1 Iy F1. destruct (fo_body (Po _ _ Fg) _ Ix _ Iy) as (Wx & _). cbn [wf_stmt] in Wx. rewrite F1 in Wx.
    apply andb_prop in Wx as [NdR Wx]. apply andb_prop in Wx as [Wx _]. apply andb_prop in Wx as [Wx _]. apply andb_prop in Wx as [Ln _]. apply Nat.eqb_eq. exact Ln. }
  assert (W0 : RunWalk.Wr (groot m) [] (env_for Q m) s []).
  { split.
    - change (RunWalk.hret (env_for Q m) (groot m) ++ []) with (@nil SimInv.holding). apply FrameWalk.init_wk. exact Pn.
    - constructor; [apply le_n|intros c _ []|intros h c []|intros x X; discriminate X]. }
  assert (A0 : DanglingTrace.Alv [] s (env_for Q m) []).
  { split; [|constructor]. assert (Al0 : forall o ob, alook (objt s) o = Some ob -> alive ob = true /\ o <= 2 + n).
    { intros o ob H. apply RunKinds.alook_In in H. cbn [s init_stn objt] in H. destruct H as [H|H]; [injection H as <- <-; split; [reflexivity|lia]|].
      apply in_app_iff in H as [H|[H|[]]].
      - unfold static_objs in H. apply in_map_iff in H as (k & H & K). injection H as <- <-. apply in_seq in K. split; [reflexivity|lia].
      - injection H as <- <-. split; [reflexivity|lia]. }
    change (DanglingTrace.eids (env_for Q m) (decl (env_for Q m)) ++ []) with (@nil nat). constructor.
    - reflexivity.
    - intros o ob H Z. rewrite (proj1 (Al0 _ _ H)) in Z. discriminate.
    - constructor.
    - intros o [].
    - cbn. lia.
    - cbn. lia.
    - intros o ob H. exact (proj2 (Al0 _ _ H)). }
  assert (Rl0 : grel [] (groot m) (OriginGhost.g0 (OriginGhost.init_alpha s)) (env_for Q m) s).
  { unfold grel. constructor.
    - constructor; [reflexivity|]. intros k Rk. cbn in Rk. lia.
    - intros v x l Hv. unfold env_for in Hv. rewrite Pn in Hv. discriminate Hv.
    - intros o ob q x l Ho _ Hq. apply RunKinds.alook_In in Ho. exfalso. cbn [s init_stn objt] in Ho.
      assert (C : cells ob = []).
      { destruct Ho as [H|H]; [injection H as _ <-; reflexivity|]. apply in_app_iff in H as [H|[H|[]]].
        - unfold static_objs in H. apply in_map_iff in H as (k & H & _). injection H as _ <-. reflexivity.
        - injection H as _ <-. reflexivity. }
      rewrite C in Hq. discriminate Hq.
    - constructor.
      + intros k X Rk. cbn in Rk. lia.
      + intros o ob q x l Ho _ Hq. apply RunKinds.alook_In in Ho. exfalso. cbn [s init_stn objt] in Ho.
        assert (C : cells ob = []).
        { destruct Ho as [H|H]; [injection H as _ <-; reflexivity|]. apply in_app_iff in H as [H|[H|[]]].
          - unfold static_objs in H. apply in_map_iff in H as (k & H & _). injection H as _ <-. reflexivity.
          - injection H as _ <-. reflexivity. }
        rewrite C in Hq. discriminate Hq.
      + cbn [s init_stn litid nid]. lia.
      + intros v oid X. unfold env_for in X. cbn [eo] in X. destruct X.
    - intros xs i x l X. discriminate X. }
  assert (At0 : At E [] 0 (Rule.V HRet 0) (infer Q m) (ret m) (env_for Q m) (groot m) s (OriginGhost.g0 (OriginGhost.init_alpha s)) [] (init_oty_n n) [] [] [] []).
  { constructor; try assumption.
    - split; [apply Nat.le_0_l|reflexivity].
    - apply RunKinds.TyH_init.
    - intros v t _ Dc; discriminate Dc.
    - split; [exact TypedTrace.typed_nil|]. split; [exact VouchedEvents.vouched_nil|]. split; [split; reflexivity|repeat split].
    - split; reflexivity.
    - unfold env_for. rewrite Pn. cbn [map]. constructor; unfold OriginInvRun.dns, OriginInvRun.keys; cbn [ev eo decl map].
      + intros v [[]|[]].
      + constructor.
      + constructor.
      + intros d [].
    - intros q k [].
    - intros q k [].
    - apply OriginInvRun.init_inv; unfold env_for; rewrite ?Pn; reflexivity.
    - constructor.
    - reflexivity.
    - reflexivity.
    - constructor.
    - intros o ob Ho _ _. left. apply RunKinds.alook_In in Ho. cbn [s init_stn objt litid] in Ho |- *. destruct Ho as [Ho|Ho]; [injection Ho as <- _; lia|].
      apply in_app_iff in Ho as [Ho|[Ho|[]]].
      + unfold static_objs in Ho. apply in_map_iff in Ho as (k & Ho & Kk). injection Ho as <- _. apply in_seq in Kk. lia.
      + injection Ho as <- _. lia.
    - intros o []. }
  assert (St0 : Stat Q E [] fuel 0 0 1 (Rule.V HRet 0) (infer Q m) (ret m) (env_for Q m) (SBlk (body m))).
  { destruct (Na _ _ F) as (_ & Nd & _). constructor.
    - exact Bo.
    - intros v _. unfold OriginInvRun.dns, env_for. cbn [decl map]. auto.
    - exact Nd.
    - intros v g1 args h1 Iy F1. rewrite st_all_blk in Iy. destruct Iy as [Iy|Iy]; [discriminate Iy|]. apply in_flat_map in Iy as (x & Ix & Iy).
      exact (Ap _ _ x F Ix v g1 args h1 Iy F1).
    - unfold E, OriginGhost.body_edges. rewrite F. exact (@RunEdgesInFacts.needsT_in_facts _ Q fuel m Pn). }
  destruct (urun Q entry fuel chs) as [[[r sg'] g'] L'] eqn:U. pose proof U as U0. unfold urun in U. rewrite F in U. fold n in U. fold s in U.
  assert (Nmx : forall f x Pm I rt e s e' s', body_ok Q I rt x -> OriginInvRun.Sc Pm e -> OriginInvRun.ahead Pm e (Resolve.dnums x) -> NoDup (Resolve.dnums x) ->
    exec_s Q f x e s = (Some e', s') -> NamedObjectsLive.NR s s' (NamedObjectsLive.ids e) (NamedObjectsLive.ids e')).
  { intros f x Pm I rt e s0 e' s' B Sc_ Ah_ Nd_ Ex_. exact (proj2 (@NamedObjectsLive.exec_nm _ P entry W f x Pm I rt e s0 e' s' B Sc_ Ah_ Nd_ Ex_)). }
  destruct (@lg_all Q E Po Fx Na Ap Nmx fuel (SBlk (body m)) [] fuel 0 0 1 (Rule.V HRet 0) (infer Q m) (ret m) (env_for Q m) (groot m) s (OriginGhost.g0 (OriginGhost.init_alpha s)) []
              (init_oty_n n) [] [] [] [] 0 1 [] r sg' g' [] L' At0 St0 (le_n _) eq_refl U) as (news & Q1 & En).
  cbv zeta in En. rewrite app_nil_r in Q1. subst news.
  unfold log_of, full_tr. rewrite U0. cbn [fst snd]. unfold entries. apply Forall_rev. exact En. Qed.

(* ====================== J1, J2 of the trace's tokens at every entry ====================== *)
(** J1 and J2 of the trace's token [u] at the node [a], in the terms of the ghost of the whole run [gf]: [u] is the [k]-th making; every making it
    is made from is one of the makings, whose signature reaches [a]; behind [a] is a reference to the object of [u]'s origin *)
Definition Jf (E:list edge) (full:trace) (gf:OriginGhost.ghost) (a:node) (u:nat) : Prop :=
  exists k T, 1 <= k /\ mk full k = u /\ alook (OriginGhost.gt gf) k = Some T /\ (OriginGhost.marked (OriginGhost.alpha_w gf (OriginGhost.torig_of gf (Some k))) = false -> OriginInvEdges.J2 E (OriginInv.al gf k) a) /\
    (forall v, tok full v = true -> anc full v u ->
       exists j R, 1 <= j /\ j <= length (mks full) /\ j <= OriginGhost.gn gf /\ v = mk full j /\ alook (OriginGhost.gt gf) j = Some R /\ depends E (OriginGhost.tsig R) a).

Lemma jf_of : forall E full gf i gh e s n y l k u, i <= length full -> Tab (firstn i full) gh -> OriginInv.fresh_ok e s gh -> (forall o, OriginGhost.marked (OriginGhost.alpha_w gh (OriginGhost.ON o)) = true -> o <= nid s) ->
  OriginInvRun.gpast (nid s) gh gf -> OriginInv.good E gh n (Some k) y -> OriginGhost.managedv y = Some l ->
  holds (firstn i full) gh u (Some k) -> forall w, look (tmem (firstn i full)) u = Some w -> Jf E full gf n w.
Proof.
  intros E full gf i gh e s n y l k q Li Tb Fr_ Mo P Gd M (k0 & Q0 & Rk & Lk) w Lw. injection Q0 as <-. assert (w = mk (firstn i full) k) by congruence. subst w.
  set (t := firstn i full) in *.
  assert (Fl : full = t ++ skipn i full) by (symmetry; apply firstn_skipn).
  assert (Mk : forall j, 1 <= j <= OriginGhost.gn gh -> mk full j = mk t j).
  { intros j Rj. rewrite Fl. destruct (mks_app (skipn i full) t) as (m & E0). unfold mk. rewrite E0. apply app_nth1. rewrite (tb_n Tb). lia. }
  destruct (@OriginInvRun.good_past E e s gh gf n (Some k) y Fr_ Mo P Gd l M) as (i0 & Q1 & L1 & C & J). injection Q1 as <-.
  destruct P as (Ln & Keep & _).
  assert (Le_ : OriginGhost.gn gh <= length (mks full)).
  { rewrite <- (tb_n Tb), Fl. destruct (mks_app (skipn i full) t) as (m9 & E9). rewrite E9, length_app. lia. }
  destruct (tb_tok Tb Rk) as (T & Lt & En).
  destruct (Keep k (proj2 Rk)) as [Kt _].
  exists k, T. split; [lia|]. split; [exact (Mk k Rk)|]. split; [rewrite Kt; exact Lt|]. split; [intro Um; rewrite Um in J; exact J|].
  intros v Tv A. destruct (@mk_in t k) as [Lm _]; [rewrite (tb_n Tb); exact Rk|].
  rewrite Fl in A, Tv. apply anc_app in A; [|exact Lm].
  assert (Lv : v < length t) by (apply anc_le in A; lia). rewrite tok_app in Tv by exact Lv.
  destruct (e_up En Tv A) as (j & Ij & ->). pose proof (e_down En _ Ij) as Rj.
  assert (Ia : In j (OriginGhost.anc_of gf k)).
  { unfold OriginGhost.anc_of. rewrite Kt, Lt. exact Ij. }
  destruct (C j Ia) as (R & Lr & D). exists j, R. split; [lia|]. split; [lia|]. split; [lia|]. split; [symmetry; exact (Mk j Rj)|]. split; assumption. Qed.

(** Bridge B.  At every entry of the log of every run, for every live frame: the holders of its names and its result slot, and every filled cell
    of a living object, have J1, J2 *)
Theorem bridge_B : forall P entry m fuel chs x, wf P entry = true -> find_fn (map resolve_fn P) entry = Some m ->
  In x (log_of (map resolve_fn P) entry fuel chs) ->
  let Q := map resolve_fn P in let E := OriginGhost.body_edges Q entry fuel in
  let full := full_tr Q entry fuel chs in let gf := OriginGhost.ig (ghost_of Q entry fuel chs m) in let t := firstn (en x) full in
  (forall fr e vm v y l c u, In (fr,e,vm) (combine (efr x) (evms x)) -> alook (ev e) v = Some y -> OriginGhost.managedv y = Some l ->
     alook vm v = Some c -> look (tmem t) (vobj c, []) = Some u -> Jf E full gf (Rule.V (HVar fr v) 0) u) /\
  (forall i fr e vm r ys j y l u, nth_error (combine (efr x) (evms x)) i = Some (fr,e,vm) -> nth_error (ers x) i = Some r ->
     eret e = Some ys -> nth_error ys j = Some y -> OriginGhost.managedv y = Some l -> look (tmem t) (vobj (r + j), []) = Some u -> exists rn, Jf E full gf rn u) /\
  (exists gh ee s, Rel t (hd [] (evms x)) (hd 0 (ers x)) gh ee s /\
     forall o ob q y l u, alook (objt s) o = Some ob -> alive ob = true -> plook (cells ob) q = Some y -> OriginGhost.managedv y = Some l ->
       look (tmem t) (oobj o, q) = Some u -> Jf E full gf (OriginGhost.alpha_w gh (OriginGhost.corig gh o q)) u).
Proof.
  intros P entry m fuel chs x W F I Q E full gf t.
  pose proof (@log_entries P entry m fuel chs W F) as En. cbv zeta in En. fold Q E full in En. fold gf in En.
  unfold entries in En. rewrite Forall_forall in En. destruct (En x I) as
    (Fs1 & fr0 & R & e0 & s & gh & vm0 & rs0 & K & Le & Ef & Ev_ & Er & Rl & Iv & Fc & Hd_ & Kp & Sg & Ps & _).
  rewrite app_nil_r in *. fold t in Rl, Kp. pose proof (rl_tab Rl) as Tb. pose proof (OriginInv.ifr Iv) as Fr_.
  assert (J : forall n y l k q u, OriginInv.good E gh n (Some k) y -> OriginGhost.managedv y = Some l -> holds t gh q (Some k) ->
            look (tmem t) q = Some u -> Jf E full gf n u).
  { intros n y l k q u Gd M H Lu. exact (@jf_of E full gf (en x) gh e0 s n y l k q Le Tb Fr_ (OriginInv.marked_old Iv) Ps Gd M H u Lu). }
  assert (Comb : combine (efr x) (evms x) = (fr0, e0, vm0) :: map (fun F9 => (sfr F9, sen F9, svm F9)) Fs1).
  { rewrite Ef, Ev_. cbn [combine]. f_equal. clear. induction Fs1 as [|a l IH]; [reflexivity|]. cbn [map combine]. rewrite IH. reflexivity. }
  split; [|split].
  - intros fr e vm v y l c u In_ Hv M Vc Lu. rewrite Comb in In_. destruct In_ as [In_|In_].
    + injection In_ as <- <- <-. destruct (rl_var Rl _ Hv M) as (c' & Vc' & H). assert (c' = c) by congruence. subst c'.
      pose proof (OriginInv.iv Iv v Hv) as Gd. destruct H as (k & Qk & Rk & Lk). rewrite Qk in Gd.
      exact (J _ _ _ _ _ _ Gd M (ex_intro _ k (conj eq_refl (conj Rk Lk))) Lu).
    + apply in_map_iff in In_ as (F9 & Q9 & I9). injection Q9 as <- <- <-. rewrite Forall_forall in Sg. destruct (Sg _ I9) as [A _].
      destruct (A v y c Hv Vc l M) as (k & Ik & Gd). exact (J _ _ _ _ _ _ Gd M (Kp _ _ Ik) Lu).
  - intros i fr e vm r ys j y l u Ni Nr Hy Nj M Lu. rewrite Comb in Ni. rewrite Er in Nr. destruct i as [|i]; cbn [nth_error] in Ni, Nr.
    + injection Ni as <- <- <-. injection Nr as <-. exists R. pose proof (rl_res Rl j Hy Nj M) as H. pose proof (OriginInv.ir Iv j Hy Nj) as Gd.
      destruct H as (k & Qk & Rk & Lk). rewrite Qk in Gd. exact (J _ _ _ _ _ _ Gd M (ex_intro _ k (conj eq_refl (conj Rk Lk))) Lu).
    + rewrite nth_error_map in Ni, Nr. destruct (nth_error Fs1 i) as [F9|] eqn:N9; [|discriminate Ni]. cbn [option_map] in Ni, Nr.
      injection Ni as <- <- <-. injection Nr as <-. exists (sR F9). rewrite Forall_forall in Sg. destruct (Sg _ (nth_error_In _ _ N9)) as [_ B].
      destruct (B ys j y Hy Nj l M) as (k & Ik & Gd). exact (J _ _ _ _ _ _ Gd M (Kp _ _ Ik) Lu).
  - exists gh, e0, s. rewrite Ev_, Er. cbn [hd]. split; [exact Rl|]. intros o ob q y l u Ho Al Hq M Lu.
    destruct (rl_cell Rl _ _ Ho Al Hq M) as ((k & Qk & Rk & Lk) & _ & _).
    pose proof (proj2 (OriginInv.ic Iv _ _ Ho Hq)) as Gd. rewrite Qk in Gd.
    exact (J _ _ _ _ _ _ Gd M (ex_intro _ k (conj eq_refl (conj Rk Lk))) Lu). Qed.

(* ====================== the signatures, by number and by token ====================== *)
(** [RecordDefs.sigs_of], restated: the signature of the [j]-th making, at index [j - 1] *)
Definition sigs_of (Q:prog) (entry fuel:nat) (chs:list nat) : list node :=
  match find_fn Q entry with
  | None => []
  | Some m => let J := ghost_of Q entry fuel chs m in
      map (fun k => match alook (OriginGhost.gt (OriginGhost.ig J)) k with Some T => OriginGhost.tsig T | None => Rule.V HStat 0 end) (seq 1 (OriginGhost.gn (OriginGhost.ig J)))
  end.
Theorem tsig_sigs : forall Q entry m fuel chs j T, find_fn Q entry = Some m -> 1 <= j <= OriginGhost.gn (OriginGhost.ig (ghost_of Q entry fuel chs m)) ->
  alook (OriginGhost.gt (OriginGhost.ig (ghost_of Q entry fuel chs m))) j = Some T ->
  nth (pred j) (sigs_of Q entry fuel chs) (Rule.V HStat 2) = OriginGhost.tsig T.
Proof. intros Q entry m fuel chs j T F Rj L. unfold sigs_of. rewrite F. cbv zeta. set (g := OriginGhost.ig (ghost_of Q entry fuel chs m)) in *.
  set (h := fun k => match alook (OriginGhost.gt g) k with Some T0 => OriginGhost.tsig T0 | None => Rule.V HStat 0 end).
  rewrite (nth_indep _ (Rule.V HStat 2) (h 0)) by (rewrite length_map, length_seq; lia).
  rewrite map_nth, seq_nth by lia. replace (1 + pred j) with j by lia. unfold h. rewrite L. reflexivity. Qed.

End WithTable.
