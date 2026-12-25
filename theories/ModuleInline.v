(** ModuleInline.v -- module <= inline and the contract of a call: induction on the depth of unfolding.
    Generic in the edges a statement and a route make: nothing here looks into [s_leaf] or [s10_routes]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule Ways Wf Renaming.
Import ListNotations.
Set Implicit Arguments.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

(* ---------- [facts_of] at any depth and stack ---------- *)
Definition facts_at (P:prog) (dt:nat -> bool) (stop:stop_t) (d:nat) (S0:list nat) (g:fn) : facts * list (nat*hid) * hid :=
  let R := HRet in
  let w := open_blk None false 1 facts0 in
  let w := with_C (mkC R 0 (inr None) None) (with_C (mkC HStat 0 (inr None) None) w) in
  let F := new_fr P g 0 (Some R) S0 (0,0) in
  let '(F, w) := declare_params P g 0 F w in
  let A := map (fun p => (fst p, HArg 0 0 (fst p))) (filter (fun p => holder_ (snd p)) (params g)) in
  let w := fold_left (fun w pa => let w := with_C (mkC (snd pa) 0 (inr None) None) w in
                                  with_E (s3_copy (nodes (snd pa)) (vnodes F (fst pa))) w) A w in
  let '(F, w) := walk_body P dt (call_s P dt stop d) (body g) 0 (map fst (params g)) F w in
  (close_blk 0 w, A, R).
Lemma facts_of_at : forall P dt inline g, facts_of P dt inline g = facts_at P dt (if inline then st_inl else st_sig) (length P) [fname g] g.
Proof. reflexivity. Qed.

(* ---------- the walk depends on the caller function only through its values ---------- *)
Definition same_call (c1 c2:caller) : Prop := forall F w v g args b, c1 F w v g args b = c2 F w v g args b.
Lemma s_leaf_ext : forall dt c1 c2 st rest b F w, same_call c1 c2 -> s_leaf dt c1 st rest b F w = s_leaf dt c2 st rest b F w.
Proof. intros dt c1 c2 st rest b F w H. destruct st; try reflexivity. exact (H _ _ _ _ _ _). Qed.
Lemma walk_list_ext : forall P dt c1 c2 (w1 w2:stmt -> nat -> frame -> facts -> frame * facts), same_call c1 c2 ->
  forall l, Forall (fun s => forall b F w, w1 s b F w = w2 s b F w) l ->
  forall b decls F w, walk_list P dt c1 w1 l b decls F w = walk_list P dt c2 w2 l b decls F w.
Proof. intros P dt c1 c2 w1 w2 H l K. induction K as [|s r Ks Kr IH]; intros b decls F w; [reflexivity|]. cbn [walk_list].
  destruct s; cbn [compound].
  all: try (rewrite (@s_leaf_ext dt c1 c2) by exact H;
    match goal with |- (let '(_,_) := ?e in _) = _ => destruct e end; apply IH).
  all: try (rewrite Ks; match goal with |- (let '(_,_) := ?e in _) = _ => destruct e end; apply IH).
  destruct (s5_declare F w b (decl_seq w b r v) v (s5_early P F r v)); apply IH. Qed.
(** an induction principle for statements with their lists *)
Lemma stmt_ind_l : forall (Pr:stmt -> Prop),
  (forall s, match s with SIf x y => Forall Pr x -> Forall Pr y -> Pr s | SLoop c | SBlk c | SLab _ c => Forall Pr c -> Pr s | _ => Pr s end) ->
  forall s, Pr s.
Proof. intros Pr H. fix IH 1. intro s.
  assert (L : forall l, Forall Pr l) by (fix IHl 1; intros [|x r]; constructor; [exact (IH x)|exact (IHl r)]).
  specialize (H s). destruct s; try exact H.
  - apply H; [exact (L a)|exact (L b)].
  - apply H. exact (L b).
  - apply H. exact (L b).
  - apply H. exact (L b). Qed.
Lemma walk_s_ext : forall P dt c1 c2, same_call c1 c2 -> forall st b F w, walk_s P dt c1 st b F w = walk_s P dt c2 st b F w.
Proof. intros P dt c1 c2 H. apply (stmt_ind_l (fun st => forall b F w, walk_s P dt c1 st b F w = walk_s P dt c2 st b F w)).
  intro s. destruct s; try (intros; reflexivity).
  - intros Ka Kb b0 F w. cbn [walk_s]. rewrite (@walk_list_ext P dt c1 c2 _ _ H _ Ka).
    match goal with |- (let '(_,_) := ?e in _) = _ => destruct e end.
    rewrite (@walk_list_ext P dt c1 c2 _ _ H _ Kb). reflexivity.
  - intros K b0 F w. cbn [walk_s]. rewrite (@walk_list_ext P dt c1 c2 _ _ H _ K). reflexivity.
  - intros K b0 F w. cbn [walk_s]. rewrite (@walk_list_ext P dt c1 c2 _ _ H _ K). reflexivity.
  - intros K b0 F w. cbn [walk_s]. rewrite (@walk_list_ext P dt c1 c2 _ _ H _ K). reflexivity. Qed.
Lemma walk_body_ext : forall P dt c1 c2, same_call c1 c2 -> forall l b decls F w,
  walk_body P dt c1 l b decls F w = walk_body P dt c2 l b decls F w.
Proof. intros P dt c1 c2 H l b decls F w. unfold walk_body. apply walk_list_ext; [exact H|].
  apply Forall_forall. intros s _ b' F' w'. apply walk_s_ext. exact H. Qed.
(** unfolding to depth 0 is judging by signatures *)
Lemma call_depth0 : forall P dt stop d, same_call (call_s P dt stop 0) (call_s P dt st_sig d).
Proof. intros P dt stop d F w v g args b. destruct d; reflexivity. Qed.
Lemma facts_at_0 : forall P dt stop d S0 g, facts_at P dt stop 0 S0 g = facts_at P dt st_sig d S0 g.
Proof. intros. unfold facts_at. cbv zeta. destruct (declare_params _ _ _ _ _) as [F w].
  rewrite (walk_body_ext P dt (call_depth0 P dt stop d)). reflexivity. Qed.
(** judged by signatures, the stack of the frame is not read *)
Definition rs (s:list nat) (F:frame) : frame := mkFr (ffid F) (fty F) (fret F) (fvar F) (fdefd F) (fobj F) (fR F) s (fcall F) (fdflt F).
Definition onF (s:list nat) (x:frame * facts) : frame * facts := let '(G,w) := x in (rs s G, w).
Definition blind (c:caller) : Prop := forall s F w v g args b, c (rs s F) w v g args b = onF s (c F w v g args b).
Lemma define_rs : forall s F w v, s1_define (rs s F) w v = onF s (s1_define F w v).
Proof. intros. unfold s1_define. cbn [rs fdefd]. destruct (smem_ v (fdefd F)); reflexivity. Qed.
Lemma resolve_rs : forall s F w pl, s4_resolve (rs s F) w pl = s4_resolve F w pl.
Proof. intros s F w. induction pl as [o p|v p|c IH p]; [reflexivity|reflexivity|]. cbn [s4_resolve]. rewrite IH. reflexivity. Qed.
Lemma through_rs : forall s F w pl, s7_read_through (rs s F) w pl = s7_read_through F w pl.
Proof. intros. unfold s7_read_through. rewrite resolve_rs. reflexivity. Qed.
End WithTable.
Ltac unrs s F :=
  cbn [rs ffid fty fret fvar fdefd fobj fR];
  repeat first [ progress change (s9_moveread (rs s F)) with (s9_moveread F)
               | progress rewrite resolve_rs
               | progress rewrite through_rs
               | progress change (s1_decay (rs s F)) with (s1_decay F)
               | progress change (s3_put (rs s F)) with (s3_put F)
               | progress change (vtype (rs s F)) with (vtype F)
               | progress change (vnodes (rs s F)) with (vnodes F)
               | progress change (vhid (rs s F)) with (vhid F)
               | progress change (born_var (rs s F)) with (born_var F)
               | progress change (isx (rs s F)) with (isx F) ].
Section WithTable.
Context {TB:Table}.
Lemma recvs_rs : forall s R l F w, fold_left (recv_one R) l (rs s F, w) = onF s (fold_left (recv_one R) l (F, w)).
Proof. intros s R. induction l as [|x r IH]; intros F w; [reflexivity|]. cbn [fold_left].
  assert (E : recv_one R (rs s F, w) x = onF s (recv_one R (F, w) x)).
  { unfold recv_one. rewrite define_rs. destruct (s1_define F w x) as [G u]. reflexivity. }
  rewrite E. destruct (recv_one R (F, w) x) as [G u]. apply IH. Qed.
Lemma blind_call : forall P dt d, blind (call_s P dt st_sig d).
Proof. intros P dt d s F w v g args b. destruct d; cbn [call_s]; destruct (find_fn P g) as [h|]; try reflexivity.
  all: cbv zeta; unfold st_sig; try match goal with |- context [rs ?s ?F] => unrs s F; change (fcall (rs s F)) with (fcall F); change (fr_call (rs s F)) with (rs s (fr_call F)) end.
  all: match goal with |- fold_left (recv_one ?R) ?l (rs ?s0 ?F1, ?u) = _ => exact (recvs_rs s0 R l F1 u) end. Qed.
End WithTable.
Ltac pairs s F :=
  unrs s F; repeat (first
    [ rewrite define_rs
    | match goal with |- context [onF s (s1_define F ?w ?v)] => destruct (s1_define F w v); cbn [onF] end ]; unrs s F).
Section WithTable.
Context {TB:Table}.
Lemma leaf_rs : forall dt c st rest b s F w, blind c -> s_leaf dt c st rest b (rs s F) w = onF s (s_leaf dt c st rest b F w).
Proof. intros dt c st rest b s F w H.
  destruct st; try (destruct k); cbn [s_leaf]; cbv zeta; try (apply H); pairs s F; try reflexivity.
  all: try (destruct (fR F); pairs s F; reflexivity).
  all: repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity. Qed.
Lemma declare_rs : forall s F w b seqn v early, s5_declare (rs s F) w b seqn v early = onF s (s5_declare F w b seqn v early).
Proof. reflexivity. Qed.
Lemma early_rs : forall P s F l v, s5_early P (rs s F) l v = s5_early P F l v.
Proof. intros. unfold s5_early. change (isx (rs s F) v) with (isx F v). destruct (last_mention l v) as [x|]; [|reflexivity].
  assert (E : forall y, s5_empties P (rs s F) y v = s5_empties P F y v) by (intro y; apply empties_ext; intros z _ _; destruct z; reflexivity).
  rewrite E. reflexivity. Qed.
Lemma ended_rs : forall P s F w b st r decls, s5_ended P (rs s F) w b st r decls = s5_ended P F w b st r decls.
Proof. intros. unfold s5_ended. revert w. induction decls as [|v d IH]; intro w; [reflexivity|]. cbn [fold_left].
  assert (E : ends_here P (rs s F) st r v = ends_here P F st r v).
  { unfold ends_here. rewrite (@empties_ext _ P (rs s F) v P F v st); [reflexivity|]. intros z _ _. destruct z; reflexivity. }
  rewrite E. change (born_var (rs s F)) with (born_var F). change (vhid (rs s F) v) with (vhid F v). apply IH. Qed.
Definition ws_blind (ws:stmt -> nat -> frame -> facts -> frame * facts) (s0:stmt) : Prop :=
  forall b s F w, ws s0 b (rs s F) w = onF s (ws s0 b F w).
Lemma list_rs : forall P dt c ws, blind c -> forall l, Forall (ws_blind ws) l ->
  forall b decls s F w, walk_list P dt c ws l b decls (rs s F) w = onF s (walk_list P dt c ws l b decls F w).
Proof. intros P dt c ws H l K. induction K as [|x r Kx Kr IH]; intros b decls s F w; [reflexivity|]. cbn [walk_list].
  destruct x; cbn [compound]. all: try (rewrite ended_rs, (@leaf_rs dt c) by exact H;
    match goal with |- (let '(_,_) := onF _ ?e in _) = _ => destruct e end; cbn [onF]; apply IH).
  all: try (rewrite Kx; match goal with |- (let '(_,_) := onF _ ?e in _) = _ => destruct e end; cbn [onF]; rewrite ended_rs; apply IH).
  rewrite early_rs, declare_rs. destruct (s5_declare F w b (decl_seq w b r v) v (s5_early P F r v)); cbn [onF]; apply IH. Qed.
Lemma walk_rs : forall P dt c, blind c -> forall st, ws_blind (walk_s P dt c) st.
Proof. intros P dt c H. apply (stmt_ind_l (ws_blind (walk_s P dt c))). intro x. unfold ws_blind.
  destruct x; try (intros; reflexivity).
  - intros Ka Kb b0 s F w. cbn [walk_s]. rewrite (@list_rs P dt c _ H _ Ka).
    match goal with |- (let '(_,_) := (let '(_,_) := onF _ ?e in _) in _) = _ => destruct e as [G w1] end. cbn [onF].
    rewrite (@list_rs P dt c _ H _ Kb).
    match goal with |- context [walk_list P dt c (walk_s P dt c) b ?i [] ?G0 ?u] => destruct (walk_list P dt c (walk_s P dt c) b i [] G0 u) end. cbn [onF]. reflexivity.
  - intros K b0 s F w. cbn [walk_s]. rewrite (@list_rs P dt c _ H _ K).
    match goal with |- context [onF s ?e] => destruct e as [G w1] end. cbn [onF]. reflexivity.
  - intros K b0 s F w. cbn [walk_s]. rewrite (@list_rs P dt c _ H _ K).
    match goal with |- (let '(_,_) := onF _ ?e in _) = _ => destruct e as [G w1] end. cbn [onF]. reflexivity.
  - intros K b0 s F w. cbn [walk_s]. rewrite (@list_rs P dt c _ H _ K).
    match goal with |- context [onF s ?e] => destruct e as [G w1] end. cbn [onF]. reflexivity. Qed.
Lemma params_rs : forall P g b s F w, declare_params P g b (rs s F) w = onF s (declare_params P g b F w).
Proof. intros P g b s F w. unfold declare_params. generalize (params g). intro l. revert F w.
  induction l as [|p r IH]; intros F w; [reflexivity|]. cbn [fold_left]. rewrite early_rs, declare_rs.
  destruct (s5_declare F w b (bs (blook w b) - 1) (fst p) (s5_early P F (body g) (fst p))) as [G w1]. cbn [onF].
  change (fr_def (rs s G) (fst p)) with (rs s (fr_def G (fst p))). apply IH. Qed.
Lemma stack_free : forall P dt d d' s s' g, facts_at P dt st_sig d s g = facts_at P dt st_sig d' s' g.
Proof. intros P dt d d' s s' g.
  assert (E : forall d t, facts_at P dt st_sig d t g = facts_at P dt st_sig d [] g).
  { clear d d' s s'. intros d t. unfold facts_at. cbv zeta. change (new_fr P g 0 (Some HRet) t (0,0)) with (rs t (new_fr P g 0 (Some HRet) [] (0,0))).
    rewrite params_rs. destruct (declare_params P g 0 (new_fr P g 0 (Some HRet) [] (0,0)) _) as [F w]. cbn [onF].
    change (vnodes (rs t F)) with (vnodes F). unfold walk_body.
    rewrite (@list_rs P dt (call_s P dt st_sig d) (walk_s P dt (call_s P dt st_sig d))).
    - match goal with |- context [onF t ?e] => destruct e as [G w1] end. reflexivity.
    - apply blind_call.
    - apply Forall_forall. intros x _. apply walk_rs, blind_call. }
  rewrite (E d s), (E d' s'). unfold facts_at. cbv zeta. destruct (declare_params _ _ _ _ _) as [F w].
  rewrite (walk_body_ext P dt (c1 := call_s P dt st_sig d) (c2 := call_s P dt st_sig d')); [reflexivity|].
  intros F0 w0 v g0 args b. destruct d, d'; reflexivity. Qed.

(* ---------- reachability is closed under calls ---------- *)
Definition weight (P:prog) (seen:list nat) : nat :=
  fold_right (fun g n => (if smem_ (fname g) seen then 0 else length (fn_calls g)) + n) 0 P.
Lemma smem_In : forall x l, smem_ x l = true <-> In x l.
Proof. intros. unfold smem_. rewrite existsb_exists. split.
  - intros (y & H & E). apply Nat.eqb_eq in E. subst. exact H.
  - intro H. exists x. split; [exact H|apply Nat.eqb_refl]. Qed.
Lemma weight_mono : forall P s g, weight P (s ++ [g]) <= weight P s.
Proof. intros P s g. induction P as [|h r IH]; cbn [weight fold_right]; [lia|]. fold (weight r (s ++ [g])) (weight r s).
  destruct (smem_ (fname h) s) eqn:E.
  - assert (smem_ (fname h) (s ++ [g]) = true) as ->; [|lia]. apply smem_In, in_app_iff. left. apply smem_In. exact E.
  - destruct (smem_ (fname h) (s ++ [g])); lia. Qed.
Lemma weight_step : forall P s g h, find_fn P g = Some h -> smem_ g s = false -> weight P (s ++ [g]) + length (fn_calls h) <= weight P s.
Proof. intros P s g h. induction P as [|k r IH]; intros F N; [discriminate F|]. cbn [find_fn find] in F. cbn [weight fold_right].
  fold (weight r (s ++ [g])) (weight r s). destruct (Nat.eqb (fname k) g) eqn:E.
  - injection F as <-. apply Nat.eqb_eq in E. rewrite E, N.
    assert (smem_ g (s ++ [g]) = true) as -> by (apply smem_In, in_app_iff; right; left; reflexivity). pose proof (weight_mono r s g). lia.
  - specialize (IH F N). destruct (smem_ (fname k) s) eqn:Q.
    + assert (smem_ (fname k) (s ++ [g]) = true) as -> by (apply smem_In, in_app_iff; left; apply smem_In; exact Q). lia.
    + destruct (smem_ (fname k) (s ++ [g])); lia. Qed.
Definition closed_but (P:prog) (seen todo:list nat) : Prop :=
  forall n h m, In n seen -> find_fn P n = Some h -> In m (fn_calls h) -> In m seen \/ In m todo.
Lemma reach_closed : forall P fuel seen todo, length todo + weight P seen < fuel -> closed_but P seen todo ->
  let out := reach_fns P fuel seen todo in
  (forall x, In x seen \/ In x todo -> In x out) /\ closed_but P out [].
Proof. intros P. induction fuel as [|f IH]; intros seen todo L C; [lia|]. cbn [reach_fns]. destruct todo as [|g r].
  - cbv zeta. split; [intros x [H|[]]; exact H|exact C].
  - destruct (smem_ g seen) eqn:M.
    + apply smem_In in M. destruct (IH seen r) as [I1 I2].
      * cbn [length] in L. lia.
      * intros n h m Hn Hf Hm. destruct (C _ _ _ Hn Hf Hm) as [H|[<-|H]]; auto.
      * split; [|exact I2]. intros x [H|[<-|H]]; apply I1; auto.
    + set (cs := match find_fn P g with Some h => fn_calls h | None => [] end). destruct (IH (seen ++ [g]) (r ++ cs)) as [I1 I2].
      * rewrite length_app. cbn [length] in L. unfold cs. destruct (find_fn P g) as [h|] eqn:E.
        -- pose proof (@weight_step P seen g h E M). lia.
        -- pose proof (weight_mono P seen g). cbn [length]. lia.
      * intros n h m Hn Hf Hm. apply in_app_iff in Hn as [Hn|[<-|[]]].
        -- destruct (C _ _ _ Hn Hf Hm) as [H|[<-|H]]; [left|left|right]; apply in_app_iff; [left; exact H|right; left; reflexivity|left; exact H].
        -- right. apply in_app_iff. right. unfold cs. rewrite Hf. exact Hm.
      * split; [|exact I2]. intros x [H|[<-|H]]; apply I1.
        -- left. apply in_app_iff. left. exact H.
        -- left. apply in_app_iff. right. left. reflexivity.
        -- right. apply in_app_iff. left. exact H. Qed.
Lemma reach_least : forall P (Q:nat -> Prop),
  (forall n h m, Q n -> find_fn P n = Some h -> In m (fn_calls h) -> Q m) ->
  forall fuel seen todo, (forall x, In x seen \/ In x todo -> Q x) -> forall x, In x (reach_fns P fuel seen todo) -> Q x.
Proof. intros P Q C. induction fuel as [|f IH]; intros seen todo H x; cbn [reach_fns]; [intro I; apply H; left; exact I|].
  destruct todo as [|g r]; [intro I; apply H; left; exact I|]. destruct (smem_ g seen).
  - apply IH. intros y [I|I]; apply H; [left; exact I|right; right; exact I].
  - apply IH. intros y [I|I].
    + apply in_app_iff in I as [I|[<-|[]]]; apply H; [left; exact I|right; left; reflexivity].
    + apply in_app_iff in I as [I|I]; [apply H; right; right; exact I|].
      destruct (find_fn P g) as [h|] eqn:E; [|destruct I]. apply (C g h); [apply H; right; left; reflexivity|exact E|exact I]. Qed.
Lemma weight_total : forall P, weight P [] = call_count P.
Proof. induction P as [|g r IH]; [reflexivity|]. change (length (fn_calls g) + weight r [] = length (fn_calls g) + call_count r). rewrite IH. reflexivity. Qed.
Lemma reachable_closed : forall P e, In e (reachable P e) /\
  (forall n h m, In n (reachable P e) -> find_fn P n = Some h -> In m (fn_calls h) -> In m (reachable P e)).
Proof. intros P e. destruct P as [|g0 P0].
  { unfold reachable. cbn. destruct (Nat.eqb e e) eqn:Q; (split; [left; reflexivity|intros n h m _ Hf; discriminate Hf]). }
  set (P := g0 :: P0). unfold reachable. destruct (@reach_closed P (S (length P + call_count P + length P)) [] [e]) as [A B].
  - cbn [length]. rewrite weight_total. unfold P. cbn [length]. lia.
  - intros n h m [].
  - split; [apply A; right; left; reflexivity|]. intros n h m Hn Hf Hm. destruct (B _ _ _ Hn Hf Hm) as [H|[]]; exact H. Qed.
Lemma reachable_sub : forall P e k, In k (reachable P e) -> forall n, In n (reachable P k) -> In n (reachable P e).
Proof. intros P e k Hk n. unfold reachable at 1.
  apply (@reach_least P (fun x => In x (reachable P e))).
  - intros a h m Ha Hf Hm. exact (proj2 (reachable_closed P e) a h m Ha Hf Hm).
  - intros x [[]|[<-|[]]]. exact Hk. Qed.
Lemma kept_reached : forall P e d stack g, (forall m, In m (fn_calls g) -> In m (reachable P e)) ->
  forall k, In k (kept P d stack g) -> In k (reachable P e).
Proof. intros P e. induction d as [|d IH]; intros stack g C k; cbn [kept]; [apply C|]. intro H. apply in_flat_map in H as (n & Hn & H).
  destruct (smem_ n stack); [destruct H as [<-|[]]; apply C; exact Hn|]. destruct (find_fn P n) as [h|] eqn:E; [|destruct H].
  apply (IH (n :: stack) h); [|exact H]. intros m Hm. exact (proj2 (reachable_closed P e) n h m (C n Hn) E Hm). Qed.

(* ---------- the induction on the depth ---------- *)
Section Depth.
  Variables (P:prog) (dt:nat -> bool) (entry:nat).
  Let Q := res_prog P.
  (** every body reached, unfolded to depth [d] with any stack, meets (7),(8) and, where it has a signature, (11) *)
  Definition ok_depth (stop:stop_t) (d:nat) : Prop := forall n g stack, In n (reachable Q entry) -> find_fn Q n = Some g ->
    let '(w,Ar,R) := facts_at Q dt stop d stack g in s7_s8_ok w /\ (n <> entry -> s11_routes_ok g w Ar R).
End Depth.

(* ---------- witnesses, the part about positions: a hold is judged through a witness in facts that are accepted ---------- *)
(** the lifetime [c] of [w0] covers at least what the lifetime [c'] of [wi] does, as far as the hold [h] can tell.  No position of one is named in the
    other: only order, and only at the places where (6)-(8) look *)
Definition relevant (wi:facts) (h:hold) : Prop := exists i a, nth_error (fA wi) i = Some a /\ may_disturb h a.
Record dom (wi w0:facts) (h:hold) (c c':cover) : Prop := mkDom {
  dom_reach : forall i a, nth_error (fA wi) i = Some a -> may_disturb h a -> reaches (fst (cov_end wi c')) (apos a) = true ->
              reaches (fst (cov_end w0 c)) (apos a) = true;
  dom_born : forall bo so, hborn h = Some (bo,so) -> later (cov_end wi c') (Some (be (blook wi bo)), Some so) = true ->
             later (cov_end w0 c) (Some (be (blook w0 bo)), Some so) = true;
  dom_loop : relevant wi h -> forall b, In b (blocks_of wi (hblk h)) -> bloop (blook wi b) = true -> born_within wi h b = false ->
             (cov_lo c' < bs (blook wi b) \/ reaches (fst (cov_end wi c')) (S (be (blook wi b))) = true) ->
             (cov_lo c < bs (blook w0 b) \/ reaches (fst (cov_end w0 c)) (S (be (blook w0 b))) = true);
  dom_dtor : forall i a o, nth_error (fA wi) i = Some a -> may_disturb h a -> alook_ (fend wi) i = Some o ->
             later (Some (be (blook w0 (fst o))), Some (snd o)) (cov_end w0 c) = true ->
             later (Some (be (blook wi (fst o))), Some (snd o)) (cov_end wi c') = true;
  dom_lo : forall i a, nth_error (fA wi) i = Some a -> may_disturb h a -> cov_lo c' <= apos a -> reaches (fst (cov_end wi c')) (apos a) = true ->
              cov_lo c <= apos a }.
(** [h0] of [w0] witnesses [h] of [wi].  Accesses are matched only where they can disturb; blocks only where the hold can be carried *)
Record witness (wi w0:facts) (h h0:hold) : Prop := mkWit {
  wit_in : In h0 (fH w0);
  wit_pos : hpos h0 = hpos h;
  wit_locus : hbase h0 = hbase h /\ hpath h0 = hpath h /\ htr h0 = htr h;
  wit_node : hnode h0 = hnode h;
  wit_born : hborn h0 = hborn h;
  wit_way : forall r, In r (falt w0) -> In r (falt wi);
  wit_leads : forall i a, nth_error (fA wi) i = Some a -> may_disturb h a -> leads wi (hpos h) (apos a) -> leads w0 (hpos h) (apos a);
  wit_lap : relevant wi h -> forall b, In b (blocks_of wi (hblk h)) -> bloop (blook wi b) = true -> born_within wi h b = false ->
     leads wi (hpos h) (be (blook wi b)) -> ~ left wi (be (blook wi b)) -> leads w0 (hpos h) (be (blook wi b));
  wit_access : forall i a, nth_error (fA wi) i = Some a -> may_disturb h a ->
     exists i0, nth_error (fA w0) i0 = Some a /\ (hown h < i -> hown h0 < i0) /\ alook_ (fend w0) i0 = alook_ (fend wi) i;
  wit_cover : forall c', dep_cover wi (hnode h) c' -> exists c, dep_cover w0 (hnode h) c /\ dom wi w0 h c c';
  wit_carried : relevant wi h -> forall b, In b (blocks_of wi (hblk h)) -> bloop (blook wi b) = true -> born_within wi h b = false ->
     In b (blocks_of w0 (hblk h0)) /\ bloop (blook w0 b) = true /\ born_within w0 h0 b = false /\
     bs (blook w0 b) = bs (blook wi b) /\ be (blook w0 b) = be (blook wi b) }.

Section Witness.
  Variables (wi w0:facts) (h h0:hold).
  Hypothesis K : witness wi w0 h h0.
  Lemma wit_dep : forall c', dep_cover wi (hnode h) c' -> exists c, dep_cover w0 (hnode h0) c /\ dom wi w0 h c c'.
  Proof. intros c' H. rewrite (wit_node K). exact (wit_cover K H). Qed.
  Lemma carried_w : relevant wi h -> forall b, s6_carried wi h b -> s6_carried w0 h0 b /\ bs (blook w0 b) = bs (blook wi b) /\ be (blook w0 b) = be (blook wi b).
  Proof. intros Rl b (I & L & N & Nb & Nl & c' & Hc & R). destruct (wit_carried K Rl I L N) as (I0 & L0 & N0 & Es & Ee).
    destruct (wit_dep Hc) as (c & Hc0 & D). split; [|split; assumption].
    split; [exact I0|]. split; [exact L0|]. split; [exact N0|].
    split; [rewrite (wit_pos K), Ee; exact (wit_lap K Rl I L N Nb Nl)|]. split; [rewrite Ee; intro Z; apply Nl; destruct Z as [Z|(f & l & Z)]; [left; exact (wit_way K _ Z)|right; exists f, l; exact (wit_way K _ Z)]|]. exists c. split; [exact Hc0|]. exact (dom_loop D Rl I L N R). Qed.
  Lemma holds_w : forall i a, nth_error (fA wi) i = Some a -> may_disturb h a -> holds_at wi h (apos a) -> holds_at w0 h0 (apos a).
  Proof. intros i a Ha M (c' & Hc & L & R). destruct (wit_dep Hc) as (c & Hc0 & D). exists c. split; [exact Hc0|].
    split; [exact (dom_lo D i Ha M L R)|exact (dom_reach D i Ha M R)]. Qed.
  Lemma used_w : forall i a, nth_error (fA wi) i = Some a -> may_disturb h a -> still_used wi h (apos a) -> still_used w0 h0 (apos a).
  Proof. intros i a Ha M [[[L R] Na]|(b & C & B)].
    - left. split; [|rewrite (wit_pos K); exact (wit_leads K i Ha M Na)].
      split; [rewrite (wit_pos K); exact L|]. destruct R as [R|R]; [left; rewrite (wit_pos K); exact R|right].
      exact (holds_w i Ha M R).
    - right. assert (Rl : relevant wi h) by (exists i, a; split; assumption). destruct (carried_w Rl C) as (C0 & Es & Ee). exists b. split; [exact C0|]. destruct B as [B Hb].
      split; [rewrite Es, Ee; exact B|exact (holds_w i Ha M Hb)]. Qed.
  Lemma dangles_w : dangles wi h -> dangles w0 h0.
  Proof. unfold dangles. rewrite (wit_born K). destruct (hborn h) as [[bo so]|] eqn:B; [|trivial]. intros [N [Ns (c' & Hc & R)]].
    destruct (wit_locus K) as (_ & P & _). rewrite P. split; [exact N|]. split; [intro Q; exact (Ns (wit_way K _ Q))|]. destruct (wit_dep Hc) as (c & Hc0 & D).
    exists c. split; [exact Hc0|exact (dom_born D B R)]. Qed.
  Lemma disturbs_w : forall i a, nth_error (fA wi) i = Some a -> disturbs wi h i a ->
    exists i0, nth_error (fA w0) i0 = Some a /\ disturbs w0 h0 i0 a.
  Proof. intros i a Ha H. pose proof (disturbs_needs H) as M. destruct H as (O & U & Own & St & E).
    destruct (wit_access K i Ha M) as (i0 & Ha0 & Ho & Ef). exists i0. split; [exact Ha0|].
    destruct (wit_locus K) as (Lb & Lp & Lx). split; [rewrite Lb, Lp; exact O|]. split; [exact (used_w i Ha M U)|]. split.
    - destruct Own as [Own|(b & C)]; [left; exact (Ho Own)|right; exists b; apply carried_w; [exists i, a; split; assumption|exact C]].
    - split; [rewrite Lx; exact St|]. intros o Fo En. rewrite Ef in Fo. apply (E o Fo). intros c' Hc.
      destruct (wit_dep Hc) as (c & Hc0 & D). exact (dom_dtor D i Ha M Fo (En c Hc0)). Qed.
  Theorem witness_ok : s7_s8_ok w0 -> ~ dangles wi h /\ forall i a, nth_error (fA wi) i = Some a -> ~ disturbs wi h i a.
  Proof. intros [_ H]. destruct (H h0 (wit_in K)) as [Nd Nx]. split.
    - intro D. exact (Nd (dangles_w D)).
    - intros i a Ha D. destruct (disturbs_w Ha D) as (i0 & Ha0 & D0). exact (Nx i0 a Ha0 D0). Qed.
End Witness.

(* ====================================================================================================================================
   The intermediate judgement K: calls judged by signature, the counters (positions, blocks, frames, access indices) advanced as if the call had
   been unfolded.  No position map is needed between K and the unfolding: what they share has the same names and places.
   ==================================================================================================================================== *)
(** a call in three parts: the arguments; the middle (the routes, or the callee pasted); the result *)
Definition call_A (F:frame) (w:facts) (h:fn) (args:list nat) : list (nat*hid) :=
  map (fun pa => (fst (fst pa), HArg (ffid F) (fcall F) (fst (fst pa)))) (filter (fun pa => holder_ (snd (fst pa))) (combine (params h) args)).
Definition call_R (F:frame) (w:facts) : hid := HRes (ffid F) (fcall F).
Definition call_pre (F:frame) (w:facts) (h:fn) (args:list nat) (b:nat) : facts :=
  let t := fpos w in
  let pa := combine (params h) args in
  let xs := map snd (filter (fun pa => isx F (snd pa) && (Nat.ltb 1 (count_ (snd pa) args) || moves_ty (vtype F (snd pa)) (Some (snd (fst pa))))) pa) in
  let w := if nodup_b xs then w else with_bad w in
  fold_left (fun w pa =>
                 let '((p,pt),a) := pa in
                 let ha := HArg (ffid F) (fcall F) p in
                 let w := s9_moveread F w a (Some pt) in
                 let w := with_C (mkC ha t (inr (Some t)) None) w in
                 s3_put F w a (Some pt) (V ha 0) b) pa w.
Definition call_routes (h:fn) (A:list (nat*hid)) (R:hid) : list edge := s10_routes (s12_routes h) A R.
Definition call_paste (P:prog) (dt:nat -> bool) (stop:stop_t) (d:nat) (F:frame) (A:list (nat*hid)) (R:hid) (h:fn) (g b:nat) (w:facts) : facts :=
  let w := new_frame w in
  let i := fnblk w in
  let w := open_blk (Some b) false (fpos w) w in
  let G := new_fr P h (fnf w) (Some R) (g :: fstack F) (i, pred (fpos w)) in
  let '(G, w) := declare_params P h i G w in
  let w := fold_left (fun w p => match alook_ A (fst p) with Some ha => with_E (s3_copy (nodes ha) (vnodes G (fst p))) w | None => w end) (params h) w in
  let '(G, w) := walk_body P dt (call_s P dt stop d) (body h) i (map fst (params h)) G w in
  let w := close_blk i w in with_alt (Catch i (ffid G) None (fpos w)) w.
Definition call_post (F:frame) (w:facts) (t:nat) (R:hid) (h:fn) (dsts:list nat) : frame * facts :=
  let w := tickw w in
  let w := with_C (mkC R t (inr (Some (fpos w))) None) w in
  fold_left (recv_one R) dsts (fr_call F, w).
(** the two judgements of [Rule.call_f] are these parts (a check that the parts are the rule's) *)
Lemma call_f_sig : forall P dt d F w v g args b h, find_fn P g = Some h ->
  call_s P dt st_sig d F w v g args b =
  call_post F (with_E (call_routes h (call_A F w h args) (call_R F w)) (call_pre F w h args b)) (fpos w) (call_R F w) h v.
Proof. intros P dt d F w v g args b h E. destruct d; cbn [call_s]; rewrite E; reflexivity. Qed.
Lemma call_f_unf : forall P dt stop d F w v g args b h, find_fn P g = Some h ->
  call_s P dt stop (S d) F w v g args b =
  call_post F (if stop g (fstack F) then with_E (call_routes h (call_A F w h args) (call_R F w)) (call_pre F w h args b)
               else call_paste P dt stop d F (call_A F w h args) (call_R F w) h g b (call_pre F w h args b)) (fpos w) (call_R F w) h v.
Proof. intros P dt stop d F w v g args b h E. cbn [call_s]. rewrite E. destruct (stop g (fstack F)); reflexivity. Qed.

(** an access that overlaps the locus of nothing: it holds the place of an access of a callee *)
Definition dummy (f:nat) : access := mkA 0 (BObj f 999) [] MR.      (* 999 names a static object: no hold has this base *)
(** one unfolded call of the body, placed where it is called: [iw] what the callee adds (its accesses behind as many dummies as the caller has, so that
    indices agree), [ipre] the lifetimes it has when judged alone (immortal, result, arguments: for ever), [ihost], [iA], [iR] its interface; [iat] the position of the call *)
Record inst := mkI { iat : nat; iw : facts; ipre : list cover; ihost : fn; iA : list (nat*hid); iR : hid }.
Definition with_pre (x:inst) : facts :=
  mkF (fpos (iw x)) (fnf (iw x)) (fnblk (iw x)) (fblk (iw x)) (fE_ (iw x)) (ipre x ++ fC (iw x)) (fA (iw x)) (fH (iw x)) (fend (iw x)) (fbad (iw x)) (falt (iw x)).
Definition strip (w:facts) : facts := mkF (fpos w) (fnf w) (fnblk w) [] [] [] (repeat (dummy (S (fnf w))) (length (fA w))) [] [] false [].
Definition forever (t:nat) (h:hid) : cover := mkC h t (inr None) None.
Definition place (P:prog) (dt:nat -> bool) (stop:stop_t) (d:nat) (F:frame) (A:list (nat*hid)) (R:hid) (h:fn) (g b:nat) (w1:facts) : inst :=
  mkI (fpos w1) (call_paste P dt stop d F A R h g b (strip w1)) (forever (pred (fpos w1)) HStat :: forever (pred (fpos w1)) R :: map (fun pa => forever (pred (fpos w1)) (snd pa)) A) h A R.
(** K's middle: the routes, the counters of the pasted callee *)
Definition skip (wk wp:facts) : facts :=
  mkF (fpos wp) (fnf wp) (fnblk wp) (fblk wk) (fE_ wk) (fC wk)
      (fA wk ++ repeat (dummy (S (fnf wk))) (length (fA wp) - length (fA wk))) (fH wk) (fend wk) (fbad wk) (falt wk).
(** a call that reports what it placed *)
Definition callerL := frame -> facts -> list nat -> nat -> list nat -> nat -> (frame * facts) * list inst.
Definition call_K (P:prog) (dt:nat -> bool) (stop:stop_t) (d:nat) : callerL := fun F w v g args b =>
  match find_fn P g with
  | None => ((F, with_bad w), [])
  | Some h =>
    let A := call_A F w h args in let R := call_R F w in
    let w1 := call_pre F w h args b in
    let wk := with_E (call_routes h A R) w1 in
    if stop g (fstack F) then (call_post F wk (fpos w) R h v, [])
    else (call_post F (skip wk (call_paste P dt stop d F A R h g b w1)) (fpos w) R h v, [place P dt stop d F A R h g b w1])
  end.

(** the walk of Rule.v, with the reports collected: the same clauses as [walk_list], [walk_s] *)
Definition walk_list_L (P:prog) (dt:nat -> bool) (call:callerL) (ws:stmt -> nat -> frame -> facts -> list inst -> (frame * facts) * list inst) :=
  fix go (l:list stmt) (b:nat) (decls:list nat) (F:frame) (w:facts) (L:list inst) {struct l} : (frame * facts) * list inst :=
    match l with
    | [] => ((F, w), L)
    | SDecl v _ :: r =>
        let '(F, w) := s5_declare F w b (decl_seq w b r v) v (s5_early P F r v) in
        go r b (v :: decls) F w L
    | st :: r =>
        if compound st then
          let '((F, w), L) := ws st b F w L in
          go r b decls F (s5_ended P F w b st r decls) L
        else
          let w := s5_ended P F (tickw w) b st r decls in
          match st with
          | SCall v g args => let '((F, w), L1) := call F w v g args b in go r b decls F w (L ++ L1)
          | _ => let '(F, w) := s_leaf dt (fun F w _ _ _ _ => (F, w)) st r b F w in go r b decls F w L
          end
    end.
Fixpoint walk_s_L (P:prog) (dt:nat -> bool) (call:callerL) (st:stmt) (b:nat) (F:frame) (w:facts) (L:list inst) {struct st} : (frame * facts) * list inst :=
  let sub (lp:bool) (l:list stmt) (F:frame) (w:facts) (L:list inst) : (frame * facts) * list inst :=
    let i := fnblk w in
    let w := open_blk (Some b) lp (S (fpos w)) w in
    let '((F, w), L) := walk_list_L P dt call (walk_s_L P dt call) l i [] F w L in
    ((F, close_blk i w), L) in
  match st with
  | SIf x y => let p := fpos w in let '((F, w), L) := sub false x F w L in
               let q := fpos w in let '((F, w), L) := sub false y F w L in ((F, with_alt (Also p q) (with_alt (Goto (pred q) (fpos w)) w)), L)
  | SLoop c => let p := fpos w in let '((F, w), L) := sub true c F w L in ((F, with_alt (Also p (fpos w)) w), L)
  | SBlk c => sub false c F w L
  | SLab m c => let j := fnblk w in let '((F, w), L) := sub false c F w L in ((F, with_alt (Catch j (ffid F) (Some m) (fpos w)) w), L)
  | _ => ((F, with_bad w), L)
  end.
(** the body [g] judged by K at depth [d] with the stack [S0]: its facts, interface, and the calls placed *)
Definition facts_K (P:prog) (dt:nat -> bool) (stop:stop_t) (d:nat) (S0:list nat) (g:fn) : (facts * list (nat*hid) * hid) * list inst :=
  let R := HRet in
  let w := open_blk None false 1 facts0 in
  let w := with_C (mkC R 0 (inr None) None) (with_C (mkC HStat 0 (inr None) None) w) in
  let F := new_fr P g 0 (Some R) S0 (0,0) in
  let '(F, w) := declare_params P g 0 F w in
  let A := map (fun p => (fst p, HArg 0 0 (fst p))) (filter (fun p => holder_ (snd p)) (params g)) in
  let w := fold_left (fun w pa => let w := with_C (mkC (snd pa) 0 (inr None) None) w in
                                  with_E (s3_copy (nodes (snd pa)) (vnodes F (fst pa))) w) A w in
  let '((F, w), L) := walk_list_L P dt (call_K P dt stop d) (walk_s_L P dt (call_K P dt stop d)) (body g) 0 (map fst (params g)) F w [] in
  ((close_blk 0 w, A, R), L).

(** the unfolding is K without the routes of the placed calls, plus what they placed: the same names, positions, blocks, access indices *)
Definition in_some {X} (f:inst -> list X) (L:list inst) (x:X) : Prop := exists i, In i L /\ In x (f i).
Definition gam (x:inst) : list edge := call_routes (ihost x) (iA x) (iR x).
Record split (wi wk:facts) (L:list inst) : Prop := mkSplit {
  sp_bad : fbad wi = fbad wk || existsb (fun x => fbad (iw x)) L;
  sp_count : fpos wi = fpos wk /\ fnblk wi = fnblk wk /\ length (fA wi) = length (fA wk);
  sp_acc : forall i a, nth_error (fA wi) i = Some a -> nth_error (fA wk) i = Some a \/ exists x, In x L /\ nth_error (fA (iw x)) i = Some a;
  sp_hold : forall h, In h (fH wi) <-> In h (fH wk) \/ in_some (fun x => fH (iw x)) L h;
  sp_cov : forall c, In c (fC wi) <-> In c (fC wk) \/ in_some (fun x => fC (iw x)) L c;
  sp_edge_i : forall e, In e (fE_ wi) <-> (In e (fE_ wi) /\ In e (fE_ wk)) \/ in_some (fun x => fE_ (iw x)) L e;
  sp_edge_k : forall e, In e (fE_ wk) <-> (In e (fE_ wi) /\ In e (fE_ wk)) \/ in_some gam L e;
  sp_blk : forall x k bl, In x L -> alook_ (fblk (iw x)) k = Some bl -> blook wi k = bl;
  sp_blk_k : forall k, (forall x, In x L -> alook_ (fblk (iw x)) k = None) -> blook wi k = blook wk k;
  sp_end : forall i o, alook_ (fend wi) i = Some o <-> alook_ (fend wk) i = Some o \/ exists x, In x L /\ alook_ (fend (iw x)) i = Some o ;
  sp_alt : forall r, In r (falt wi) <-> In r (falt wk) \/ in_some (fun x => falt (iw x)) L r }.

(* ====================================================================================================================================
   The relational walk lemma.  Two states of the walk, [x] (first walk) and [y] with its log [L] (second), related by [R]: if every action on the
   facts preserves [R], and the two ways of running a call do, then the walk does.
   ==================================================================================================================================== *)
Definition has (w:facts) (k:nat) : Prop := alook_ (fblk w) k <> None.
Definition grows (y y':facts) : Prop := length (fA y) <= length (fA y') /\ forall k, has y k -> has y' k.
Definition plain (c:caller) : callerL := fun F w v g args b => (c F w v g args b, []).
Lemma grows_refl : forall y, grows y y. Proof. intro y. split; [lia|auto]. Qed.
Lemma grows_trans : forall a b c, grows a b -> grows b c -> grows a c.
Proof. intros a b c [L1 H1] [L2 H2]. split; [lia|auto]. Qed.
Lemma has_add : forall (l:list (nat*blk)) j bl k, alook_ l k <> None -> alook_ ((j,bl) :: l) k <> None.
Proof. intros l j bl k H. unfold alook_ in *. cbn [find fst]. destruct (Nat.eqb j k); [discriminate|exact H]. Qed.
Lemma has_new : forall (l:list (nat*blk)) j bl, alook_ ((j,bl) :: l) j <> None.
Proof. intros. unfold alook_. cbn [find fst]. rewrite Nat.eqb_refl. discriminate. Qed.
Lemma resolve_w : forall F w w' pl, s4_resolve F w pl = s4_resolve F w' pl.
Proof. intros F w w'. induction pl as [o p|v p|c IH p]; [reflexivity|reflexivity|]. cbn [s4_resolve]. rewrite IH. reflexivity. Qed.

Section Rel.
  Variables (P:prog) (dt:nat -> bool) (R:facts -> facts -> list inst -> Prop).
  Hypothesis r_read : forall x y L, R x y L -> fpos x = fpos y /\ fnf x = fnf y /\ fnblk x = fnblk y /\ length (fA x) = length (fA y).
  Hypothesis r_blk : forall x y L b, R x y L -> has y b -> blook x b = blook y b.
  Hypothesis r_E : forall x y L e, R x y L -> R (with_E e x) (with_E e y) L.
  Hypothesis r_C : forall x y L c, R x y L -> R (with_C c x) (with_C c y) L.
  Hypothesis r_A : forall x y L a, R x y L -> R (with_A a x) (with_A a y) L.
  Hypothesis r_H : forall x y L h, R x y L -> R (with_H h x) (with_H h y) L.
  Hypothesis r_bad : forall x y L, R x y L -> R (with_bad x) (with_bad y) L.
  Hypothesis r_tick : forall x y L, R x y L -> R (tickw x) (tickw y) L.
  Hypothesis r_new : forall x y L, R x y L -> R (new_frame x) (new_frame y) L.
  Hypothesis r_open : forall x y L p l s, R x y L -> R (open_blk p l s x) (open_blk p l s y) L.
  Hypothesis r_close : forall x y L i, R x y L -> has y i -> R (close_blk i x) (close_blk i y) L.
  Hypothesis r_alt : forall x y L r, R x y L -> R (with_alt r x) (with_alt r y) L.

  Definition Q (x y:facts) (L:list inst) (y0:facts) : Prop := R x y L /\ grows y0 y.
  Lemma q_read : forall x y L y0, Q x y L y0 -> fpos x = fpos y /\ fnf x = fnf y /\ fnblk x = fnblk y /\ length (fA x) = length (fA y).
  Proof. intros x y L y0 [H _]. exact (r_read H). Qed.
  Lemma q_blk : forall x y L y0 b, Q x y L y0 -> has y b -> blook x b = blook y b.
  Proof. intros x y L y0 b [H _] Hb. eapply r_blk; eassumption. Qed.
  Ltac grow G := split; [|eapply grows_trans; [exact G|split; [|]]].
  Lemma q_E : forall x y L y0 e, Q x y L y0 -> Q (with_E e x) (with_E e y) L y0.
  Proof. intros x y L y0 e [H G]. grow G; [apply r_E; exact H|cbn; lia|auto]. Qed.
  Lemma q_C : forall x y L y0 c, Q x y L y0 -> Q (with_C c x) (with_C c y) L y0.
  Proof. intros x y L y0 c [H G]. grow G; [apply r_C; exact H|cbn; lia|auto]. Qed.
  Lemma q_A : forall x y L y0 a, Q x y L y0 -> Q (with_A a x) (with_A a y) L y0.
  Proof. intros x y L y0 a [H G]. grow G; [apply r_A; exact H|cbn; rewrite length_app; lia|auto]. Qed.
  Lemma q_H : forall x y L y0 h, Q x y L y0 -> Q (with_H h x) (with_H h y) L y0.
  Proof. intros x y L y0 h [H G]. grow G; [apply r_H; exact H|cbn; lia|auto]. Qed.
  Lemma q_bad : forall x y L y0, Q x y L y0 -> Q (with_bad x) (with_bad y) L y0.
  Proof. intros x y L y0 [H G]. grow G; [apply r_bad; exact H|cbn; lia|auto]. Qed.
  Lemma q_tick : forall x y L y0, Q x y L y0 -> Q (tickw x) (tickw y) L y0.
  Proof. intros x y L y0 [H G]. grow G; [apply r_tick; exact H|cbn; lia|auto]. Qed.
  Lemma q_new : forall x y L y0, Q x y L y0 -> Q (new_frame x) (new_frame y) L y0.
  Proof. intros x y L y0 [H G]. grow G; [apply r_new; exact H|cbn; lia|auto]. Qed.
  Lemma q_open : forall x y L y0 p l s, Q x y L y0 -> Q (open_blk p l s x) (open_blk p l s y) L y0 /\ has (open_blk p l s y) (fnblk y).
  Proof. intros x y L y0 p l s [H G]. split; [|apply has_new]. grow G; [apply r_open; exact H|cbn; lia|intros k Hk; apply has_add; exact Hk]. Qed.
  Lemma q_close : forall x y L y0 i, Q x y L y0 -> has y i -> Q (close_blk i x) (close_blk i y) L y0.
  Proof. intros x y L y0 i [H G] Hi. grow G; [apply r_close; assumption|cbn; lia|intros k Hk; apply has_add; exact Hk]. Qed.

  Lemma q_alt : forall x y L y0 r, Q x y L y0 -> Q (with_alt r x) (with_alt r y) L y0.
  Proof. intros x y L y0 r [H G]. grow G; [apply r_alt; exact H|cbn; lia|auto]. Qed.
  Lemma q_define : forall F x y L y0 v, Q x y L y0 ->
    fst (s1_define F x v) = fst (s1_define F y v) /\ Q (snd (s1_define F x v)) (snd (s1_define F y v)) L y0.
  Proof. intros F x y L y0 v H. unfold s1_define. destruct (smem_ v (fdefd F)); cbn [fst snd]; (split; [reflexivity|]); [|exact H].
    unfold acc. rewrite (proj1 (q_read H)). apply q_A. exact H. Qed.
  Lemma q_moveread : forall F x y L y0 v d, Q x y L y0 -> Q (s9_moveread F x v d) (s9_moveread F y v d) L y0.
  Proof. intros F x y L y0 v d H. unfold s9_moveread, acc. rewrite (proj1 (q_read H)). apply q_A. exact H. Qed.
  Lemma q_acc : forall x y L y0 b p m, Q x y L y0 -> Q (acc x b p m) (acc y b p m) L y0.
  Proof. intros x y L y0 b p m H. unfold acc. rewrite (proj1 (q_read H)). apply q_A. exact H. Qed.
  Lemma q_hold : forall x y L y0 r p tr n b born own, Q x y L y0 -> Q (s4_hold x r p tr n b born own) (s4_hold y r p tr n b born own) L y0.
  Proof. intros x y L y0 r p tr n b born own H. unfold s4_hold. rewrite (proj1 (q_read H)). apply q_H. exact H. Qed.
  Lemma q_nacc : forall x y L y0, Q x y L y0 -> nacc x = nacc y.
  Proof. intros x y L y0 H. exact (proj2 (proj2 (proj2 (q_read H)))). Qed.
  Lemma q_decay : forall F x y L y0 v d n b, Q x y L y0 -> Q (s1_decay F x v d n b) (s1_decay F y v d n b) L y0.
  Proof. intros F x y L y0 v d n b H. unfold s1_decay. destruct (vtype F v) as [[| |[] ?]|]; try exact H;
    destruct d as [[| |[] ?]|]; try exact H; cbv zeta; rewrite (q_nacc H); change (born_var F x v) with (born_var F y v); apply q_hold, q_acc; exact H. Qed.
  Lemma q_put : forall F x y L y0 u d c b, Q x y L y0 -> Q (s3_put F x u d c b) (s3_put F y u d c b) L y0.
  Proof. intros. unfold s3_put. apply q_decay, q_E. assumption. Qed.
  Lemma q_reads : forall F x y L y0 pl, Q x y L y0 -> Q (s7_read_through F x pl) (s7_read_through F y pl) L y0.
  Proof. intros F x y L y0 pl H. unfold s7_read_through. cbv zeta. rewrite (resolve_w F x y).
    generalize (through_reads [] (rpath (s4_resolve F y pl))) (rbase (s4_resolve F y pl)). intros l b. revert x y H.
    induction l as [|q r IH]; intros x y H; [exact H|]. cbn [fold_left]. apply IH, q_acc. exact H. Qed.
  Lemma q_declare : forall F x y L y0 b s v e, Q x y L y0 -> has y b ->
    fst (s5_declare F x b s v e) = fst (s5_declare F y b s v e) /\ Q (snd (s5_declare F x b s v e)) (snd (s5_declare F y b s v e)) L y0.
  Proof. intros F x y L y0 b s v e H Hb. unfold s5_declare. cbn [fst snd]. split; [reflexivity|]. destruct e; [exact H|].
    rewrite (q_blk H Hb). apply q_C. exact H. Qed.
  Lemma q_ended : forall F b st r d x y L y0, Q x y L y0 -> has y b -> Q (s5_ended P F x b st r d) (s5_ended P F y b st r d) L y0.
  Proof. intros F b st r d. unfold s5_ended. induction d as [|v d IH]; intros x y L y0 H Hb; [exact H|]. cbn [fold_left].
    destruct (ends_here P F st r v); [|apply IH; assumption]. rewrite (q_blk H Hb), (proj1 (q_read H)). apply IH; [apply q_C; exact H|exact Hb]. Qed.
  Lemma q_decl_seq : forall x y L y0 b r v, Q x y L y0 -> has y b -> decl_seq x b r v = decl_seq y b r v.
  Proof. intros x y L y0 b r v H Hb. unfold decl_seq. exact (proj1 (q_read H)). Qed.

  Definition callQ (c1:caller) (c2:callerL) : Prop := forall F x y L y0 v g args b, Q x y L y0 -> has y b ->
    let '(G1,x') := c1 F x v g args b in let '((G2,y'),L1) := c2 F y v g args b in G1 = G2 /\ Q x' y' (L ++ L1) y0.

  Definition leafQ (p:frame * facts) (q:frame * facts) (L:list inst) (y0:facts) : Prop := fst p = fst q /\ Q (snd p) (snd q) L y0.
  Lemma leafQ_define : forall F x y L y0 v, Q x y L y0 -> leafQ (s1_define F x v) (s1_define F y v) L y0.
  Proof. intros. apply q_define. assumption. Qed.
  (** a reference expression, in the shape of [s_leaf] *)
  Definition refbody (tb:bool) (k:kd) (F:frame) (v:nat) (b:nat) (pl:Syntax.place) (rr:rplace) (w:facts) : frame * facts :=
    let w := if tb then with_bad w else w in
    let own := nacc w in
    let w := acc w (rbase rr) (rpath rr) (md_of k) in
    let '(F, w) := s1_define F w v in
    let w := with_E (s3_through (rthru rr) (V (vhid F v) 0)) w in
    let w := with_E (s3_copy (behind pl (rcont rr)) [V (vhid F v) 1; V (vhid F v) 2; V (vhid F v) 2]) w in let w := with_E (at_static pl (vnodes F v)) w in
    (F, s4_hold w (rbase rr) (rpath rr) k (V (vhid F v) 0) b (rborn rr) own).
  Lemma q_refbody : forall tb k F v b pl rr x y L y0, Q x y L y0 ->
    leafQ (refbody tb k F v b pl rr x) (refbody tb k F v b pl rr y) L y0.
  Proof. intros tb k F v b pl rr x y L y0 H. unfold refbody. cbv zeta.
    assert (H1 : Q (if tb then with_bad x else x) (if tb then with_bad y else y) L y0) by (destruct tb; [apply q_bad|]; exact H).
    set (x1 := if tb then with_bad x else x) in *. set (y1 := if tb then with_bad y else y) in *. clearbody x1 y1.
    rewrite (q_nacc H1). pose proof (q_acc (rbase rr) (rpath rr) (md_of k) H1) as H2.
    match goal with |- leafQ (let '(_,_) := s1_define F ?u v in _) (let '(_,_) := s1_define F ?u2 v in _) _ _ =>
      pose proof (@q_define F u u2 L y0 v H2) as [E D]; destruct (s1_define F u v) as [G1 x3], (s1_define F u2 v) as [G2 y3] end.
    cbn [fst snd] in E, D. subst G2. split; [reflexivity|]. apply q_hold, q_E, q_E, q_E. exact D. Qed.
  (** every statement but a call, whatever the function that runs calls *)
  Lemma q_leaf : forall c c' st rest b F x y L y0, (forall v g a, st <> SCall v g a) -> Q x y L y0 -> has y b ->
    leafQ (s_leaf dt c st rest b F x) (s_leaf dt c' st rest b F y) L y0.
  Proof. intros c c' st rest b F x y L y0 NC H Hb.
    destruct st as [v t|p|p|v k p|v u|v p|p u|u|v|v|v u|v s|v k r|md p|xa ya|la|lb|vs|ds g args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe]; cbn [s_leaf];
      try (split; [reflexivity|cbn [snd]; first [exact H|apply q_bad; exact H|rewrite (proj1 (q_read H)); apply q_alt; exact H]]); try (apply leafQ_define; exact H).
    - unfold note_obj. cbv zeta. rewrite (q_blk H Hb), (proj1 (q_read H)). split; [reflexivity|]. cbn [snd].
      match goal with |- Q (if ?c then ?a else _) (if _ then ?d else _) _ _ => assert (H1 : Q a d L y0) by (apply q_alt; destruct (gets_out rest); [exact H|apply q_alt; exact H]) end.
      destruct (existsb (kills_o v) rest); [exact H1|apply q_C; exact H1].
    - cbv zeta. rewrite (resolve_w F x y). split; [reflexivity|]. apply q_acc. exact H.
    - cbv zeta. rewrite (resolve_w F x y). split; [reflexivity|]. apply q_acc. exact H.
    - destruct k; try (apply leafQ_define, q_reads; exact H).
      all: cbv zeta; rewrite (resolve_w F x y); apply q_refbody; exact H.
    - cbv zeta. pose proof (@q_define F (s9_moveread F x u (vtype F v)) (s9_moveread F y u (vtype F v)) L y0 v (q_moveread F u _ H)) as [E D].
      destruct (s1_define F (s9_moveread F x u _) v) as [G1 x1], (s1_define F (s9_moveread F y u _) v) as [G2 y1]. cbn [fst snd] in *. subst G2.
      split; [reflexivity|]. apply q_put. exact D.
    - cbv zeta. rewrite (resolve_w F x y). set (rs_ := s4_resolve F y p).
      match goal with |- context [if ?c then with_bad x else x] =>
        assert (H0 : Q (if c then with_bad x else x) (if c then with_bad y else y) L y0) by (destruct c; [apply q_bad|]; exact H);
        set (xx := if c then with_bad x else x) in *; set (yy := if c then with_bad y else y) in *; clearbody xx yy end.
      set (md := if moves_ty _ _ then MV else MR).
      pose proof (@q_define F (acc xx (rbase rs_) (rpath rs_) md) (acc yy (rbase rs_) (rpath rs_) md) L y0 v (q_acc _ _ _ H0)) as [E D].
      destruct (s1_define F (acc xx (rbase rs_) (rpath rs_) md) v) as [G1 x1], (s1_define F (acc yy (rbase rs_) (rpath rs_) md) v) as [G2 y1]. cbn [fst snd] in *. subst G2.
      match goal with |- context [with_E ?e x1] => assert (D' : Q (with_E e x1) (with_E e y1) L y0) by (apply q_E; exact D) end.
      match goal with |- context [if ?t then _ else _] => destruct t end; [|split; [reflexivity|exact D']].
      split; [reflexivity|]. cbn [snd]. match goal with |- context [with_E ?e (with_E ?e0 x1)] => pose proof (q_E e D') as D2 end.
      rewrite (q_nacc D2). apply q_hold, q_acc. exact D2.
    - cbv zeta. pose proof (q_moveread F u (place_ty (fty F) p) H) as M. rewrite (resolve_w F (s9_moveread F x u _) (s9_moveread F y u (place_ty (fty F) p))).
      split; [reflexivity|]. apply q_put, q_acc. exact M.
    - cbv zeta. split; [reflexivity|]. apply q_put, q_acc, q_moveread. exact H.
    - cbv zeta. pose proof (@q_define F (acc x BStat [] MR) (acc y BStat [] MR) L y0 v (q_acc _ _ _ H)) as [E D].
      destruct (s1_define F (acc x BStat [] MR) v) as [G1 x1], (s1_define F (acc y BStat [] MR) v) as [G2 y1]. cbn [fst snd] in *. subst G2.
      split; [reflexivity|]. apply q_E. exact D.
    - apply leafQ_define, q_acc. exact H.
    - cbv zeta. rewrite (resolve_w F x y). split; [reflexivity|]. cbn [snd]. apply q_acc. destruct md; try exact H.
      destruct (base_eqb _ BStat); [apply q_bad|]; exact H.
    - (* SRet *) split; [reflexivity|]. cbn [snd]. clear Hb. rewrite (proj1 (q_read H)). apply q_alt. revert x y H. induction (enum vs) as [|iv l IH]; [intros x y H; exact H|].
      intros x y H. cbn [fold_left]. apply IH. unfold ret_one. cbv zeta. destruct (fR F); [apply q_put|]; apply q_moveread; exact H.
    - exfalso. exact (NC ds g args eq_refl).
    - (* SRPut *) split; [reflexivity|]. cbn [snd]. apply q_moveread. exact H.
    - (* SKill *) split; [reflexivity|]. cbn [snd]. unfold end_obj. destruct (alook_ (fobj F) v) as [[bo so]|]; [|exact H]. destruct (Nat.eqb bo b); [|apply q_bad; exact H].
      cbv zeta. pose proof (@q_acc x y L y0 (BObj (ffid F) v) [] MV H) as H1. change (blook (acc x (BObj (ffid F) v) [] MV) b) with (blook x b). change (blook (acc y (BObj (ffid F) v) [] MV) b) with (blook y b).
      rewrite (q_blk H Hb), (proj1 (q_read H)).
      match goal with |- Q (if _ then with_bad ?a else _) (if _ then with_bad ?d else _) _ _ => assert (H2 : Q a d L y0) by (apply q_alt, q_C; exact H1) end.
      destruct (existsb (fun s => names s v) rest); [apply q_bad|]; exact H2. Qed.

  (* ---------- the walk ---------- *)
  Definition ws_rel (w1:stmt -> nat -> frame -> facts -> frame * facts)
      (w2:stmt -> nat -> frame -> facts -> list inst -> (frame * facts) * list inst) (st:stmt) : Prop :=
    forall b F x y L y0, Q x y L y0 -> has y b ->
    let '(G1,x') := w1 st b F x in let '((G2,y'),L') := w2 st b F y L in G1 = G2 /\ Q x' y' L' y0.
  Lemma q_list : forall c1 c2 w1 w2, callQ c1 c2 -> forall l, Forall (ws_rel w1 w2) l ->
    forall b decls F x y L y0, Q x y L y0 -> has y b ->
    let '(G1,x') := walk_list P dt c1 w1 l b decls F x in let '((G2,y'),L') := walk_list_L P dt c2 w2 l b decls F y L in G1 = G2 /\ Q x' y' L' y0.
  Proof. intros c1 c2 w1 w2 K l Fa. induction Fa as [|s r Hs Hr IH]; intros b decls F x y L y0 H Hb; [split; [reflexivity|exact H]|].
    cbn [walk_list walk_list_L].
    assert (Simple : compound s = false -> (forall v t, s <> SDecl v t) ->
      let '(G1,x') := (let w := s5_ended P F (tickw x) b s r decls in let '(F', w') := s_leaf dt c1 s r b F w in walk_list P dt c1 w1 r b decls F' w') in
      let '((G2,y'),L') := (let w := s5_ended P F (tickw y) b s r decls in
          match s with
          | SCall v g args => let '((F', w'), L1) := c2 F w v g args b in walk_list_L P dt c2 w2 r b decls F' w' (L ++ L1)
          | _ => let '(F', w') := s_leaf dt (fun F w _ _ _ _ => (F, w)) s r b F w in walk_list_L P dt c2 w2 r b decls F' w' L end) in G1 = G2 /\ Q x' y' L' y0).
    { intros _ _. cbv zeta.
      assert (H1 : Q (s5_ended P F (tickw x) b s r decls) (s5_ended P F (tickw y) b s r decls) L y0) by (apply q_ended; [apply q_tick; exact H|exact Hb]).
      set (xa := s5_ended P F (tickw x) b s r decls) in *. set (ya := s5_ended P F (tickw y) b s r decls) in *.
      assert (H2 : Q xa ya L ya) by (split; [exact (proj1 H1)|apply grows_refl]).
      assert (Gya : forall k, has y k -> has ya k).
      { assert (H0 : Q x y L y) by (split; [exact (proj1 H)|apply grows_refl]).
        pose proof (@q_ended F b s r decls _ _ L y (@q_tick _ _ _ _ H0) Hb) as [_ [_ G]]. exact G. }
      pose proof (Gya b Hb) as Hb2.
      assert (Fin : forall F1 F2 x2 y2 L2, F1 = F2 -> Q x2 y2 L2 ya ->
          let '(G1,x') := walk_list P dt c1 w1 r b decls F1 x2 in let '((G2,y'),L') := walk_list_L P dt c2 w2 r b decls F2 y2 L2 in G1 = G2 /\ Q x' y' L' y0).
      { intros F1 F2 x2 y2 L2 <- [R2 G2]. apply IH; [split; [exact R2|]|].
        - eapply grows_trans; [exact (proj2 H1)|exact G2].
        - apply (proj2 G2). exact Hb2. }
      assert (Leaf : (forall v g a, s <> SCall v g a) ->
          let '(G1,x') := (let '(F', w') := s_leaf dt c1 s r b F xa in walk_list P dt c1 w1 r b decls F' w') in
          let '((G2,y'),L') := (let '(F', w') := s_leaf dt (fun F w _ _ _ _ => (F, w)) s r b F ya in walk_list_L P dt c2 w2 r b decls F' w' L) in G1 = G2 /\ Q x' y' L' y0).
      { intro NC. pose proof (@q_leaf c1 (fun F w _ _ _ _ => (F, w)) s r b F xa ya L ya NC H2 Hb2) as [E D].
        destruct (s_leaf dt c1 s r b F xa) as [F1 x2], (s_leaf dt _ s r b F ya) as [F2 y2]. apply Fin; assumption. }
      destruct s; try (apply Leaf; intros; discriminate).
      cbn [s_leaf]. pose proof (K F xa ya L ya dsts f args b H2 Hb2) as C.
      destruct (c1 F xa dsts f args b) as [F1 x2], (c2 F ya dsts f args b) as [[F2 y2] L1]. destruct C as (E & D). apply Fin; assumption. }
    assert (Comp : let '(G1,x') := (let '(F', w') := w1 s b F x in walk_list P dt c1 w1 r b decls F' (s5_ended P F' w' b s r decls)) in
                   let '((G2,y'),L') := (let '((F', w'), L2) := w2 s b F y L in walk_list_L P dt c2 w2 r b decls F' (s5_ended P F' w' b s r decls) L2) in G1 = G2 /\ Q x' y' L' y0).
    { assert (H0 : Q x y L y) by (split; [exact (proj1 H)|apply grows_refl]).
      pose proof (Hs b F x y L y H0 Hb) as C. destruct (w1 s b F x) as [F1 x2], (w2 s b F y L) as [[F2 y2] L2]. destruct C as (<- & D).
      assert (Hb2 : has y2 b) by (apply (proj2 (proj2 D)); exact Hb).
      apply IH; [apply q_ended; [split; [exact (proj1 D)|eapply grows_trans; [exact (proj2 H)|exact (proj2 D)]]|exact Hb2]|].
      apply (proj2 (@q_ended F1 b s r decls x2 y2 L2 y2 (conj (proj1 D) (grows_refl y2)) Hb2)). exact Hb2. }
    destruct s as [v t|p|p|v k p|v u|v p|p u|u|v|v|v u|v s|v k r0|md p|xa ya|la|lb|vs|ds g args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe]; cbn [compound];
      try (apply Simple; [reflexivity|intros; discriminate]); try exact Comp.
    assert (H0 : Q x y L y) by (split; [exact (proj1 H)|apply grows_refl]).
    pose proof (@q_declare F x y L y b (decl_seq x b r v) v (s5_early P F r v) H0 Hb) as [E D].
    rewrite <- (@q_decl_seq x y L y b r v H0 Hb).
    destruct (s5_declare F x b (decl_seq x b r v) v (s5_early P F r v)) as [F1 x2], (s5_declare F y b (decl_seq x b r v) v (s5_early P F r v)) as [F2 y2].
    cbn [fst snd] in E, D. subst F2. apply IH; [split; [exact (proj1 D)|eapply grows_trans; [exact (proj2 H)|exact (proj2 D)]]|apply (proj2 (proj2 D)); exact Hb]. Qed.
  (** a new block: its body, its destructors, its end *)
  Lemma q_sub : forall c1 c2 w1 w2, callQ c1 c2 -> forall l, Forall (ws_rel w1 w2) l -> forall (lp:bool) b F x y L y0, Q x y L y0 ->
    let '(G1,x') := (let i := fnblk x in let w := open_blk (Some b) lp (S (fpos x)) x in
                     let '(G, w') := walk_list P dt c1 w1 l i [] F w in (G, close_blk i w')) in
    let '((G2,y'),L') := (let i := fnblk y in let w := open_blk (Some b) lp (S (fpos y)) y in
                     let '((G, w'), L2) := walk_list_L P dt c2 w2 l i [] F w L in ((G, close_blk i w'), L2)) in G1 = G2 /\ Q x' y' L' y0.
  Proof. intros c1 c2 w1 w2 K l Fa lp b F x y L y0 H. cbv zeta. destruct (q_read H) as (Ep & _ & En & _). rewrite Ep, En.
    destruct (q_open (Some b) lp (S (fpos y)) H) as [H1 Hi].
    pose proof (@q_list c1 c2 w1 w2 K l Fa (fnblk y) [] F _ _ L y0 H1 Hi) as C.
    destruct (walk_list P dt c1 w1 l (fnblk y) [] F _) as [F1 x2].
    destruct (walk_list_L P dt c2 w2 l (fnblk y) [] F _ L) as [[F2 y2] L2] eqn:E2. destruct C as (<- & D).
    split; [reflexivity|]. assert (Hi2 : has y2 (fnblk y)).
    { (* the block opened above is still there *)
      pose proof (@q_list c1 c2 w1 w2 K l Fa (fnblk y) [] F _ _ L (open_blk (Some b) lp (S (fpos y)) y)
                    (conj (proj1 H1) (grows_refl _)) Hi) as C'. rewrite E2 in C'.
      destruct (walk_list P dt c1 w1 l (fnblk y) [] F _) as [F3 x3]. destruct C' as (_ & _ & G). apply (proj2 G). exact Hi. }
    apply q_close; [exact D|exact Hi2]. Qed.
  Lemma q_walk : forall c1 c2, callQ c1 c2 -> forall st, ws_rel (walk_s P dt c1) (walk_s_L P dt c2) st.
  Proof. intros c1 c2 K. apply (stmt_ind_l (ws_rel (walk_s P dt c1) (walk_s_L P dt c2))). intro s. unfold ws_rel.
    assert (Bad : forall (F:frame) x y L y0, Q x y L y0 -> F = F /\ Q (with_bad x) (with_bad y) L y0) by (intros; split; [reflexivity|apply q_bad; assumption]).
    destruct s as [v t|p|p|v k p|v u|v p|p u|u|v|v|v u|v s|v k r0|md p|xa ya|la|lb|vs|ds g args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe];
      try (intros b F x y L y0 H Hb; cbn [walk_s walk_s_L]; apply Bad; exact H).
    - intros Ka Kb b F x y L y0 H Hb. cbn [walk_s walk_s_L]. cbv zeta.
      pose proof (@q_sub c1 c2 _ _ K xa Ka false b F x y L y0 H) as C. cbv zeta in C.
      destruct (walk_list P dt c1 (walk_s P dt c1) xa _ _ _ _) as [F1 x2].
      destruct (walk_list_L P dt c2 (walk_s_L P dt c2) xa _ _ _ _ _) as [[F2 y2] L2]. destruct C as (<- & D).
      pose proof (@q_sub c1 c2 _ _ K ya Kb false b F1 _ _ L2 y0 D) as E. cbv zeta in E.
      destruct (walk_list P dt c1 (walk_s P dt c1) ya _ _ _ _) as [F3 x3].
      destruct (walk_list_L P dt c2 (walk_s_L P dt c2) ya _ _ _ _ _) as [[F4 y4] L4]. destruct E as (<- & E). split; [reflexivity|].
      rewrite (proj1 (q_read H)), (proj1 (q_read D)), (proj1 (q_read E)). apply q_alt, q_alt. exact E.
    - intros Kl b F x y L y0 H Hb. cbn [walk_s walk_s_L]. cbv zeta.
      pose proof (@q_sub c1 c2 _ _ K _ Kl true b F x y L y0 H) as C. cbv zeta in C.
      match type of C with context [walk_list P dt c1 (walk_s P dt c1) ?l _ _ _ _] => destruct (walk_list P dt c1 (walk_s P dt c1) l _ _ _ _) as [F1 x2] end.
      match type of C with context [walk_list_L P dt c2 (walk_s_L P dt c2) ?l _ _ _ _ _] => destruct (walk_list_L P dt c2 (walk_s_L P dt c2) l _ _ _ _ _) as [[F2 y2] L2] end. destruct C as (<- & D). split; [reflexivity|].
      rewrite (proj1 (q_read H)), (proj1 (q_read D)). apply q_alt. exact D.
    - intros Kl b F x y L y0 H Hb. cbn [walk_s walk_s_L]. exact (@q_sub c1 c2 _ _ K _ Kl false b F x y L y0 H).
    - intros Kl b F x y L y0 H Hb. cbn [walk_s walk_s_L]. cbv zeta.
      pose proof (@q_sub c1 c2 _ _ K _ Kl false b F x y L y0 H) as C. cbv zeta in C.
      destruct (walk_list P dt c1 (walk_s P dt c1) xb _ _ _ _) as [F1 x2].
      destruct (walk_list_L P dt c2 (walk_s_L P dt c2) xb _ _ _ _ _) as [[F2 y2] L2]. destruct C as (<- & D). split; [reflexivity|]. rewrite (proj1 (q_read D)).
      replace (fnblk x) with (fnblk y) in * by (symmetry; exact (proj1 (proj2 (proj2 (q_read H))))). apply q_alt. exact D. Qed.
  Lemma q_body : forall c1 c2, callQ c1 c2 -> forall l b decls F x y L y0, Q x y L y0 -> has y b ->
    let '(G1,x') := walk_body P dt c1 l b decls F x in
    let '((G2,y'),L') := walk_list_L P dt c2 (walk_s_L P dt c2) l b decls F y L in G1 = G2 /\ Q x' y' L' y0.
  Proof. intros c1 c2 K l b decls F x y L y0 H Hb. unfold walk_body. apply q_list; try assumption.
    apply Forall_forall. intros s _. apply q_walk. exact K. Qed.
  Lemma q_params : forall g b F x y L y0, Q x y L y0 -> has y b ->
    fst (declare_params P g b F x) = fst (declare_params P g b F y) /\ Q (snd (declare_params P g b F x)) (snd (declare_params P g b F y)) L y0.
  Proof. intros g b F x y L y0 H Hb. unfold declare_params. revert F x y H Hb. induction (params g) as [|p r IH]; intros F x y H Hb; [split; [reflexivity|exact H]|].
    cbn [fold_left]. rewrite (q_blk H Hb).
    assert (H0 : Q x y L y) by (split; [exact (proj1 H)|apply grows_refl]).
    pose proof (@q_declare F x y L y b (bs (blook y b) - 1) (fst p) (s5_early P F (body g) (fst p)) H0 Hb) as [E D].
    destruct (s5_declare F x b _ (fst p) _) as [F1 x2], (s5_declare F y b _ (fst p) _) as [F2 y2]. cbn [fst snd] in E, D. subst F2.
    apply IH; [split; [exact (proj1 D)|eapply grows_trans; [exact (proj2 H)|exact (proj2 D)]]|apply (proj2 (proj2 D)); exact Hb]. Qed.
End Rel.

Lemma walk_s_plain : forall P dt c st b F w L, walk_s_L P dt (plain c) st b F w L = (walk_s P dt c st b F w, L).
Proof. intros P dt c.
  assert (Lst : forall l, Forall (fun s => forall b F w L, walk_s_L P dt (plain c) s b F w L = (walk_s P dt c s b F w, L)) l ->
    forall b d F w L, walk_list_L P dt (plain c) (walk_s_L P dt (plain c)) l b d F w L = (walk_list P dt c (walk_s P dt c) l b d F w, L)).
  { intros l K. induction K as [|s r Ks Kr IH]; intros b d F w L; [reflexivity|]. cbn [walk_list walk_list_L].
    destruct s; cbn [compound];
      try (match goal with |- context [s_leaf dt c ?s ?r ?b ?F ?u] =>
             change (s_leaf dt (fun F w _ _ _ _ => (F, w)) s r b F u) with (s_leaf dt c s r b F u); destruct (s_leaf dt c s r b F u) end; apply IH);
      try (rewrite Ks; match goal with |- context [walk_s P dt c ?s ?b ?F ?w] => destruct (walk_s P dt c s b F w) end; apply IH).
    - cbn [s_leaf]. unfold plain at 1. match goal with |- context [c ?F ?w ?v ?g ?a ?b] => destruct (c F w v g a b) end. rewrite app_nil_r. apply IH.
    - match goal with |- context [s5_declare ?a ?b ?c ?d ?e ?f] => destruct (s5_declare a b c d e f) end. apply IH. }
  apply (stmt_ind_l (fun st => forall b F w L, walk_s_L P dt (plain c) st b F w L = (walk_s P dt c st b F w, L))). intro s.
  destruct s; try (intros; reflexivity).
  - intros Ka Kb bb F w L. cbn [walk_s walk_s_L]. cbv zeta. rewrite (Lst _ Ka).
    match goal with |- context [walk_list P dt c (walk_s P dt c) a ?i ?d F ?u] => destruct (walk_list P dt c (walk_s P dt c) a i d F u) as [G w1] end.
    rewrite (Lst _ Kb). match goal with |- context [walk_list P dt c (walk_s P dt c) b ?i ?d ?G ?u] => destruct (walk_list P dt c (walk_s P dt c) b i d G u) end. reflexivity.
  - intros K bb F w L. cbn [walk_s walk_s_L]. cbv zeta. rewrite (Lst _ K).
    match goal with |- context [walk_list ?a ?b0 ?c0 ?d ?e ?i ?f ?g ?h] => destruct (walk_list a b0 c0 d e i f g h) end. reflexivity.
  - intros K bb F w L. cbn [walk_s walk_s_L]. cbv zeta. rewrite (Lst _ K).
    match goal with |- context [walk_list ?a ?b0 ?c0 ?d ?e ?i ?f ?g ?h] => destruct (walk_list a b0 c0 d e i f g h) end. reflexivity.
  - intros K bb F w L. cbn [walk_s walk_s_L]. cbv zeta. rewrite (Lst _ K).
    match goal with |- context [walk_list ?a ?b0 ?c0 ?d ?e ?i ?f ?g ?h] => destruct (walk_list a b0 c0 d e i f g h) end. reflexivity. Qed.
Lemma walk_plain : forall P dt c l b d F w L,
  walk_list_L P dt (plain c) (walk_s_L P dt (plain c)) l b d F w L = (walk_body P dt c l b d F w, L).
Proof. intros P dt c l. unfold walk_body. induction l as [|s r IH]; intros b d F w L; [reflexivity|]. cbn [walk_list walk_list_L].
  destruct s; cbn [compound];
    try (match goal with |- context [s_leaf dt c ?s ?r ?b ?F ?u] =>
           change (s_leaf dt (fun F w _ _ _ _ => (F, w)) s r b F u) with (s_leaf dt c s r b F u); destruct (s_leaf dt c s r b F u) end; apply IH);
    try (rewrite walk_s_plain; match goal with |- context [walk_s P dt c ?s ?b ?F ?w] => destruct (walk_s P dt c s b F w) end; apply IH).
  - cbn [s_leaf]. unfold plain at 1. match goal with |- context [c ?F ?w ?v ?g ?a ?b] => destruct (c F w v g a b) end. rewrite app_nil_r. apply IH.
  - match goal with |- context [s5_declare ?a ?b ?c ?d ?e ?f] => destruct (s5_declare a b c d e f) end. apply IH. Qed.

(* ---------- the call, when both walks run it the same way ---------- *)
Section Same.
  Variables (P:prog) (dt:nat -> bool) (R:facts -> facts -> list inst -> Prop).
  Hypothesis r_read : forall x y L, R x y L -> fpos x = fpos y /\ fnf x = fnf y /\ fnblk x = fnblk y /\ length (fA x) = length (fA y).
  Hypothesis r_blk : forall x y L b, R x y L -> has y b -> blook x b = blook y b.
  Hypothesis r_E : forall x y L e, R x y L -> R (with_E e x) (with_E e y) L.
  Hypothesis r_C : forall x y L c, R x y L -> R (with_C c x) (with_C c y) L.
  Hypothesis r_A : forall x y L a, R x y L -> R (with_A a x) (with_A a y) L.
  Hypothesis r_H : forall x y L h, R x y L -> R (with_H h x) (with_H h y) L.
  Hypothesis r_bad : forall x y L, R x y L -> R (with_bad x) (with_bad y) L.
  Hypothesis r_tick : forall x y L, R x y L -> R (tickw x) (tickw y) L.
  Hypothesis r_new : forall x y L, R x y L -> R (new_frame x) (new_frame y) L.
  Hypothesis r_open : forall x y L p l s, R x y L -> R (open_blk p l s x) (open_blk p l s y) L.
  Hypothesis r_close : forall x y L i, R x y L -> has y i -> R (close_blk i x) (close_blk i y) L.
  Hypothesis r_alt : forall x y L r, R x y L -> R (with_alt r x) (with_alt r y) L.
  Notation Q := (Q R).

  Lemma q_pre : forall F h args b x y L y0, Q x y L y0 -> Q (call_pre F x h args b) (call_pre F y h args b) L y0.
  Proof. intros F h args b x y L y0 H. unfold call_pre. cbv zeta. rewrite (proj1 (q_read r_read H)).
    set (t := fpos y). match goal with |- context [nodup_b ?l] => set (nd_ := nodup_b l) end.
    assert (H1 : Q (if nd_ then x else with_bad x) (if nd_ then y else with_bad y) L y0) by (destruct nd_; [|apply (@q_bad R r_bad)]; exact H).
    revert H1. generalize (if nd_ then x else with_bad x) (if nd_ then y else with_bad y). clearbody t. intros x1 y1.
    revert x1 y1. generalize (combine (params h) args). intro l.
    induction l as [|[[p pt] a] r IH]; intros x1 y1 H1; [exact H1|]. cbn [fold_left]. apply IH.
    eapply q_put; try eassumption. eapply q_C; try eassumption. eapply q_moveread; try eassumption. Qed.
  Lemma q_bind : forall (AA:list (nat*hid)) G (l:list (nat*ty)) x y L y0, Q x y L y0 ->
    Q (fold_left (fun w p => match alook_ AA (fst p) with Some ha => with_E (s3_copy (nodes ha) (vnodes G (fst p))) w | None => w end) l x)
      (fold_left (fun w p => match alook_ AA (fst p) with Some ha => with_E (s3_copy (nodes ha) (vnodes G (fst p))) w | None => w end) l y) L y0.
  Proof. intros AA G l. induction l as [|p r IH]; intros x y L y0 H; [exact H|]. cbn [fold_left]. apply IH.
    destruct (alook_ AA (fst p)); [apply (@q_E R r_E); exact H|exact H]. Qed.
  Lemma q_paste : forall stop d, callQ R (call_s P dt stop d) (plain (call_s P dt stop d)) ->
    forall F A Rr h g b x y L y0, Q x y L y0 -> Q (call_paste P dt stop d F A Rr h g b x) (call_paste P dt stop d F A Rr h g b y) L y0.
  Proof. intros stop d K F A Rr h g b x y L y0 H. unfold call_paste. cbv zeta.
    pose proof (@q_new R r_new x y L y0 H) as H1. destruct (q_read r_read H) as (Ep & Ef & En & _).
    change (fnf (open_blk (Some b) false (fpos (new_frame x)) (new_frame x))) with (S (fnf x)).
    change (fnf (open_blk (Some b) false (fpos (new_frame y)) (new_frame y))) with (S (fnf y)).
    change (fpos (new_frame x)) with (fpos x). change (fpos (new_frame y)) with (fpos y).
    change (fnblk (new_frame x)) with (fnblk x). change (fnblk (new_frame y)) with (fnblk y).
    change (fpos (open_blk (Some b) false (fpos x) (new_frame x))) with (fpos x).
    change (fpos (open_blk (Some b) false (fpos y) (new_frame y))) with (fpos y).
    rewrite Ef, Ep, En.
    destruct (@q_open R r_open (new_frame x) (new_frame y) L y0 (Some b) false (fpos y) H1) as [H2 Hi].
    change (fnblk (new_frame y)) with (fnblk y) in Hi. set (i := fnblk y) in *.
    match goal with |- context [declare_params P h i ?G0 (open_blk ?p ?l ?s (new_frame x))] =>
      pose proof (@q_params P R r_blk r_C h i G0 _ _ L y0 H2 Hi) as [E3 H3];
      destruct (declare_params P h i G0 (open_blk p l s (new_frame x))) as [G1 x3], (declare_params P h i G0 (open_blk p l s (new_frame y))) as [G2 y3] eqn:Q3 end.
    cbn [fst snd] in E3, H3. subst G2.
    assert (Hi3 : has y3 i).
    { match type of Q3 with declare_params P h i ?G0 ?w = _ =>
        pose proof (@q_params P R r_blk r_C h i G0 _ _ L w (conj (proj1 H2) (grows_refl w)) Hi) as [_ [_ Gr]] end.
      rewrite Q3 in Gr. cbn [snd] in Gr. apply (proj2 Gr). exact Hi. }
    pose proof (@q_bind A G1 (params h) x3 y3 L y0 H3) as H4.
    match type of H4 with Q ?xa ?ya _ _ => set (x4 := xa) in *; set (y4 := ya) in * end.
    assert (Hi4 : has y4 i).
    { pose proof (@q_bind A G1 (params h) x3 y3 L y3 (conj (proj1 H3) (grows_refl y3))) as [_ Gr]. apply (proj2 Gr). exact Hi3. }
    pose proof (@q_body P dt R r_read r_blk r_E r_C r_A r_H r_bad r_tick r_open r_close r_alt _ _ K (body h) i (map fst (params h)) G1 x4 y4 L y0 H4 Hi4) as C.
    destruct (walk_body P dt (call_s P dt stop d) (body h) i (map fst (params h)) G1 x4) as [G5 x5].
    assert (Plain : forall l bb ds FF w LL, walk_list_L P dt (plain (call_s P dt stop d)) (walk_s_L P dt (plain (call_s P dt stop d))) l bb ds FF w LL
                    = (walk_body P dt (call_s P dt stop d) l bb ds FF w, LL)) by apply walk_plain.
    rewrite (Plain (body h) i (map fst (params h)) G1 y4 L) in C.
    destruct (walk_body P dt (call_s P dt stop d) (body h) i (map fst (params h)) G1 y4) as [G6 y5] eqn:Q5. destruct C as (<- & H5).
    assert (Hi5 : has y5 i).
    { pose proof (@q_body P dt R r_read r_blk r_E r_C r_A r_H r_bad r_tick r_open r_close r_alt _ _ K (body h) i (map fst (params h)) G1 x4 y4 L y4 (conj (proj1 H4) (grows_refl y4)) Hi4) as C'.
      destruct (walk_body P dt (call_s P dt stop d) (body h) i (map fst (params h)) G1 x4) as [G7 x7]. rewrite Plain, Q5 in C'. destruct C' as (_ & _ & Gr). apply (proj2 Gr). exact Hi4. }
    pose proof (@q_close R r_close _ _ _ _ _ H5 Hi5) as H6. rewrite (proj1 (q_read r_read H6)). apply (@q_alt R r_alt). exact H6. Qed.
  Lemma q_post : forall F t Rr h v x y L y0, Q x y L y0 ->
    fst (call_post F x t Rr h v) = fst (call_post F y t Rr h v) /\ Q (snd (call_post F x t Rr h v)) (snd (call_post F y t Rr h v)) L y0.
  Proof. intros F t Rr h v x y L y0 H. unfold call_post. cbv zeta.
    pose proof (@q_tick R r_tick x y L y0 H) as H1. rewrite (proj1 (q_read r_read H1)).
    match goal with |- context [with_C ?c (tickw x)] => pose proof (@q_C R r_C _ _ L y0 c H1) as H2 end.
    revert H2. match goal with |- context [with_C ?c (tickw x)] => generalize (with_C c (tickw x)) end.
    match goal with |- context [with_C ?c (tickw y)] => generalize (with_C c (tickw y)) end.
    generalize (fr_call F). intros G x1 y1 H2. revert x1 y1 G H2.
    induction v as [|z r IH]; intros y1 x1 G H2; [split; [reflexivity|exact H2]|]. cbn [fold_left]. unfold recv_one at 2 4.
    pose proof (@q_define R r_read r_A G _ _ L y0 z H2) as [E D].
    destruct (s1_define G x1 z) as [G1 x3] eqn:E1, (s1_define G y1 z) as [G2 y3] eqn:E2.
    cbn [fst snd] in E, D. subst G2.
    assert (U1 : recv_one Rr (G, x1) z = (G1, with_E (of_value (vtype G1 z) (s3_copy (nodes Rr) (vnodes G1 z))) x3)) by (unfold recv_one; rewrite E1; reflexivity).
    assert (U2 : recv_one Rr (G, y1) z = (G1, with_E (of_value (vtype G1 z) (s3_copy (nodes Rr) (vnodes G1 z))) y3)) by (unfold recv_one; rewrite E2; reflexivity).
    rewrite ?U1, ?U2. apply IH. apply (@q_E R r_E). exact D. Qed.
  Lemma same_call_rel : forall stop d, callQ R (call_s P dt stop d) (plain (call_s P dt stop d)).
  Proof. intros stop. induction d as [|d IH]; intros F x y L y0 v g args b H Hb; unfold plain.
    all: destruct (find_fn P g) as [h|] eqn:E.
    2,4: cbn [call_s]; rewrite E; rewrite app_nil_r; split; [reflexivity|apply (@q_bad R r_bad); exact H].
    - rewrite !(@call_depth0 _ P dt stop 0), !(@call_f_sig P dt 0 F _ v g args b h E).
      change (call_A F x h args) with (call_A F y h args). change (call_R F x) with (call_R F y). rewrite (proj1 (q_read r_read H)).
      pose proof (q_E r_E (call_routes h (call_A F y h args) (call_R F y)) (q_pre F h args b H)) as H1.
      pose proof (@q_post F (fpos y) (call_R F y) h v _ _ L y0 H1) as [E1 D1].
      destruct (call_post F (with_E _ (call_pre F x h args b)) _ _ h v) as [G1 x1], (call_post F (with_E _ (call_pre F y h args b)) _ _ h v) as [G2 y1].
      rewrite app_nil_r. split; [exact E1|assumption].
    - rewrite !(@call_f_unf P dt stop d F _ v g args b h E).
      change (call_A F x h args) with (call_A F y h args). change (call_R F x) with (call_R F y). rewrite (proj1 (q_read r_read H)).
      pose proof (q_pre F h args b H) as H1.
      assert (H2 : Q (if stop g (fstack F) then with_E (call_routes h (call_A F y h args) (call_R F y)) (call_pre F x h args b)
                      else call_paste P dt stop d F (call_A F y h args) (call_R F y) h g b (call_pre F x h args b))
                     (if stop g (fstack F) then with_E (call_routes h (call_A F y h args) (call_R F y)) (call_pre F y h args b)
                      else call_paste P dt stop d F (call_A F y h args) (call_R F y) h g b (call_pre F y h args b)) L y0).
      { destruct (stop g (fstack F)); [apply (@q_E R r_E); exact H1|apply q_paste; [exact IH|exact H1]]. }
      pose proof (@q_post F (fpos y) (call_R F y) h v _ _ L y0 H2) as [E1 D1].
      destruct (call_post F (if stop g (fstack F) then _ else call_paste P dt stop d F _ _ h g b (call_pre F x h args b)) _ _ h v) as [G1 x1],
               (call_post F (if stop g (fstack F) then _ else call_paste P dt stop d F _ _ h g b (call_pre F y h args b)) _ _ h v) as [G2 y1].
      rewrite app_nil_r. split; [exact E1|assumption]. Qed.
End Same.

(* ---------- instance 1: a walk does not read the lists it was given (the frame property) ---------- *)
Definition glue (B w:facts) : facts :=
  mkF (fpos w) (fnf w) (fnblk w) (fblk w ++ fblk B) (fE_ B ++ fE_ w) (fC B ++ fC w) (fA B ++ skipn (length (fA B)) (fA w)) (fH B ++ fH w)
      (fend w ++ fend B) (fbad B || fbad w) (falt w ++ falt B).
Definition framed (B x y:facts) (L:list inst) : Prop := x = glue B y /\ length (fA B) <= length (fA y).
Lemma glue_len : forall B y, length (fA B) <= length (fA y) -> length (fA (glue B y)) = length (fA y).
Proof. intros B y H. cbn [glue fA]. rewrite length_app, length_skipn. lia. Qed.
Lemma skipn_snoc : forall (l:list access) n a, n <= length l -> skipn n (l ++ [a]) = skipn n l ++ [a].
Proof. intros l n a H. rewrite skipn_app. replace (n - length l) with 0 by lia. reflexivity. Qed.
Lemma alook_app : forall X (l l':list (nat*X)) k, alook_ (l ++ l') k = match alook_ l k with Some v => Some v | None => alook_ l' k end.
Proof. intros X l l' k. unfold alook_. induction l as [|p r IH]; [reflexivity|]. cbn [app find]. destruct (Nat.eqb (fst p) k); [reflexivity|exact IH]. Qed.
Lemma glue_blk : forall B y b, has y b -> blook (glue B y) b = blook y b.
Proof. intros B y b H. unfold blook. cbn [glue fblk]. rewrite alook_app. unfold has in H. destruct (alook_ (fblk y) b); [reflexivity|congruence]. Qed.
Lemma glue_E : forall B y e, with_E e (glue B y) = glue B (with_E e y).
Proof. intros. unfold with_E, glue. cbn. rewrite app_assoc. reflexivity. Qed.
Lemma glue_C : forall B y c, with_C c (glue B y) = glue B (with_C c y).
Proof. intros. unfold with_C, glue. cbn. rewrite app_assoc. reflexivity. Qed.
Lemma glue_A : forall B y a, length (fA B) <= length (fA y) -> with_A a (glue B y) = glue B (with_A a y).
Proof. intros B y a H. unfold with_A, glue. cbn. rewrite (skipn_snoc _ _ H), app_assoc. reflexivity. Qed.
Lemma glue_H : forall B y h, with_H h (glue B y) = glue B (with_H h y).
Proof. intros. unfold with_H, glue. cbn. rewrite app_assoc. reflexivity. Qed.
Lemma glue_bad : forall B y, with_bad (glue B y) = glue B (with_bad y).
Proof. intros. unfold with_bad, glue. cbn. rewrite orb_true_r. reflexivity. Qed.
Lemma glue_close : forall B y i, has y i -> close_blk i (glue B y) = glue B (close_blk i y).
Proof. intros B y i H. unfold close_blk. rewrite (@glue_blk B y i H). unfold glue. cbn. reflexivity. Qed.
Lemma paste_frames : forall P dt stop d F A R h g b B w, length (fA B) <= length (fA w) ->
  call_paste P dt stop d F A R h g b (glue B w) = glue B (call_paste P dt stop d F A R h g b w) /\
  length (fA B) <= length (fA (call_paste P dt stop d F A R h g b w)).
Proof. intros P dt stop d F A Rr h g b B w H.
  assert (r_read : forall x y (L:list inst), framed B x y L -> fpos x = fpos y /\ fnf x = fnf y /\ fnblk x = fnblk y /\ length (fA x) = length (fA y)).
  { intros x y L [-> K]. rewrite (glue_len B y K). repeat split. }
  assert (r_blk : forall x y (L:list inst) b0, framed B x y L -> has y b0 -> blook x b0 = blook y b0) by (intros x y L b0 [-> K] Hb; apply glue_blk; exact Hb).
  assert (r_E : forall x y (L:list inst) e, framed B x y L -> framed B (with_E e x) (with_E e y) L) by (intros x y L e [-> K]; split; [apply glue_E|exact K]).
  assert (r_C : forall x y (L:list inst) c, framed B x y L -> framed B (with_C c x) (with_C c y) L) by (intros x y L c [-> K]; split; [apply glue_C|exact K]).
  assert (r_A : forall x y (L:list inst) a, framed B x y L -> framed B (with_A a x) (with_A a y) L).
  { intros x y L a [-> K]. split; [apply glue_A; exact K|cbn; rewrite length_app; lia]. }
  assert (r_H : forall x y (L:list inst) h0, framed B x y L -> framed B (with_H h0 x) (with_H h0 y) L) by (intros x y L h0 [-> K]; split; [apply glue_H|exact K]).
  assert (r_bad : forall x y (L:list inst), framed B x y L -> framed B (with_bad x) (with_bad y) L) by (intros x y L [-> K]; split; [apply glue_bad|exact K]).
  assert (r_tick : forall x y (L:list inst), framed B x y L -> framed B (tickw x) (tickw y) L) by (intros x y L [-> K]; split; [reflexivity|exact K]).
  assert (r_new : forall x y (L:list inst), framed B x y L -> framed B (new_frame x) (new_frame y) L) by (intros x y L [-> K]; split; [reflexivity|exact K]).
  assert (r_open : forall x y (L:list inst) p l s, framed B x y L -> framed B (open_blk p l s x) (open_blk p l s y) L) by (intros x y L p l s [-> K]; split; [reflexivity|exact K]).
  assert (r_close : forall x y (L:list inst) i, framed B x y L -> has y i -> framed B (close_blk i x) (close_blk i y) L).
  { intros x y L i [-> K] Hi. split; [apply glue_close; exact Hi|exact K]. }
  assert (r_alt : forall x y (L:list inst) r0, framed B x y L -> framed B (with_alt r0 x) (with_alt r0 y) L) by (intros x y L r0 [-> K]; split; [reflexivity|exact K]).
  assert (S : callQ (framed B) (call_s P dt stop d) (plain (call_s P dt stop d))).
  { apply same_call_rel; assumption. }
  assert (H0 : Q (framed B) (glue B w) w [] w) by (split; [split; [reflexivity|exact H]|apply grows_refl]).
  pose proof (@q_paste P dt (framed B) r_read r_blk r_E r_C r_A r_H r_bad r_tick r_new r_open r_close r_alt stop d S F A Rr h g b _ _ [] w H0) as [[E Len] _].
  split; assumption. Qed.

(* ---------- instance 2: the blocks and destructor ends that a callee adds are its own ---------- *)
Definition keys (n0 na:nat) (x y:facts) (L:list inst) : Prop :=
  x = y /\ n0 <= fnblk y /\ na <= length (fA y) /\ (forall k, has y k -> n0 <= k < fnblk y) /\
  (forall i, alook_ (fend y) i <> None -> na <= i < length (fA y)).
Lemma alook_cons : forall X (l:list (nat*X)) j v k, alook_ ((j,v) :: l) k = if Nat.eqb j k then Some v else alook_ l k.
Proof. intros. unfold alook_. cbn [find fst]. destruct (Nat.eqb j k); reflexivity. Qed.
Lemma paste_keys : forall P dt stop d F A R h g b w, (forall k, has w k -> False) -> fend w = [] ->
  let w' := call_paste P dt stop d F A R h g b w in
  (forall k, has w' k -> fnblk w <= k < fnblk w') /\ (forall i, alook_ (fend w') i <> None -> length (fA w) <= i < length (fA w')).
Proof. intros P dt stop d F A Rr h g b w Nb Ne. cbv zeta. set (n0 := fnblk w). set (na := length (fA w)).
  assert (r_read : forall x y (L:list inst), keys n0 na x y L -> fpos x = fpos y /\ fnf x = fnf y /\ fnblk x = fnblk y /\ length (fA x) = length (fA y)).
  { intros x y L [-> _]. repeat split. }
  assert (r_blk : forall x y (L:list inst) b0, keys n0 na x y L -> has y b0 -> blook x b0 = blook y b0) by (intros x y L b0 [-> _] _; reflexivity).
  assert (Same : forall x y (L:list inst) (f:facts -> facts), keys n0 na x y L -> fnblk (f y) = fnblk y -> fblk (f y) = fblk y -> fend (f y) = fend y ->
            length (fA y) <= length (fA (f y)) -> keys n0 na (f x) (f y) L).
  { intros x y L f (-> & K1 & K2 & K3 & K4) En Eb Ee Le. split; [reflexivity|]. rewrite En. split; [exact K1|]. split; [lia|]. split.
    - intros k Hk. apply K3. unfold has in *. rewrite Eb in Hk. exact Hk.
    - intros i Hi. rewrite Ee in Hi. apply K4 in Hi. lia. }
  assert (r_E : forall x y (L:list inst) e, keys n0 na x y L -> keys n0 na (with_E e x) (with_E e y) L) by (intros x y L e K; apply Same; [exact K|reflexivity..|cbn; lia]).
  assert (r_C : forall x y (L:list inst) c, keys n0 na x y L -> keys n0 na (with_C c x) (with_C c y) L) by (intros x y L c K; apply Same; [exact K|reflexivity..|cbn; lia]).
  assert (r_A : forall x y (L:list inst) a, keys n0 na x y L -> keys n0 na (with_A a x) (with_A a y) L).
  { intros x y L a K. apply Same; [exact K|reflexivity..|cbn; rewrite length_app; lia]. }
  assert (r_H : forall x y (L:list inst) h0, keys n0 na x y L -> keys n0 na (with_H h0 x) (with_H h0 y) L) by (intros x y L h0 K; apply Same; [exact K|reflexivity..|cbn; lia]).
  assert (r_bad : forall x y (L:list inst), keys n0 na x y L -> keys n0 na (with_bad x) (with_bad y) L) by (intros x y L K; apply Same; [exact K|reflexivity..|cbn; lia]).
  assert (r_tick : forall x y (L:list inst), keys n0 na x y L -> keys n0 na (tickw x) (tickw y) L) by (intros x y L K; apply Same; [exact K|reflexivity..|cbn; lia]).
  assert (r_new : forall x y (L:list inst), keys n0 na x y L -> keys n0 na (new_frame x) (new_frame y) L) by (intros x y L K; apply Same; [exact K|reflexivity..|cbn; lia]).
  assert (r_open : forall x y (L:list inst) p l s, keys n0 na x y L -> keys n0 na (open_blk p l s x) (open_blk p l s y) L).
  { intros x y L p l s (-> & K1 & K2 & K3 & K4). split; [reflexivity|]. split; [cbn; lia|]. split; [exact K2|]. split; [|exact K4].
    intros k Hk. unfold has in Hk. cbn [open_blk fblk fnblk] in *. rewrite alook_cons in Hk. destruct (Nat.eqb (fnblk y) k) eqn:E.
    - apply Nat.eqb_eq in E. lia.
    - apply K3 in Hk. lia. }
  assert (r_close : forall x y (L:list inst) i, keys n0 na x y L -> has y i -> keys n0 na (close_blk i x) (close_blk i y) L).
  { intros x y L i (-> & K1 & K2 & K3 & K4) Hi. split; [reflexivity|]. split; [exact K1|]. split; [exact K2|]. split; [|exact K4].
    intros k Hk. unfold has in Hk. cbn [close_blk fblk fnblk] in *. rewrite alook_cons in Hk. destruct (Nat.eqb i k) eqn:E.
    - apply Nat.eqb_eq in E. subst. apply K3. exact Hi.
    - apply K3. exact Hk. }
  assert (r_alt : forall x y (L:list inst) r0, keys n0 na x y L -> keys n0 na (with_alt r0 x) (with_alt r0 y) L) by (intros x y L r0 K; apply Same; [exact K|reflexivity..|cbn; lia]).
  assert (S : callQ (keys n0 na) (call_s P dt stop d) (plain (call_s P dt stop d))).
  { apply same_call_rel; assumption. }
  assert (H0 : Q (keys n0 na) w w [] w).
  { split; [|apply grows_refl]. split; [reflexivity|]. split; [unfold n0; lia|]. split; [unfold na; lia|]. split.
    - intros k Hk. destruct (Nb k Hk).
    - intros i Hi. rewrite Ne in Hi. exfalso. apply Hi. reflexivity. }
  pose proof (@q_paste P dt (keys n0 na) r_read r_blk r_E r_C r_A r_H r_bad r_tick r_new r_open r_close r_alt stop d S F A Rr h g b _ _ [] w H0) as [(_ & _ & _ & K3 & K4) _].
  split; assumption. Qed.

(* ---------- instance 3: the unfolding and K side by side ---------- *)
Definition splitR (x y:facts) (L:list inst) : Prop :=
  split x y L /\ fnf x = fnf y /\ (forall k, has y k -> k < fnblk y) /\
  (forall z k, In z L -> has (iw z) k -> k < fnblk y /\ ~ has y k) /\
  (forall i, alook_ (fend y) i <> None -> i < length (fA y)) /\ (forall i, alook_ (fend x) i <> None -> i < length (fA y)) /\
  (forall z i, In z L -> alook_ (fend (iw z)) i <> None -> i < length (fA y)) /\
  (forall k, has y k -> has x k).

Lemma in_some_app : forall X (f:inst -> list X) L z a, in_some f (L ++ [z]) a <-> in_some f L a \/ In a (f z).
Proof. intros X f L z a. unfold in_some. split.
  - intros (i & Hi & Ha). apply in_app_iff in Hi as [Hi|[<-|[]]]; [left; exists i; auto|right; exact Ha].
  - intros [(i & Hi & Ha)|Ha]; [exists i; split; [apply in_app_iff; left; exact Hi|exact Ha]|exists z; split; [apply in_app_iff; right; left; reflexivity|exact Ha]]. Qed.
Lemma in_app_two : forall X (f:inst -> list X) L (xx yy new:list X),
  (forall a, In a xx <-> In a yy \/ in_some f L a) -> forall a, In a (xx ++ new) <-> In a (yy ++ new) \/ in_some f L a.
Proof. intros X f L xx yy new H a. rewrite !in_app_iff, H. tauto. Qed.

Lemma split_step_blk : forall x y L, split x y L -> (forall k, has y k -> has x k) -> forall b, has y b -> blook x b = blook y b \/
  exists z, In z L /\ has (iw z) b.
Proof. intros x y L S K b Hb.
  destruct (existsb (fun z => match alook_ (fblk (iw z)) b with Some _ => true | None => false end) L) eqn:E.
  - right. apply existsb_exists in E as (z & Hz & Q). exists z. split; [exact Hz|]. unfold has. destruct (alook_ (fblk (iw z)) b); [discriminate|discriminate Q].
  - left. apply (sp_blk_k S). intros z Hz. destruct (alook_ (fblk (iw z)) b) as [bl|] eqn:Q; [|reflexivity].
    assert (existsb (fun z => match alook_ (fblk (iw z)) b with Some _ => true | None => false end) L = true); [|congruence].
    apply existsb_exists. exists z. rewrite Q. auto. Qed.

Lemma splitR_blk : forall x y L b, splitR x y L -> has y b -> blook x b = blook y b.
Proof. intros x y L b (S & _ & _ & A & _ & _ & _ & K) Hb. destruct (split_step_blk S K Hb) as [E|(z & Hz & Hk)]; [exact E|].
  destruct (A z b Hz Hk) as [_ N]. contradiction. Qed.

(** an action that appends the same items to both, and leaves the accesses, blocks and destructor ends, keeps the split *)
Lemma split_same : forall x y L x' y' (eE:list edge) (eC:list cover) (eH:list hold),
  splitR x y L ->
  fpos x' = fpos y' -> fnf x' = fnf y' -> fnblk x' = fnblk y' -> fnblk y' = fnblk y ->
  fE_ x' = fE_ x ++ eE -> fE_ y' = fE_ y ++ eE -> fC x' = fC x ++ eC -> fC y' = fC y ++ eC -> fH x' = fH x ++ eH -> fH y' = fH y ++ eH ->
  fA x' = fA x -> fA y' = fA y -> fblk x' = fblk x -> fblk y' = fblk y -> fend x' = fend x -> fend y' = fend y ->
  fbad x' = fbad x -> fbad y' = fbad y ->
  falt x' = falt x -> falt y' = falt y ->
  splitR x' y' L.
Proof. intros x y L x' y' eE eC eH (S & K0 & K1 & K2 & K3 & K4 & K5 & K6) Ep Ef En En' E1 E2 C1 C2 H1 H2 A1 A2 B1 B2 F1 F2 G1 G2 T1 T2.
  assert (Bx : forall k, blook x' k = blook x k) by (intro k; unfold blook; rewrite B1; reflexivity).
  assert (By : forall k, blook y' k = blook y k) by (intro k; unfold blook; rewrite B2; reflexivity).
  split.
  - constructor.
    + rewrite G1, G2. exact (sp_bad S).
    + rewrite A1, A2. destruct (sp_count S) as (_ & _ & Len). repeat split; assumption.
    + intros i a. rewrite A1, A2. apply (sp_acc S).
    + intro h. rewrite H1, H2. apply in_app_two. exact (sp_hold S).
    + intro c. rewrite C1, C2. apply in_app_two. exact (sp_cov S).
    + intro e. rewrite E1, E2, !in_app_iff. pose proof (sp_edge_i S e). tauto.
    + intro e. rewrite E1, E2, !in_app_iff. pose proof (sp_edge_k S e). tauto.
    + intros z k bl Hz Q. rewrite Bx. exact (sp_blk S _ _ Hz Q).
    + intros k Q. rewrite Bx, By. exact (sp_blk_k S k Q).
    + intros i o. rewrite F1, F2. apply (sp_end S).
    + rewrite T1, T2. exact (sp_alt S).
  - unfold has in *. rewrite B1, B2, F1, F2, A2, En'. split; [exact Ef|]. repeat (split; [assumption|]). assumption. Qed.

Lemma s_read : forall x y L, splitR x y L -> fpos x = fpos y /\ fnf x = fnf y /\ fnblk x = fnblk y /\ length (fA x) = length (fA y).
Proof. intros x y L (S & K0 & _). destruct (sp_count S) as (A & B & C). repeat split; assumption. Qed.
Lemma s_E : forall x y L e, splitR x y L -> splitR (with_E e x) (with_E e y) L.
Proof. intros x y L e R. destruct (s_read R) as (A & B & C & _). apply (@split_same x y L _ _ e [] [] R); cbn; rewrite ?app_nil_r; try reflexivity; assumption. Qed.
Lemma s_C : forall x y L c, splitR x y L -> splitR (with_C c x) (with_C c y) L.
Proof. intros x y L c R. destruct (s_read R) as (A & B & C & _). apply (@split_same x y L _ _ [] [c] [] R); cbn; rewrite ?app_nil_r; try reflexivity; assumption. Qed.
Lemma s_H : forall x y L h, splitR x y L -> splitR (with_H h x) (with_H h y) L.
Proof. intros x y L h R. destruct (s_read R) as (A & B & C & _). apply (@split_same x y L _ _ [] [] [h] R); cbn; rewrite ?app_nil_r; try reflexivity; assumption. Qed.
Lemma s_tick : forall x y L, splitR x y L -> splitR (tickw x) (tickw y) L.
Proof. intros x y L R. destruct (s_read R) as (A & B & C & _). apply (@split_same x y L _ _ [] [] [] R); cbn; rewrite ?app_nil_r; try reflexivity; try assumption. congruence. Qed.
Lemma s_bad : forall x y L, splitR x y L -> splitR (with_bad x) (with_bad y) L.
Proof. intros x y L (S & K0 & K). split; [|split; [exact K0|exact K]]. destruct S. constructor; try assumption. reflexivity. Qed.
Lemma s_alt : forall x y L r, splitR x y L -> splitR (with_alt r x) (with_alt r y) L.
Proof. intros x y L r (S & K0 & K). split; [|split; [exact K0|exact K]]. destruct S as [A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A]. constructor; try assumption.
  intro z. cbn [with_alt falt In]. rewrite (A z). tauto. Qed.
Lemma nth_snoc : forall (l:list access) a i b, nth_error (l ++ [a]) i = Some b -> (i < length l /\ nth_error l i = Some b) \/ (i = length l /\ b = a).
Proof. intros l a i b H. destruct (Nat.lt_ge_cases i (length l)) as [L|G].
  - left. rewrite nth_error_app1 in H by exact L. auto.
  - right. rewrite nth_error_app2 in H by exact G. destruct (i - length l) as [|n] eqn:E; [injection H as <-; split; [lia|reflexivity]|destruct n; discriminate H]. Qed.
Lemma s_A : forall x y L a, splitR x y L -> splitR (with_A a x) (with_A a y) L.
Proof. intros x y L a (S & K0 & K1 & K2 & K3 & K4 & K5 & K6). destruct (sp_count S) as (Ep & En & Len). split.
  - constructor.
    + exact (sp_bad S).
    + cbn. rewrite !length_app, Len. repeat split; assumption.
    + intros i b Hi. cbn [with_A fA] in *. apply nth_snoc in Hi as [[Lt Hi]|[-> ->]].
      * destruct (sp_acc S _ Hi) as [Q|Q]; [left|right; exact Q]. rewrite nth_error_app1; [exact Q|]. rewrite <- Len. exact Lt.
      * left. rewrite Len, nth_error_app2, Nat.sub_diag by lia. reflexivity.
    + exact (sp_hold S).
    + exact (sp_cov S).
    + exact (sp_edge_i S).
    + exact (sp_edge_k S).
    + exact (sp_blk S).
    + exact (sp_blk_k S).
    + exact (sp_end S).
    + exact (sp_alt S).
  - split; [exact K0|]. split; [exact K1|]. split; [exact K2|]. cbn [with_A fA fend]. rewrite length_app. cbn [length].
    split; [intros i Hi; apply K3 in Hi; lia|]. split; [intros i Hi; apply K4 in Hi; lia|]. split; [intros z i Hz Hi; pose proof (K5 z i Hz Hi); lia|exact K6]. Qed.
Lemma s_open : forall x y L p l s, splitR x y L -> splitR (open_blk p l s x) (open_blk p l s y) L.
Proof. intros x y L p l s (S & K0 & K1 & K2 & K3 & K4 & K5 & K6). destruct (sp_count S) as (Ep & En & Len).
  assert (B : forall w k, blook (open_blk p l s w) k = if Nat.eqb (fnblk w) k then mkB p l s s else blook w k).
  { intros w k. unfold blook. cbn [open_blk fblk]. rewrite alook_cons. destruct (Nat.eqb (fnblk w) k); reflexivity. }
  assert (Ha : forall w k, has (open_blk p l s w) k <-> fnblk w = k \/ has w k).
  { intros w k. unfold has. cbn [open_blk fblk]. rewrite alook_cons. destruct (Nat.eqb (fnblk w) k) eqn:E.
    - apply Nat.eqb_eq in E. split; [intros _; left; exact E|intros _; discriminate].
    - apply Nat.eqb_neq in E. split; [intro H; right; exact H|intros [H|H]; [contradiction|exact H]]. }
  split.
  - constructor.
    + exact (sp_bad S).
    + cbn. repeat split; try assumption. congruence.
    + exact (sp_acc S).
    + exact (sp_hold S).
    + exact (sp_cov S).
    + exact (sp_edge_i S).
    + exact (sp_edge_k S).
    + intros z k bl Hz Q. rewrite B. destruct (Nat.eqb (fnblk x) k) eqn:E; [|exact (sp_blk S _ _ Hz Q)].
      apply Nat.eqb_eq in E. assert (Hk : has (iw z) k) by (unfold has; rewrite Q; discriminate). destruct (K2 z k Hz Hk) as [P _]. lia.
    + intros k Q. rewrite !B, En. destruct (Nat.eqb (fnblk y) k); [reflexivity|exact (sp_blk_k S k Q)].
    + exact (sp_end S).
    + exact (sp_alt S).
  - split; [exact K0|]. split; [intros k Hk; apply Ha in Hk as [<-|Hk]; [cbn; lia|apply K1 in Hk; cbn; lia]|]. split.
    { intros z k Hz Hk. destruct (K2 z k Hz Hk) as [P N]. split; [cbn; lia|]. intro H. apply Ha in H as [H|H]; [lia|contradiction]. }
    split; [exact K3|]. split; [exact K4|]. split; [exact K5|].
    intros k Hk. apply Ha in Hk as [<-|Hk]; apply Ha; [left; exact En|right; apply K6; exact Hk]. Qed.
Lemma s_close : forall x y L i, splitR x y L -> has y i -> splitR (close_blk i x) (close_blk i y) L.
Proof. intros x y L i R Hi. pose proof (@splitR_blk x y L i) as Bi.
  assert (Eb : blook x i = blook y i).
  { destruct R as (S & _ & _ & A & _ & _ & _ & K). destruct (split_step_blk S K Hi) as [E|(z & Hz & Hk)]; [exact E|]. destruct (A z i Hz Hk). contradiction. }
  destruct R as (S & K0 & K1 & K2 & K3 & K4 & K5 & K6). destruct (sp_count S) as (Ep & En & Len).
  set (bl := mkB (bpar (blook y i)) (bloop (blook y i)) (bs (blook y i)) (fpos y)).
  assert (Bx : forall k, blook (close_blk i x) k = if Nat.eqb i k then bl else blook x k).
  { intro k. unfold blook at 1. cbn [close_blk fblk]. rewrite alook_cons. destruct (Nat.eqb i k); [unfold bl; rewrite Eb, Ep; reflexivity|reflexivity]. }
  assert (By : forall k, blook (close_blk i y) k = if Nat.eqb i k then bl else blook y k).
  { intro k. unfold blook at 1. cbn [close_blk fblk]. rewrite alook_cons. destruct (Nat.eqb i k); reflexivity. }
  assert (Ha : forall w k, has (close_blk i w) k <-> i = k \/ has w k).
  { intros w k. unfold has. cbn [close_blk fblk]. rewrite alook_cons. destruct (Nat.eqb i k) eqn:E.
    - apply Nat.eqb_eq in E. split; [intros _; left; exact E|intros _; discriminate].
    - apply Nat.eqb_neq in E. split; [intro H; right; exact H|intros [H|H]; [contradiction|exact H]]. }
  split.
  - constructor.
    + exact (sp_bad S).
    + cbn. repeat split; try assumption. congruence.
    + exact (sp_acc S).
    + exact (sp_hold S).
    + exact (sp_cov S).
    + exact (sp_edge_i S).
    + exact (sp_edge_k S).
    + intros z k b0 Hz Q. rewrite Bx. destruct (Nat.eqb i k) eqn:E; [|exact (sp_blk S _ _ Hz Q)].
      apply Nat.eqb_eq in E. subst k. assert (Hk : has (iw z) i) by (unfold has; rewrite Q; discriminate). destruct (K2 z i Hz Hk) as [_ N]. contradiction.
    + intros k Q. rewrite Bx, By. destruct (Nat.eqb i k); [reflexivity|exact (sp_blk_k S k Q)].
    + exact (sp_end S).
    + exact (sp_alt S).
  - split; [exact K0|]. split; [intros k Hk; apply Ha in Hk as [<-|Hk]; [exact (K1 i Hi)|exact (K1 k Hk)]|]. split.
    { intros z k Hz Hk. destruct (K2 z k Hz Hk) as [P N]. split; [exact P|]. intro H. apply Ha in H as [<-|H]; [contradiction|contradiction]. }
    split; [exact K3|]. split; [exact K4|]. split; [exact K5|].
    intros k Hk. apply Ha in Hk as [<-|Hk]; apply Ha; [left; reflexivity|right; apply K6; exact Hk]. Qed.

(** the two judgements run a call: what K skips is what the unfolding added *)
Lemma nth_prefix_glue : forall (a b:list access) i x, length a <= length b -> nth_error (a ++ skipn (length a) b) i = Some x ->
  (i < length a /\ nth_error a i = Some x) \/ (length a <= i /\ nth_error b i = Some x).
Proof. intros a b i x Le H. destruct (Nat.lt_ge_cases i (length a)) as [Lt|Ge].
  - left. rewrite nth_error_app1 in H by exact Lt. auto.
  - right. split; [exact Ge|]. rewrite nth_error_app2 in H by exact Ge. rewrite nth_error_skipn in H.
    replace (length a + (i - length a)) with i in H by lia. exact H. Qed.
Lemma glue_strip : forall w, glue w (strip w) = w.
Proof. intros [p f n bk e c a h en bad alt]. unfold glue, strip. cbn. rewrite !app_nil_r, orb_false_r.
  rewrite skipn_all2 by (rewrite repeat_length; lia). rewrite app_nil_r. reflexivity. Qed.
Lemma paste_split : forall P dt stop d F A Rr h g b x y L, splitR x y L ->
  let x2 := call_paste P dt stop d F A Rr h g b x in
  let y2 := skip (with_E (call_routes h A Rr) y) (call_paste P dt stop d F A Rr h g b y) in
  splitR x2 y2 (L ++ [place P dt stop d F A Rr h g b y]) /\ grows y y2.
Proof. intros P dt stop d F A Rr h g b x y L (S & K0 & K1 & K2 & K3 & K4 & K5 & K6) x2 y2.
  destruct (sp_count S) as (Ep & En & Len). set (s := strip y). set (Pp := call_paste P dt stop d F A Rr h g b s). set (n := length (fA y)) in *.
  assert (Es : strip x = s) by (unfold s, strip; rewrite Ep, K0, En, Len; reflexivity).
  assert (Ls : length (fA s) = n) by (unfold s, strip; cbn [fA]; apply repeat_length).
  destruct (@paste_frames P dt stop d F A Rr h g b x s) as [Fx _]; [rewrite Ls, Len; unfold n; lia|].
  destruct (@paste_frames P dt stop d F A Rr h g b y s) as [Fy LP]; [rewrite Ls; unfold n; lia|].
  assert (Gx : glue x s = x) by (rewrite <- Es; apply glue_strip).
  assert (Gy : glue y s = y) by (unfold s; apply glue_strip).
  assert (Ex : x2 = glue x Pp) by (unfold x2, Pp; rewrite <- Fx, Gx; reflexivity).
  assert (Ey : call_paste P dt stop d F A Rr h g b y = glue y Pp) by (unfold Pp; rewrite <- Fy, Gy; reflexivity).
  fold Pp in LP. assert (LP' : n <= length (fA Pp)) by (unfold n; exact LP).
  assert (Nb : forall k, has s k -> False) by (intros k Hk; apply Hk; reflexivity).
  destruct (@paste_keys P dt stop d F A Rr h g b s Nb eq_refl) as [PK PE]. fold Pp in PK, PE. cbv zeta in PK, PE.
  assert (PK' : forall k, has Pp k -> fnblk y <= k < fnblk Pp) by exact PK.
  assert (PE' : forall i, alook_ (fend Pp) i <> None -> n <= i < length (fA Pp)).
  { intros i Hi. apply PE in Hi. rewrite Ls in Hi. exact Hi. }
  assert (Mono : fnblk y <= fnblk Pp).
  { assert (Hi : has Pp (fnblk y)).
    { assert (Hc : forall i w, has (close_blk i w) i) by (intros i w; unfold has; cbn [close_blk fblk]; rewrite alook_cons, Nat.eqb_refl; discriminate).
      unfold Pp, call_paste. cbv zeta. change (fnblk (new_frame s)) with (fnblk y).
      match goal with |- context [declare_params ?a ?b ?c ?d ?e] => destruct (declare_params a b c d e) as [G1 w1] end.
      match goal with |- context [walk_body ?a ?b ?c ?d ?e ?f ?g ?h] => destruct (walk_body a b c d e f g h) as [G2 w2] end.
      apply Hc. }
    apply PK' in Hi. lia. }
  assert (LenP : length (fA (glue y Pp)) = length (fA Pp)) by (apply glue_len; unfold n in LP'; exact LP').
  assert (Y : y2 = mkF (fpos Pp) (fnf Pp) (fnblk Pp) (fblk y) (fE_ y ++ call_routes h A Rr) (fC y)
                        (fA y ++ repeat (dummy (Datatypes.S (fnf y))) (length (fA Pp) - n)) (fH y) (fend y) (fbad y) (falt y)).
  { unfold y2, skip. rewrite Ey, LenP. reflexivity. }
  assert (LenY : length (fA y ++ repeat (dummy (Datatypes.S (fnf y))) (length (fA Pp) - n)) = length (fA Pp)).
  { rewrite length_app, repeat_length. fold n. lia. }
  split; [|split; [rewrite Y; cbn [fA]; rewrite LenY; exact LP'|intros k Hk; rewrite Y; exact Hk]].
  set (I := place P dt stop d F A Rr h g b y). assert (IW : iw I = Pp) by reflexivity.
  assert (XA : fA x2 = fA x ++ skipn (length (fA x)) (fA Pp)) by (rewrite Ex; reflexivity).
  split.
  - constructor.
    + rewrite Ex, Y. cbn [glue fbad]. rewrite existsb_app. cbn [existsb]. rewrite IW, (sp_bad S), orb_false_r, orb_assoc. reflexivity.
    + rewrite Ex, Y. cbn [glue fpos fnblk fA]. repeat split. rewrite LenY, length_app, length_skipn, Len. fold n. lia.
    + intros i a Hi. rewrite XA in Hi. apply nth_prefix_glue in Hi as [[Lt Hi]|[Ge Hi]]; [|right|rewrite Len; exact LP'].
      * destruct (sp_acc S _ Hi) as [Q|(z & Hz & Q)].
        -- left. rewrite Y. cbn [fA]. rewrite nth_error_app1; [exact Q|]. fold n. rewrite <- Len. exact Lt.
        -- right. exists z. split; [apply in_app_iff; left; exact Hz|exact Q].
      * exists I. split; [apply in_app_iff; right; left; reflexivity|rewrite IW; exact Hi].
    + intro z. rewrite Ex, Y. cbn [glue fH]. rewrite in_app_iff, in_some_app, IW, (sp_hold S). tauto.
    + intro c. rewrite Ex, Y. cbn [glue fC]. rewrite in_app_iff, in_some_app, IW, (sp_cov S). tauto.
    + intro e. rewrite Ex, Y. cbn [glue fE_]. rewrite !in_app_iff, in_some_app, IW. pose proof (sp_edge_i S e). tauto.
    + intro e. rewrite Ex, Y. cbn [glue fE_]. rewrite !in_app_iff, in_some_app. change (gam I) with (call_routes h A Rr). pose proof (sp_edge_k S e). tauto.
    + intros z k bl Hz Q. unfold blook. rewrite Ex. cbn [glue fblk]. rewrite alook_app. apply in_app_iff in Hz as [Hz|[<-|[]]].
      * assert (Hk : has (iw z) k) by (unfold has; rewrite Q; discriminate). destruct (K2 z k Hz Hk) as [Lt _].
        assert (alook_ (fblk Pp) k = None) as ->. { destruct (alook_ (fblk Pp) k) eqn:E; [|reflexivity]. assert (has Pp k) by (unfold has; rewrite E; discriminate). apply PK' in H. lia. }
        exact (sp_blk S _ _ Hz Q).
      * rewrite IW in Q. rewrite Q. reflexivity.
    + intros k Q. assert (QP : alook_ (fblk Pp) k = None) by (rewrite <- IW; apply Q, in_app_iff; right; left; reflexivity).
      unfold blook. rewrite Ex, Y. cbn [glue fblk]. rewrite alook_app, QP. apply (sp_blk_k S). intros z Hz. apply Q, in_app_iff. left. exact Hz.
    + intros i o. rewrite Ex, Y. cbn [glue fend]. rewrite alook_app. destruct (alook_ (fend Pp) i) as [v|] eqn:E.
      * assert (Qi : n <= i < length (fA Pp)) by (apply PE'; rewrite E; discriminate). split.
        -- intro H. right. exists I. split; [apply in_app_iff; right; left; reflexivity|rewrite IW, E; exact H].
        -- intros [H|(z & Hz & H)].
           ++ assert (Q : alook_ (fend y) i <> None) by (rewrite H; discriminate). apply K3 in Q. lia.
           ++ apply in_app_iff in Hz as [Hz|[<-|[]]]; [|rewrite IW, E in H; exact H].
              assert (Q : alook_ (fend (iw z)) i <> None) by (rewrite H; discriminate). apply (K5 z i Hz) in Q. lia.
      * rewrite (sp_end S). split; (intros [H|(z & Hz & H)]; [left; exact H|right]).
        -- exists z. split; [apply in_app_iff; left; exact Hz|exact H].
        -- apply in_app_iff in Hz as [Hz|[<-|[]]]; [exists z; auto|rewrite IW, E in H; discriminate H].
    + intro r. rewrite Ex, Y. cbn [glue falt]. rewrite in_app_iff, in_some_app, IW, (sp_alt S). tauto.
  - split; [rewrite Ex, Y; reflexivity|]. split.
    { intros k Hk. rewrite Y in Hk |- *. cbn [fnblk]. apply K1 in Hk. lia. }
    split.
    { intros z k Hz Hk. rewrite Y. cbn [fnblk]. apply in_app_iff in Hz as [Hz|[<-|[]]].
      - destruct (K2 z k Hz Hk) as [Lt N]. split; [lia|]. exact N.
      - rewrite IW in Hk. apply PK' in Hk. split; [lia|]. intro H. apply K1 in H. lia. }
    split.
    { intros i Hi. rewrite Y in Hi |- *. cbn [fend fA] in *. rewrite LenY. apply K3 in Hi. lia. }
    split.
    { intros i Hi. rewrite Ex in Hi. cbn [glue fend] in Hi. rewrite Y. cbn [fA]. rewrite LenY, alook_app in *.
      destruct (alook_ (fend Pp) i) as [v|] eqn:E; [apply PE'; rewrite E; discriminate|apply K4 in Hi; lia]. }
    split.
    { intros z i Hz Hi. rewrite Y. cbn [fA]. rewrite LenY. apply in_app_iff in Hz as [Hz|[<-|[]]].
      - apply (K5 z i Hz) in Hi. lia.
      - rewrite IW in Hi. apply PE'. exact Hi. }
    intros k Hk. rewrite Y in Hk. rewrite Ex. unfold has. cbn [glue fblk]. rewrite alook_app. destruct (alook_ (fblk Pp) k); [discriminate|apply K6; exact Hk]. Qed.

Lemma split_calls : forall P dt stop d, callQ splitR (call_s P dt stop (S d)) (call_K P dt stop d).
Proof. intros P dt stop d F x y L y0 v g args b H Hb. destruct (find_fn P g) as [h|] eqn:E.
  2:{ unfold call_K. rewrite E. cbn [call_s]. rewrite E. rewrite app_nil_r. split; [reflexivity|apply (q_bad s_bad); exact H]. }
  unfold call_K. rewrite E. rewrite (@call_f_unf P dt stop d F x v g args b h E). cbv zeta.
  change (call_A F x h args) with (call_A F y h args). change (call_R F x) with (call_R F y). rewrite (proj1 (s_read (proj1 H))).
  assert (H1 : Q splitR (call_pre F x h args b) (call_pre F y h args b) L y0).
  { exact (@q_pre splitR s_read s_E s_C s_A s_H s_bad F h args b x y L y0 H). }
  set (x1 := call_pre F x h args b) in *. set (y1 := call_pre F y h args b) in *.
  destruct (stop g (fstack F)).
  - pose proof (q_E s_E (call_routes h (call_A F y h args) (call_R F y)) H1) as H2.
    pose proof (@q_post splitR s_read s_E s_C s_A s_tick F (fpos y) (call_R F y) h v _ _ L y0 H2) as [E1 D1].
    destruct (call_post F (with_E _ x1) _ _ h v) as [G1 x3], (call_post F (with_E _ y1) _ _ h v) as [G2 y3]. rewrite app_nil_r. split; [exact E1|assumption].
  - destruct H1 as [R1 Gr1]. pose proof (@paste_split P dt stop d F (call_A F y h args) (call_R F y) h g b x1 y1 L R1) as [R2 Gr2].
    cbv zeta in R2, Gr2.
    set (x2 := call_paste P dt stop d F _ _ h g b x1) in *. set (y2 := skip _ (call_paste P dt stop d F _ _ h g b y1)) in *.
    assert (H2 : Q splitR x2 y2 (L ++ [place P dt stop d F (call_A F y h args) (call_R F y) h g b y1]) y0).
    { split; [exact R2|eapply grows_trans; eassumption]. }
    pose proof (@q_post splitR s_read s_E s_C s_A s_tick F (fpos y) (call_R F y) h v _ _ _ y0 H2) as [E1 D1].
    destruct (call_post F x2 _ _ h v) as [G1 x3], (call_post F y2 _ _ h v) as [G2 y3]. split; [exact E1|assumption]. Qed.

(** the walk: the unfolding splits into K and the placed callees *)
Lemma unfolding_splits : forall P dt stop entry, wf P entry = true -> forall d n g stack, In n (reachable (res_prog P) entry) -> find_fn (res_prog P) n = Some g ->
  split (fst (fst (facts_at (res_prog P) dt stop (S d) stack g))) (fst (fst (fst (facts_K (res_prog P) dt stop d stack g)))) (snd (facts_K (res_prog P) dt stop d stack g)) /\
  snd (fst (facts_at (res_prog P) dt stop (S d) stack g)) = snd (fst (fst (facts_K (res_prog P) dt stop d stack g))) /\
  snd (facts_at (res_prog P) dt stop (S d) stack g) = snd (fst (facts_K (res_prog P) dt stop d stack g)).
Proof. intros P dt stop entry _ d n g stack _ _. unfold facts_at, facts_K. cbv zeta.
  set (Pr := res_prog P).
  match goal with |- context [declare_params Pr g 0 (new_fr Pr g 0 (Some HRet) stack (0,0)) ?w] => set (w0 := w) end.
  assert (H0 : Q splitR w0 w0 [] w0).
  { split; [|apply grows_refl]. assert (N : forall X (l:inst -> list X) a, ~ in_some l [] a) by (intros X l a (i & [] & _)).
    split.
    - constructor.
      + reflexivity.
      + repeat split.
      + intros i a H. left. exact H.
      + intro h. split; [intro I; left; exact I|intros [I|I]; [exact I|destruct (N _ _ _ I)]].
      + intro c. split; [intro I; left; exact I|intros [I|I]; [exact I|destruct (N _ _ _ I)]].
      + intro e. split; [intro I; left; split; exact I|intros [[I _]|I]; [exact I|destruct (N _ _ _ I)]].
      + intro e. split; [intro I; left; split; exact I|intros [[_ I]|I]; [exact I|destruct (N _ _ _ I)]].
      + intros x k bl [].
      + reflexivity.
      + intros i o. split; [intro H; left; exact H|intros [H|(x & [] & _)]; exact H].
      + intro r. split; [intro I; left; exact I|intros [I|I]; [exact I|destruct (N _ _ _ I)]].
    - split; [reflexivity|]. split.
      { intros k Hk. unfold has, w0 in Hk. cbn [with_C open_blk fblk facts0 fnblk] in Hk. rewrite alook_cons in Hk.
        destruct (Nat.eqb 0 k) eqn:E; [apply Nat.eqb_eq in E; subst; cbn; lia|]. exfalso. apply Hk. reflexivity. }
      split; [intros z k []|]. split; [intros i Hi; exfalso; apply Hi; reflexivity|]. split; [intros i Hi; exfalso; apply Hi; reflexivity|].
      split; [intros z i []|auto]. }
  assert (Hb0 : has w0 0) by (unfold has, w0; cbn [with_C open_blk fblk facts0 fnblk]; rewrite alook_cons; discriminate).
  set (F := new_fr Pr g 0 (Some HRet) stack (0,0)).
  pose proof (@q_params Pr splitR splitR_blk s_C g 0 F _ _ [] w0 H0 Hb0) as [E1 D1].
  destruct (declare_params Pr g 0 F w0) as [F1 x1]. cbn [fst snd] in E1, D1. clear E1.
  set (Ar := map (fun p => (fst p, HArg 0 0 (fst p))) (filter (fun p => holder_ (snd p)) (params g))).
  match goal with |- context [fold_left ?f Ar x1] => set (bind := f) end.
  assert (D2 : Q splitR (fold_left bind Ar x1) (fold_left bind Ar x1) [] w0).
  { clearbody Ar. revert x1 D1. induction Ar as [|pa r IH]; intros x1 D1; [exact D1|]. cbn [fold_left]. apply IH.
    unfold bind. apply (q_E s_E), (q_C s_C). exact D1. }
  set (x2 := fold_left bind Ar x1) in *.
  assert (Hb2 : has x2 0) by (apply (proj2 (proj2 D2)); exact Hb0).
  assert (D3 : Q splitR x2 x2 [] x2) by (split; [exact (proj1 D2)|apply grows_refl]).
  pose proof (@q_body Pr dt splitR s_read splitR_blk s_E s_C s_A s_H s_bad s_tick s_open s_close s_alt _ _
                (split_calls Pr dt stop d) (body g) 0 (map fst (params g)) F1 x2 x2 [] x2 D3 Hb2) as C.
  destruct (walk_body Pr dt (call_s Pr dt stop (S d)) (body g) 0 (map fst (params g)) F1 x2) as [F3 x3].
  destruct (walk_list_L Pr dt (call_K Pr dt stop d) (walk_s_L Pr dt (call_K Pr dt stop d)) (body g) 0 (map fst (params g)) F1 x2 []) as [[F4 y3] L].
  destruct C as (<- & D4).
  assert (Hb3 : has y3 0) by (apply (proj2 (proj2 D4)); exact Hb2).
  assert (D5 : Q splitR x3 y3 L y3) by (split; [exact (proj1 D4)|apply grows_refl]).
  pose proof (@q_close splitR s_close _ _ _ _ 0 D5 Hb3) as D7. cbn [fst snd]. split; [exact (proj1 (proj1 D7))|split; reflexivity]. Qed.
End WithTable.
