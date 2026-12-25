(** Monotonicity.v -- monotonicity of acceptance, and subroutine pointers. *)
(** 1. Facts with fewer edges and lifetimes, weaker tribes and accesses ([facts_le]) are accepted where the larger ones are.
    2. The walk keeps [facts_le]: a body walked over smaller facts, with a smaller caller, gives smaller facts (by the lockstep of [ModuleInline.Rel]).
    3. A call judged by a signature with fewer routes is smaller: a body accepted with the routes of the type of a subroutine pointer is accepted
       with the routes of any subroutine that the pointer may hold (those are among the type's). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Lower Rule Ways Check LeadsMap Wf CallContract ModuleInline.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(* ====================== 1. the order of facts ====================== *)
(** [t'] is a weaker tribe than [t]: whatever disturbs it disturbs [t] *)
Definition tribe_le (t' t:kd) : Prop := forall m, clash m t' = true -> clash m t = true.
(** [a'] is a weaker access than [a]: the same place at the same position, and it disturbs no more *)
Definition acc_le (a' a:access) : Prop :=
  apos a' = apos a /\ abase a' = abase a /\ apath a' = apath a /\ forall t, clash (amode a') t = true -> clash (amode a) t = true.
Definition hold_le (h' h:hold) : Prop :=
  hpos h' = hpos h /\ hbase h' = hbase h /\ hpath h' = hpath h /\ hnode h' = hnode h /\ hblk h' = hblk h /\ hborn h' = hborn h /\
  hown h' = hown h /\ tribe_le (htr h') (htr h).
Record facts_le (x y:facts) : Prop := {
  fl_pos : fpos x = fpos y; fl_nf : fnf x = fnf y; fl_nb : fnblk x = fnblk y; fl_blk : fblk x = fblk y; fl_end : fend x = fend y;
  fl_bad : fbad x = true -> fbad y = true;
  fl_E : incl (fE_ x) (fE_ y); fl_C : incl (fC x) (fC y);
  fl_H : forall h, In h (fH x) -> exists h', In h' (fH y) /\ hold_le h h';
  fl_A : Forall2 acc_le (fA x) (fA y);
  fl_alt : falt x = falt y }.

Lemma tribe_refl : forall t, tribe_le t t. Proof. intros t m H. exact H. Qed.
Lemma acc_refl : forall a, acc_le a a. Proof. intros. repeat split; auto. Qed.
Lemma hold_refl : forall h, hold_le h h. Proof. intros. repeat split; auto using tribe_refl. Qed.
Lemma f2_refl : forall l, Forall2 acc_le l l. Proof. intros l. induction l; constructor; auto using acc_refl. Qed.
Lemma facts_le_refl : forall x, facts_le x x.
Proof. intros. constructor; auto using incl_refl, f2_refl. intros h I. exists h. split; [exact I|apply hold_refl]. Qed.

Section Accept.
  Variables (x y:facts).
  Hypothesis L : facts_le x y.
  Lemma le_blook : forall b, blook x b = blook y b. Proof. intro b. unfold blook. rewrite (fl_blk L). reflexivity. Qed.
  Lemma le_blocks : forall i, blocks_of x i = blocks_of y i.
  Proof. intro i. unfold blocks_of. rewrite (fl_nb L). generalize (S (fnblk y)). intro n. revert i.
    induction n as [|n IH]; intro i; cbn [ancestors]; [reflexivity|]. rewrite le_blook. destruct (bpar (blook y i)); [rewrite IH|]; reflexivity. Qed.
  Lemma le_depends : forall a b, depends (fE_ x) a b -> depends (fE_ y) a b.
  Proof. intros a b H. induction H as [a b H|a|a b c _ IH1 _ IH2]; [apply rt_step; exact (fl_E L _ H)|apply rt_refl|eapply rt_trans; eassumption]. Qed.
  Lemma le_cover : forall n c, dep_cover x n c -> dep_cover y n c.
  Proof. intros n c (I & m & D & J). split; [exact (fl_C L _ I)|]. exists m. split; [exact (le_depends D)|exact J]. Qed.
  Lemma le_cov_end : forall c, cov_end x c = cov_end y c.
  Proof. intro c. unfold cov_end. destruct (chi_blk c); [rewrite le_blook|]; reflexivity. Qed.
  Variables (h h':hold).
  Hypothesis Hh : hold_le h h'.
  Lemma le_carried : forall b, s6_carried x h b -> s6_carried y h' b.
  Proof. destruct Hh as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & _). intros b (A & B & C & Nb & Nl & c & D & E).
    unfold s6_carried. rewrite <- P1, <- P4, <- P5. split; [rewrite <- le_blocks; exact A|]. split; [rewrite <- le_blook; exact B|]. split.
    - unfold born_within in *. rewrite <- P6. destruct (hborn h) as [[bo so]|]; [|reflexivity]. unfold within_ in *. rewrite <- le_blocks. exact C.
    - rewrite <- !le_blook. split; [exact (@leads_same _ _ (fl_pos L) (fl_blk L) (fl_alt L) _ _ Nb)|]. split; [unfold left; rewrite <- (fl_alt L); exact Nl|]. exists c. split; [exact (le_cover D)|]. rewrite <- le_cov_end. exact E. Qed.
  Lemma le_holds : forall a, holds_at x h a -> holds_at y h' a.
  Proof. pose proof Hh as (P1 & P2 & P3 & P4 & _). intros a (c & D & Lc & E). exists c. rewrite <- P4. split; [exact (le_cover D)|].
    split; [exact Lc|rewrite <- le_cov_end; exact E]. Qed.
  Lemma le_used : forall a, still_used x h a -> still_used y h' a.
  Proof. pose proof Hh as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & _). intros a [[[A B] Na]|(b & C & D & Hd)].
    - left. split; [|rewrite <- P1; exact (@leads_same _ _ (fl_pos L) (fl_blk L) (fl_alt L) _ _ Na)].
      unfold s5_live. rewrite <- P1. split; [exact A|]. destruct B as [B|B]; [left; exact B|right; exact (le_holds B)].
    - right. exists b. split; [exact (le_carried C)|]. split; [rewrite <- le_blook; exact D|exact (le_holds Hd)]. Qed.
  Lemma le_dangles : dangles x h -> dangles y h'.
  Proof. destruct Hh as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & _). unfold dangles. rewrite <- P6, <- P3, <- P4. destruct (hborn h) as [[bo so]|]; [|auto].
    intros (A & S0 & c & D & E). split; [exact A|]. split; [rewrite <- (fl_alt L); exact S0|]. exists c. split; [exact (le_cover D)|rewrite <- le_cov_end, <- le_blook; exact E]. Qed.
  Lemma le_disturbs : forall i a a', acc_le a a' -> disturbs x h i a -> disturbs y h' i a'.
  Proof. pose proof Hh as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & T). intros i a a' (Q1 & Q2 & Q3 & M) (A & B & C & D & E). unfold disturbs.
    rewrite <- Q1, <- Q2, <- Q3, <- P2, <- P3, <- P7. split; [exact A|]. split; [exact (le_used B)|]. split.
    - destruct C as [C|(b & C)]; [left; exact C|right; exists b; exact (le_carried C)].
    - split; [exact (M _ (T _ D))|]. intros o F G. rewrite <- (fl_end L) in F. apply (E _ F). intros c K.
      specialize (G c). rewrite <- P4 in G. specialize (G (le_cover K)). rewrite <- le_blook, <- le_cov_end in G. exact G. Qed.
End Accept.

Lemma f2_nth : forall (A:Type) (R:A -> A -> Prop) l l', Forall2 R l l' -> forall i a, nth_error l i = Some a -> exists a', nth_error l' i = Some a' /\ R a a'.
Proof. intros A R l l' H. induction H as [|a b l l' Hab H IH]; intros [|i] c Q; cbn in *; try discriminate.
  - injection Q as <-. exists b. auto.
  - exact (IH _ _ Q). Qed.

(** the order keeps acceptance: (7), (8) *)
Theorem accept_mono : forall x y, facts_le x y -> s7_s8_ok y -> s7_s8_ok x.
Proof. intros x y L [B H]. split.
  - destruct (fbad x) eqn:Q; [|reflexivity]. rewrite (fl_bad L Q) in B. discriminate B.
  - intros h I. destruct (fl_H L _ I) as (h' & I' & Hh). destruct (H _ I') as [D K]. split.
    + intro Q. exact (D (le_dangles L Hh Q)).
    + intros i a Na Q. destruct (f2_nth (fl_A L) _ Na) as (a' & Na' & Ha). exact (K _ _ Na' (le_disturbs L Hh Ha Q)). Qed.
(** ... and (11) *)
Theorem routes_mono : forall x y g A R, facts_le x y -> s11_routes_ok g y A R -> s11_routes_ok g x A R.
Proof. intros x y g A R L H s t Is It D. apply (H s t Is It).
  clear - L D. induction D as [a b E|a|a b c _ IH1 _ IH2]; [apply rt_step|apply rt_refl|eapply rt_trans; eassumption].
  unfold edge_rel in *. apply in_app_iff in E as [E|E]; apply in_app_iff; [left; exact (fl_E L _ E)|right; exact E]. Qed.

(* ====================== 2. the walk keeps the order ====================== *)
Lemma le_tail : forall x y e e' , facts_le x y -> incl e e' -> facts_le (with_E e x) (with_E e' y).
Proof. intros x y e e' [] I. constructor; cbn [with_E fpos fnf fnblk fblk fE_ fC fA fH fend fbad]; auto.
  intros z Z. apply in_app_iff in Z as [Z|Z]; apply in_app_iff; [left; auto|right; auto]. Qed.
Lemma incl_app2 : forall (A:Type) (a b c:list A), incl a b -> incl (c ++ a) (c ++ b).
Proof. intros. apply incl_app; [apply incl_appl, incl_refl|apply incl_appr; assumption]. Qed.

Section Keep.
  Let R (x y:facts) (L:list inst) : Prop := facts_le x y.
  Lemma k_read : forall x y L, R x y L -> fpos x = fpos y /\ fnf x = fnf y /\ fnblk x = fnblk y /\ length (fA x) = length (fA y).
  Proof. intros x y L H. repeat split; [apply (fl_pos H)|apply (fl_nf H)|apply (fl_nb H)|].
    pose proof (fl_A H) as F. clear - F. induction F; cbn; congruence. Qed.
  Lemma k_blk : forall x y L b, R x y L -> has y b -> blook x b = blook y b.
  Proof. intros x y L b H _. exact (le_blook H b). Qed.
  Ltac fl H := destruct H as [Qpos Qnf Qnb Qblk Qend Qbad QE QC QH QA Qalt]; constructor;
    cbn [with_E with_C with_A with_H with_end with_bad tickw new_frame open_blk close_blk fpos fnf fnblk fblk fE_ fC fA fH fend fbad falt].
  Ltac other := first [assumption | congruence | reflexivity].
  Lemma k_E : forall x y L e, R x y L -> R (with_E e x) (with_E e y) L.
  Proof. intros x y L e H. apply le_tail; [exact H|apply incl_refl]. Qed.
  Lemma k_C : forall x y L c, R x y L -> R (with_C c x) (with_C c y) L.
  Proof. intros x y L c H. unfold R in *. fl H; try other. all: apply incl_app; [apply incl_appl; exact QC|apply incl_appr, incl_refl]. Qed.
  Lemma k_A : forall x y L a, R x y L -> R (with_A a x) (with_A a y) L.
  Proof. intros x y L a H. unfold R in *. fl H; try other. apply Forall2_app; [exact QA|constructor; [apply acc_refl|constructor]]. Qed.
  Lemma k_H : forall x y L h, R x y L -> R (with_H h x) (with_H h y) L.
  Proof. intros x y L h H. unfold R in *. fl H; try other. all: intros z Z; apply in_app_iff in Z as [Z|[<-|[]]].
    - destruct (QH _ Z) as (z' & I & Q). exists z'. split; [apply in_app_iff; left; exact I|exact Q].
    - exists h. split; [apply in_app_iff; right; left; reflexivity|apply hold_refl]. Qed.
  Lemma k_end : forall x y L a o, R x y L -> R (with_end (length (fA y)) o (with_A a x)) (with_end (length (fA y)) o (with_A a y)) L.
  Proof. intros x y L a o H. pose proof (k_A a H) as H1. unfold R in *. fl H1; try other.
    all: first [exact QA | exact QE | exact QC | exact QH | exact Qbad | (cbn in Qend; congruence) | (f_equal; cbn in Qend; exact Qend)]. Qed.
  Lemma k_bad : forall x y L, R x y L -> R (with_bad x) (with_bad y) L.
  Proof. intros x y L H. unfold R in *. fl H; try other. all: auto. Qed.
  Lemma k_tick : forall x y L, R x y L -> R (tickw x) (tickw y) L.
  Proof. intros x y L H. unfold R in *. fl H; try other. Qed.
  Lemma k_new : forall x y L, R x y L -> R (new_frame x) (new_frame y) L.
  Proof. intros x y L H. unfold R in *. fl H; try other. Qed.
  Lemma k_open : forall x y L p l s, R x y L -> R (open_blk p l s x) (open_blk p l s y) L.
  Proof. intros x y L p l s H. unfold R in *. fl H; try other. Qed.
  Lemma k_close : forall x y L i, R x y L -> has y i -> R (close_blk i x) (close_blk i y) L.
  Proof. intros x y L i H _. pose proof (le_blook H i) as B. unfold R in *. fl H; try other. Qed.
  Lemma k_alt : forall x y L r, R x y L -> R (with_alt r x) (with_alt r y) L.
  Proof. intros x y L r H. unfold R in *. destruct H as [Qpos Qnf Qnb Qblk Qend Qbad QE QC QH QA Qalt]; constructor; cbn [with_alt fpos fnf fnblk fblk fE_ fC fA fH fend fbad falt]; try assumption. congruence. Qed.
End Keep.

(* ====================== the walk and the signatures of the programme ====================== *)
(** two programmes whose subroutines have the same parameters and results: routes may differ *)
Definition same_sigs (P1 P2:prog) : Prop := forall n, option_map (fun h => (params h, ret h)) (find_fn P1 n) = option_map (fun h => (params h, ret h)) (find_fn P2 n).

Section Sig.
  Variables P1 P2 : prog.
  Hypothesis S : same_sigs P1 P2.
  Lemma sig_params : forall n, match find_fn P1 n, find_fn P2 n with
     | Some a, Some b => params a = params b /\ ret a = ret b | None, None => True | _, _ => False end.
  Proof. intro n. pose proof (S n) as Q. destruct (find_fn P1 n), (find_fn P2 n); cbn in Q; try discriminate Q; [injection Q; auto|exact Logic.I]. Qed.
  Lemma sig_transfers : forall F st v, transfers P1 F st v = transfers P2 F st v.
  Proof. intros F st v. destruct st; try reflexivity. cbn [transfers]. match goal with |- context [find_fn P1 ?q] => pose proof (sig_params q) as Q; destruct (find_fn P1 q), (find_fn P2 q) end;
    try contradiction; [destruct Q as [Q _]; rewrite Q; reflexivity|reflexivity]. Qed.
  Lemma sig_empties : forall F v st, s5_empties P1 F st v = s5_empties P2 F st v.
  Proof. intros F v st. apply empties_ext. intros x _ _. apply sig_transfers. Qed.
  Lemma sig_early : forall F l v, s5_early P1 F l v = s5_early P2 F l v.
  Proof. intros F l v. unfold s5_early. destruct (last_mention l v); [rewrite sig_empties|]; reflexivity. Qed.
  Lemma sig_ended : forall F w b st rest d, s5_ended P1 F w b st rest d = s5_ended P2 F w b st rest d.
  Proof. intros F w b st rest d. unfold s5_ended. revert w. induction d as [|v r IH]; intro w; [reflexivity|]. cbn [fold_left].
    assert (E : ends_here P1 F st rest v = ends_here P2 F st rest v) by (unfold ends_here; rewrite sig_empties; reflexivity). rewrite E. apply IH. Qed.
  Variables (dt:nat -> bool) (call:caller).
  Lemma sig_list : forall l, Forall (fun s => forall b F w, walk_s P1 dt call s b F w = walk_s P2 dt call s b F w) l ->
    forall b d F w, walk_list P1 dt call (walk_s P1 dt call) l b d F w = walk_list P2 dt call (walk_s P2 dt call) l b d F w.
  Proof. intros l H. induction H as [|s r Hs _ IH]; intros b d F w; [reflexivity|].
    destruct s; cbn [walk_list compound];
      try (destruct (s_leaf dt call _ r b F _) as [F1 w1] eqn:E; rewrite ?sig_ended; rewrite ?E; apply IH);
      try (rewrite sig_ended, E; apply IH);
      try (rewrite Hs; match goal with |- context [walk_s P2 dt call ?s ?b ?F ?w] => destruct (walk_s P2 dt call s b F w) as [F1 w1] end; rewrite sig_ended; apply IH).
    all: try (rewrite sig_early; destruct (s5_declare _ _ _ _ _ _) as [F1 w1]; apply IH).
    all: try (rewrite sig_ended; destruct (s_leaf dt call _ r b F _) as [F1 w1]; apply IH). Qed.
  Lemma sig_walk : forall s b F w, walk_s P1 dt call s b F w = walk_s P2 dt call s b F w.
  Proof. apply (stmt_ind_l (fun s => forall b F w, walk_s P1 dt call s b F w = walk_s P2 dt call s b F w)). intro s.
    destruct s; try (intros b0 F0 w0; reflexivity).
    - intros Ha Hb bb F0 w0. cbn [walk_s]. cbv zeta. rewrite (sig_list Ha).
      match goal with |- context [walk_list P2 dt call ?ws ?l ?i ?d ?F ?u] => destruct (walk_list P2 dt call ws l i d F u) as [F1 w1] end. rewrite (sig_list Hb). reflexivity.
    - intros Hl bb F0 w0. cbn [walk_s]. cbv zeta. rewrite (sig_list Hl). reflexivity.
    - intros Hl bb F0 w0. cbn [walk_s]. cbv zeta. rewrite (sig_list Hl). reflexivity.
    - intros Hl bb F0 w0. cbn [walk_s]. cbv zeta. rewrite (sig_list Hl). reflexivity. Qed.
  Lemma sig_body : forall l b d F w, walk_body P1 dt call l b d F w = walk_body P2 dt call l b d F w.
  Proof. intros. unfold walk_body. apply sig_list, Forall_forall. intros s _ . apply sig_walk. Qed.
  Lemma sig_declare : forall g b F w, declare_params P1 g b F w = declare_params P2 g b F w.
  Proof. intros g b F w. unfold declare_params. generalize (F,w). induction (params g) as [|p r IH]; intro z; [reflexivity|]. cbn [fold_left].
    destruct z as [F0 w0]. rewrite sig_early. apply IH. Qed.
End Sig.

(* ====================== 3. subroutine pointers ====================== *)
(** the typing of a body reads of a callee its result type alone *)
Lemma infer_sig : forall P1 P2, same_sigs P1 P2 -> forall l ti, infer_b P1 l ti = infer_b P2 l ti.
Proof. intros P1 P2 S.
  assert (St : forall s ti, infer_s P1 s ti = infer_s P2 s ti).
  { apply (stmt_ind_l (fun s => forall ti, infer_s P1 s ti = infer_s P2 s ti)). intro s.
    assert (M : forall l, Forall (fun s => forall ti, infer_s P1 s ti = infer_s P2 s ti) l -> forall ti,
      (fix go (l:list stmt) (ti:tinfo) {struct l} : tinfo := match l with [] => ti | z::r => go r (infer_s P1 z ti) end) l ti =
      (fix go (l:list stmt) (ti:tinfo) {struct l} : tinfo := match l with [] => ti | z::r => go r (infer_s P2 z ti) end) l ti).
    { intros l H. induction H as [|z r Hz _ IH]; intro ti; [reflexivity|]. rewrite Hz. apply IH. }
    destruct s; try (intro ti; reflexivity).
    - intros Ha Hb ti. cbn [infer_s]. rewrite (M _ Ha). apply (M _ Hb).
    - intros H ti. cbn [infer_s]. apply (M _ H).
    - intros H ti. cbn [infer_s]. apply (M _ H).
    - intro ti. cbn [infer_s infer_leaf]. match goal with |- context [match ?o with [] => _ | _ :: _ => _ end] => destruct o end; [reflexivity|].
      match goal with |- context [find_fn P1 ?q] => pose proof (S q) as Q; destruct (find_fn P1 q), (find_fn P2 q) end; cbn in Q; try discriminate Q; [injection Q as _ ->; reflexivity|reflexivity].
    - intros H ti. cbn [infer_s]. apply (M _ H). }
  induction l as [|s r IH]; intro ti; [reflexivity|]. cbn [infer_b]. rewrite St. apply IH. Qed.

Lemma routes_incl : forall r r' A Rr, incl r r' -> further_ret r = further_ret r' -> incl (s10_routes r A Rr) (s10_routes r' A Rr).
Proof. intros r r' A Rr I Fr. unfold s10_routes. rewrite Fr. repeat (apply incl_app2).
  intros z Z. apply in_flat_map in Z as (p & Ip & Z). apply in_flat_map. exists p. split; [exact (I _ Ip)|exact Z]. Qed.

End WithTable.
Ltac ks := first [exact @k_read | exact @k_blk | exact @k_E | exact @k_C | exact @k_A | exact @k_H | exact @k_end
  | exact @k_bad | exact @k_tick | exact @k_new | exact @k_open | exact @k_close | exact @k_alt].
Section WithTable.
Context {TB:Table}.
Section Pointers.
  (** [P1]: the subroutine that the pointer may hold, with its own routes; [P2]: with the routes of the type of the pointer *)
  Variables (P1 P2:prog) (dt:nat -> bool).
  Hypothesis S : same_sigs P1 P2.
  Hypothesis Len : length P1 = length P2.
  Hypothesis Fewer : forall n a b, find_fn P1 n = Some a -> find_fn P2 n = Some b -> incl (s12_routes a) (s12_routes b).
  (** both name a route to [**return], or neither does: where the signature names none, the result may move from two behind to one behind
      ([Rule.s10_routes]), so edge inclusion does not hold otherwise.  Follows from equal routes: [pointer_mono_same] *)
  Hypothesis Fret : forall n a b, find_fn P1 n = Some a -> find_fn P2 n = Some b -> further_ret (s12_routes a) = further_ret (s12_routes b).

  Let R (x y:facts) (L:list inst) : Prop := facts_le x y.

  Lemma call_sig_le : forall d, callQ R (call_s P1 dt st_sig d) (plain (call_s P2 dt st_sig d)).
  Proof. intros d F x y L y0 v g args b H Hb. unfold plain.
    rewrite <- (@call_depth0 _ P1 dt st_sig d), <- (@call_depth0 _ P2 dt st_sig d).
    pose proof (sig_params S g) as Sg.
    destruct (find_fn P1 g) as [h1|] eqn:E1, (find_fn P2 g) as [h2|] eqn:E2; try contradiction.
    2:{ cbn [call_s]. rewrite E1, E2, app_nil_r. split; [reflexivity|]. unshelve eapply q_bad; try ks; exact H. }
    destruct Sg as [Pa Re].
    rewrite (@call_f_sig _ P1 dt 0 F x v g args b h1 E1), (@call_f_sig _ P2 dt 0 F y v g args b h2 E2).
    assert (A : call_A F x h1 args = call_A F y h2 args) by (unfold call_A; rewrite Pa; reflexivity).
    assert (Pre : call_pre F y h1 args b = call_pre F y h2 args b) by (unfold call_pre; rewrite Pa; reflexivity).
    change (call_R F y) with (call_R F x). rewrite A.
    assert (H1 : Q R (call_pre F x h1 args b) (call_pre F y h2 args b) L y0).
    { rewrite <- Pre. unshelve eapply q_pre; try ks; exact H. }
    assert (H2 : Q R (with_E (call_routes h1 (call_A F y h2 args) (call_R F x)) (call_pre F x h1 args b))
                     (with_E (call_routes h2 (call_A F y h2 args) (call_R F x)) (call_pre F y h2 args b)) L y0).
    { destruct H1 as [H1 G1]. split; [apply le_tail; [exact H1|apply routes_incl; [apply (Fewer g)|apply (Fret g)]; assumption]|exact G1]. }
    assert (Po : call_post F (with_E (call_routes h2 (call_A F y h2 args) (call_R F x)) (call_pre F y h2 args b)) (fpos y) (call_R F x) h2 v
               = call_post F (with_E (call_routes h2 (call_A F y h2 args) (call_R F x)) (call_pre F y h2 args b)) (fpos y) (call_R F x) h1 v)
      by (unfold call_post; reflexivity).
    rewrite Po, (fl_pos (proj1 H)).
    assert (PP : fst (call_post F (with_E (call_routes h1 (call_A F y h2 args) (call_R F x)) (call_pre F x h1 args b)) (fpos y) (call_R F x) h1 v)
                 = fst (call_post F (with_E (call_routes h2 (call_A F y h2 args) (call_R F x)) (call_pre F y h2 args b)) (fpos y) (call_R F x) h1 v)
                 /\ Q R (snd (call_post F (with_E (call_routes h1 (call_A F y h2 args) (call_R F x)) (call_pre F x h1 args b)) (fpos y) (call_R F x) h1 v))
                        (snd (call_post F (with_E (call_routes h2 (call_A F y h2 args) (call_R F x)) (call_pre F y h2 args b)) (fpos y) (call_R F x) h1 v)) L y0)
      by (unshelve eapply q_post; try ks; exact H2).
    destruct PP as [Q1 Q2].
    destruct (call_post F (with_E _ (call_pre F x h1 args b)) _ _ h1 v) as [G1 x1], (call_post F (with_E _ (call_pre F y h2 args b)) _ _ h1 v) as [G2 y1].
    rewrite app_nil_r. split; [exact Q1|assumption]. Qed.

  Lemma facts_of_le : forall g,
    let '(w1,A1,R1) := facts_of P1 dt false g in let '(w2,A2,R2) := facts_of P2 dt false g in facts_le w1 w2 /\ A1 = A2 /\ R1 = R2.
  Proof. intro g. unfold facts_of. cbv zeta.
    assert (NF : new_fr P1 g 0 (Some HRet) [fname g] (0,0) = new_fr P2 g 0 (Some HRet) [fname g] (0,0))
      by (unfold new_fr, infer; rewrite (infer_sig S); reflexivity).
    rewrite NF, (sig_declare S).
    match goal with |- context [declare_params P2 g 0 ?F0 ?u] => set (w0 := u) in *; set (F00 := F0) in * end.
    assert (Hb : has (snd (declare_params P2 g 0 F00 w0)) 0).
    { assert (G : forall F u, has u 0 -> has (snd (declare_params P2 g 0 F u)) 0).
      { intros F u. unfold declare_params. revert F u. induction (params g) as [|p r IH]; intros F u H; [exact H|]. cbn [fold_left].
        unfold s5_declare. apply IH. destruct (s5_early _ _ _ _); exact H. }
      apply G. unfold w0, has. cbn. discriminate. }
    destruct (declare_params P2 g 0 F00 w0) as [F w] eqn:D. cbn [fst snd] in Hb.
    match goal with |- context [fold_left ?f ?l w] => set (wa := fold_left f l w) end.
    assert (Hb' : has wa 0).
    { unfold wa. match goal with |- has (fold_left ?f ?l w) 0 => generalize l end. intro l. revert Hb. generalize w.
      induction l as [|p r IH]; intros u H; [exact H|]. cbn [fold_left]. apply IH. exact H. }
    rewrite Len, (sig_body S). unfold call_f.
    assert (I : Q R wa wa [] wa) by (split; [apply facts_le_refl|apply grows_refl]).
    assert (C : let '(G1,x') := walk_body P2 dt (call_s P1 dt st_sig (length P2)) (body g) 0 (map fst (params g)) F wa in
                let '((G2,y'),L') := walk_list_L P2 dt (plain (call_s P2 dt st_sig (length P2)))
                     (walk_s_L P2 dt (plain (call_s P2 dt st_sig (length P2)))) (body g) 0 (map fst (params g)) F wa [] in
                G1 = G2 /\ Q R x' y' L' wa).
    { unshelve eapply q_body; try ks; [apply call_sig_le|exact I|exact Hb']. }
    rewrite walk_plain in C.
    destruct (walk_body P2 dt (call_s P1 dt st_sig (length P2)) (body g) 0 (map fst (params g)) F wa) as [F1 x1].
    destruct (walk_body P2 dt (call_s P2 dt st_sig (length P2)) (body g) 0 (map fst (params g)) F wa) as [F2 y1].
    destruct C as (<- & C & G). split; [|split; reflexivity].
    apply (@k_close _ _ [] 0 C). exact (proj2 G 0 Hb'). Qed.

  (** the theorem: a body accepted with the routes of the type is accepted with the subroutine's own *)
  Theorem pointer_mono : forall g root, frame_ok P2 dt false root g -> frame_ok P1 dt false root g.
  Proof. intros g root. unfold frame_ok. pose proof (facts_of_le g) as H.
    destruct (facts_of P1 dt false g) as [[w1 A1] R1], (facts_of P2 dt false g) as [[w2 A2] R2]. destruct H as (L & -> & ->).
    intros [A B]. split; [exact (accept_mono L A)|]. intro Q. exact (routes_mono L (B Q)). Qed.
End Pointers.

(** specification §8.1.4, when two signatures have the same routes: the two signatures name the same pairs (source, target) *)
Definition same_routes (a b:list (slot*slot)) : Prop := incl a b /\ incl b a.
Lemma further_ret_incl : forall a b, incl a b -> further_ret a = true -> further_ret b = true.
Proof. intros a b I H. unfold further_ret in *. apply existsb_exists in H as (x & Ix & Hx). apply existsb_exists. exists x. split; [exact (I _ Ix)|exact Hx]. Qed.
Lemma same_further : forall a b, same_routes a b -> further_ret a = further_ret b.
Proof. intros a b [I J]. destruct (further_ret a) eqn:A, (further_ret b) eqn:B; try reflexivity.
  - rewrite (further_ret_incl I A) in B. discriminate B.
  - rewrite (further_ret_incl J B) in A. discriminate A. Qed.
(** subroutine pointers, for the routes that the language asks for (equal ones): no premise on [**return] *)
Corollary pointer_mono_same : forall (P1 P2:prog) (dt:nat -> bool),
  same_sigs P1 P2 -> length P1 = length P2 ->
  (forall n a b, find_fn P1 n = Some a -> find_fn P2 n = Some b -> same_routes (s12_routes a) (s12_routes b)) ->
  forall g root, frame_ok P2 dt false root g -> frame_ok P1 dt false root g.
Proof. intros P1 P2 dt S Len E. apply pointer_mono; try assumption.
  - intros n a b A B. exact (proj1 (E n a b A B)).
  - intros n a b A B. exact (same_further (E n a b A B)). Qed.

(* ====================== instances ====================== *)
(** the caller of a "pointer": it calls 2 with two references; [r] are the routes that 2 is said to have *)
Definition ptr (r:list (slot*slot)) : prog :=
  [mkFn 1 [] None (Some []) [SObj 1 (TSt sN); SDecl 3 (TRef KM sN); SRef 3 KM (PObj 1 []);
                            SBlk [SObj 2 (TSt sN); SDecl 4 (TRef KM sN); SRef 4 KM (PObj 2 []); SCall [] 2 [3;4]]];
   mkFn 2 [(8,TRef KM sN); (9,TRef KM sN)] None (Some r) []].
Definition type_routes : list (slot*slot) := [(SlP 9 0, SlP 8 1)].     (* what [9] holds may be behind [8]: the inner object behind the outer *)
(* the hypotheses of [pointer_mono] hold of the pair, both ways round as far as the signatures go *)
Example ptr_sigs : same_sigs (res_prog (ptr [])) (res_prog (ptr type_routes)).
Proof. intros [|[|[|n]]]; vm_compute; reflexivity. Qed.
(* with the type's routes the caller is refused, with the subroutine's (none) it is accepted: the order is strict, and the converse is false *)
Example ptr_type_refused : check_module (ptr type_routes) no_dtor 1 = Some (1,2). Proof. vm_compute. reflexivity. Qed.
Example ptr_own_accepted : check_module (ptr []) no_dtor 1 = None. Proof. vm_compute. reflexivity. Qed.
(* a pair where the type's routes are accepted: by the theorem so are the subroutine's *)
Example ptr_both : (check_module (ptr [(SlP 8 0, SlP 9 1)]) no_dtor 1, check_module (ptr []) no_dtor 1) = (None, None).
Proof. vm_compute. reflexivity. Qed.
End WithTable.
