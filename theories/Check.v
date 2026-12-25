(** Check.v -- the executable checker of the rule of Rule.v, and [check = None <-> the declarative acceptance]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule.
Import ListNotations.
Set Implicit Arguments.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

(* ---------- dependence by search ---------- *)
Definition nmem (n:node) (l:list node) : bool := existsb (node_eqb n) l.
Definition succs (E:list edge) (x:node) : list node := map snd (filter (fun e => node_eqb (fst e) x) E).
Fixpoint search (E:list edge) (fuel:nat) (seen todo:list node) : list node :=
  match fuel with
  | 0 => seen
  | S f => match todo with
           | [] => seen
           | x :: r => if nmem x seen then search E f seen r else search E f (x :: seen) (succs E x ++ r)
           end end.
Definition reach (E:list edge) (n:node) : list node := search E (S (S (length E))) [] [n].

Lemma nmem_In : forall n l, nmem n l = true <-> In n l.
Proof. intros. unfold nmem. rewrite existsb_exists. split.
  - intros (x & H & E). apply node_eqb_spec in E. subst. exact H.
  - intro H. exists n. split; [exact H|apply node_eqb_spec; reflexivity]. Qed.
Lemma succs_In : forall E x y, In y (succs E x) <-> In (x,y) E.
Proof. intros. unfold succs. rewrite in_map_iff. split.
  - intros ((a,b) & Eq & H). apply filter_In in H as [H K]. apply node_eqb_spec in K. cbn in *. subst. exact H.
  - intro H. exists (x,y). split; [reflexivity|]. apply filter_In. split; [exact H|apply node_eqb_spec; reflexivity]. Qed.
(** the edges whose source is not yet seen: what the search can still push *)
Definition open_edges (E:list edge) (seen:list node) : nat := length (filter (fun e => negb (nmem (fst e) seen)) E).
Lemma open_step : forall E x seen, nmem x seen = false -> open_edges E (x::seen) + length (succs E x) = open_edges E seen.
Proof. intros E x seen N. unfold open_edges, succs. rewrite length_map. induction E as [|[a b] r IH]; [reflexivity|]. cbn [filter fst].
  change (nmem a (x::seen)) with (node_eqb a x || nmem a seen). destruct (node_eqb a x) eqn:Q.
  - apply node_eqb_spec in Q. subst a. rewrite N. cbn [negb orb length]. lia.
  - cbn [orb]. destruct (nmem a seen); cbn [negb length]; lia. Qed.
Lemma search_spec : forall E start fuel seen todo,
  length todo + open_edges E seen < fuel ->
  (forall y, In y seen \/ In y todo -> depends E start y) ->
  (forall x y, In x seen -> In (x,y) E -> In y seen \/ In y todo) ->
  (In start seen \/ In start todo) ->
  let out := search E fuel seen todo in
  (forall y, In y out -> depends E start y) /\ In start out /\ (forall x y, In x out -> In (x,y) E -> In y out).
Proof. intros E start. induction fuel as [|f IH]; intros seen todo L S C I; [lia|]. cbn [search]. destruct todo as [|x r].
  - cbv zeta. split; [intros y H; apply S; left; exact H|]. split; [destruct I as [I|[]]; exact I|].
    intros a b Ha Hb. destruct (C _ _ Ha Hb) as [H|[]]; exact H.
  - destruct (nmem x seen) eqn:M.
    + apply nmem_In in M. apply IH.
      * cbn [length] in L. lia.
      * intros y [H|H]; apply S; [left; exact H|right; right; exact H].
      * intros a b Ha Hb. destruct (C _ _ Ha Hb) as [H|[H|H]]; [left; exact H|subst; left; exact M|right; exact H].
      * destruct I as [I|[I|I]]; [left; exact I|subst; left; exact M|right; exact I].
    + pose proof (open_step E x seen M) as O. apply IH.
      * rewrite length_app. cbn [length] in L. lia.
      * intros y [[H|H]|H].
        -- subst y. apply S. right. left. reflexivity.
        -- apply S. left. exact H.
        -- apply in_app_iff in H as [H|H].
           ++ eapply rt_trans; [apply S; right; left; reflexivity|apply rt_step; apply succs_In in H; exact H].
           ++ apply S. right. right. exact H.
      * intros a b [Ha|Ha] Hb.
        -- subst a. right. apply in_app_iff. left. apply succs_In. exact Hb.
        -- destruct (C _ _ Ha Hb) as [H|[H|H]]; [left; right; exact H|left; left; exact H|right; apply in_app_iff; right; exact H].
      * destruct I as [I|[I|I]]; [left; right; exact I|left; left; exact I|right; apply in_app_iff; right; exact I]. Qed.
Theorem reach_spec : forall E n m, In m (reach E n) <-> depends E n m.
Proof. intros E n m. unfold reach.
  assert (O : open_edges E [] <= length E). { unfold open_edges. apply filter_length_le. }
  destruct (@search_spec E n (S (S (length E))) [] [n]) as (A & B & C).
  - cbn [length]. lia.
  - intros y [[]|[<-|[]]]. apply rt_refl.
  - intros x y [].
  - right. left. reflexivity.
  - split; [apply A|]. intro D. apply clos_rt_rtn1 in D. induction D as [|y z H D IH]; [exact B|]. exact (C _ _ IH H). Qed.

(* ---------- the checker ---------- *)
Definition dep_covers (w:facts) (n:node) : list cover :=
  let r := reach (fE_ w) n in filter (fun c => existsb (fun m => nmem m r) (nodes (chid c))) (fC w).
(** the traces, by the same search: the position [p] as a node *)
Definition pn (p:nat) : node := V (HVar 0 p) 0.
Definition left_b (w:facts) (p:nat) : bool := existsb (fun r => match r with Stop x | Leave x _ _ => Nat.eqb x p | _ => false end) (falt w).
Definition jumps_b (w:facts) (p:nat) : bool := existsb (fun r => match r with Goto x _ => Nat.eqb x p | _ => false end) (falt w).
Definition within_bb (w:facts) (i p:nat) : bool := Nat.leb (bs (blook w i)) p && Nat.leb p (be (blook w i)).
Definition lab_b (l' l:option nat) : bool := match l', l with None, _ => true | Some x, Some y => Nat.eqb x y | _, _ => false end.
Definition enters_b (w:facts) (b:nat) : list nat := bs (blook w b) ::
  flat_map (fun r => match r with Also p q | Goto p q => if Nat.eqb p (pred (bs (blook w b))) && within_bb w b q then [q] else [] | _ => [] end) (falt w).
Definition ways_of (w:facts) (a:nat) : list (nat*nat) :=
  map (fun p => (p, S p)) (filter (fun p => negb (left_b w p) && negb (jumps_b w p)) (seq 0 (fpos w))) ++
  flat_map (fun r => match r with
    | Also p q | Goto p q => if left_b w p then [] else [(p, q)]
    | Leave p f l => flat_map (fun c => match c with
        | Catch i g l' q => if Nat.eqb g f && lab_b l' l && within_bb w i p then [(p, q)] else [] | _ => [] end) (falt w)
    | _ => [] end) (falt w) ++
  flat_map (fun b => if bloop (blook w b) && negb (left_b w (be (blook w b))) && negb (within_bb w b a) then map (fun q => (be (blook w b), q)) (enters_b w b) else []) (nodup Nat.eq_dec (map fst (fblk w))).
Definition leads_b (w:facts) (p a:nat) : bool := nmem (pn a) (reach (map (fun e => (pn (fst e), pn (snd e))) (ways_of w a)) (pn p)).
Lemma left_spec : forall w p, left_b w p = true <-> left w p.
Proof. intros. unfold left_b, left. rewrite existsb_exists. split.
  - intros (r & I & Q). destruct r; try discriminate Q; apply Nat.eqb_eq in Q; subst; [right; eexists; eexists; exact I|left; exact I].
  - intros [I|(f & l & I)]; eexists; (split; [exact I|cbn; apply Nat.eqb_refl]). Qed.
Lemma left_no : forall w p, left_b w p = false <-> ~ left w p.
Proof. intros. rewrite <- left_spec. apply iff_sym, not_true_iff_false. Qed.
Lemma jumps_no : forall w p, jumps_b w p = false <-> (forall q, ~ In (Goto p q) (falt w)).
Proof. intros. rewrite <- not_true_iff_false. unfold jumps_b. rewrite existsb_exists. split.
  - intros N q I. apply N. eexists. split; [exact I|cbn; apply Nat.eqb_refl].
  - intros N (r & I & Q). destruct r; try discriminate Q. apply Nat.eqb_eq in Q. subst. exact (N _ I). Qed.
Lemma within_spec : forall w i p, within_bb w i p = true <-> within_b w i p.
Proof. intros. unfold within_bb, within_b. rewrite andb_true_iff, !Nat.leb_le. reflexivity. Qed.
Lemma lab_spec : forall l' l, lab_b l' l = true <-> (l' = l \/ l' = None).
Proof. intros [x|] [y|]; cbn; rewrite ?Nat.eqb_eq; split; intro H; try discriminate H; try (destruct H as [H|H]; congruence); auto; left; congruence. Qed.
Lemma enters_spec : forall w b q, In q (enters_b w b) <-> enters w b q.
Proof. intros. unfold enters_b, enters. cbn [In]. rewrite in_flat_map. split.
  - intros [H|(r & I & J)]; [left; congruence|right].
    destruct r as [p x|p x| | | | | |]; try destruct J; (destruct (Nat.eqb p (pred (bs (blook w b))) && within_bb w b x) eqn:Q; [|destruct J]);
      destruct J as [<-|[]]; apply andb_prop in Q as [E W]; apply Nat.eqb_eq in E; subst p; (split; [auto|apply within_spec; exact W]).
  - intros [H|[I W]]; [left; congruence|right]. apply within_spec in W. destruct I as [I|I]; (eexists; split; [exact I|]; cbn beta iota; rewrite Nat.eqb_refl, W; left; reflexivity). Qed.
Lemma ways_spec : forall w a p q, In (p, q) (ways_of w a) <-> goes w a p q.
Proof. intros w a p q. unfold ways_of. rewrite !in_app_iff, in_map_iff, !in_flat_map. split.
  - intros [(x & E & I)|[(r & I & J)|(b & I & J)]].
    + injection E as <- <-. apply filter_In in I as [I N]. apply in_seq in I. apply andb_prop in N as [N M]. apply negb_true_iff in N, M.
      apply g_next; [lia|apply left_no; exact N|apply jumps_no; exact M].
    + destruct r as [x y|x y|x f l| | | | |]; try destruct J.
      * destruct (left_b w x) eqn:N; [destruct J|]. destruct J as [J|[]]. injection J as <- <-. apply g_also; [exact I|apply left_no; exact N].
      * destruct (left_b w x) eqn:N; [destruct J|]. destruct J as [J|[]]. injection J as <- <-. apply g_goto; [exact I|apply left_no; exact N].
      * apply in_flat_map in J as (c & Ic & J). destruct c as [| | | |i g l' z| | |]; try destruct J.
        destruct (Nat.eqb g f && lab_b l' l && within_bb w i x) eqn:Q; [|destruct J]. destruct J as [J|[]]. injection J as <- <-.
        apply andb_prop in Q as [Q W]. apply andb_prop in Q as [G L]. apply Nat.eqb_eq in G. subst g. apply lab_spec in L. apply within_spec in W. eapply g_leave; eassumption.
    + destruct (bloop (blook w b) && negb (left_b w (be (blook w b))) && negb (within_bb w b a)) eqn:Q; [|destruct J]. apply in_map_iff in J as (y & J & Iy). injection J as <- <-. apply enters_spec in Iy.
      apply andb_prop in Q as [Q N]. apply andb_prop in Q as [L M]. apply negb_true_iff in M. apply g_lap; [exact L|apply left_no; exact M| |exact Iy]. rewrite <- within_spec. destruct (within_bb w b a); [discriminate N|discriminate].
  - intro G. destruct G as [p L N M|p q I N|p q I N|p f l i l' q I C L W|b q L M N En].
    + left. exists p. split; [reflexivity|]. apply filter_In. split; [apply in_seq; lia|]. apply left_no in N. apply jumps_no in M. rewrite N, M. reflexivity.
    + right. left. eexists. split; [exact I|]. cbn beta iota. apply left_no in N. rewrite N. left. reflexivity.
    + right. left. eexists. split; [exact I|]. cbn beta iota. apply left_no in N. rewrite N. left. reflexivity.
    + right. left. eexists. split; [exact I|]. cbn beta iota. apply in_flat_map. eexists. split; [exact C|]. cbn beta iota.
      apply lab_spec in L. apply within_spec in W. rewrite Nat.eqb_refl, L, W. left. reflexivity.
    + right. right. exists b. split.
      * apply nodup_In. unfold blook, alook_ in L. destruct (find (fun x => Nat.eqb (fst x) b) (fblk w)) as [[k B]|] eqn:E; [|discriminate L].
        apply find_some in E as [I Q]. apply Nat.eqb_eq in Q. cbn [fst] in Q. subst k. apply in_map_iff. exists (b, B). split; [reflexivity|exact I].
      * apply left_no in M. rewrite L, M. rewrite <- within_spec in N. destruct (within_bb w b a); [exfalso; apply N; reflexivity|]. apply in_map_iff. exists q. split; [reflexivity|apply enters_spec; exact En]. Qed.
Lemma leads_spec : forall w p a, leads_b w p a = true <-> leads w p a.
Proof. intros. unfold leads_b, leads. rewrite nmem_In, reach_spec. unfold depends. generalize a at 2 4. intro z. split.
  - intro H. apply clos_rt_rt1n in H. remember (pn p) as x eqn:X. remember (pn z) as y eqn:Y. revert p X. induction H as [|x y z0 S H IH]; intros p ->.
    + injection Y as ->. apply rt_refl.
    + unfold edge_rel in S. apply in_map_iff in S as ([u v] & E & I). cbn [fst snd] in E. injection E as -> <-. apply rt_trans with v; [apply rt_step, ways_spec, I|exact (IH Y v eq_refl)].
  - intro H. induction H as [x y S|x|x y z H1 IH1 H2 IH2].
    + apply rt_step. unfold edge_rel. apply in_map_iff. exists (x, y). split; [reflexivity|apply ways_spec; exact S].
    + apply rt_refl.
    + eapply rt_trans; eassumption. Qed.
Definition carried (w:facts) (h:hold) (cs:list cover) : list nat :=
  filter (fun b => bloop (blook w b) && negb (born_within w h b) && (leads_b w (hpos h) (be (blook w b)) && negb (left_b w (be (blook w b)))) &&
                   existsb (fun c => Nat.ltb (cov_lo c) (bs (blook w b)) || reaches (fst (cov_end w c)) (S (be (blook w b)))) cs)
         (blocks_of w (hblk h)).
Definition holds_b (w:facts) (cs:list cover) (a:nat) : bool := existsb (fun c => Nat.leb (cov_lo c) a && reaches (fst (cov_end w c)) a) cs.
Definition live_b (w:facts) (h:hold) (cs:list cover) (a:nat) : bool :=
  Nat.leb (hpos h) a && (Nat.leb a (hpos h) || holds_b w cs a).
Definition used_b (w:facts) (h:hold) (cs:list cover) (cb:list nat) (a:nat) : bool :=
  (live_b w h cs a && leads_b w (hpos h) a) || existsb (fun b => Nat.leb (bs (blook w b)) a && Nat.leb a (be (blook w b)) && holds_b w cs a) cb.
Definition ended_b (w:facts) (h:hold) (cs:list cover) (o:nat*nat) : bool :=
  let k := (Some (be (blook w (fst o))), Some (snd o)) in
  forallb (fun c => later k (cov_end w c)) cs.
Definition disturbs_b (w:facts) (h:hold) (cs:list cover) (cb:list nat) (i:nat) (a:access) : bool :=
  s4_overlap (abase a) (apath a) (hbase h) (hpath h) && used_b w h cs cb (apos a) &&
  (Nat.ltb (hown h) i || negb (match cb with [] => true | _ => false end)) &&
  clash (amode a) (htr h) &&
  negb (match alook_ (fend w) i with Some o => ended_b w h cs o | None => false end).
Definition stayed_b (w:facts) (bo so:nat) : bool := existsb (fun r => match r with Stay b s => Nat.eqb b bo && Nat.eqb s so | _ => false end) (falt w).
Lemma stayed_spec : forall w bo so, stayed_b w bo so = true <-> In (stay_mark (bo, so)) (falt w).
Proof. intros. unfold stayed_b, stay_mark. rewrite existsb_exists. cbn [fst snd]. split.
  - intros (r & I & M). destruct r; try discriminate M. apply andb_prop in M as [A B]. apply Nat.eqb_eq in A, B. subst. exact I.
  - intro I. eexists. split; [exact I|]. cbn. rewrite !Nat.eqb_refl. reflexivity. Qed.
Definition dangles_b (w:facts) (h:hold) (cs:list cover) : bool :=
  match hborn h with
  | Some (bo, so) =>
      negb (existsb (Nat.eqb star) (hpath h)) && negb (stayed_b w bo so) &&
      existsb (fun c => later (cov_end w c) (Some (be (blook w bo)), Some so)) cs
  | None => false end.
Fixpoint existsi_from (f:nat -> access -> bool) (i:nat) (l:list access) : bool :=
  match l with [] => false | a::r => f i a || existsi_from f (S i) r end.
Definition hold_bad (w:facts) (h:hold) : bool :=
  let cs := dep_covers w (hnode h) in
  let cb := carried w h cs in
  dangles_b w h cs || existsi_from (disturbs_b w h cs cb) 0 (fA w).
(** 1: a prohibition on one expression or a construct outside the IR of this rule; 2: (7)/(8); 3: (11) *)
Definition route_ok_b (g:fn) (w:facts) (A:list (nat*hid)) (R:hid) : bool :=
  let vis := s11_visible A R in
  let T := seen_edges A R ++ s10_routes (s12_routes g) A R in
  forallb (fun s => let rc := reach (fE_ w ++ seen_edges A R) s in let rt := reach T s in
                    forallb (fun t => negb (nmem t rc) || nmem t rt) vis) vis.
Definition check_frame (P:prog) (dt:nat -> bool) (inline root:bool) (g:fn) : option nat :=
  let '(w,A,R) := facts_of P dt inline g in
  if fbad w then Some 1
  else if existsb (hold_bad w) (fH w) then Some 2
  else if negb root && negb (route_ok_b g w A R) then Some 3
  else None.

Definition check_named (P:prog) (dt:nat -> bool) (entry n:nat) : option (nat*nat) :=
  match find_fn P n with
  | Some g => match check_frame P dt false (Nat.eqb n entry) g with Some c => Some (n,c) | None => None end
  | None => Some (n,0) end.
Fixpoint first_bad (f:nat -> option (nat*nat)) (l:list nat) : option (nat*nat) :=
  match l with [] => None | x::r => match f x with Some e => Some e | None => first_bad f r end end.
(** the checker, modular and inline *)
Definition check_module (P:prog) (dt:nat -> bool) (entry:nat) : option (nat*nat) :=
  let Q := res_prog P in first_bad (check_named Q dt entry) (reachable Q entry).
Definition check_inline (P:prog) (dt:nat -> bool) (entry:nat) : option (nat*nat) :=
  let Q := res_prog P in
  match find_fn Q entry with
  | None => Some (entry,0)
  | Some m => match check_frame Q dt true true m with
              | Some c => Some (entry,c)
              | None => first_bad (fun k => first_bad (check_named Q dt entry) (reachable Q k)) (kept Q (length P) [entry] m)
              end end.

(* ---------- check = None <-> accepted ---------- *)
Lemma dep_covers_spec : forall w n c, In c (dep_covers w n) <-> dep_cover w n c.
Proof. intros. unfold dep_covers, dep_cover. rewrite filter_In, existsb_exists. split.
  - intros [H (m & Hm & R)]. split; [exact H|]. exists m. split; [apply reach_spec, nmem_In; exact R|exact Hm].
  - intros [H (m & D & Hm)]. split; [exact H|]. exists m. split; [exact Hm|apply nmem_In, reach_spec; exact D]. Qed.
Lemma carried_spec : forall w h b, In b (carried w h (dep_covers w (hnode h))) <-> s6_carried w h b.
Proof. intros. unfold carried, s6_carried. rewrite filter_In, !andb_true_iff, !negb_true_iff, existsb_exists, leads_spec, left_no. split.
  - intros (I & [[L N] [Nb Nl]] & c & Hc & Q). repeat split; try assumption. exists c. split; [apply dep_covers_spec; exact Hc|].
    apply orb_true_iff in Q as [Q|Q]; [left; apply Nat.ltb_lt; exact Q|right; exact Q].
  - intros (I & L & N & Nb & Nl & c & Hc & Q). repeat split; try assumption. exists c. split; [apply dep_covers_spec; exact Hc|].
    apply orb_true_iff. destruct Q as [Q|Q]; [left; apply Nat.ltb_lt; exact Q|right; exact Q]. Qed.
Lemma holds_spec : forall w h a, holds_b w (dep_covers w (hnode h)) a = true <-> holds_at w h a.
Proof. intros. unfold holds_b, holds_at. rewrite existsb_exists. split.
  - intros (c & Hc & Q). apply andb_true_iff in Q as [L R]. apply Nat.leb_le in L. exists c. split; [apply dep_covers_spec; exact Hc|split; assumption].
  - intros (c & Hc & L & R). exists c. split; [apply dep_covers_spec; exact Hc|]. apply andb_true_iff. split; [apply Nat.leb_le; exact L|exact R]. Qed.
Lemma live_spec : forall w h a, live_b w h (dep_covers w (hnode h)) a = true <-> s5_live w h a.
Proof. intros. unfold live_b, s5_live. rewrite andb_true_iff, orb_true_iff, !Nat.leb_le, holds_spec. reflexivity. Qed.
Lemma used_spec : forall w h a, let cs := dep_covers w (hnode h) in used_b w h cs (carried w h cs) a = true <-> still_used w h a.
Proof. intros w h a cs. unfold used_b, still_used, cs. rewrite orb_true_iff, andb_true_iff, leads_spec, live_spec, existsb_exists.
  split; (intros [H|(b & Hb & Q)]; [left; exact H|right]).
  - rewrite !andb_true_iff, !Nat.leb_le in Q. destruct Q as [[A B] K]. exists b. split; [apply carried_spec; exact Hb|]. split; [split; assumption|apply holds_spec; exact K].
  - destruct Q as [[A B] K]. exists b. split; [apply carried_spec; exact Hb|]. rewrite !andb_true_iff, !Nat.leb_le. split; [split; assumption|apply holds_spec; exact K]. Qed.
Lemma ended_spec : forall w h o, ended_b w h (dep_covers w (hnode h)) o = true <-> ended_before w h o.
Proof. intros. unfold ended_b, ended_before. rewrite forallb_forall.
  split; intros B c Hc; apply B; apply dep_covers_spec; exact Hc. Qed.
Lemma disturbs_spec : forall w h i a, let cs := dep_covers w (hnode h) in
  disturbs_b w h cs (carried w h cs) i a = true <-> disturbs w h i a.
Proof. intros w h i a cs. unfold disturbs_b, disturbs. rewrite !andb_true_iff.
  assert (U : used_b w h cs (carried w h cs) (apos a) = true <-> still_used w h (apos a)) by exact (used_spec w h (apos a)). rewrite U.
  assert (Cb : (Nat.ltb (hown h) i || negb (match carried w h cs with [] => true | _ => false end) = true)
               <-> (hown h < i \/ exists b, s6_carried w h b)).
  { rewrite orb_true_iff, Nat.ltb_lt. split; (intros [H|H]; [left; exact H|right]).
    - destruct (carried w h cs) as [|b r] eqn:E; [discriminate H|]. exists b. apply carried_spec. unfold cs in E. rewrite E. left. reflexivity.
    - destruct H as (b & Hb). apply carried_spec in Hb. unfold cs. destruct (carried w h (dep_covers w (hnode h))); [destruct Hb|reflexivity]. }
  fold cs. rewrite Cb, negb_true_iff.
  assert (Nd : match alook_ (fend w) i with Some o => ended_b w h cs o | None => false end = false
               <-> (forall o, alook_ (fend w) i = Some o -> ~ ended_before w h o)).
  { destruct (alook_ (fend w) i) as [o|].
    - split.
      + intros H o' E F. injection E as <-. apply ended_spec in F. unfold cs in H. congruence.
      + intro H. destruct (ended_b w h cs o) eqn:E; [|reflexivity]. exfalso. apply (H o eq_refl). apply ended_spec. exact E.
    - split; [intros _ o E; discriminate E|reflexivity]. }
  rewrite Nd. tauto. Qed.
Lemma star_spec : forall l, existsb (Nat.eqb star) l = false <-> ~ In star l.
Proof. intro l. split.
  - intros H I. assert (existsb (Nat.eqb star) l = true) by (apply existsb_exists; exists star; split; [exact I|reflexivity]). congruence.
  - intro H. destruct (existsb (Nat.eqb star) l) eqn:E; [|reflexivity]. apply existsb_exists in E as (x & I & Q). apply Nat.eqb_eq in Q. subst. contradiction. Qed.
Lemma dangles_spec : forall w h, dangles_b w h (dep_covers w (hnode h)) = true <-> dangles w h.
Proof. intros. unfold dangles_b, dangles. destruct (hborn h) as [[bo so]|]; [|split; [discriminate|contradiction]].
  rewrite !andb_true_iff, !negb_true_iff, star_spec, existsb_exists, <- stayed_spec, not_true_iff_false.
  split.
  - intros [[A B] (c & Hc & Q)]. split; [exact A|]. split; [exact B|]. exists c. split; [apply dep_covers_spec; exact Hc|exact Q].
  - intros (A & B & c & Hc & Q). split; [split; assumption|]. exists c. split; [apply dep_covers_spec; exact Hc|exact Q]. Qed.
Lemma existsi_spec : forall f l k, existsi_from f k l = false <-> forall i a, nth_error l i = Some a -> f (k+i) a = false.
Proof. intros f. induction l as [|x r IH]; intros k; cbn [existsi_from].
  - split; [intros _ [|i] a H; discriminate H|reflexivity].
  - rewrite orb_false_iff, IH. split.
    + intros [A B] [|i] a H; [injection H as <-; rewrite Nat.add_0_r; exact A|]. rewrite Nat.add_succ_r. exact (B i a H).
    + intro H. split; [rewrite <- (Nat.add_0_r k); apply H; reflexivity|]. intros i a Q. change (S k + i) with (S (k + i)). rewrite <- Nat.add_succ_r. exact (H (S i) a Q). Qed.
Lemma hold_bad_spec : forall w h, hold_bad w h = false <-> ~ dangles w h /\ forall i a, nth_error (fA w) i = Some a -> ~ disturbs w h i a.
Proof. intros w h. unfold hold_bad. cbv zeta. rewrite orb_false_iff, existsi_spec.
  assert (D : dangles_b w h (dep_covers w (hnode h)) = false <-> ~ dangles w h).
  { rewrite <- dangles_spec. destruct (dangles_b w h (dep_covers w (hnode h))); split; congruence. }
  rewrite D. split; intros [A B]; (split; [exact A|]); intros i a H.
  - intro F. apply disturbs_spec in F. pose proof (B i a H) as Q. cbn [Nat.add] in Q. congruence.
  - cbn [Nat.add]. destruct (disturbs_b w h _ _ i a) eqn:E; [|reflexivity]. exfalso. apply (B i a H). apply disturbs_spec. exact E. Qed.
Lemma route_spec : forall g w A R, route_ok_b g w A R = true <-> s11_routes_ok g w A R.
Proof. intros. unfold route_ok_b, s11_routes_ok. rewrite forallb_forall. split.
  - intros H s t Hs Ht D. specialize (H s Hs). cbv zeta in H. rewrite forallb_forall in H. specialize (H t Ht).
    apply orb_true_iff in H as [H|H].
    + apply negb_true_iff in H. apply reach_spec, nmem_In in D. congruence.
    + apply reach_spec, nmem_In. exact H.
  - intros H s Hs. cbv zeta. apply forallb_forall. intros t Ht. apply orb_true_iff.
    destruct (nmem t (reach (fE_ w ++ seen_edges A R) s)) eqn:E; [right|left; reflexivity].
    apply nmem_In, reach_spec. apply H; try assumption. apply reach_spec, nmem_In. exact E. Qed.
Theorem check_frame_spec : forall P dt inline root g, check_frame P dt inline root g = None <-> frame_ok P dt inline root g.
Proof. intros. unfold check_frame, frame_ok. destruct (facts_of P dt inline g) as [[w A] R]. unfold s7_s8_ok.
  destruct (fbad w) eqn:Eb.
  { split; [discriminate|intros [[H _] _]; congruence]. }
  destruct (existsb (hold_bad w) (fH w)) eqn:Eh.
  { split; [discriminate|]. intros [[_ H] _]. apply existsb_exists in Eh as (h & I & Q). apply H in I. apply hold_bad_spec in I. congruence. }
  assert (Hh : forall h, In h (fH w) -> ~ dangles w h /\ forall i a, nth_error (fA w) i = Some a -> ~ disturbs w h i a).
  { intros h I. apply hold_bad_spec. destruct (hold_bad w h) eqn:E; [|reflexivity].
    assert (existsb (hold_bad w) (fH w) = true) by (apply existsb_exists; exists h; auto). congruence. }
  destruct root; cbn [negb andb].
  - split; [intros _; split; [split; [reflexivity|exact Hh]|discriminate]|reflexivity].
  - destruct (route_ok_b g w A R) eqn:Er; cbn [negb].
    + split; [intros _|reflexivity]. split; [split; [reflexivity|exact Hh]|intros _; apply route_spec; exact Er].
    + split; [discriminate|]. intros [_ H]. specialize (H eq_refl). apply route_spec in H. congruence. Qed.
Lemma first_bad_spec : forall f l, first_bad f l = None <-> forall x, In x l -> f x = None.
Proof. intros f. induction l as [|x r IH]; cbn [first_bad]; [split; [intros _ y []|reflexivity]|]. destruct (f x) eqn:E.
  - split; [discriminate|]. intro H. rewrite (H x (or_introl eq_refl)) in E. discriminate E.
  - rewrite IH. split; intros H y Hy; [destruct Hy as [<-|Hy]; [exact E|apply H; exact Hy]|apply H; right; exact Hy]. Qed.
Lemma check_named_spec : forall Q dt entry n, check_named Q dt entry n = None <->
  match find_fn Q n with Some g => frame_ok Q dt false (Nat.eqb n entry) g | None => False end.
Proof. intros. unfold check_named. destruct (find_fn Q n) as [g|]; [|split; [discriminate|contradiction]].
  rewrite <- check_frame_spec. destruct (check_frame Q dt false (Nat.eqb n entry) g); split; congruence. Qed.
Theorem check_module_spec : forall P dt entry, check_module P dt entry = None <-> accepted P dt entry.
Proof. intros. unfold check_module, accepted. cbv zeta. rewrite first_bad_spec.
  split; intros H n Hn; apply check_named_spec; apply H; exact Hn. Qed.
Theorem check_inline_spec : forall P dt entry, check_inline P dt entry = None <-> accepted_inline P dt entry.
Proof. intros. unfold check_inline, accepted_inline. cbv zeta. destruct (find_fn (res_prog P) entry) as [m|]; [|split; [discriminate|contradiction]].
  rewrite <- check_frame_spec. destruct (check_frame (res_prog P) dt true true m) eqn:E.
  - split; [discriminate|intros [H _]; discriminate H].
  - rewrite first_bad_spec. split.
    + intro H. split; [reflexivity|]. intros k Hk n Hn. apply check_named_spec. specialize (H k Hk). rewrite first_bad_spec in H. apply H. exact Hn.
    + intros [_ H] k Hk. apply first_bad_spec. intros n Hn. apply check_named_spec. exact (H k Hk n Hn). Qed.
End WithTable.
