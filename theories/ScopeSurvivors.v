(** ScopeSurvivors.v -- which holders the run has at an entry of the log: a holder of a live frame has a lifetime in the facts that ends after what
    a block left before the entry declares ([survivors_end_after]); and the two ways into [still_used] ([used_at_holder], [carried_by_holder]).
    [scope_bad] is the test by computation that the lifetimes cover what is in scope. *)

From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule CallContract Wf UnfoldedFacts LoggedRun LifetimeCover.

Import ListNotations.
Section WithTable.
Context {TB:Table}.

(** [LifetimeCover.covered w h p]: some lifetime of [h] in the facts [w] contains the position [p] *)
(** an object in scope; a variable in scope that holds a value *)
Definition good_bind (w:facts) (fr:nat) (e:env) (p:nat) (v:nat) : bool :=
  match alook (eo e) v with
  | Some _ => covered w (HObj fr v) p
  | None => match alook (ev e) v with
            | Some (VRef _ _ _ _) => covered w (HVar fr v) p
            | _ => true end
  end.
Definition names_of (e:env) : list nat := map fst (ev e) ++ map fst (eo e).
Definition good_frame (w:facts) (p:nat) (f:nat * env) : bool := forallb (good_bind w (fst f) (snd f) p) (names_of (snd f)).
Definition good_entry (w:facts) (x:lentry) : bool := forallb (good_frame w (epos x)) (efr x).
(** the test: the first step that is not covered *)
Definition scope_bad (P:prog) (entry fuel:nat) (chs:list nat) : option (nat * list (nat * list nat)) :=
  let Q := res_prog P in
  match find_fn Q entry with
  | None => None
  | Some m => let w := facts_u Q no_dtor fuel m in
      match find (fun x => negb (good_entry w x)) (log_of Q entry fuel chs) with
      | None => None
      | Some x => Some (epos x, map (fun f => (fst f, filter (fun v => negb (good_bind w (fst f) (snd f) (epos x) v)) (names_of (snd f)))) (efr x))
      end
  end.

(** ends.  A holder that is usable where the run has passed the end of a block has a lifetime that ends after everything declared in that block
    (the form that [NoDangling.v] asks for).  The log has an entry at every exit of a block and at every return ([LoggedRun]: position after the
    block), and there the holders of all live frames are the survivors. *)
Definition ends_after_ (w:facts) (h:hid) (bo so:nat) : Prop :=
  exists c, In c (fC w) /\ chid c = h /\ later (cov_end w c) (Some (be (blook w bo)), Some so) = true.
Lemma hid_eqb_eq : forall a b, hid_eqb a b = true -> a = b.
Proof. intros a b H. destruct a, b; cbn in H; try discriminate H; try reflexivity;
  repeat (apply andb_prop in H as [H ?]); repeat match goal with E : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in E end; congruence. Qed.
Lemma covered_later : forall w h q bo so, covered w h q = true -> be (blook w bo) < q -> ends_after_ w h bo so.
Proof. intros w h q bo so H L. unfold covered in H. apply existsb_exists in H as (c & I & S). unfold spans in S.
  apply andb_prop in S as [S E]. apply andb_prop in S as [S _]. exists c. split; [exact I|]. split; [exact (hid_eqb_eq _ _ S)|].
  unfold later. destruct (cov_end w c) as [[y|] s1]; cbn [fst] in E; [|reflexivity].
  apply Nat.leb_le in E. apply orb_true_iff. left. apply Nat.ltb_lt. lia. Qed.
Theorem survivors_end_after : forall P entry m fuel chs x fr e bo so,
  wf P entry = true -> find_fn (res_prog P) entry = Some m -> In x (log_of (res_prog P) entry fuel chs) -> In (fr, e) (efr x) ->
  let w := facts_u (res_prog P) no_dtor fuel m in be (blook w bo) < epos x ->
  (forall v o, alook (eo e) v = Some o -> covered w (HObj fr v) (epos x) = true -> ends_after_ w (HObj fr v) bo so) /\ (forall v, holds e v -> ends_after_ w (HVar fr v) bo so).
Proof. intros P entry m fuel chs x fr e bo so W F I If w L. pose proof (@run_covered _ P entry m fuel chs W F) as G. unfold log_of in I. apply in_rev in I. apply in_split in I as (A0 & r0 & E0). rewrite E0 in G. apply goodL_at in G. unfold good_ in G. rewrite Forall_forall in G.
  destruct (G _ If) as [_ B]. cbn [fst snd] in B. split.
  - intros v o _ H. exact (covered_later _ _ _ _ so H L).
  - intros v H. exact (covered_later _ _ _ _ so (B v H) L). Qed.

(** the two ways into [still_used].  [hh]: a holder that the run has at some entry, so it is covered there ([run_covered]); J1 is the premise
    [depends]: the holder has a node below that of the making. *)
Lemma covered_reaches : forall w hh q, covered w hh q = true -> exists c, In c (fC w) /\ chid c = hh /\ reaches (fst (cov_end w c)) q = true.
Proof. intros w hh q H. unfold covered in H. apply existsb_exists in H as (c & I & S). unfold spans in S.
  apply andb_prop in S as [S E]. apply andb_prop in S as [S _]. exists c. split; [exact I|]. split; [exact (hid_eqb_eq _ _ S)|]. exact E. Qed.
(** (5): at a position after the making *)
Lemma holds_of_cover : forall w h hh n q, covered w hh q = true -> In n (nodes hh) -> depends (fE_ w) (hnode h) n -> holds_at w h q.
Proof. intros w h hh n q C N D. unfold covered in C. apply existsb_exists in C as (c & I & S). unfold spans in S.
  apply andb_prop in S as [S E]. apply andb_prop in S as [S Lo]. apply Nat.leb_le in Lo. exists c. split; [split; [exact I|]|split; [exact Lo|exact E]].
  exists n. rewrite (hid_eqb_eq _ _ S). split; assumption. Qed.
Theorem used_at_holder : forall w h hh n q, covered w hh q = true -> In n (nodes hh) -> depends (fE_ w) (hnode h) n -> hpos h <= q ->
  s5_live w h q.
Proof. intros w h hh n q C N D L. split; [exact L|]. right. exact (holds_of_cover w h hh n q C N D). Qed.
(** (6): a holder that is there where the loop block [b] has been left (the position after it, where the entry of the exit stands and the
    variables of the lap are emptied) outlives the block: the reference is carried, hence used throughout the loop *)
Theorem carried_by_holder : forall w h hh n b, covered w hh (S (be (blook w b))) = true -> In n (nodes hh) -> depends (fE_ w) (hnode h) n ->
  In b (blocks_of w (hblk h)) -> bloop (blook w b) = true -> born_within w h b = false -> leads w (hpos h) (be (blook w b)) -> ~ left w (be (blook w b)) -> s6_carried w h b.
Proof. intros w h hh n b C N D B L W Le Nb. destruct (covered_reaches _ _ _ C) as (c & I & E & R).
  split; [exact B|]. split; [exact L|]. split; [exact W|]. split; [exact Le|]. split; [exact Nb|]. exists c. split; [split; [exact I|]; exists n; rewrite E; split; assumption|right; exact R]. Qed.
End WithTable.
