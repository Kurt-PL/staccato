(** AccessCheck.v -- the door from the run to (7): what an access of the trace is for the rule, and an accepted body's hold meets no breaking
    access. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax Sem Lower Rule Check Wf CallContract UnfoldedFacts Trace TraceProof TraceSem RunToTrace Honest OriginGhost OriginInv OriginInvRun RunEdges RunEdgesInFacts NoDangling.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

(* ---------- the door from the run to (7) ---------- *)
(** what an access of the trace is for the rule *)
Definition mode_of (k:Trace.kind) : mode :=
  match k with KRead => MR | KWrite => MW | KXfer => MV | KMkX | KMkN => MX | KMkM => MM | KMkS => MS end.
(** all of (7) but the modes *)
Definition meets (w:facts) (h:hold) (i:nat) (a:access) : Prop :=
  s4_overlap (abase a) (apath a) (hbase h) (hpath h) = true /\ still_used w h (apos a) /\
  (hown h < i \/ exists b, s6_carried w h b) /\ (forall o, alook_ (fend w) i = Some o -> ~ ended_before w h o).
(** (7): what D7 forbids, met by an accepted body's hold, is no such thing.  This is the one place where a proof of D7 looks at [disturbs].  What D7
    asks of the rule is that making a [$] or a [&mut] disturbs a [$] and making a [$] disturbs a [&mut] *)
Theorem accepted_no_breaks : forall w h i a lt l k, s7_s8_ok w -> In h (fH w) -> nth_error (fA w) i = Some a ->
  meets w h i a -> amode a = mode_of k \/ (k = KWrite /\ amode a = MV) -> breaks (kx (htr h)) (storing (htr h)) lt l k = true -> False.
Proof. intros w h i a lt l k [_ Ok] Ih Na (Ov & Su & Own & Dt) Hm B. destruct (Ok h Ih) as [_ Nd]. apply (Nd i a Na).
  unfold disturbs. repeat split; try assumption. destruct Hm as [Hm|[_ Hm]]; rewrite Hm; [|reflexivity].
  unfold breaks in B. destruct (htr h) eqn:T;
    destruct k; cbn in B |- *; try reflexivity; try discriminate B. Qed.
End WithTable.
