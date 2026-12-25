(** DispatcherExample.v -- [dispatcher_ok] and the soundness of an indirect programme on instances. *)
From Stdlib Require Import List Arith Bool Lia.
Import ListNotations.
From Staccato Require Import Syntax Sem Lower Rule Check Wf CallContract Trace TraceSem Honest Statements NoPercent ModuleInline FactMaps CrossEdges CrossRoutes Indirect TableSample Dispatcher.
#[local] Existing Instance table0.

Lemma by_frame : forall P dt root f, check_frame P dt false root f = None -> frame_ok P dt false root f.
Proof. intros P dt root f H. exact (proj1 (check_frame_spec _ _ _ _ _) H). Qed.
Definition L_ok : prog := res_prog (lower P_ok D_ok).
(** the routes of the lowered bodies, and what the entry reaches: the dispatcher (9) and its three candidates among them *)
Definition six : list (slot*slot) := [(SlP 1 0, SlRet 0); (SlP 1 1, SlRet 0); (SlP 1 2, SlRet 0); (SlP 2 0, SlRet 0); (SlP 2 1, SlRet 0); (SlP 2 2, SlRet 0)].
Example L_ok_routes : map (fun f => (fname f, s12_routes f)) L_ok = [(1, []); (2, six); (3, six); (4, six); (9, six)].
Proof. vm_cast_no_check (eq_refl [(1, []); (2, six); (3, six); (4, six); (9, six)]). Qed.
Example L_ok_reachable : reachable L_ok 1 = [1; 9; 2; 3; 4].
Proof. vm_cast_no_check (eq_refl [1; 9; 2; 3; 4]). Qed.

(** the premise on the programme's own bodies: the dispatcher is not judged *)
Lemma ok_own : own_accepted P_ok D_ok 1 no_dtor.
Proof. intros n I. change (res_prog (lower P_ok D_ok)) with L_ok in *. vm_compute in I.
  repeat (destruct I as [<-|I]; [cbn [find_fn find fname P_ok caller first_ second_ again_ Nat.eqb]; try (apply by_frame; vm_compute; reflexivity); try (vm_compute; discriminate)|]).
  destruct I. Qed.
(** the premise on the pointer type: its three candidates have its signature and no route that it does not have *)
Lemma ok_types : types_ok P_ok D_ok.
Proof. intros t [<-|[]] name I. change (res_prog (lower P_ok D_ok)) with L_ok.
  assert (T : forall g, find_fn L_ok name = Some g -> map snd (params g) = [mt; mt] -> map fst (params g) = [1;2] -> ret g = Some mt ->
              s12_routes g = s12_routes (dispatcher (pick_type [2;3;4] None)) -> exists h, target (pick_type [2;3;4] None) L_ok name h).
  { intros g F S1 S2 R E. exists g. constructor; [exact F|exact S1|rewrite S2; repeat constructor; cbn; intuition discriminate|exact R| |rewrite E; reflexivity].
    intros a b J. rewrite E in J. assert (K : forall x, In x (s12_routes (dispatcher (pick_type [2;3;4] None))) -> (ksl (kap g) (fst x), ksl (kap g) (snd x)) = x).
    { intros x Ix. vm_compute in Ix. unfold kap. rewrite S2. repeat (destruct Ix as [<-|Ix]; [reflexivity|]). destruct Ix. }
    pose proof (K (a,b) J) as Z. cbn [fst snd] in Z. rewrite Z. exact J. }
  cbn [ptargets pick_type] in I. destruct I as [<-|[<-|[<-|[]]]];
    (eapply T; [vm_compute; reflexivity|vm_compute; reflexivity..]). Qed.
Theorem ok_dispatcher : frame_ok L_ok no_dtor false false (resolve_fn (dispatcher (pick_type [2;3;4] None))).
Proof. apply dispatcher_ok, (ok_types (pick_type [2;3;4] None) (or_introl eq_refl)). Qed.
Theorem ok_safe_own : ~ Unsafe (lower P_ok D_ok) 1.
Proof. apply indirect_soundness_own; [exact ok_wf|exact ok_own|exact ok_types]. Qed.
(** the comparison of signatures is needed and is what excludes the refused type: the second candidate has a route that the type does not name *)
Theorem narrow_excluded : ~ types_ok [caller []; first_; second_] D_narrow.
Proof. intro H. pose proof (H (pick_type [2;3] (Some [(SlP 1 0, SlRet 0)])) (or_introl eq_refl)) as C. unfold types_ok in *.
  destruct (C 3 (or_intror (or_introl eq_refl))) as (h & [F _ _ _ R _]). vm_compute in F. injection F as <-.
  assert (I : In (SlP 2 0, SlRet 0) (s12_routes (resolve_fn second_))) by (vm_compute; tauto). apply R in I. vm_compute in I.
  destruct I as [I|I]; [discriminate I|destruct I]. Qed.
