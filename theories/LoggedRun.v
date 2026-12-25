(** LoggedRun.v -- [TraceSem.texec] with a log beside it: for every step the frame, the position of the walk, the number of events so far, the
    mark of a new lap, and the environments of all live frames.  The control is that of [texec] line by line; the log is only written. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Lower Trace TraceSem.
From Staccato Require TokenGhost.
Import ListNotations.
Set Implicit Arguments.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

Record lentry := mkE {
  en : nat;                        (* events so far *)
  epos : nat;                      (* the position of the step in the walk *)
  elap : option (nat*nat);         (* a new lap of the loop whose block spans these positions *)
  efr : list (nat * env);          (* the live frames, the running one first: (number, environment) *)
  evms : list (list (nat*nat));    (* their maps name -> cell of the trace, in the same order *)
  ers : list nat }.                (* their result slots *)
Definition ulog := list lentry.     (* last first *)
(** the result objects of a frame: one for each leaf of its result, at least one, from its slot [r] on; [esl]: those of all live frames *)
Definition nslots (e:env) : nat := Nat.max 1 (length (ret_tys (ert e))).
Definition sblock (e:env) (r:nat) : list nat := seq r (nslots e).
Definition esl (x:lentry) : list nat := flat_map (fun p => sblock (snd p) (fst p)) (combine (ers x) (map snd (efr x))).

Definition note (g:ghost) (p:nat) (lap:option (nat*nat)) (fs:list (nat*env)) (L:ulog) : ulog :=
  mkE (length (evs g)) p lap fs (vm g :: map (fun x => f_vm (snd x)) (stk (bks g))) (rslot g :: map (fun x => f_rslot (snd x)) (stk (bks g))) :: L.

Section U.
  Variable P : prog.
  Definition pl_ (d:nat) (l:list stmt) : nat := fold_right (fun y n => TokenGhost.npos P d y + n) 0 l.
  Definition fl_ (d:nat) (l:list stmt) : nat := fold_right (fun y n => TokenGhost.nframes P d y + n) 0 l.
  Definition res_ := ((option env * Sem.st) * ghost * ulog)%type.

  (** [p]: the positions spent before the statement; [fr]: the frame that runs; [base]: the frames opened before it; [d]: the depth of the walk
      below this frame; [K]: the suspended frames *)
  Fixpoint uexec (fu p fr base d:nat) (K:list (nat*env)) (s:stmt) (e:env) (g:ghost) (sg:Sem.st) (L:ulog) : res_ :=
    match fu with 0 => ((None, sg), g, L) | S f =>
    let go := fix go (l:list stmt) (p base:nat) (e:env) (g:ghost) (sg:Sem.st) (L:ulog) {struct l} : res_ :=
        match l with
        | [] => ((Some e, sg), g, L)
        | s :: r => match uexec f p fr base d K s e g sg L with
                    | ((Some e1, sg1), g1, L1) => if retstop s e1 then ((Some e1, sg1), g1, L1)
                                                  else go r (p + TokenGhost.npos P d s) (base + TokenGhost.nframes P d s) e1 g1 sg1 L1
                    | bad => bad end
        end in
    match s with
    | SIf a b =>
        let n0 := length (decl e) in
        match choose 2 sg with
        | (Some c, sg0) =>
            match (if Nat.eqb c 0 then go a p base e g sg0 L else go b (p + pl_ d a + 1) (base + fl_ d a) e g sg0 L) with
            | ((Some e1, sg1), g1, L1) => let r := kill_decl e1 n0 sg1 in
                let g2 := match r with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 n0 g1) | _ => gkill e1 n0 g1 end in
                (* the exit of the block is an entry: the position after it, the environment without its bindings *)
                (r, g2, match r with
                        | (Some e2, _) => note g2 (if Nat.eqb c 0 then p + pl_ d a + 1 else p + pl_ d a + 1 + pl_ d b + 1) None ((fr,e2)::K) L1
                        | _ => L1 end)
            | bad => bad end
        | (None, sg0) => ((None, sg0), g, L) end
    | SLoop b =>
        match choose 2 sg with
        | (Some c, sg0) =>
            if Nat.eqb c 1 then
              match uexec f p fr base d K (SBlk b) e g sg0 L with
              | ((Some e1, sg1), g1, L1) => if retstop (SBlk b) e1 then ((Some e1, sg1), g1, L1)
                                            else uexec f p fr base d K (SLoop b) e1 g1 sg1 (note g1 (S p) (Some (S p, p + pl_ d b)) ((fr,e1)::K) L1)
              | bad => bad end
            else ((Some e, sg0), g, L)
        | (None, sg0) => ((None, sg0), g, L) end
    | SBlk b =>
        let n0 := length (decl e) in
        match go b p base e g sg L with
        | ((Some e1, sg1), g1, L1) => let r := kill_decl e1 n0 sg1 in
            let g2 := match r with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 n0 g1) | _ => gkill e1 n0 g1 end in
            (r, g2, match r with (Some e2, _) => note g2 (p + pl_ d b + 1) None ((fr,e2)::K) L1 | _ => L1 end)
        | bad => bad end
    | SLab l b =>
        match uexec f p fr base d K (SBlk b) e g sg L with
        | ((Some e1, sg1), g1, L1) => ((Some (at_label l e1), sg1), g1, L1)
        | bad => bad end
    | SCall dsts gn args =>
        match find_fn P gn with
        | None => ((None, sg), g, L)
        | Some callee =>
          let rdargs := fix rdargs (l:list nat) (ps:list (nat*ty)) (e:env) : M (list val * env) :=
            match l with [] => mret ([],e)
            | a::r => xe <- rdt e a (tkind (option_map snd (hd_error ps))) ;; yr <- rdargs r (tl ps) (snd xe) ;; mret (fst xe::fst yr, snd yr) end in
          let L := note g (S p) None ((fr,e)::K) L in
          let '(g1, pm) := targs args (params callee) e g sg [] in
          match rdargs args (params callee) e sg with
          | (None, sg1) => ((None, sg1), tstuck s e g sg, L)
          | (Some ae, sg1) =>
              let e1 := snd ae in
              let nv0 := bind_params (combine (params callee) (fst ae)) [] in
              let '(rs, g2) := gfreshn (length (ret_tys (ret callee))) g1 in
              let gin := set_stk (mkG (evs g2) pm [] (nv g2) rs (bks g2)) ((e1, frame_of g) :: stk (bks g)) in
              let fr' := S base in
              let d' := pred d in
              let ne0 := mkEnv nv0 [] [] None (frame_ti P callee) (ret callee) in
              let goc := (fix goc (l:list stmt) (p base:nat) (e:env) (g:ghost) (sg:Sem.st) (L:ulog) {struct l} : res_ :=
                  match l with
                  | [] => ((Some e, sg), g, L)
                  | s :: r => match uexec f p fr' base d' ((fr,e1)::K) s e g sg L with
                              | ((Some e2, sg2), g2, L2) => if retstop s e2 then ((Some e2, sg2), g2, L2)
                                                            else goc r (p + TokenGhost.npos P d' s) (base + TokenGhost.nframes P d' s) e2 g2 sg2 L2
                              | bad => bad end
                  end) in
              match goc (body callee) (S p) fr' ne0 gin sg1 (note gin (S p) None ((fr',ne0)::(fr,e1)::K) L) with
              | ((None, sg2), g3, L3) => ((None, sg2), mkG (evs g3) (vm g) (vstack g) (nv g3) (rslot g) (bks g3), L3)
              | ((Some ne, sg2), g3, L3) =>
                  let g4 := emit g3 (map (fun po => EEnd (oobj (snd po))) (eo ne) ++ map (fun c => EEnd (vobj c)) (frame_cells g3)) in
                  let back := set_stk (mkG (evs g4) (vm g) (vstack g) (nv g4) (rslot g) (bks g4)) (stk (bks g)) in
                  let pr := p + pl_ d' (body callee) + 3 in
                  match (_ <- mfold (fun po (_:unit) => kill (snd po)) (eo ne) tt ;;
                         match dsts with
                         | [] => mret e1
                         | _ :: _ => match eret ne with None => mabort | Some rs_ => recvs e1 dsts rs_ end end) sg2 with
                  | (Some e3, sg3) =>
                      let g5 := match eret ne with Some vals => recv_evs back e1 rs 0 dsts vals | None => back end in
                      let g6 := emit g5 (map (fun c => EEnd (vobj c)) (seq rs (Nat.max 1 (length (ret_tys (ret callee)))))) in
                      ((Some e3, sg3), snapshot e3 sg3 g6, note g6 pr None ((fr,e3)::K) L3)
                  | (None, sg3) => ((None, sg3), back, L3) end
              end
          end
        end
    (* a declaration spends no position and makes no event: it is no entry of the log (an entry at [p] would stand before the block that declares) *)
    | SDecl _ _ =>
        match exec_s P fu s e sg with
        | (Some e1, sg1) => ((Some e1, sg1), snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1)), L)
        | (None, sg1) => ((None, sg1), tstuck s e g sg, L) end
    | _ =>
        let q := S p in
        let L := note g q None ((fr,e)::K) L in
        match exec_s P fu s e sg with
        | (Some e1, sg1) => let g1 := snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1)) in ((Some e1, sg1), g1, note g1 q None ((fr,e1)::K) L)
        | (None, sg1) => ((None, sg1), tstuck s e g sg, L) end
    end end.

  (** the log is only written: the run is [texec] *)
  Theorem uexec_texec : forall fu p fr base d K s e g sg L, fst (uexec fu p fr base d K s e g sg L) = texec P fu s e g sg.
  Proof.
    induction fu as [|f IH]; intros p fr base d K s e g sg L; [reflexivity|].
    assert (Go : forall fr d K l p base e g sg L,
      fst ((fix go (l:list stmt) (p base:nat) (e:env) (g:ghost) (sg:Sem.st) (L:ulog) {struct l} : res_ :=
        match l with
        | [] => ((Some e, sg), g, L)
        | s :: r => match uexec f p fr base d K s e g sg L with
                    | ((Some e1, sg1), g1, L1) => if retstop s e1 then ((Some e1, sg1), g1, L1)
                                                  else go r (p + TokenGhost.npos P d s) (base + TokenGhost.nframes P d s) e1 g1 sg1 L1
                    | bad => bad end
        end) l p base e g sg L) =
      (fix go (l:list stmt) (e:env) (g:ghost) (sg:Sem.st) {struct l} : (option env * Sem.st) * ghost :=
        match l with
        | [] => ((Some e, sg), g)
        | s :: r => match texec P f s e g sg with
                    | ((Some e1, sg1), g1) => if retstop s e1 then ((Some e1, sg1), g1) else go r e1 g1 sg1
                    | bad => bad end
        end) l e g sg).
    { intros fr0 d0 K0. induction l as [|a r IHr]; intros p0 b0 e0 g0' sg0 L0; [reflexivity|].
      rewrite <- (IH p0 fr0 b0 d0 K0 a e0 g0' sg0 L0). destruct (uexec f p0 fr0 b0 d0 K0 a e0 g0' sg0 L0) as [[[[e1|] sg1] g1] L1] eqn:E; cbn [fst]; [|reflexivity].
      destruct (retstop a e1); [reflexivity|]. apply IHr. }
    destruct s; try (cbn [uexec texec]; match goal with |- context [exec_s ?P0 (S f) ?s0 ?e0 ?sg0] => destruct (exec_s P0 (S f) s0 e0 sg0) as [[?|] ?] end; reflexivity).
    - (* SIf *)
      cbn [uexec texec]. destruct (choose 2 sg) as [[c|] sg0]; [|reflexivity]. destruct (Nat.eqb c 0).
      + rewrite <- (Go fr d K a p base e g sg0 L). match goal with |- fst (match ?x with _ => _ end) = _ => destruct x as [[[[e1|] sg1] g1] L1] end; reflexivity.
      + rewrite <- (Go fr d K b (p + pl_ d a + 1) (base + fl_ d a) e g sg0 L). match goal with |- fst (match ?x with _ => _ end) = _ => destruct x as [[[[e1|] sg1] g1] L1] end; reflexivity.
    - (* SLoop *)
      cbn [uexec texec]. destruct (choose 2 sg) as [[c|] sg0]; [|reflexivity]. destruct (Nat.eqb c 1); [|reflexivity].
      rewrite <- (IH p fr base d K (SBlk b) e g sg0 L). destruct (uexec f p fr base d K (SBlk b) e g sg0 L) as [[[[e1|] sg1] g1] L1]; cbn [fst]; [|reflexivity].
      destruct (retstop (SBlk b) e1); [reflexivity|]. apply IH.
    - (* SBlk *)
      cbn [uexec texec]. rewrite <- (Go fr d K b p base e g sg L). match goal with |- fst (match ?x with _ => _ end) = _ => destruct x as [[[[e1|] sg1] g1] L1] end; reflexivity.
    - (* SCall *)
      cbn [uexec texec]. destruct (find_fn P f0) as [callee|]; [|reflexivity].
      destruct (targs args (params callee) e g sg []) as [g1 pm].
      match goal with |- context [match ?m sg with _ => _ end] => destruct (m sg) as [[ae|] sg1] end; [|reflexivity].
      destruct (gfreshn (length (ret_tys (ret callee))) g1) as [rs g2]. cbv zeta.
      match goal with |- context [note ?gg (S p) None ?fs ?LL] => set (gin := gg); set (L2 := note gin (S p) None fs LL) end.
      rewrite <- (Go (S base) (pred d) ((fr, snd ae) :: K) (body callee) (S p) (S base) (mkEnv (bind_params (combine (params callee) (fst ae)) []) [] [] None (frame_ti P callee) (ret callee)) gin sg1 L2).
      match goal with |- fst (match ?x with _ => _ end) = _ => destruct x as [[[[ne|] sg2] g3] L3] end; cbn [fst]; [|reflexivity].
      match goal with |- context [match ?m sg2 with _ => _ end] => destruct (m sg2) as [[e4|] sg3] end; reflexivity.
    - (* SLab *)
      cbn [uexec texec]. rewrite <- (IH p fr base d K (SBlk b) e g sg L). destruct (uexec f p fr base d K (SBlk b) e g sg L) as [[[[e1|] sg1] g1] L1]; reflexivity.
  Qed.
End U.

Definition urun (P:prog) (entry fuel:nat) (chs:list nat) : res_ :=
  match find_fn P entry with
  | None => ((None, init_stn (snum_prog P) chs), g0, [])
  | Some m => uexec P fuel 1 0 0 fuel [] (SBlk (body m)) (env_for P m) (groot m) (init_stn (snum_prog P) chs) []
  end.
Theorem urun_trun : forall P entry fuel chs, fst (urun P entry fuel chs) = trun P entry fuel chs.
Proof. intros. unfold urun, trun. destruct (find_fn P entry); [apply uexec_texec|reflexivity]. Qed.
Definition log_of (P:prog) (entry fuel:nat) (chs:list nat) : ulog := rev (snd (urun P entry fuel chs)).
End WithTable.
