(** MakingNodes.v -- the nodes of the makings of a run, one per making event of the trace, in order.  A definition beside [LoggedRun.uexec] (same control):
    the makings of a statement get the node of the reference that the statement makes.  A vouched load or a making from `%` gets a node that
    nothing reads. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax Sem Rule Trace TraceSem LoggedRun RecordSteps.
From Staccato Require TokenGhost OriginGhost.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Definition node_of (fr:nat) (R:node) (s:stmt) : node :=
  match s with
  | SRef v _ _ | SCopy v _ | SLoad v _ | SGld v | SLit v | SMng v _ _ | SRTake v _ _ _ => V (HVar fr v) 0
  | SStore pl _ => put_node (OriginGhost.rcont_of fr pl)
  | SRet _ => R
  | _ => V HStat 0 end.
(** the arguments, as [TraceSem.targs] reads them *)
Fixpoint argsigs (fr cn:nat) (l:list nat) (ps:list (nat*ty)) (e:env) (g:ghost) (sg:Sem.st) : list node :=
  match l, ps with
  | a :: r, p :: q =>
      let tk := tkind (Some (snd p)) in
      let '(c, g1) := gfresh g in
      let g2 := emit g1 (mv_var e g a (vloc_ c) tk) in
      repeat (V (HArg fr cn (fst p)) 0) (way_toks g g2) ++
      match rdt e a tk sg with (Some xe, sg1) => argsigs fr cn r q (snd xe) g2 sg1 | _ => [] end
  | _, _ => [] end.

(** the receivers of a call, one after the other: each making is of the receiver's own reference *)
Definition is_make (ev:event) : bool := match ev with EMake _ _ _ => true | _ => false end.
Fixpoint rsigs (fr:nat) (e1:env) (i:nat) (xs:list nat) (vals:list val) : list node :=
  match xs, vals with
  | x :: xr, r :: rr =>
      repeat (V (HVar fr x) 0) (match r with VRef k _ _ _ => length (filter is_make (move_ev (rloc 0 i) (vloc_ 0) k (vtk e1 x))) | _ => 0 end)
      ++ rsigs fr e1 (S i) xr rr
  | _, _ => []
  end.

Section U.
  Variable P : prog.
  Fixpoint usigs (fu p fr base cn d:nat) (K:list (nat*env)) (R:node) (s:stmt) (e:env) (g:ghost) (sg:Sem.st) : list node :=
    match fu with 0 => [] | S f =>
    let go := fix go (l:list stmt) (p base cn:nat) (e:env) (g:ghost) (sg:Sem.st) {struct l} : list node :=
        match l with
        | [] => []
        | s :: r => usigs f p fr base cn d K R s e g sg ++
                    match uexec P f p fr base d K s e g sg [] with
                    | ((Some e1, sg1), g1, _) => if retstop s e1 then []
                                                  else go r (p + TokenGhost.npos P d s) (base + TokenGhost.nframes P d s) (cn + TokenGhost.ncalls P s) e1 g1 sg1
                    | _ => [] end
        end in
    match s with
    | SIf a b =>
        match choose 2 sg with
        | (Some c, sg0) => if Nat.eqb c 0 then go a p base cn e g sg0
                           else go b (p + pl_ P d a + 1) (base + fl_ P d a) (cn + list_sum (map (TokenGhost.ncalls P) a)) e g sg0
        | (None, _) => [] end
    | SLoop b =>
        match choose 2 sg with
        | (Some c, sg0) =>
            if Nat.eqb c 1 then
              usigs f p fr base cn d K R (SBlk b) e g sg0 ++
              match uexec P f p fr base d K (SBlk b) e g sg0 [] with
              | ((Some e1, sg1), g1, _) => if retstop (SBlk b) e1 then [] else usigs f p fr base cn d K R (SLoop b) e1 g1 sg1
              | _ => [] end
            else []
        | (None, _) => [] end
    | SBlk b => go b p base cn e g sg
    | SLab _ b => usigs f p fr base cn d K R (SBlk b) e g sg
    | SCall gn_dsts gn args =>
        match find_fn P gn with
        | None => []
        | Some callee =>
          let rdargs := fix rdargs (l:list nat) (ps:list (nat*ty)) (e:env) : M (list val * env) :=
            match l with [] => mret ([],e)
            | a::r => xe <- rdt e a (tkind (option_map snd (hd_error ps))) ;; yr <- rdargs r (tl ps) (snd xe) ;; mret (fst xe::fst yr, snd yr) end in
          let '(g1, pm) := targs args (params callee) e g sg [] in
          argsigs fr cn args (params callee) e g sg ++
          match rdargs args (params callee) e sg with
          | (None, _) => []
          | (Some ae, sg1) =>
              let e1 := snd ae in
              let nv0 := bind_params (combine (params callee) (fst ae)) [] in
              let '(rs, g2) := gfreshn (length (ret_tys (ret callee))) g1 in
              let gin := set_stk (mkG (evs g2) pm [] (nv g2) rs (bks g2)) ((e1, frame_of g) :: stk (bks g)) in
              let fr' := S base in
              let d' := pred d in
              let ne0 := mkEnv nv0 [] [] None (frame_ti P callee) (ret callee) in
              let R' := V (HRes fr cn) 0 in
              let goc := (fix goc (l:list stmt) (p base cn:nat) (e:env) (g:ghost) (sg:Sem.st) {struct l} : list node * (option env * ghost) :=
                  match l with
                  | [] => ([], (Some e, g))
                  | s :: r => let ns := usigs f p fr' base cn d' ((fr,e1)::K) R' s e g sg in
                              match uexec P f p fr' base d' ((fr,e1)::K) s e g sg [] with
                              | ((Some e2, sg2), g2, _) => if retstop s e2 then (ns, (Some e2, g2))
                                    else let rest := goc r (p + TokenGhost.npos P d' s) (base + TokenGhost.nframes P d' s) (cn + TokenGhost.ncalls P s) e2 g2 sg2 in
                                         (ns ++ fst rest, snd rest)
                              | (_, g2, _) => (ns, (None, g2)) end
                  end) in
              let body_ := goc (body callee) (S p) fr' 1 ne0 gin sg1 in
              fst body_ ++
              match snd body_ with
              | (Some ne, _) => match eret ne with Some vals => rsigs fr e1 0 gn_dsts vals | None => [] end
              | _ => [] end
          end
        end
    | _ => match uexec P fu p fr base d K s e g sg [] with
           | ((Some _, _), g1, _) => repeat (node_of fr R s) (way_toks g g1)
           | _ => [] end
    end end.
End U.
Definition sig_run (Q:prog) (entry fuel:nat) (chs:list nat) : list node :=
  match find_fn Q entry with
  | None => []
  | Some m => usigs Q fuel 1 0 0 1 fuel [] (V HRet 0) (SBlk (body m)) (env_for Q m) (groot m) (init_stn (snum_prog Q) chs) end.
End WithTable.
