(** OriginGhost.v -- the ghost instrumentation by origins.  Every managed reference has a token with parents; a token carries its origin ([ON o]: made
    by a name of the object [o]; [OW j]: the token [j] is a making from `%`, a literal or a vouched load) and the slot of the graph is a function of
    the origin, not of the object; a cell remembers the origin of the path by which it was stored.  The behaviour is that of [Sem.exec_s]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule UnfoldedFacts.
From Staccato Require TokenGhost.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** [tsig]: the node of the graph at which the reference was made (the [hnode] of its [Rule.hold]); [tanc]: the reference expressions it
    depends on in the run, itself included (the reflexive-transitive closure of "via"); [tx]: exclusive; [tclk]: the run's clock at the making *)
Inductive orig := ON (o:nat) | OW (j:nat).
Definition orig_eqb (a b:orig) : bool := match a, b with ON x, ON y | OW x, OW y => Nat.eqb x y | _, _ => false end.
Record tok := mkTok { tsig : node; tanc : list nat; tx : bool; tclk : nat; torig : orig }.
Record ghost := mkG {
  gn : nat;                             (* last token id *)
  gt : list (nat * tok);
  gv : list (nat * nat);                (* variable -> token *)
  gc : list (nat * list (fpath * nat)); (* object -> path -> token *)
  gr : list (option nat);               (* the result: one entry per leaf *)
  ga : list (nat * node);               (* object -> its slot in the graph (alpha of [ON]) *)
  gl : list (nat * node);               (* token [j] -> the slot of the origin [OW j] *)
  gco : list (nat * list (fpath * orig)) }.  (* cell -> the origin by which it was stored *)
Definition g0 (a:list (nat*node)) : ghost := mkG 0 [] [] [] [] a [] [].

Definition gtok (g:ghost) (t:option nat) : list nat := match t with Some i => [i] | None => [] end.
Definition anc_of (g:ghost) (i:nat) : list nat := match alook (gt g) i with Some T => tanc T | None => [] end.
Definition new_tok (sig:node) (via:list nat) (x:bool) (c:nat) (w:nat -> orig) (g:ghost) : ghost * nat :=
  let i := S (gn g) in
  (mkG i (aset (gt g) i (mkTok sig (i :: flat_map (anc_of g) via) x c (w i))) (gv g) (gc g) (gr g) (ga g) (gl g) (gco g), i).
Definition torig_of (g:ghost) (t:option nat) : orig :=
  match t with Some i => match alook (gt g) i with Some T => torig T | None => ON 0 end | None => ON 0 end.
Definition alpha_w (g:ghost) (w:orig) : node :=
  match w with ON o => match alook (ga g) o with Some n => n | None => V HStat 0 end
             | OW j => match alook (gl g) j with Some n => n | None => V HStat 0 end end.
Definition setl (j:nat) (n:node) (g:ghost) : ghost := mkG (gn g) (gt g) (gv g) (gc g) (gr g) (ga g) (aset (gl g) j n) (gco g).
Definition setv (v:nat) (t:option nat) (g:ghost) : ghost :=
  mkG (gn g) (gt g) (match t with Some i => aset (gv g) v i | None => adel (gv g) v end) (gc g) (gr g) (ga g) (gl g) (gco g).
Definition cells_of (g:ghost) (o:nat) : list (fpath*nat) := match alook (gc g) o with Some l => l | None => [] end.
Definition ctok (g:ghost) (o:nat) (p:fpath) : option nat := plook (cells_of g o) p.
Definition setc (o:nat) (p:fpath) (t:option nat) (g:ghost) : ghost :=
  mkG (gn g) (gt g) (gv g) (aset (gc g) o (match t with Some i => pset (cells_of g o) p i | None => pdel (cells_of g o) p end)) (gr g) (ga g) (gl g) (gco g).
Definition corig (g:ghost) (o:nat) (p:fpath) : orig :=
  match alook (gco g) o with Some l => match plook l p with Some w => w | None => ON o end | None => ON o end.
Definition setco (o:nat) (p:fpath) (w:orig) (g:ghost) : ghost :=
  mkG (gn g) (gt g) (gv g) (gc g) (gr g) (ga g) (gl g) (aset (gco g) o (pset (match alook (gco g) o with Some l => l | None => [] end) p w)).
Definition setr (t:list (option nat)) (g:ghost) : ghost := mkG (gn g) (gt g) (gv g) (gc g) t (ga g) (gl g) (gco g).
Definition seta (o:nat) (n:node) (g:ghost) : ghost := mkG (gn g) (gt g) (gv g) (gc g) (gr g) (aset (ga g) o n) (gl g) (gco g).

(** the slot of the graph that a place denotes in the body of the frame 0 ([Rule.rcont] of [Rule.s4_resolve]) *)
Section Frame.
Variable fr : nat.   (* the frame of the body that runs: the identifier that [Rule.facts_of] gives it *)
Fixpoint rcont_of (pl:place) : node :=
  match pl with
  | PObj o _ => if isstatn o then V HStat 0 else V (HObj fr o) 0
  | PThru v _ => V (HVar fr v) 1
  | PCell c _ => let n := rcont_of c in V (nh n) (Nat.min (nd n + 1) 2)
  end.
(** the location a resolved place denotes in the state [s] (no effect on the run) *)
Definition locate (e:env) (pl:place) (s:st) : option loc :=
  match res_old e pl s with (Some r, _) => Some (fst (fst r)) | (None, _) => None end.
(** the reference in the cell ([o],[q]), loaded by the origin [w]: as it is where the cell was stored by [w]; else a new one, made at this load
    ([$]: it replaces the one in the cell, which then counts as stored by [w]; [&mut], [&]: a copy, the cell stays).  [back]: the way has passed this
    cell before; then the statement goes on from the new [$] in an object of its own too *)
(** a new token for a reference loaded by the origin [w]: it is an origin of its own, and what is behind it is behind what [w] stands for *)
Definition new_own (w:orig) (x:bool) (c:nat) (g:ghost) : ghost * nat :=
  let '(g1, j) := new_tok (alpha_w g w) [] x c OW g in (setl j (V (nh (alpha_w g w)) (Nat.min (nd (alpha_w g w) + 1) 2)) g1, j).
(** ... placed in the cell *)
Definition replace_cell (o:nat) (q:fpath) (w:orig) (c:nat) (g:ghost) : ghost * nat :=
  let '(g1, j) := new_own w true c g in (setco o q w (setc o q (Some j) g1), j).
Definition passed (vis:list loc) (o:nat) (q:fpath) : bool := existsb (fun l => Nat.eqb (fst l) o && peq (snd l) q) vis.
Definition load_cell (g:ghost) (w:orig) (back:bool) (o:nat) (q:fpath) (c:nat) : ghost * option nat :=
  match ctok g o q with
  | None => (g, None)
  | Some t =>
      if orig_eqb (corig g o q) w then (g, Some t) else
      let x := match alook (gt g) t with Some T => tx T | None => false end in
      if x then let '(g1, j) := replace_cell o q w c g in
                if back then let '(g2, j2) := new_own w true c g1 in (g2, Some j2) else (g1, Some j)
      else let '(g1, j) := new_own w false c g in (g1, Some j)
  end.
(** the cells that the way has passed since it last went on from an object of its own *)
Definition vis_on (g:ghost) (w:orig) (vis:list loc) (o:nat) (q:fpath) : list loc :=
  match ctok g o q with
  | None => vis
  | Some t => if orig_eqb (corig g o q) w then (o,q) :: vis
              else if match alook (gt g) t with Some T => tx T | None => false end && negb (passed vis o q) then (o,q) :: vis else [] end.
(** the way to a place: the ghost (adoptions), the origin of the way, and the tokens gone through ([via]) with the cells passed ([vis_on]) *)
Fixpoint way (g:ghost) (e:env) (pl:place) (s:st) : ghost * orig * (list nat * list loc) :=
  match pl with
  | PObj o _ => (g, ON (if in_force e o then match alook (eo e) o with Some i => i | None => 0 end else if isstatn o && Nat.ltb (stid o) (litid s) then stid o else 0), ([],[]))
  | PThru v _ => (g, torig_of g (alook (gv g) v), (gtok g (alook (gv g) v), []))
  | PCell c _ => let '(g1, w, via) := way g e c s in
                 match locate e c s with
                 | Some (o,q) => let '(g2, t) := load_cell g1 w (passed (snd via) o q) o q (clk s) in (g2, torig_of g2 t, (fst via ++ gtok g2 t, vis_on g1 w (snd via) o q))
                 | None => (g1, w, via) end
  end.

Definition is_dec (from:option kd) (to:option kd) : bool :=
  match from, to with Some KX, Some (KN|KM|KS) => true | Some KN, Some KS => true | Some KM, Some KS => true | _, _ => false end.
Definition vk (e:env) (v:nat) : option kd := match alook (ev e) v with Some x => vkind x | None => None end.
(** what is made by a decay into the kind [to] is exclusive where [to] is *)
Definition xto (to:option kd) : bool := match to with Some k => kx k | None => false end.
(** a value with token [t] and runtime kind [k] goes to a holder of kind [to]: the same token, or a decayed one *)
Definition pass (g:ghost) (t:option nat) (k to:option kd) (sig:node) (c:nat) : ghost * option nat :=
  if is_dec k to then let w := torig_of g t in let '(g, i) := new_tok sig (gtok g t) (xto to) c (fun _ => w) g in (g, Some i) else (g, t).

(** [return]: the leaves move one after the other, as the run reads them; [ts] the entries made so far *)
Fixpoint rghost (R:node) (i:nat) (vs:list nat) (e:env) (s:st) (g:ghost) (ts:list (option nat)) : ghost :=
  match vs with
  | [] => setr ts g
  | w :: r => let '(g1, t) := pass g (alook (gv g) w) (vk e w) (rtk e i) R (clk s) in
      match rdt e w (rtk e i) s with
      | (Some xe, s1) => rghost R (S i) r (snd xe) s1 g1 (ts ++ [t])
      | (None, _) => setr (ts ++ [t]) g1
      end
  end.
(** the ghost of one leaf statement run in ([e], [s]) *)
Definition gstep (R:node) (st_:stmt) (e:env) (s:st) (g:ghost) : ghost :=
  match st_ with
  | SObj v _ => seta (S (nid s)) (V (HObj fr v) 0) g
  | SDecl v _ => setv v None g
  | SSetk pl | SRead pl | SAcc _ pl => match elems_pl pl s with (Some pl', s1) => fst (fst (way g e pl' s1)) | _ => g end
  | SRef v KR pl => match elems_pl pl s with (Some pl', s1) => setv v None (fst (fst (way g e pl' s1))) | _ => g end
  | SRef v k pl =>
      match elems_pl pl s with
      | (Some pl', s1) => let '(g1, w, via) := way g e pl' s1 in
          let '(g2, i) := new_tok (V (HVar fr v) 0) (fst via) (kx k) (clk s) (fun _ => w) g1 in
          (* into a weaker variable: the reference is made and then decays, as the trace records it ([TraceSem.def_new]) *)
          let '(g3, t) := pass g2 (Some i) (Some k) (vtk e v) (V (HVar fr v) 0) (clk s) in setv v t g3
      | _ => g end
  | SCopy v w => let '(g, t) := pass g (alook (gv g) w) (vk e w) (vtk e v) (V (HVar fr v) 0) (clk s) in setv v t g
  | SLoad v pl =>
      match elems_pl pl s with
      | (Some pl', s1) =>
          let '(g1, w, via) := way g e pl' s1 in
          match locate e pl' s1 with
          | Some (o,q) =>
              let ck := match alook (objt s1) o with Some ob => match plook (cells ob) q with Some x => vkind x | None => None end | None => None end in
              match ck with Some KR => setv v None g1 | _ =>   (* a `%` cell: nothing managed is loaded *)
              let '(g2, t) := load_cell g1 w (passed (snd via) o q) o q (clk s) in
              if is_dec ck (vtk e v)
              then let w' := torig_of g2 t in let '(g3, i) := new_tok (V (HVar fr v) 0) (match ck with Some (KX|KN) => fst via | _ => [] end ++ gtok g2 t) (xto (vtk e v)) (clk s) (fun _ => w') g2 in setv v (Some i) g3
              else setv v t g2 end
          | None => g end
      | _ => g end
  | SStore pl w =>
      match rdt e w (ptk e pl) s with
      | (Some xe, s0) =>
          match elems_pl pl s0 with
          | (Some pl', s1) =>
              let '(g1, wo, _) := way g (snd xe) pl' s1 in
              let '(g2, t) := pass g1 (alook (gv g1) w) (vk e w) (ptk e pl) (put_node (rcont_of pl)) (clk s) in
              match locate (snd xe) pl' s1 with Some (o,q) => setco o q wo (setc o q t g2) | None => g end
          | _ => g end
      | _ => g end
  | SGst w => let '(g, t) := pass g (alook (gv g) w) (vk e w) (Some KM) (V HStat 0) (clk s) in setco (gid s) [] (ON (gid s)) (setc (gid s) [] t g)
  | SGld v => let '(g1, t) := load_cell g (ON (gid s)) false (gid s) [] (clk s) in
      let ck := match alook (objt s) (gid s) with Some ob => match plook (cells ob) [] with Some x => vkind x | None => None end | None => None end in
      let '(g2, t2) := pass g1 t ck (vtk e v) (V (HVar fr v) 0) (clk s) in setv v t2 g2
  | SLit v => let '(g1, i) := new_tok (V (HVar fr v) 0) [] false (clk s) OW g in setv v (Some i) (setl i (V (HVar fr v) 1) g1)
  | SUnm v _ => setv v None g
  | SRaw v _ => setv v None g
  | SMng v k r =>
      match alook (ev e) r with
      | Some _ => match k with KR => setv v None g | _ =>   (* into `%` nothing is made, as for [SRef] *)
                  let '(g1, i) := new_tok (V (HVar fr v) 0) [] (kx k) (clk s) OW g in
                  let '(g2, t) := pass (setl i (V (HVar fr v) 1) g1) (Some i) (Some k) (vtk e v) (V (HVar fr v) 0) (clk s) in setv v t g2 end
      | None => g end
  (* the cell written through [%] is marked: its token has an origin of its own that no way has, at a node of the deepest layer, so that nothing is
     asked of the rule for it; a load of it adopts *)
  | SRPut r q w =>
      match raw_loc_ e r q (raw_base e r) s with
      | (Some l, s1) =>
          match rdt e w (raw_tk e r q) s1 with
          | (Some xe, _) =>
              match vkind (fst xe) with
              | Some KR | None => g
              | Some k => let '(g1, i) := new_tok (V HStat 2) [] (kx k) (clk s) OW g in
                          setco (fst l) (snd l) (OW i) (setc (fst l) (snd l) (Some i) (setl i (V HStat 2) g1))
              end
          | _ => g end
      | _ => g end
  | SRTake v k r q =>
      match raw_loc_ e r q (raw_base e r) s with
      | (Some _, _) => match k with KR => setv v None g | _ =>
          let '(g1, i) := new_tok (V (HVar fr v) 0) [] (kx k) (clk s) OW g in
          let '(g2, t) := pass (setl i (V (HVar fr v) 1) g1) (Some i) (Some k) (vtk e v) (V (HVar fr v) 0) (clk s) in setv v t g2 end
      | _ => g end
  | SRet vs => rghost R 0 vs e s g []
  | SKill v => setv v None g
  | _ => g
  end.
End Frame.

(** the instrumented run, calls walked through [dep] deep.  [fr]: the frame that runs; [base]: the frames opened before the statement; [cn]:
    the number of the next call of this frame ([Rule.fcall]); [R]: the node of the result of this frame.  [chk] is a test made after every leaf
    statement, at the entry of a callee and after a call; its first failure is kept in [ibad] *)
Record ist := mkI { ie : env; is_ : st; ig : ghost; ibad : option nat; iok : bool; isteps : nat }.
Section Run.
  Variable P : prog.
  Variable chk : nat -> node -> env -> st -> ghost -> nat.      (* 0: holds; else a code *)
  Definition imark (fr:nat) (R:node) (J:ist) : ist :=
    let c := chk fr R (ie J) (is_ J) (ig J) in
    mkI (ie J) (is_ J) (ig J) (match ibad J with Some b => Some b | None => if Nat.eqb c 0 then None else Some c end) (iok J) (S (isteps J)).
  Definition ileaf (fr:nat) (R:node) (x:stmt) (J:ist) : ist :=
    let e := ie J in let s := is_ J in
    match exec_s P 1 x e s with
    | (Some e', s') => imark fr R (mkI e' s' (gstep fr R x e s (ig J)) (ibad J) true (isteps J))
    | (None, s') => mkI e s' (ig J) (ibad J) false (isteps J)
    end.
  Definition iput (J:ist) (e:env) (s:st) : ist := mkI e s (ig J) (ibad J) (iok J) (isteps J).
  Definition istop (J:ist) : ist := mkI (ie J) (is_ J) (ig J) (ibad J) false (isteps J).
  Definition ichoose (J:ist) (n:nat) : nat * ist :=
    match choose n (is_ J) with (Some c, s) => (c, iput J (ie J) s) | (None, s) => (0, iput J (ie J) s) end.
  Definition ikill (J:ist) (n0:nat) : ist :=
    if iok J then
      match kill_decl (ie J) n0 (is_ J) with
      | (Some e', s') => iput J e' s'
      | (None, s') => mkI (ie J) s' (ig J) (ibad J) false (isteps J) end
    else J.
  (** the arguments, as [exec_s] reads them; each arrives at the holder of the call, [HArg fr cn p] *)
  Fixpoint iargs (fr cn:nat) (l:list nat) (ps:list (nat*ty)) (J:ist) (gp:list (nat*nat)) : list val * ist * list (nat*nat) :=
    match l, ps with
    | a::r, q::qs =>
        match rdt (ie J) a (tkind (Some (snd q))) (is_ J) with
        | (Some xe, s) =>
            let '(g, t) := pass (ig J) (alook (gv (ig J)) a) (vk (ie J) a) (tkind (Some (snd q))) (V (HArg fr cn (fst q)) 0) (clk (is_ J)) in
            let '(vs, J', gp') := iargs fr cn r qs (mkI (snd xe) s g (ibad J) (iok J) (isteps J))
                                        (match t with Some i => aset gp (fst q) i | None => gp end) in
            (fst xe :: vs, J', gp')
        | (None, s) => ([], istop (iput J (ie J) s), gp)
        end
    | _, _ => ([], J, gp)
    end.
  (** the ghost of the callee: the tokens and the heap go on, the variables are the parameters' *)
  Definition genter (g:ghost) (gp:list (nat*nat)) : ghost := mkG (gn g) (gt g) gp (gc g) [] (ga g) (gl g) (gco g).
  Definition gback (g g2:ghost) : ghost := mkG (gn g2) (gt g2) (gv g) (gc g2) (gr g) (ga g2) (gl g2) (gco g2).
  (** the receivers take the leaves: [gs] the entries of the callee's result *)
  Fixpoint irecv (fr:nat) (gs:list (option nat)) (i:nat) (xs:list nat) (rs:list val) (e:env) (s:st) (g:ghost) : (option env * st) * ghost :=
    match xs, rs with
    | x :: xr, r :: rr =>
        match define e x r s with
        | (Some e2, s2) =>
            let '(g3, t) := pass g (nth i gs None) (vkind r) (vtk e x) (V (HVar fr x) 0) (clk s) in irecv fr gs (S i) xr rr e2 s2 (setv x t g3)
        | (None, s2) => ((None, s2), g)
        end
    | _, _ => ((Some e, s), g)
    end.
  Fixpoint iexec (fu fr base cn:nat) (R:node) (dep:nat) (x:stmt) (J:ist) : ist :=
    if negb (iok J) then J else
    match fu with 0 => istop J | S f =>
    let go := fix go (l:list stmt) (base cn:nat) (J:ist) {struct l} : ist :=
      match l with [] => J | x::r => let J' := iexec f fr base cn R dep x J in
        if negb (iok J') then J' else if retstop x (ie J') then J' else go r (base + TokenGhost.nframes P dep x) (cn + TokenGhost.ncalls P x) J' end in
    let tf := fix tf (l:list stmt) : nat := match l with [] => 0 | y::r => TokenGhost.nframes P dep y + tf r end in
    let tc := fix tc (l:list stmt) : nat := match l with [] => 0 | y::r => TokenGhost.ncalls P y + tc r end in
    match x with
    | SIf a b => let n0 := length (decl (ie J)) in
                 let '(c, J) := ichoose J 2 in ikill (if Nat.eqb c 0 then go a base cn J else go b (base + tf a) (cn + tc a) J) n0
    | SLoop b => let '(c, J) := ichoose J 2 in
                 if Nat.eqb c 1 then let J1 := iexec f fr base cn R dep (SBlk b) J in
                   if negb (iok J1) then J1 else if retstop (SBlk b) (ie J1) then J1 else iexec f fr base cn R dep (SLoop b) J1
                 else J
    | SBlk b => let n0 := length (decl (ie J)) in ikill (go b base cn J) n0
    | SLab l b => let J1 := iexec f fr base cn R dep (SBlk b) J in if negb (iok J1) then J1 else iput J1 (at_label l (ie J1)) (is_ J1)
    | SCall v g args =>
        match find_fn P g, dep with
        | Some callee, S d =>
          let '(vs, J1, gp) := iargs fr cn args (params callee) J [] in
          if negb (iok J1) then J1 else
          let e1 := ie J1 in
          let gc_ := ig J1 in
          let ne0 := mkEnv (bind_params (combine (params callee) vs) []) [] [] None (frame_ti P callee) (ret callee) in
          let fr' := S base in
          let R' := V (HRes fr cn) 0 in
          let goc := (fix goc (l:list stmt) (base cn:nat) (J:ist) {struct l} : ist :=
                      match l with [] => J | x::r => let J' := iexec f fr' base cn R' d x J in
                        if negb (iok J') then J' else if retstop x (ie J') then J'
                        else goc r (base + TokenGhost.nframes P d x) (cn + TokenGhost.ncalls P x) J' end) in
          let J2 := goc (body callee) fr' 1 (imark fr' R' (mkI ne0 (is_ J1) (genter gc_ gp) (ibad J1) true (isteps J1))) in
          if negb (iok J2) then J2 else
          match mfold (fun po (_:unit) => kill (snd po)) (eo (ie J2)) tt (is_ J2) with
          | (Some _, s) =>
              let g2 := ig J2 in
              let back := gback gc_ g2 in
              match v with
              | [] => imark fr R (mkI e1 s back (ibad J2) true (isteps J2))
              | _ :: _ =>
                  match eret (ie J2) with
                  | None => istop (mkI e1 s back (ibad J2) true (isteps J2))
                  | Some rs =>
                      match irecv fr (gr g2) 0 v rs e1 s back with
                      | ((Some e2, s2), g3) => imark fr R (mkI e2 s2 g3 (ibad J2) true (isteps J2))
                      | ((None, s2), g3) => istop (mkI e1 s2 g3 (ibad J2) true (isteps J2)) end
                  end
              end
          | (None, s) => istop J2 end
        | _, _ => istop J
        end
    | _ => ileaf fr R x J
    end end.
End Run.

(* ---------- the invariant J1, J2 as a test ---------- *)
Definition managedv (v:val) : option loc := match v with VRef KR _ _ _ => None | VRef _ l _ _ => Some l | VDead => None end.

(** the slots of the objects present at the start: all immortal *)
(** a static object whose type is not reference-bearing is at no place: it is given the slot [nowhere], which no fact mentions (a result of a
    call is numbered from 1) *)
Definition nowhere : node := V (HRes 0 0) 0.
Definition marked (n:node) : bool := node_eqb n nowhere.
Definition plain_id (lit o:nat) : bool := (2 <=? o) && (o <? lit) && negb (is_ref (stat_ty (o - 2))).
Definition slot0 (lit o:nat) : node := if plain_id lit o then nowhere else V HStat 0.
Definition init_alpha (s:st) : list (nat*node) := map (fun k => (S k, slot0 (litid s) (S k))) (seq 0 (litid s)).
(** the edges of the root unfolded [D] calls deep *)
Definition body_edges (P:prog) (entry D:nat) : list edge :=
  match find_fn P entry with Some m => fE_ (facts_u P (fun _ => false) D m) | None => [] end.
End WithTable.
