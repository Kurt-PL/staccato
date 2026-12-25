(** TokenGhost.v -- ghost instrumentation of the run with one slot of the graph per object: every managed reference made by the run has a token with
    parents, and every holder of a reference (variable, cell, result) knows its token.  The behaviour is that of [Sem.exec_s] (leaf statements are
    run by [exec_s]; only the control is repeated here); the ghost is a function of the states before. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Check.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** [tsig]: the node of the graph at which the reference was made (the [hnode] of its [Rule.hold]); [tanc]: the reference expressions it
    depends on in the run, itself included (the reflexive-transitive closure of "via"); [tx]: exclusive; [tclk]: the run's clock at the making *)
Record tok := mkTok { tsig : node; tanc : list nat; tx : bool; tclk : nat }.
Record ghost := mkG {
  gn : nat;                             (* last token id *)
  gt : list (nat * tok);
  gv : list (nat * nat);                (* variable -> token *)
  gc : list (nat * list (fpath * nat)); (* object -> path -> token *)
  gr : option nat;                      (* the result *)
  ga : list (nat * node) }.             (* object -> its slot in the graph (alpha) *)
Definition g0 (a:list (nat*node)) : ghost := mkG 0 [] [] [] None a.

Definition gtok (g:ghost) (t:option nat) : list nat := match t with Some i => [i] | None => [] end.
Definition anc_of (g:ghost) (i:nat) : list nat := match alook (gt g) i with Some T => tanc T | None => [] end.
Definition new_tok (sig:node) (via:list nat) (x:bool) (c:nat) (g:ghost) : ghost * nat :=
  let i := S (gn g) in
  (mkG i (aset (gt g) i (mkTok sig (i :: flat_map (anc_of g) via) x c)) (gv g) (gc g) (gr g) (ga g), i).
Definition setv (v:nat) (t:option nat) (g:ghost) : ghost :=
  mkG (gn g) (gt g) (match t with Some i => aset (gv g) v i | None => adel (gv g) v end) (gc g) (gr g) (ga g).
Definition cells_of (g:ghost) (o:nat) : list (fpath*nat) := match alook (gc g) o with Some l => l | None => [] end.
Definition ctok (g:ghost) (o:nat) (p:fpath) : option nat := plook (cells_of g o) p.
Definition setc (o:nat) (p:fpath) (t:option nat) (g:ghost) : ghost :=
  mkG (gn g) (gt g) (gv g) (aset (gc g) o (match t with Some i => pset (cells_of g o) p i | None => pdel (cells_of g o) p end)) (gr g) (ga g).
Definition setr (t:option nat) (g:ghost) : ghost := mkG (gn g) (gt g) (gv g) (gc g) t (ga g).
Definition seta (o:nat) (n:node) (g:ghost) : ghost := mkG (gn g) (gt g) (gv g) (gc g) (gr g) (aset (ga g) o n).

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
(** the tokens through which the run reaches the place ([via]) *)
Fixpoint via_of (g:ghost) (e:env) (pl:place) (s:st) : list nat :=
  match pl with
  | PObj _ _ => []
  | PThru v _ => gtok g (alook (gv g) v)
  | PCell c _ => via_of g e c s ++ match locate e c s with Some (o,q) => gtok g (ctok g o q) | None => [] end
  end.

Definition is_dec (from:option kd) (to:option kd) : bool :=
  match from, to with Some KX, Some (KN|KM|KS) => true | Some KN, Some KS => true | _, _ => false end.
Definition vk (e:env) (v:nat) : option kd := match alook (ev e) v with Some x => vkind x | None => None end.
(** a value with token [t] and runtime kind [k] goes to a holder of kind [to]: the same token, or a decayed one *)
Definition pass (g:ghost) (t:option nat) (k to:option kd) (sig:node) (c:nat) : ghost * option nat :=
  if is_dec k to then let '(g, i) := new_tok sig (gtok g t) (match to with Some k' => kx k' | None => false end) c g in (g, Some i) else (g, t).

(** the ghost of one leaf statement run in ([e], [s]) *)
Definition gstep (st_:stmt) (e:env) (s:st) (g:ghost) : ghost :=
  match st_ with
  | SObj v _ => seta (S (nid s)) (V (HObj fr v) 0) g
  | SDecl v _ => setv v None g
  | SRef v KR _ => setv v None g
  | SRef v k pl =>
      match elems_pl pl s with
      | (Some pl', s1) => let '(g, i) := new_tok (V (HVar fr v) 0) (via_of g e pl' s1) (kx k) (clk s) g in setv v (Some i) g
      | _ => g end
  | SCopy v w => let '(g, t) := pass g (alook (gv g) w) (vk e w) (vtk e v) (V (HVar fr v) 0) (clk s) in setv v t g
  | SLoad v pl =>
      match elems_pl pl s with
      | (Some pl', s1) =>
          match locate e pl' s1 with
          | Some (o,q) =>
              let ck := match alook (objt s1) o with Some ob => match plook (cells ob) q with Some x => vkind x | None => None end | None => None end in
              if is_dec ck (vtk e v)
              then let '(g, i) := new_tok (V (HVar fr v) 0) (via_of g e pl' s1 ++ gtok g (ctok g o q)) false (clk s) g in setv v (Some i) g
              else setv v (ctok g o q) g
          | None => g end
      | _ => g end
  | SStore pl w =>
      let '(g, t) := pass g (alook (gv g) w) (vk e w) (ptk e pl) (put_node (rcont_of pl)) (clk s) in
      match rdt e w (ptk e pl) s with
      | (Some xe, s0) =>
          match elems_pl pl s0 with
          | (Some pl', s1) => match locate (snd xe) pl' s1 with Some (o,q) => setc o q t g | None => g end
          | _ => g end
      | _ => g end
  | SGst w => let '(g, t) := pass g (alook (gv g) w) (vk e w) (Some KM) (V HStat 0) (clk s) in setc (gid s) [] t g
  | SGld v => setv v (ctok g (gid s) []) g
  | SLit v => setv v None g
  | SUnm v _ => setv v None g
  | SRaw v _ => setv v None g
  | SMng v k r =>
      match alook (ev e) r with
      | Some x =>
          let g := seta (fst (vloc x)) (V (HVar fr v) 1) g in
          let '(g, i) := new_tok (V (HVar fr v) 0) [] (kx k) (clk s) g in setv v (Some i) g
      | None => g end
  | SRet vs => fold_left (fun g w => let '(g1, t) := pass g (alook (gv g) w) (vk e w) (rtk e 0) (if Nat.eqb fr 0 then V HRet 0 else V (HVar fr w) 0) (clk s) in setr t g1) vs g
  | SKill v => setv v None g
  | _ => g
  end.
End Frame.

(** the number of frames that the walk opens in a statement, calls unfolded [dep] deep ([UnfoldedFacts.call_u]) *)
Fixpoint nframes (P:prog) (dep:nat) : stmt -> nat :=
  fix st_ (x:stmt) : nat :=
    let fix go (l:list stmt) : nat := match l with [] => 0 | y::r => st_ y + go r end in
    match x with
    | SIf a b => go a + go b | SLoop b | SBlk b | SLab _ b => go b
    | SCall _ g _ => match dep, find_fn P g with
                     | S d, Some h => S (fold_right (fun y n => nframes P d y + n) 0 (body h))
                     | _, _ => 0 end
    | _ => 0 end.
(** the positions that the walk spends on a statement ([Rule.walk_list], [Rule.walk_s], [UnfoldedFacts.call_u]) *)
Fixpoint npos (P:prog) (dep:nat) : stmt -> nat :=
  fix st_ (x:stmt) : nat :=
    let fix go (l:list stmt) : nat := match l with [] => 0 | y::r => st_ y + go r end in
    match x with
    | SDecl _ _ => 0
    | SIf a b => (go a + 1) + (go b + 1) | SLoop b | SBlk b | SLab _ b => go b + 1
    | SCall _ g _ => match find_fn P g with
                     | Some h => match dep with S d => fold_right (fun y n => npos P d y + n) 0 (body h) + 3 | 0 => 2 end
                     | None => 1 end
    | _ => 1 end.
(** the number of the calls of this frame in a statement ([Rule.fcall]) *)
Fixpoint ncalls (P:prog) (x:stmt) : nat :=
  let go := fix go (l:list stmt) : nat := match l with [] => 0 | y::r => ncalls P y + go r end in
  match x with
  | SIf a b => go a + go b | SLoop b | SBlk b | SLab _ b => go b
  | SCall _ g _ => match find_fn P g with Some _ => 1 | None => 0 end
  | _ => 0 end.

(** In [ilog] a step whose tokens begin with [0] (no token has that number) marks a new lap of a loop: its second entry is the end of the loop's block.

    ---------- what a statement uses: the variables it reads, the places it goes through, the cells it reads ---------- *)
Definition read_vars (x:stmt) : list nat :=
  match x with SCopy _ w | SUnm _ w | SGst w => [w] | SRet vs => vs | SStore _ w => [w] | _ => [] end.
Definition read_places (x:stmt) : list place :=
  match x with SSetk p | SRead p | SRef _ _ p | SLoad _ p | SStore p _ => [p] | _ => [] end.
Definition used_in (fr:nat) (g:ghost) (x:stmt) (e:env) (s:st) : list nat :=
  flat_map (fun v => gtok g (alook (gv g) v)) (read_vars x) ++
  flat_map (fun p => match elems_pl p s with (Some q, s1) => via_of g e q s1 | _ => [] end) (read_places x) ++
  match x with
  | SLoad _ p => match elems_pl p s with          (* a load uses the reference it loads *)
                 | (Some q, s1) => match locate e q s1 with Some (o,c) => gtok g (ctok g o c) | None => [] end
                 | _ => [] end
  | SRead p => match elems_pl p s with            (* a read uses the references held in what it reads *)
               | (Some q, s1) => match locate e q s1 with
                                 | Some (o,c) => map snd (filter (fun pt => pprefix c (fst pt)) (cells_of g o))
                                 | None => [] end
               | _ => [] end
  | SGld _ => gtok g (ctok g (gid s) [])
  | _ => [] end.
(** the token made last (if the step made one) was made at [n] *)
Definition retsig (n:node) (g0 g:ghost) : ghost :=
  if Nat.ltb (gn g0) (gn g) then
    match alook (gt g) (gn g) with
    | Some T => mkG (gn g) (aset (gt g) (gn g) (mkTok n (tanc T) (tx T) (tclk T))) (gv g) (gc g) (gr g) (ga g)
    | None => g end
  else g.

(** the instrumented run: the control of [exec_s]; [chk] is a test made after every leaf statement, its first failure is kept in [bad].
    [p]: the positions spent before the statement; [fr]: the frame that runs; [base]: the frames opened before the statement; [cn]: the
    calls of this frame before it, plus 1 ([Rule.fcall] starts at 1); [R]: the node of the result of this frame; [dep]: the calls that the walk still unfolds.
    [ilog]: for every step (last first) its position, the tokens it uses, the last token made after it *)
Record ist := mkI { ie : env; is_ : st; ig : ghost; ibad : option nat; iok : bool; isteps : nat; ilog : list (nat * list nat * nat) }.
Section Run.
  Variable P : prog.
  Variable chk : nat -> env -> st -> ghost -> nat.      (* 0: holds; else a code *)
  Definition imark (fr:nat) (J:ist) : ist :=
    let c := chk fr (ie J) (is_ J) (ig J) in
    mkI (ie J) (is_ J) (ig J) (match ibad J with Some b => Some b | None => if Nat.eqb c 0 then None else Some c end) (iok J) (S (isteps J)) (ilog J).
  Definition ilg (J:ist) (p:nat) (u:list nat) : ist :=
    mkI (ie J) (is_ J) (ig J) (ibad J) (iok J) (isteps J) ((p, u, gn (ig J)) :: ilog J).
  Definition ileaf (fr p:nat) (R:node) (x:stmt) (J:ist) : ist :=
    let e := ie J in let s := is_ J in
    let u := used_in fr (ig J) x e s in
    match exec_s P 1 x e s with
    | (Some e', s') =>
        let g := gstep fr x e s (ig J) in
        let g := match x with SRet _ => if Nat.eqb fr 0 then g else retsig R (ig J) g | _ => g end in
        imark fr (ilg (mkI e' s' g (ibad J) true (isteps J) (ilog J)) p u)
    | (None, s') => ilg (mkI e s' (ig J) (ibad J) false (isteps J) (ilog J)) p u
    end.
  Definition iput (J:ist) (e:env) (s:st) : ist := mkI e s (ig J) (ibad J) (iok J) (isteps J) (ilog J).
  Definition istop (J:ist) : ist := mkI (ie J) (is_ J) (ig J) (ibad J) false (isteps J) (ilog J).
  Definition ichoose (J:ist) (n:nat) : nat * ist :=
    match choose n (is_ J) with (Some c, s) => (c, iput J (ie J) s) | (None, s) => (0, iput J (ie J) s) end.
  Definition ikill (J:ist) (n0:nat) : ist :=
    if iok J then
      match kill_decl (ie J) n0 (is_ J) with
      | (Some e', s') => iput J e' s'
      | (None, s') => mkI (ie J) s' (ig J) (ibad J) false (isteps J) (ilog J) end
    else J.
  (** the arguments, as [exec_s] reads them; each goes into its parameter.  [cn]: the number of this call *)
  Fixpoint iargs (fr cn:nat) (l:list nat) (ps:list (nat*ty)) (J:ist) (gp:list (nat*nat)) : list val * ist * list (nat*nat) :=
    match l, ps with
    | a::r, q::qs =>
        match rdt (ie J) a (tkind (Some (snd q))) (is_ J) with
        | (Some xe, s) =>
            let '(g, t) := pass (ig J) (alook (gv (ig J)) a) (vk (ie J) a) (tkind (Some (snd q))) (V (HArg fr cn (fst q)) 0) (clk (is_ J)) in
            let '(vs, J', gp') := iargs fr cn r qs (mkI (snd xe) s g (ibad J) (iok J) (isteps J) (ilog J))
                                        (match t with Some i => aset gp (fst q) i | None => gp end) in
            (fst xe :: vs, J', gp')
        | (None, s) => ([], istop (iput J (ie J) s), gp)
        end
    | _, _ => ([], J, gp)
    end.
  Fixpoint iexec (fu p fr base cn:nat) (R:node) (dep:nat) (x:stmt) (J:ist) : ist :=
    if negb (iok J) then J else
    match fu with 0 => istop J | S f =>
    let go := fix go (l:list stmt) (p base cn:nat) (J:ist) {struct l} : ist :=
      match l with [] => J | x::r => let J' := iexec f p fr base cn R dep x J in
        if negb (iok J') then J' else if retstop x (ie J') then J' else go r (p + npos P dep x) (base + nframes P dep x) (cn + ncalls P x) J' end in
    let tp := fix tp (l:list stmt) : nat := match l with [] => 0 | y::r => npos P dep y + tp r end in
    let tf := fix tf (l:list stmt) : nat := match l with [] => 0 | y::r => nframes P dep y + tf r end in
    let tc := fix tc (l:list stmt) : nat := match l with [] => 0 | y::r => ncalls P y + tc r end in
    match x with
    | SIf a b => let n0 := length (decl (ie J)) in
                 let '(c, J) := ichoose J 2 in
                 ikill (if Nat.eqb c 0 then go a p base cn J else go b (p + tp a + 1) (base + tf a) (cn + tc a) J) n0
    | SLoop b => let '(c, J) := ichoose J 2 in
                 if Nat.eqb c 1 then let J1 := iexec f p fr base cn R dep (SBlk b) J in
                   if negb (iok J1) then J1 else if retstop (SBlk b) (ie J1) then J1 else iexec f p fr base cn R dep (SLoop b) (ilg J1 p [0; p + tp b])      (* a new lap: the block [S p .. p + tp b] begins again *)
                 else J
    | SBlk b => let n0 := length (decl (ie J)) in ikill (go b p base cn J) n0
    | SLab l b => let J1 := iexec f p fr base cn R dep (SBlk b) J in if negb (iok J1) then J1 else iput J1 (at_label l (ie J1)) (is_ J1)
    | SCall v g args =>
        match find_fn P g, dep with
        | Some callee, S d =>
          let uargs := flat_map (fun a => gtok (ig J) (alook (gv (ig J)) a)) args in
          let '(vs, J1, gp) := iargs fr cn args (params callee) J [] in
          let J1 := ilg J1 (S p) uargs in
          if negb (iok J1) then J1 else
          let e1 := ie J1 in
          let gc_ := ig J1 in
          let ne0 := mkEnv (bind_params (combine (params callee) vs) []) [] [] None (frame_ti P callee) (ret callee) in
          let fr' := S base in
          let R' := V (HRes fr cn) 0 in
          let goc := (fix goc (l:list stmt) (p base cn:nat) (J:ist) {struct l} : ist :=
                      match l with [] => J | x::r => let J' := iexec f p fr' base cn R' d x J in
                        if negb (iok J') then J' else if retstop x (ie J') then J'
                        else goc r (p + npos P d x) (base + nframes P d x) (cn + ncalls P x) J' end) in
          let J2 := goc (body callee) (S p) fr' 1 (imark fr' (mkI ne0 (is_ J1) (mkG (gn gc_) (gt gc_) gp (gc gc_) None (ga gc_)) (ibad J1) true (isteps J1) (ilog J1))) in
          if negb (iok J2) then J2 else
          match mfold (fun po (_:unit) => kill (snd po)) (eo (ie J2)) tt (is_ J2) with
          | (Some _, s) =>
              let g2 := ig J2 in
              let back := mkG (gn g2) (gt g2) (gv gc_) (gc g2) (gr gc_) (ga g2) in
              let pr := p + fold_right (fun y n => npos P d y + n) 0 (body callee) + 3 in
              let ur := gtok g2 (gr g2) in
              match v, ret callee with
              | [vv], Some _ =>
                  match eret (ie J2) with
                  | None => istop (mkI e1 s back (ibad J2) true (isteps J2) (ilog J2))
                  | Some [] => istop (mkI e1 s back (ibad J2) true (isteps J2) (ilog J2))
                  | Some (r :: _) =>
                      match define e1 vv r s with
                      | (Some e2, s2) =>
                          let '(g3, t) := pass back (gr g2) (vkind r) (vtk e1 vv) (V (HVar fr vv) 0) (clk s) in
                          imark fr (ilg (mkI e2 s2 (setv vv t g3) (ibad J2) true (isteps J2) (ilog J2)) pr ur)
                      | (None, s2) => istop (mkI e1 s2 back (ibad J2) true (isteps J2) (ilog J2)) end
                  end
              | _, _ => imark fr (mkI e1 s back (ibad J2) true (isteps J2) (ilog J2)) end
          | (None, s) => istop J2 end
        | _, _ => istop J
        end
    | SDecl _ _ => ileaf fr p R x J
    | _ => ileaf fr (S p) R x J
    end end.
End Run.

(* ---------- the invariant J1, J2 as a test ---------- *)
Definition dep_b (E:list edge) (a b:node) : bool := nmem b (reach E a).
(** [x] is below [y]: the contents, the insertion and the descent *)
Definition below_b (E:list edge) (x y:node) : bool := dep_b E x y && dep_b E (ins_ y) (ins_ x) && dep_b E (down_ x) (down_ y).
Definition lev (j:nat) (n:node) : node := V (nh n) (Nat.min (nd n + j) 2).
(** the holders: (the node of the holder, the token, the location designated) *)
Definition alpha (g:ghost) (o:nat) : node := match alook (ga g) o with Some n => n | None => V HStat 0 end.
Definition managedv (v:val) : option loc := match v with VRef KR _ _ _ => None | VRef _ l _ _ => Some l | VDead => None end.
Definition holders (fr:nat) (e:env) (s:st) (g:ghost) : list (node * option nat * loc) :=
  flat_map (fun vx => match managedv (snd vx) with Some l => [(V (HVar fr (fst vx)) 0, alook (gv g) (fst vx), l)] | None => [] end) (ev e)
  ++ flat_map (fun io => flat_map (fun pv => match managedv (snd pv) with
        | Some l => [(alpha g (fst io), ctok g (fst io) (fst pv), l)] | None => [] end) (cells (snd io))) (objt s)
  ++ match (if Nat.eqb fr 0 then eret e else None) with Some (x :: _) => match managedv x with Some l => [(V HRet 0, gr g, l)] | None => [] end | _ => [] end.
Definition j1_b (E:list edge) (g:ghost) (n:node) (t:nat) : bool :=
  forallb (fun r => match alook (gt g) r with Some R => dep_b E (tsig R) n | None => false end) (anc_of g t).
(** referents that J2 is about: not the literals' object, and not the immortal objects (their levels are one thing, which the checker does not spell out) *)
Definition j2_b (E:list edge) (g:ghost) (n:node) (o:nat) : bool :=
  match alook (ga g) o with
  | None => true
  | Some a => forallb (fun j => below_b E (lev j a) (lev (S j) n)) [0;1;2]
  end.
(** codes: 1: a holder of a managed reference without token (other than to immortal storage); 2: J1; 3: J2; 4: a referent without slot *)
Definition inv_code (E:list edge) (fr:nat) (e:env) (s:st) (g:ghost) : nat :=
  fold_left (fun c h => if negb (Nat.eqb c 0) then c else
     let '(n, t, l) := h in
     let o := fst l in
     match t with
     | None => if Nat.ltb (litid s) o then 1 else if Nat.eqb o (litid s) then 0 else 1
     | Some t =>
        if negb (j1_b E g n t) then 2
        else if Nat.eqb o (litid s) then 0
        else match alook (ga g) o with None => 4 | Some _ => if j2_b E g n o then 0 else 3 end
     end) (holders fr e s g) 0.

(** the slots of the objects present at the start: all immortal *)
Definition init_alpha (s:st) : list (nat*node) := map (fun k => (S k, V HStat 0)) (seq 0 (litid s - 1)).
Definition irun (P:prog) (entry fuel:nat) (chs:list nat) (E:list edge) : option ist :=
  match find_fn P entry with
  | None => None
  | Some m => let s := init_stn (snum_prog P) chs in
      (* the body of the root is block 0 of the walk, which starts at position 1; the walk unfolds [fuel] calls deep *)
      Some (iexec P (inv_code E) fuel 1 0 0 1 (V HRet 0) fuel (SBlk (body m)) (mkI (env_for P m) s (g0 (init_alpha s)) None true 0 []))
  end.
End WithTable.
