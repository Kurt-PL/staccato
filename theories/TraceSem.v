(** TraceSem.v -- the event trace of a run of [Sem.v] ([trace_of]).  [texec] runs [Sem.exec_s] and, beside it, records the events of [Trace.v].
    Objects: the object [o] of [Sem] is the object [2*o] of the trace; a binding of an identifier (and a result slot) is an object [2*c+1] of its
    own.  Calls are walked through: a frame's bindings are objects of their own, so the trace has one level. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax Sem Trace.
Import ListNotations.
Set Implicit Arguments.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

Definition oobj (o:nat) : nat := 2*o.
Definition vobj (c:nat) : nat := 2*c+1.
Definition vloc_ (c:nat) : locus := (vobj c, []).
(** the origin of an access: the object itself (by its name, or through references whose making goes back to a name for it) or one making of
    a managed reference from `%` (that reference or one made from it). *)
Inductive origin := ON (o:nat) | OW (t:nat).
Definition orig_eqb (a b:origin) : bool := match a,b with ON x, ON y => Nat.eqb x y | OW x, OW y => Nat.eqb x y | _,_ => false end.
(** the books of origins: the memory of the trace so far, the origin of every token, and for every cell the origin by which the reference
    that lies there was stored.  Ghost state only: nothing of it is read by the run. *)
Record frame := mkF { f_vm : list (nat*nat); f_vstack : list (option nat); f_rslot : nat }.
(** what the invariant of the simulation speaks of, taken at a statement boundary (ghost, for the check by computation) *)
Record snap := mkSn { s_env : env; s_st : Sem.st; s_fr : frame; s_nv : nat; s_n : nat; s_lm : list (nat*nat); s_wm : list nat;
                      s_stk : list (env * frame) }.
(** [lm]: the token of every lease; [wm]: the event of every write of [Sem], in order; [stk]: the suspended frames *)
Record books := mkB { tst : Trace.state; tn : nat; torig : list (nat*origin); marks : list (Trace.place * origin);
                      lm : list (nat*nat); wm : list nat; stk : list (env * frame); snaps : list snap }.
Fixpoint mlook (m:list (Trace.place * origin)) (q:Trace.place) : option origin :=
  match m with [] => None | (p,o)::r => if pleqb p q then Some o else mlook r q end.
(** the origin of the way to the place of a locus: that of the last reference read on the way, the object's own where there is none *)
Definition path_orig (b:books) (l:locus) : origin :=
  match evl (tst b) l with
  | Some (p, u::_) => match alook (torig b) u with Some o => o | None => ON (fst p) end
  | Some (p, []) => ON (fst p)
  | None => ON (fst l)
  end.
Definition book (b:books) (e:event) : books :=
  let i := tn b in
  let s := exec1 i e (tst b) in
  let mark := fun (d:locus) => (plc (tst b) d, path_orig b d) :: marks b in
  match e with
  | EMake dst src _ => mkB s (S i) ((i, path_orig b src) :: torig b) (mark dst) (lm b) (wm b) (stk b) (snaps b)
  | EWild dst _ _ => mkB s (S i) ((i, OW i) :: torig b) (mark dst) (lm b) (wm b) (stk b) (snaps b)
  (* a making of its own, with an origin of its own; a `$` cell counts as stored by the origin of the load *)
  | EAdopt q x _ via => mkB s (S i) ((i, OW i) :: torig b) (if tx x then (q, path_orig b via) :: marks b else marks b) (lm b) (wm b) (stk b) (snaps b)
  | EPut q _ _ => mkB s (S i) ((i, OW i) :: torig b) ((q, OW i) :: marks b) (lm b) (wm b) (stk b) (snaps b)
  | ECopy _ dst | EMove _ dst => mkB s (S i) (torig b) (mark dst) (lm b) (wm b) (stk b) (snaps b)
  | _ => mkB s (S i) (torig b) (marks b) (lm b) (wm b) (stk b) (snaps b)
  end.
(** the books after the first [j] events *)
Definition books_at (tr:trace) (j:nat) : books := fold_left book (firstn j tr) (mkB s0 0 [] [] [] [] [] []).
(** the reference in the cell [q] is read as it is by the origin [o]: the cell counts as stored by [o], or is one that a load has just
    made (no mark: the temporary of an adopted copy).  Read by any other origin it is not used: the load [tload] takes a new token. *)
Definition read_as_is (b:books) (q:Trace.place) (o:origin) : bool :=
  match mlook (marks b) q with Some m => orig_eqb m o | None => true end.
(** what a run uses by value: the references held where a copy, a transfer or a read takes from, read by the origin that stored them *)
Definition vuses (tr:trace) : uses := fun j =>
  match nth_error tr j with
  | Some (ERead l) | Some (ECopy l _) | Some (EMove l _) =>
      map snd (filter (fun e => isunder (plc (st tr j) l) (fst e) && read_as_is (books_at tr j) (fst e) (path_orig (books_at tr j) l)) (sm (st tr j)))
  | _ => [] end.
(** the ghost state: the events (last first), the object of every binding in force, what the declarations hid, the next binding object,
    the object of the result slot (a leaf of the result has its own part of it, [rloc]), and the books of origins *)
Record ghost := mkG { evs : list event; vm : list (nat*nat); vstack : list (option nat); nv : nat; rslot : nat; bks : books }.
Definition b0 : books := mkB s0 0 [] [] [] [] [] [].
Definition g0 : ghost := mkG [] [] [] 1 0 b0.
(** the start of a run: the result slot of the root has one object for each leaf of the root's result *)
Definition groot (m:fn) : ghost := mkG [] [] [] (Nat.max 1 (length (ret_tys (ret m)))) 0 b0.
Definition emit (g:ghost) (l:list event) : ghost := mkG (rev l ++ evs g) (vm g) (vstack g) (nv g) (rslot g) (fold_left book l (bks g)).
Definition vc (g:ghost) (v:nat) : nat := match alook (vm g) v with Some c => c | None => 0 end.
Definition gset (g:ghost) (m:list (nat*nat)) (st:list (option nat)) : ghost := mkG (evs g) m st (nv g) (rslot g) (bks g).
Definition gfresh (g:ghost) : nat * ghost := (nv g, mkG (evs g) (vm g) (vstack g) (S (nv g)) (rslot g) (bks g)).

(** the result slot of an invocation: one object for each leaf of the result ([rs], [rs+1], ...); at least one *)
Definition gfreshn (n:nat) (g:ghost) : nat * ghost := (nv g, mkG (evs g) (vm g) (vstack g) (Nat.max 1 n + nv g) (rslot g) (bks g)).
Definition with_books (g:ghost) (f:books -> books) : ghost := mkG (evs g) (vm g) (vstack g) (nv g) (rslot g) (f (bks g)).
Definition add_lease (g:ghost) (i t:nat) : ghost :=
  with_books g (fun b => mkB (tst b) (tn b) (torig b) (marks b) ((i,t) :: lm b) (wm b) (stk b) (snaps b)).
(** the write of [Sem] that the statement makes is the last event so far *)
Definition add_w (g:ghost) : ghost :=
  with_books g (fun b => mkB (tst b) (tn b) (torig b) (marks b) (lm b) (wm b ++ [pred (tn b)]) (stk b) (snaps b)).
Definition set_stk (g:ghost) (k:list (env*frame)) : ghost :=
  with_books g (fun b => mkB (tst b) (tn b) (torig b) (marks b) (lm b) (wm b) k (snaps b)).
Definition frame_of (g:ghost) : frame := mkF (vm g) (vstack g) (rslot g).
Definition snapshot (e:env) (sg:Sem.st) (g:ghost) : ghost :=
  with_books g (fun b => mkB (tst b) (tn b) (torig b) (marks b) (lm b) (wm b) (stk b)
                             (mkSn e sg (frame_of g) (nv g) (tn b) (lm b) (wm b) (stk b) :: snaps b)).

Definition tribe_of (k:kd) : tribe := match k with KX => TX | KM => TM | KN => TN | _ => TS end.
(** a value of kind [sk] goes from [src] to [dst], where a value of kind [tk] is wanted *)
Definition move_ev (src dst:locus) (sk:kd) (tk:option kd) : list event :=
  let k := match tk with Some k' => if kd_decays sk k' then k' else sk | None => sk end in
  match sk, k with
  | KR, _ => [ERead src; EWrite dst]
  | _, KR => [ERead src; EWrite dst]
  | KX, KX | KN, KN => [EMove src dst]
  | KM, KM => [ECopy src dst]
  | KS, KS => [ECopy src dst]
  | _, _ => [EMake dst (fst src, snd src ++ [Dr]) (tribe_of k)]
  end.
Definition fields (p:fpath) : list Trace.step := map F p.
(** the place with its element choices made as the run makes them *)
Definition chosen (pl:Syntax.place) (sg:Sem.st) : Syntax.place := match elems_pl pl sg with (Some q, _) => q | _ => pl end.
Definition eloc (l:loc) : Trace.place := (oobj (fst l), snd l).
Definition cellv (sg:Sem.st) (l:loc) : option val :=
  match alook (objt sg) (fst l) with Some ob => if alive ob then plook (cells ob) (snd l) else None | None => None end.
(** Vouching at a load.  (The reference made at a load is a new origin, whatever it was loaded through.)  A managed reference that is loaded
    from a cell by the origin by which it was stored there is as it is (the duty of the rule).  Loaded by another origin it counts as made from
    `%` at this load ([EAdopt]), and whoever made the reference it is loaded through vouches for it.  A `$` is one reference in one cell: the
    vouched one replaces it there, and the cell counts as stored by the origin of the load.  A `&mut`/`&` is copied: the cell stays as it is, and
    the statement goes on from the copy, in an object of its own.
    A way through `$` cells can come back, by another origin, to a cell that it has passed.  The reference that it read there before and the one that
    this load yields are two; a locus that reads the cell twice would find the second at both places.  So here too the statement goes on from an
    object of its own, which holds the new reference as the cell does. *)
Definition adopt (g:ghost) (q:Trace.place) (x:tribe) (p:Trace.place) (via:locus) : ghost := emit g [EAdopt q x p via].
(** the object of its own that a way goes on from: the reference lies in its field 0 ([Trace.before]) *)
Definition own_p (c:nat) : Trace.place := (vobj c, [0]).
Definition own_l (c:nat) : locus := (vobj c, [F 0]).
(** what is recorded where the statement goes on from an object of its own: the way so far is read; a `$` cell gets a new reference, as at any load
    by another origin *)
Definition cut_evs (lc:locus) (q:Trace.place) (x:tribe) (p:Trace.place) : list event :=
  ERead lc :: if tx x then [EAdopt q x p lc] else [].
(** the load from the cell that the locus [lc] reaches; the locus the statement goes on by *)
Definition tload (g:ghost) (lc:locus) : ghost * locus :=
  let b := bks g in
  match evl (tst b) lc with
  | Some (q,_) =>
      match look (sm (tst b)) q with
      | Some y =>
          let o := path_orig b lc in
          if match mlook (marks b) q with Some m => orig_eqb m o | None => false end then (g, lc)
          else
            let x := match nth_error (rev (evs g)) y with Some (EMake _ _ x) | Some (EWild _ x _) | Some (EAdopt _ x _ _) | Some (EPut _ x _) => x | _ => TS end in
            let p := dsm (tst b) y in
            if tx x && negb (existsb (pleqb q) (drl (tst b) lc)) then (adopt g q x p lc, lc)
            else let '(c, g1) := gfresh g in (adopt (emit g1 (cut_evs lc q x p)) (own_p c) x p (if tx x then own_l c else lc), own_l c)
      | None => (g, lc)
      end
  | None => (g, lc)
  end.
(** the way to a place: the loads are those of [Sem.res_old] *)
Fixpoint tres (e:env) (g:ghost) (pl:Syntax.place) (sg:Sem.st) : ghost * locus * option (loc * fam) * Sem.st :=
  match pl with
  | PObj o p =>
      let i := if in_force e o then match alook (eo e) o with Some i => i | None => 0 end else if isstatn o && Nat.ltb (stid o) (litid sg) then stid o else 0 in
      (* as [Sem.res_old]: a name that is bound to no object, and is no static name, leads nowhere *)
      (g, (oobj i, fields p),
       if (if in_force e o then match alook (eo e) o with Some _ => true | None => false end else isstatn o && Nat.ltb (stid o) (litid sg))
       then Some ((i,p), FN i) else None, sg)
  (* where the way cannot go on, the locus ends at the last place that was reached: nothing is read beyond it *)
  | PThru v p =>
      let r := match alook (ev e) v with Some (VRef KR _ _ _) => None | Some (VRef _ (o,p0) _ f) => Some ((o, p0++p), f) | _ => None end in
      (g, (vobj (vc g v), match r with Some _ => Dr :: fields p | None => [] end), r, sg)
  | PCell c p =>
      let '(g1, lc, r, sg1) := tres e g c sg in
      match r with
      | None => (g1, lc, None, sg1)
      | Some (l, orig) =>
          (* a cell that holds no managed reference, or whose object has ended: nothing is loaded, the way ends at the cell *)
          match cellv sg1 l with
          | Some (VRef KR _ _ _) | Some VDead | None => (g1, lc, None, sg1)
          | Some (VRef _ (o,p0) _ f) =>
              let '(g2, lc2) := tload g1 lc in
              (g2, (fst lc2, snd lc2 ++ Dr :: fields p), Some ((o, p0++p), f), sg1)
          end
      end
  end.
Definition tplace (e:env) (g:ghost) (pl:Syntax.place) (sg:Sem.st) : ghost * locus * option (loc * fam) * Sem.st :=
  tres e g (chosen pl sg) (match elems_pl pl sg with (_, s) => s end).
Definition vkd (e:env) (v:nat) : option kd := match alook (ev e) v with Some (VRef k _ _ _) => Some k | _ => None end.
Definition mv_var (e:env) (g:ghost) (w:nat) (dst:locus) (tk:option kd) : list event :=
  match vkd e w with Some k => move_ev (vloc_ (vc g w)) dst k tk | None => [] end.
(** a new value of kind [k], made by [mk] into a locus, goes into the binding [v]; where [v] wants a weaker kind the value is made into a
    binding of its own first and decays from there *)
Definition def_new (g:ghost) (v:nat) (k:kd) (tk:option kd) (mk:locus -> list event) : ghost :=
  match tk with
  | Some k' => if kd_decays k k'
               then let '(c, g1) := gfresh g in emit g1 (mk (vloc_ c) ++ move_ev (vloc_ c) (vloc_ (vc g v)) k (Some k'))
               else emit g (mk (vloc_ (vc g v)))
  | None => emit g (mk (vloc_ (vc g v)))
  end.
(** what was loaded from the cell at [lc] goes to the binding [v].  A [&mut] that decays where it is loaded is copied into a binding of its
    own first: the two statements [load]; [copy] make no reference through the way to the cell, and the one statement is the same.  (A [$] in a
    cell is not copied; there the way counts.) *)
Definition load_ev (g:ghost) (lc:locus) (v:nat) (k:kd) (tk:option kd) : ghost :=
  match k, tk with
  | KM, Some KS => let '(c, g1) := gfresh g in emit g1 (ECopy lc (vloc_ c) :: move_ev (vloc_ c) (vloc_ (vc g1 v)) KM (Some KS))
  | _, _ => emit g (move_ev lc (vloc_ (vc g v)) k tk)
  end.
(** the events of a statement that runs, from the state before it *)
(** the part of the result object [rs] where leaf [i] goes: the first at the object itself, the others at fields of their own *)
Definition rloc (rs i:nat) : locus := vloc_ (rs + i).
Fixpoint ret_evs (e:env) (g:ghost) (i:nat) (vs:list nat) (sg:Sem.st) : ghost :=
  match vs with
  | [] => g
  | v :: r => let tk := tkind (ret_ty (ert e) i) in
              let g1 := emit g (mv_var e g v (rloc (rslot g) i) tk) in
              match rdt e v tk sg with
              | (Some xe, sg1) => ret_evs (snd xe) g1 (S i) r sg1
              | (None, _) => g1
              end
  end.
(** the leaves of the result go to the receivers *)
Fixpoint recv_evs (back:ghost) (e1:env) (rs i:nat) (xs:list nat) (vals:list val) : ghost :=
  match xs, vals with
  | x :: xr, r :: rr =>
      let g' := match r with VRef k _ _ _ => emit back (move_ev (rloc rs i) (vloc_ (vc back x)) k (vtk e1 x)) | _ => back end in
      recv_evs g' e1 rs (S i) xr rr
  | _, _ => back
  end.
Definition atom (s:stmt) (e:env) (g:ghost) (sg:Sem.st) (e':env) (sg':Sem.st) : ghost :=
  match s with
  | SObj v _ => gset g (adel (vm g) v) (vstack g ++ [alook (vm g) v])
  | SDecl v _ => let '(c, g1) := gfresh g in gset g1 (aset (vm g) v c) (vstack g ++ [alook (vm g) v])
  | SSetk pl => let '(g1, lc, _, _) := tplace e g pl sg in add_w (emit g1 [ETouch lc])
  | SRead pl => let '(g1, lc, _, _) := tplace e g pl sg in emit g1 [ERead lc]
  | SRef v k pl =>
      let '(g1, lc, _, _) := tplace e g pl sg in
      match k with
      | KR => emit g1 [ERead lc; EWrite (vloc_ (vc g1 v))]
      | KX | KN => def_new (add_lease g1 (S (nl sg)) (tn (bks g1))) v k (vtk e v) (fun d => [EMake d lc (tribe_of k)])
      | _ => def_new g1 v k (vtk e v) (fun d => [EMake d lc (tribe_of k)])
      end
  | SCopy v w => emit g (mv_var e g w (vloc_ (vc g v)) (vtk e v))
  | SLoad v pl =>
      let '(g1, lc, r, sg1) := tplace e g pl sg in
      match r with
      | Some (l, orig) =>
          let '(g2, lc2) := tload g1 lc in
          match cellv sg1 l with
          | Some (VRef k _ _ _) =>
              let g3 := load_ev g2 lc2 v k (vtk e v) in
              if is_transfer k (vtk e v) then add_w g3 else g3
          | _ => g2 end
      | None => g1 end
  | SStore pl w =>
      match rdt e w (ptk e pl) sg with
      | (Some xe, s1) => let '(g1, lc, _, _) := tplace (snd xe) g pl s1 in add_w (emit g1 (mv_var e g1 w lc (ptk e pl)))
      | _ => g end
  | SGst w => add_w (emit g (mv_var e g w (oobj (gid sg), []) (tkind (Some global_ty))))
  | SGld v =>
      let '(g2, lc2) := tload g (oobj (gid sg), []) in
      match cellv sg (gid sg, []) with Some (VRef k _ _ _) => load_ev g2 lc2 v k (vtk e v) | _ => g2 end
  | SLit v => def_new g v KS (vtk e v) (fun d => [EMake d (oobj (litid sg), []) TS])
  | SUnm v w => emit g [ERead (vloc_ (vc g w)); EWrite (vloc_ (vc g v))]
  | SRaw v _ => emit g [EWrite (vloc_ (vc g v))]
  | SMng v k r =>
      match alook (ev e) r, k with
      | Some (VRef _ l _ _), KR => emit g [EWrite (vloc_ (vc g v))]
      | Some (VRef _ l _ _), (KX | KN) => def_new (add_lease g (S (nl sg)) (tn (bks g))) v k (vtk e v) (fun d => [EWild d (tribe_of k) (eloc l)])
      | Some (VRef _ l _ _), _ => def_new g v k (vtk e v) (fun d => [EWild d (tribe_of k) (eloc l)])
      | _, _ => g end
  (* an access to a whole place: a read, or a write that leaves the references where they are (the references of the parts are moved by their own
     statements; [Sem] changes no cell here, so no [EMove]) *)
  | SAcc m pl => let '(g1, lc, _, _) := tplace e g pl sg in
      match m with AR => emit g1 [ERead lc] | _ => add_w (emit g1 [ETouch lc]) end
  | SRSet _ _ => g
  | SRPut r q w =>
      match raw_loc_ e r q (raw_base e r) sg with
      | (Some c, s1) =>
          match rdt e w (raw_tk e r q) s1 with
          | (Some xe, _) =>
              match fst xe with
              | VRef k l _ _ =>
                  match k with
                  | KR => emit g [EWrite (oobj (fst c), fields (snd c))]
                  | _ => (* the variable is loaded, the cell gets a reference that counts as made from `%` *)
                         let g1 := emit (emit g [ERead (vloc_ (vc g w))]) [EPut (eloc c) (tribe_of k) (eloc l)] in
                         (* a transfer empties the variable *)
                         if match vkd e w with Some k0 => is_transfer k0 (raw_tk e r q) | None => false end then emit g1 [EWrite (vloc_ (vc g1 w))] else g1
                  end
              | VDead => g end
          | _ => g end
      | _ => g end
  | SRTake v k r q =>
      match raw_loc_ e r q (raw_base e r) sg with
      | (Some c, _) => match cellv sg c with
          | Some (VRef _ l _ _) =>
              match k with
              | KR => emit g [EWrite (vloc_ (vc g v))]
              | KX | KN => def_new (add_lease g (S (nl sg)) (tn (bks g))) v k (vtk e v) (fun d => [EWild d (tribe_of k) (eloc l)])
              | _ => def_new g v k (vtk e v) (fun d => [EWild d (tribe_of k) (eloc l)])
              end
          | _ => g end
      | _ => g end
  (* invalidating a variable makes it uninitialized, which is no store; one that is uninitialized already ([VDead]) stays as it is, so
     nothing happens then ([atom_kill_live]: a variable that holds a value is written as before) *)
  | SKill v => match alook (ev e) v with Some VDead => g | Some _ => emit g [EWrite (vloc_ (vc g v))] | None => g end
  | SRet vs => ret_evs e g 0 vs sg
  | SIf _ _ | SLoop _ | SBlk _ | SLab _ _ | SCall _ _ _ | SExit _ => g
  end.
Lemma atom_kill_live : forall v e g sg e' sg' x, alook (ev e) v = Some x -> x <> VDead ->
  atom (SKill v) e g sg e' sg' = emit g [EWrite (vloc_ (vc g v))].
Proof. intros v e g sg e' sg' x H N. cbn [atom]. rewrite H. destruct x; [congruence|reflexivity]. Qed.
(** what a statement that gets stuck had already read: the loci it was about to use (the longest part of each that can be followed) is
    recorded by the driver of the run; see [stuck] *)
Definition stuck_loci (s:stmt) (e:env) (g:ghost) (sg:Sem.st) : ghost * list locus :=
  match s with
  | SSetk pl | SRead pl | SRef _ _ pl | SLoad _ pl | SAcc _ pl => let '(g1, lc, _, _) := tplace e g pl sg in (g1, [lc])
  | SStore pl w => let '(g1, lc, _, _) := tplace e g pl sg in (g1, [vloc_ (vc g1 w); lc])
  | SCopy _ w | SGst w | SUnm _ w | SRPut _ _ w => (g, [vloc_ (vc g w)])
  | SRet vs => (g, map (fun w => vloc_ (vc g w)) vs)
  | SCall _ _ args => (g, map (fun a => vloc_ (vc g a)) args)
  | _ => (g, []) end.

(** the longest part of a locus that can be followed after the events so far *)
Definition tstate (g:ghost) : Trace.state := tst (bks g).
Fixpoint longest (s:Trace.state) (o:nat) (sp:list Trace.step) (k:nat) : locus :=
  match k with
  | 0 => (o, [])
  | S j => match evl s (o, firstn k sp) with Some _ => (o, firstn k sp) | None => longest s o sp j end
  end.
Definition read_of (s:Trace.state) (l:locus) : event := ERead (longest s (fst l) (snd l) (length (snd l))).

(** leaving a scope *)
Definition gunbind (g:ghost) (v:nat) : ghost :=
  match rev (vstack g) with
  | o :: r => gset g (restore (vm g) v o) (rev r)
  | [] => g end.
Definition gkill (e:env) (n0:nat) (g:ghost) : ghost :=
  let ents := rev (skipn n0 (decl e)) in
  snd (fold_left (fun (a:env*ghost) d =>
          let '(e1,g1) := a in
          let g2 := match alook (eo e1) (dn d) with Some oid => emit g1 [EEnd (oobj oid)] | None => g1 end in
          (* the cell of a variable that ends is emptied: an end, no access, no token used *)
          let g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end in
          (unbind e1 d, gunbind g3 (dn d))) ents (e, g)).

Definition somes (l:list (option nat)) : list nat := flat_map (fun o => match o with Some c => [c] | None => [] end) l.
(** the cells of the bindings of the running frame, the hidden ones included *)
Definition frame_cells (g:ghost) : list nat := map snd (vm g) ++ somes (vstack g).
(** the temporaries of one statement (made from [n0] on, bound by no name) are emptied where the statement ends *)
Definition gtemps (n0:nat) (g:ghost) : ghost :=
  emit g (map (fun c => EEnd (vobj c)) (filter (fun c => negb (existsb (Nat.eqb c) (frame_cells g))) (seq n0 (nv g - n0)))).

Definition tstuck (s:stmt) (e:env) (g:ghost) (sg:Sem.st) : ghost :=
  let '(g1, l) := stuck_loci s e g sg in emit g1 (map (read_of (tstate g1)) l).

(** the arguments go into the bindings of the parameters *)
Fixpoint targs (l:list nat) (ps:list (nat*ty)) (e:env) (g:ghost) (sg:Sem.st) (acc:list (nat*nat)) : ghost * list (nat*nat) :=
  match l, ps with
  | a :: r, p :: q =>
      let tk := tkind (Some (snd p)) in
      let '(c, g1) := gfresh g in
      let g2 := emit g1 (mv_var e g a (vloc_ c) tk) in
      match rdt e a tk sg with
      | (Some xe, sg1) => targs r q (snd xe) g2 sg1 (aset acc (fst p) c)
      | _ => (g2, acc) end
  | _, _ => (g, acc) end.

(** [texec] is [exec_s] (the same function of the state and the frame) with the ghost beside it; the third component tells whether it got stuck *)
Fixpoint texec (P:prog) (fu:nat) (s:stmt) (e:env) (g:ghost) (sg:Sem.st) : (option env * Sem.st) * ghost :=
  match fu with 0 => ((None, sg), g) | S f =>
  let go := fix go (l:list stmt) (e:env) (g:ghost) (sg:Sem.st) {struct l} : (option env * Sem.st) * ghost :=
      match l with
      | [] => ((Some e, sg), g)
      | s :: r => match texec P f s e g sg with
                  | ((Some e1, sg1), g1) => if retstop s e1 then ((Some e1, sg1), g1) else go r e1 g1 sg1
                  | bad => bad end
      end in
  match s with
  | SIf a b =>
      let n0 := length (decl e) in
      match choose 2 sg with
      | (Some c, sg0) =>
          match (if Nat.eqb c 0 then go a e g sg0 else go b e g sg0) with
          | ((Some e1, sg1), g1) => let r := kill_decl e1 n0 sg1 in
              (r, match r with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 n0 g1) | _ => gkill e1 n0 g1 end)
          | bad => bad end
      | (None, sg0) => ((None, sg0), g) end
  | SLoop b =>
      match choose 2 sg with
      | (Some c, sg0) =>
          if Nat.eqb c 1 then
            match texec P f (SBlk b) e g sg0 with
            | ((Some e1, sg1), g1) => if retstop (SBlk b) e1 then ((Some e1, sg1), g1) else texec P f (SLoop b) e1 g1 sg1
            | bad => bad end
          else ((Some e, sg0), g)
      | (None, sg0) => ((None, sg0), g) end
  | SBlk b =>
      let n0 := length (decl e) in
      match go b e g sg with
      | ((Some e1, sg1), g1) => let r := kill_decl e1 n0 sg1 in
          (r, match r with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 n0 g1) | _ => gkill e1 n0 g1 end)
      | bad => bad end
  | SLab l b =>
      match texec P f (SBlk b) e g sg with
      | ((Some e1, sg1), g1) => ((Some (at_label l e1), sg1), g1)
      | bad => bad end
  | SCall dsts gn args =>
      match find_fn P gn with
      | None => ((None, sg), g)
      | Some callee =>
        let rdargs := fix rdargs (l:list nat) (ps:list (nat*ty)) (e:env) : M (list val * env) :=
          match l with [] => mret ([],e)
          | a::r => xe <- rdt e a (tkind (option_map snd (hd_error ps))) ;; yr <- rdargs r (tl ps) (snd xe) ;; mret (fst xe::fst yr, snd yr) end in
        let '(g1, pm) := targs args (params callee) e g sg [] in
        match rdargs args (params callee) e sg with
        | (None, sg1) => ((None, sg1), tstuck s e g sg)
        | (Some ae, sg1) =>
            let e1 := snd ae in
            let nv0 := bind_params (combine (params callee) (fst ae)) [] in
            let '(rs, g2) := gfreshn (length (ret_tys (ret callee))) g1 in
            let gin := set_stk (mkG (evs g2) pm [] (nv g2) rs (bks g2)) ((e1, frame_of g) :: stk (bks g)) in
            match go (body callee) (mkEnv nv0 [] [] None (frame_ti P callee) (ret callee)) gin sg1 with
            | ((None, sg2), g3) => ((None, sg2), mkG (evs g3) (vm g) (vstack g) (nv g3) (rslot g) (bks g3))
            | ((Some ne, sg2), g3) =>
                let g4 := emit g3 (map (fun po => EEnd (oobj (snd po))) (eo ne) ++ map (fun c => EEnd (vobj c)) (frame_cells g3)) in
                let back := set_stk (mkG (evs g4) (vm g) (vstack g) (nv g4) (rslot g) (bks g4)) (stk (bks g)) in
                match (_ <- mfold (fun po (_:unit) => kill (snd po)) (eo ne) tt ;;
                       match dsts with
                       | [] => mret e1
                       | _ :: _ => match eret ne with None => mabort | Some rs_ => recvs e1 dsts rs_ end end) sg2 with
                | (Some e3, sg3) =>
                    let g5 := match eret ne with Some vals => recv_evs back e1 rs 0 dsts vals | None => back end in
                    ((Some e3, sg3), snapshot e3 sg3 (emit g5 (map (fun c => EEnd (vobj c)) (seq rs (Nat.max 1 (length (ret_tys (ret callee))))))))
                | (None, sg3) => ((None, sg3), back) end
            end
        end
      end
  | _ => match exec_s P fu s e sg with
         | (Some e1, sg1) => ((Some e1, sg1), snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1)))
         | (None, sg1) => ((None, sg1), tstuck s e g sg) end
  end end.

Definition trun (P:prog) (entry fuel:nat) (chs:list nat) : (option env * Sem.st) * ghost :=
  match find_fn P entry with
  | None => ((None, init_stn (snum_prog P) chs), g0)
  | Some m => texec P fuel (SBlk (body m)) (env_for P m) (groot m) (init_stn (snum_prog P) chs) end.
(** the trace of a run *)
Definition trace_of (P:prog) (entry fuel:nat) (chs:list nat) : trace := rev (evs (snd (trun P entry fuel chs))).
End WithTable.
