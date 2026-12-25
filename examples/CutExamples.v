(** CutExamples.v -- a use counts for a reference only where a trace leads to it from the making ([Rule.leads]): not in the other branch of a conditional,
    nor behind an exit or a [return] on the way.  [y] = object 1, [x] = object 9, [r] = variable 2; [r = $mut y] first. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract TableSample.
Import ListNotations.
#[local] Existing Instance table0.
Definition N := TSt sN. Definition xN := TRef KX sN.
Definition ok (o:option (nat*nat)) : bool := match o with None => true | Some _ => false end.
Definition judged (b:list stmt) : bool * bool * bool :=
  let P := [mkFn 1 [] None (Some []) b] in (wf P 1, ok (check_module P no_dtor 1), ok (check_inline P no_dtor 1)).
Definition objs := [SObj 1 N; SObj 9 N].
Definition rd := [SDecl 2 xN; SRef 2 KX (PObj 1 [])].
Definition pre := objs ++ rd.
Definition mk := SRef 2 KX (PObj 9 []). Definition wr := SSetk (PObj 9 [0]). Definition use := SSetk (PThru 2 [0]).
(** a loop that may be left at the head of a lap: the label 1 round it ([break]), the label 2 round its body ([continue]) *)
Definition loopf (b:list stmt) : stmt := SLab 1 [SLoop [SLab 2 b]].
Definition brk := SExit 1. Definition cnt := SExit 2.
Example accepted : map judged [
  (* the two branches of a conditional, either way round; in a loop, where [r] is declared in the lap *)
  pre ++ [SIf [mk] [wr]; use]; pre ++ [SIf [wr] [mk]; use]; objs ++ [loopf (rd ++ [SIf [mk] [wr]; use])];
  (* a reference that ends with its lap *)
  objs ++ [loopf [wr; SDecl 3 xN; SRef 3 KX (PObj 9 []); SSetk (PThru 3 [0])]];
  (* no lap follows a [break] or a [return] *)
  pre ++ [loopf [wr; mk; use; brk]]; pre ++ [loopf [wr; mk; use; SRet []]];
  (* nothing behind the conditional follows the branch that returns or leaves *)
  pre ++ [SIf [mk; SRet []] []; wr; use]; pre ++ [SIf [SIf [mk; SRet []] [wr]] []; use];
  pre ++ [SLab 1 [SIf [mk; brk] []; wr]; use]; pre ++ [loopf [SIf [mk; brk] []; wr]; use]; pre ++ [loopf [SIf [mk; brk] [wr]]; use]]
  = repeat (true, true, true) 11.
Proof. vm_compute. reflexivity. Qed.
Example refused : map judged [
  (* the next lap stores into [x] while [r] holds it *)
  pre ++ [loopf [SIf [mk] [wr]; use]]; pre ++ [loopf [wr; mk; use]]; pre ++ [loopf [wr; mk; use; cnt]];
  (* a conditional that does not part the two *)
  pre ++ [mk; SIf [wr] []; use];
  (* behind the label the exit goes on *)
  pre ++ [SLab 1 [SIf [mk; brk] []; SRet []]; wr; use]]
  = repeat (true, false, false) 5.
Proof. vm_compute. reflexivity. Qed.

(** [let v = $mut x; let h = $mut y;] first; [H] is [h = $mut *v;], [K] is [let k = $mut *v; *k = _; *h = _;]: no run comes from [H] to [K] in the
    programmes of [no_way], one may in those of [a_way] *)
Definition two := objs ++ rd ++ [SDecl 3 xN; SRef 3 KX (PObj 9 [])].
Definition hh := SRef 3 KX (PThru 2 []).
Definition kk := [SDecl 4 xN; SRef 4 KX (PThru 2 []); SSetk (PThru 4 [0]); SSetk (PThru 3 [0])].
Definition exA := SExit 5. Definition exB := SExit 6.
Example no_way : map judged [
  (* ['A: { 'B: { if _ { H break 'B; } break 'A; } return; } K] *)
  two ++ [SLab 5 [SLab 6 [SIf [hh; exB] []; exA]; SRet []]] ++ kk;
  (* ['A: { if _ { break 'A; } H return; } K], and with [H] in the other branch *)
  two ++ [SLab 5 [SIf [exA] []; hh; SRet []]] ++ kk;
  two ++ [SLab 5 [SIf [hh] [exA]; SRet []]] ++ kk;
  (* the same with a block between the two labels, and in a loop left at the head of a lap *)
  two ++ [SLab 5 [SBlk [SLab 6 [SIf [hh; exB] []; exA]]; SRet []]] ++ kk;
  two ++ [SLab 5 [SLoop [SIf [exA] []; hh; SRet []]; SRet []]] ++ kk]
  = repeat (true, true, true) 5.
Proof. vm_compute. reflexivity. Qed.
Example a_way : map judged [
  (* the [break 'B] goes on to [K] *)
  two ++ [SLab 5 [SLab 6 [SIf [hh; exB] []; SRet []]; exA]] ++ kk;
  two ++ [SLab 5 [SIf [exA] []; hh; exA]] ++ kk;
  two ++ [SLab 5 [SIf [hh; exA] []; SRet []]] ++ kk;
  (* the next lap leaves *)
  two ++ [SLab 5 [SLoop [SIf [exA] []; hh]; SRet []]] ++ kk;
  (* the next lap leaves by the other branch of a conditional whose first branch is empty, or returns *)
  two ++ [SLab 5 [SLoop [SIf [] [exA]; hh]; SRet []]] ++ kk;
  two ++ [SLab 5 [SLoop [SIf [SRet []] []; SIf [exA] []; hh]; SRet []]] ++ kk]
  = repeat (true, false, false) 6.
Proof. vm_compute. reflexivity. Qed.
