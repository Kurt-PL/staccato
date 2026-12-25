# The specification and the model

This file sets the statements of the Kurt specification 0.1, §8.1.1 to §8.1.4
and annex M.4, against the names of the Rocq development. The match between a
sentence and a definition was made by reading. No theorem states it. [ROWS.txt](ROWS.txt) goes through §8.1.1 to §8.1.4 and M.4.1 to M.4.4 sentence by sentence.

Names are `Module.name`; modules are the files of `theories/` and `examples/`.

## The model in brief

The rule is stated on an intermediate language (`Syntax.stmt`, `Syntax.prog`),
not on Kurt source. `Rule.facts_of` collects from one body a graph of
dependence edges, object lifetimes, accesses, references made and blocks;
`Rule.frame_ok` states the rule on these; `Check.check_module` is an executable
checker equivalent to `Rule.accepted` (`Check.check_module_spec`). It is written
to be read, not to be fast. By reading, not by proof: a checker can ask
`Rule.leads` for all points at once, from one making, in time and space linear in
the body. A loop that does not contain the making is entered from the position before it
alone, so its new laps lead to no point that the first does not; for the loops round the
making the search goes from the innermost outwards, and at each takes in the new
laps of the one before. So the constraints on ways take time at most quadratic in the
body, and space linear in it.

The annex works with sets `H`, `S`, `D` of references for each place and a
relation between places. The model has instead a node for each holder, depth
(0, 1, 2) and tag, where the tag `TV` stands for what `H` is about, `TI` for
`S` and `TD` for `D`, and `Rule.depends`, the least reflexive and transitive
relation that contains the edges.

## §8.1.1 Dependence, M.4.1

| Statement | Rocq |
|---|---|
| Reference expressions (decays included) make references | `Rule.s_leaf` (`SRef`, the decay in `SLoad`), `Rule.s1_decay` |
| Holds, behind, further behind; array elements one; immortal objects of reference-bearing type one (M.4.1.1) | `Rule.hid`, `Rule.node`, `Rule.nodes`, `Rule.view`, `Rule.pstep`, `Rule.STAT`, `Rule.plain_op` |
| The sets `H`, `S`, `D` (M.4.1.2) | `Rule.tag`, `Rule.depends` |
| Takes (M.4.1.3) | `Rule.copy1`, `Rule.s3_copy` |
| The place of an operand (M.4.1.4) | `Rule.s4_resolve` |
| What a reference expression makes depend (M.4.1.5, first sentence); at `(Z, 0)` the reference takes it too | `Rule.s_leaf` (`SRef`), `Rule.s3_through`, `Rule.at_static`; `AnnexExamples.further_only_refused`, `behind_accepted` |
| Put (M.4.1.6) | `Rule.put_edges`, `Rule.s3_store`, `Rule.of_value`, `Rule.carries` |
| `S` and `D` along `u ≺ v` (M.4.1.7) | `Rule.ins_edges`, `Rule.down_edges` |
| The sets of the immortal object are equal (M.4.1.8) | `Rule.nearer`, and the edges among `Rule.STAT` in `Rule.s10_routes` |
| Least solution, all statements together (M.4.1.9) | `Rule.depends`, `Rule.facts_of` |
| "as are the distinct objects that one binding identifier names, or one expression produces, in different iterations" | one holder for each declaration of the text, whatever the lap (`Rule.hid`); an expression's object is a declared one of the lowering |
| An object and its constituent objects hold the same references | one holder for each object, whatever the path (`Rule.s4_resolve`); `StaticExamples.same_refused`, `apart_accepted` |
| An operand reached directly through an unmanaged reference holds no reference and receives none | `Rule.s_leaf` (`SMng`, `SRPut`: no edge); `StaticExamples.pct_holds_none`, `mng_holds`, `pct_receives_none`, `mng_receives` |
| Nothing from `%` | `Rule.s_leaf` (`SMng`, `SRTake`, `SRaw`) |
| The operand of a cast is neither copied nor transferred (§8.7) | `Rule.s_leaf` (`SUnm`, a read), `Rule.moves_ty`, `Rule.decays_ty` |

## §8.1.2 Protection, M.4.2

| Statement | Rocq |
|---|---|
| Locus, overlap (M.4.2.1, M.4.2.2) | `Rule.base`, `Rule.s4_overlap` |
| The way to an operand (M.4.2.3) | `Rule.s4_resolve`; the copy of a copyable reference is written by the lowering (`Wf.x_cells`) |
| A reference made, and from which locus | `Rule.hold` |
| Still used: "On each trace (§2.4) from its making, a reference is **still used** until no holder holds, or has behind it, a reference depending on it, whether or not anything mentions a holder again." The body speaks of each trace; M.4.2.4 and the model state the points that are reached: some holder is there at the point, "and some trace leads there from the making of *r* along which *o* does not cease to be a holder and the destruction of the object at which the locus of *r* starts is not completed". A making that is never reached begins no trace and asks nothing: `Prep.prep` drops such a statement, which the walk by itself would judge | `Rule.still_used`. On one pass: `Rule.s5_live`, a holder being there at the point (`Rule.holds_at`, `Rule.dep_cover`), and `Rule.leads`, a trace that leads there. On a further lap of a loop: `Rule.s6_carried`. The destruction of the object at which the locus starts: `Rule.born_within` |
| When a binding ceases to be a holder: "A binding’s object, a parameter’s too, ceases to be one sooner, after the last block item (§7.1) of its scope that mentions the binding, where every trace through that item leaves it uninitialized." | `Rule.cover`, `Rule.s5_early`, `Rule.ends_here`; on the prepared programme, `Prep.prep`. Of an object with a place: `SKill`, which the lowering writes behind that item (see "An object emptied whole"), `Rule.end_obj`, `Rule.Ends`; in the run `EndedUse.no_read`. `CeaseExamples` |
| The traces (§2.4): from the position of a making, control goes to the next position, past the first branch of a conditional or past a loop, from the end of the first branch behind the second, from an exit or a `return` to where it is caught, from the end of a lap into a new one | `Rule.goes`, over what the walk notes (`Rule.way`): `g_next`, `g_also`, `g_goto`, `g_leave`, `g_lap`; `Rule.left`, a position where control leaves or stops. `Rule.leads`, "some trace leads there", is the steps of `Rule.goes` repeated. A new lap of a loop that contains the point is `Rule.s6_carried`'s and no step of `Rule.goes`. In the run: of two accesses, where no trace leads from the first to the second, a new lap of a loop round both lies between them (`LoopLemma.h_lap`). `CutExamples.no_way`, `a_way` |
| Nothing disturbs a reference still used (M.4.2.5) | `Rule.disturbs`, `Rule.clash`, `Rule.one_exclusive`; the exclusive kinds are `Syntax.kx` (`KX`, a `$mut`; `KN`, a `$`) |
| Tethered references and destroyed objects (M.4.2.6): "No holder shall hold, or have behind it, by §8.1.1 or by a route of an invocation in the body (§8.1.3), a reference tethered to another object when that object is destroyed." | `Rule.dangles` |
| An object whose scope is never left is never destroyed, so nothing is asked at its end: what follows its declaration in the scope can neither finish nor leave by an exit or a `return` | `Rule.outs`, `Rule.gets_out`, noted by `Rule.stay_mark`; an invocation of a subroutine that returns `!` is followed by `SExit never_lab` (see "Subroutines that return `!`"), and any other is taken to return, whatever its subroutine does. In the run: control never passes an `SExit never_lab` (`Sem.exec_s`), and a statement that is finished was left in one of its ways (`WayRun.outs_run`). `StayExamples.stays`, `leaves`, `endless_safe`, `halts`, `may_halt` |
| No shared reference on the way to a `$` operand | `Wf.excl_path` (a condition of well-formedness) |
| Stores, and references that permit them, only where the operand is storable (§8.7) | `Wf.storable` (a condition of well-formedness); on the trace, `Trace.storing_way` |
| A `$` operand reached through no reference is not immortal | `Rule.s_leaf` (`SRef`), `Rule.with_bad` |
| The constraints together | `Rule.s7_s8_ok` |

## §8.1.3 Invocations, M.4.3

| Statement | Rocq |
|---|---|
| A destructor is judged as any `$mut` expression | written by the lowering as a call; `CallContract.no_dtor` |
| Arguments, result, their holders (M.4.3.1) | `Rule.call_s`, `Rule.facts_of` |
| Names of a route (M.4.3.2) | `Syntax.slot` (`SlP`, `SlRet`, `SlStatic`); `...` is written out |
| What a route makes; no other dependence (M.4.3.3) | `Rule.route_edges`, `Rule.s10_routes` |
| The body makes no dependence beyond its routes (M.4.3.4) | `Rule.s11_routes_ok`, `Rule.seen_of`; on the unfolding, `Statements.call_contract` |

## §8.1.4 Signatures, M.4.4

| Statement | Rocq |
|---|---|
| The route of a signature without a `routes` clause (M.4.4.1) | `Rule.s12_routes`, from every parameter; `StaticExamples.fld_default_route` |
| Two signatures have the same routes (M.4.4.2) | `Monotonicity.same_routes` (the same set of source and target pairs) |
| Translation-time expressions | a subroutine with the route `static -> return`, see "Translation-time expressions" |

## M.4.5 Properties (informative)

| Statement | Rocq |
|---|---|
| Goes by (M.4.5.1) | `TraceSem.origin`: the object of a name (`ON`) or the unchecked reference (`OW`) that a locus starts from; `TraceSem.path_orig` |
| A load by the origin that stored gives the stored reference, any other a new one, which an exclusive cell keeps (M.4.5.2) | `TraceSem.marks`, `TraceSem.tload`; at the second pass of one way over one cell see below. A copy or a transfer keeps the token (`ECopy`, `EMove`) |
| Unchecked references (M.4.5.3) | `Trace.wild`: made by `SMng` or `SRTake`, or new at a load, and made from no other; reinterpretations, see below |
| Made from | `Trace.made`, `Trace.anc` |
| Use, wanted (M.4.5.4) | `Trace.live`, `TraceSem.vuses` |
| Vouched for (M.4.5.5): an object of its type, its storage not released while wanted | `Sem.vouches` at the making (where it fails the run stops): an object that the type of the storage places, an integer over a part without references, or what a view shows (a step that only `%` yields) where its type has no managed reference; `Trace.Hlive` |
| An exclusive one is overlapped only by accesses through references | `Trace.Hname`, of accesses alone: a reference to a name may be made meanwhile (`NameAccess.made_by_name`), a store by the name may not (`NameAccess.stored_by_name`) |
| One exclusive and the other permitting stores, neither made from the other, do not overlap | `Trace.Hroot`, `Trace.xm`. It is asked of references that are made from no other; what is made from one lies within it |
| At any place, a field, an element or a run of cells included; two overlap where they span a common cell | `Sem.any_place` (`SUnm`): the run takes any place of any object. A run of cells is a view, one more step under the object that holds it; `Trace.overlap`: one path a prefix of the other, or a common cell by the layout (`Trace.Layout`, a field of `Syntax.Table`; `Trace.no_layout`, `RangeExamples.tree`). The theorems hold of every layout in which a part lies within its whole and two fields share no cell |
| Stores through an unmanaged reference | `SRSet`, `SRPut` of `Sem`: where one does not meet the condition the run stops |
| A managed reference is written where an object of its type or none lies | `Sem.typed_cell`; the type of new storage is any type of the table (`Sem.raw_new`), the one that it is first written with. Storage for several objects has the type of a struct that lays them out |
| Safety (M.4.5.7) | `Prefix.prefix_soundness`: every initial part of a run that is honest taken alone is safe taken alone; for the whole run, `Statements.soundness`; for programmes without `SMng`, `SRSet`, `SRPut`, `SRTake`, `NoPercent.no_percent_soundness` |
| Safety of a programme with exits, pointers, protocol references and generic subroutines, of every initial part | `Whole.whole_safe`. Each subroutine that is reached is accepted as it stands, or is written from an accepted generic one, or is a dispatcher, or is one of these with calls written before its loads (`Fill`, below). With pointers, each body judged on its own text: `Whole.indirect_prefix_soundness` |
| Safety through the prepared programme. `Prep.prep` drops what cannot be reached, lets go by an `SKill` a variable that is left uninitialized after its last mention in its list (`Kill.dout`, a forward analysis with exits; a variable that is declared and not stored into is uninitialized), and ends each list that falls through with an empty block. The programme and the prepared one have the same traces, so a well-formed programme whose prepared form is well formed and sound is safe, though the walk refuses the programme itself | `Prep.tr_of_prep`, `Prep.prep_safe`, `Prep.prep_calls`; `Kill.sound`, `Kill.dead_after`, `Kill.dead_state`, `Kill.dead_decl`; `TraceSem.atom_kill_live` (an `SKill` writes where the variable holds a value, and does nothing where it holds none). Examples: `PrepExamples` |
| Invocations (M.4.5.8) | `Statements.module_below_inline`, `Statements.call_contract` |

## What the theorems assume and do not cover

M.4.5.6 lists the conditions of the properties. In the development:

| M.4.5.6 | In the model |
|---|---|
| an execution is what one execution context performs; lifetimes end where they end in the whole | one run: one stack of invocations. The part of M.4.5.7, in which each load of a managed reference reads what the last write in the part placed, is read as an initial part of such a run; an object of another context, as one whose lifetime can have ended |
| `express`, `break`, `continue` need no condition | they are statements: `SExit l` leaves for the end of the nearest labelled block `SLab l` round it (`Syntax.stmt`, `Sem.exec_s`), destroying what the scopes left hold. The walk makes no edge, access or reference of an exit (`Rule.s_leaf`), and every theorem is of programmes with exits. Examples: `ExitExamples`, `ExitIndirectExamples` |
| `trap` needs no condition | an invocation of the handler, followed by `SExit never_lab`. Without that exit too the part up to the end of the handler is an initial part of a run (`Exclusions.t_part_safe`) |
| field mutability needs no condition on the programme | a reference whose referent type holds a field with field mutability is written with the tribe that carries `mut`; so M.4.5.5 has to count it as permitting stores (`Exclusions.hole_not_safe`) |
| a permanent object may hold a managed reference before the execution | the evaluation root stores it first (`Exclusions.s_read`) |
| no condition on parts of arrays or other views of storage | a run of cells has a place (`RangeExamples.Header`, `Halves`, `Pun`, `Split`, `Ends`). Left over: one view lies within one object; what a view shows has no managed reference |

M.4.5.7 takes the longest initial part of an execution in which nothing but the rules has acted. What the
model states of this:

- the theorem holds of every initial part of a run (`Prefix.prefix_soundness`, for every `n`);
- a run followed further begins with the same events (`RunExtends.run_extends`, `RunExtends.run_prefix`), so
  what is said of an initial part does not depend on how far the run is followed.

That the initial part of an execution is an initial part of a run is not a theorem. The model has no
executions in which another context, a signal or a fault acts, so there is nothing of which it could be
stated; it needs a semantics of several contexts and a relation from that to `Sem.run`. It is read so:

| M.4.5.7 | In the model |
|---|---|
| the context performs what the programme determines and what §2.5 adds | a run does nothing else; what external code does is written as a body that acts through `%` |
| a pointer reaches a subroutine of its type | `Dispatcher.types_ok` |
| no capacity limit is exceeded | storage has no limit, and distinct objects do not overlap |
| a reference or discriminant is read as it was last written | a run stops at an emptied or unset binding; cells change by the statements of the programme alone; for a cell filled with bytes or a `%T`, see "Loads from cells filled with bytes" |

The theorems also need the following, which the annex does not state.

- **The lowering.** A programme is an IR programme that satisfies `Wf.wf`
  (types; explicit declarations; a name declared before it is mentioned; the
  evaluation root has no parameters and nothing invokes it; a `return` lists one
  variable for each reference constituent of the result; the receivers of one
  invocation are pairwise different; no `&` or `&mut` of a type that holds a
  `$`; no place names a view). That Kurt source is read into such a programme faithfully is assumed. A field number
  from 100 on that is even is a view's: a matter of representation, which no programme of Kurt can name.
  For a view the lowering declares such a field, of a type without managed references, in the struct of the object,
  and the layout of the table says which cells it has; a `%` field in it is read and written as data.
- **Not stated by the model.** The constraint on concealed type parameters where a value crosses (§8.1.4, with the
  definition of concealing), and crossing itself (§6.11.5); the inference of types, and of the routes written in them
  (§5.12), which the model is given; initialization rules; a second context, a signal, or a fault.
- **The default route and depth.** Depth is counted untyped, at most two behind (M.4.1.1); what the default route then
  refuses, and what accepts it, is in `DefaultRouteExamples`; an object that holds a reference to itself, in
  `SelfTetherExamples`.
- **The type table** (`Syntax.Table`) is a parameter. Struct 0, the referent of
  literals and of one static object, has no `$` constituent; code 4, the
  integer, has no field.
- **The run** is `Sem.run`. A run stops where an emptied or unset binding is
  read, and at an unvouched type; nothing is said after that point.
  Initialization rules are not modelled.
- **Honesty** (`Honest.honest`) is a condition on a run, not on a programme.
- **Exits.** An exit is a statement (`SExit`), and `SLab` is the block that it leaves. `break` is the exit of a label round
  the loop, `continue` of a label round its body, `express` of the label of its block, behind the store of the value into a
  binding declared outside it. `SLoop` may be left at the head of each lap; so a `loop`, which only its exits leave, is an
  `SLab` round an `SLoop`, followed by `SExit never_lab` (`ExitExamples.loop_`), which says that control never comes there: no trace passes it,
  and a run of the model that comes to it, its laps being used up, stops there and destroys nothing. An exit empties nothing; bindings that it is to empty are emptied
  by `SKill` before it. Of §8.1.2, "after the last block item (§7.1) of its scope that mentions the binding, where every trace through that item leaves it uninitialized": `Rule.ends_here`, over the ways in which a trace
  leaves a statement (`Rule.leaves_by`), at its end or by an exit of a label; a `return` leaves every scope and is no such way.
  `Prep.prep` takes the same over every path through the statements of the item (`Kill.dout`).
- **Scopes with destructors.** A scope that has objects with a destructor, `g1` to `gk` in the order of their declarations, is read as `k + 1` lists. The first
  has the declarations up to `g1` with it, the next those behind `g1` up to `g2`, and so on; each list but the first is a block in a label of its own
  (`SLab`), at the end of the list before it, and behind the label stands the invocation of the destructor of the object that this list declares last.
  All items of the scope stand in the last list. A variable, or an object without a destructor, that ceases to be a holder after an item of the scope (§8.1.2) is declared there too,
  wherever the text declares it. An exit or a `return` that leaves the scope while `g1` to `gi` have been initialized is an exit of the label behind `gi`,
  where the invocation of the destructor is written once more for this way out; then it goes on by its next exit, to the label before that and to the
  scopes outward, and at last by the exit or the `SRet` that was written. The value of a `return` is stored first into a variable declared outside
  all these labels, which the `SRet` returns. So what the rest declares has ended when the destructor runs. Examples: `ExitExamples.region`,
  `left_by_return`, `two_scopes`, `dropped`. An invocation copied flat before each exit is not this reading: the rule refuses it where the text accepts
  the scope (`ExitExamples.left_flat`). Where a way out leaves before the item after which a variable ceases to be a holder, the text has the variable
  a holder still at the destructor and may refuse the programme, and the model, in which the variable has ended, accepts it
  (`ExitExamples.dropped_late`); the theorems hold of it.
- **An object with a destructor that is transferred whole**, by `drop(g);`, into another binding, as an argument or as a result. The value has gone to
  the receiver, whose end runs the destructor from there on (`drop` is a subroutine with an object of its own); `g` is uninitialized, and its end
  destroys nothing. So, for each end of `g` (the end of the scope, a way out, a store into `g`), over the traces that come to it:
  - `g` holds a value on all of them: the invocation of the destructor;
  - on none: nothing;
  - on some: `SIf [invocation] []`.

  Where `g` ceases to be a holder after an item of the scope (§8.1.2), it is declared with the items, `SKill g` stands behind that item, and it is none
  of `g1` to `gk` above. Where some statement leaves such a scope, the scope is written once for each statement that leaves it, from its head up to
  and with the item that has this statement, and once for its end, whole; the copies are the branches of `SIf`s, and in each the other statements that leave the scope,
  and the end of a copy that is for a way out, are `SExit never_lab`. In the copy for a way out, a `g` that ceases after that item or a later one is one of `g1` to `gk`. Each run of the
  programme is a run of the copy for the way by which it leaves. The choice adds a way on which the destructor is invoked on an emptied object, so
  there the reading can only be stricter than the text; no programme was found that the text accepts and the reading refuses. The copies have
  holders of their own, so the model can accept a programme that the text refuses, and the theorems hold of it. `ExitExamples.guards_accepted`,
  `guards_refused`, `guards_run`, `guard_returns_safe`.
- **Subroutines that return `!`.** §2.4: "Where the subroutine that invocation invokes returns `!`, it instead occupies no further programme point."
  So an `SCall` of such a subroutine, `trap()` included, is followed by `SExit never_lab`, as a `loop` is (`StayExamples.halts`, `may_halt`). A destructor
  invocation written behind it at the end of the scope is dropped by `Prep.prep` (`StayExamples.halts_dtor`). Where the body of the callee, judged
  alone, comes to its end in the model, control comes back, and the run stops at that exit and destroys nothing of the invoker; the theorems of
  safety hold of such runs as of all others (`StayExamples.halted_safe`).
- **Objects of `let`.** The object of each `let` is there from the entry to its scope: the lowering declares it (`SObj`,
  `SDecl`) at the head of the scope, and the store stands where the `let` stands. Until then the binding is uninitialized.
- **Parameters.** All parameters are copied or transferred into locals of the body, in order of position, at its head; the
  body works on the locals.
- **What is prepared.** The theorems of `Prep` are of the programme as it is read: what cannot be reached is dropped, so a making there asks nothing, as in the text (§8.1.2, M.4.2.4), and a
  variable that is left uninitialized ends after its last mention.
- **Block items.** A block item is one statement of the list, a block (`SBlk`) where it takes several operations; a
  `let` declares its bindings outside that block. So "after the last block item (§7.1) of its scope that mentions the binding" (§8.1.2)
  is "after the last statement of the list that mentions it" (`Rule.ends_here`; `CeaseExamples.one_item`, `two_items`). `d = f(v);` is the invocation, received
  into a temporary, and the store. The end of a scope is an empty block (`SBlk []`), the last statement of the list: what the
  last item of the scope empties ceases to be a holder before the objects of the scope are destroyed (`CeaseExamples.ends_scope`). `SCall` with a receiver that is defined already does both in one statement and is
  no item of a text: `Rule` accepts it where the text refuses the item (`CeaseExamples.joined`), and the theorems hold of it.
- **A variant's payload** is part of one object. No expression makes a reference
  into a payload (§4.11: a binding holds a copy or a transferred value), so only
  an unmanaged reference reaches it, which M.4.5.5 covers.
- **Reinterpretation (`as!`) of a managed reference** is written `SUnm` and `SMng`: the reference as a `%`,
  and a managed reference made from that (`VouchedPlaces.reint`). So its result is unchecked, goes by itself and
  is made from no other, as M.4.5.3 has it. Where it reaches further than its operand and the older exclusive
  reference is still used, the execution is not vouched for (`VouchedPlaces.wider_not_vouched`), and the
  conclusion of M.4.5.7 fails there (`VouchedPlaces.wider_not_safe`). A value that holds references gives one
  such pair for each.
  §8.1.1 has a reinterpretation yield a reference that depends on nothing, and no reference expression makes it; so the model.
- **A way that comes back to a cell.** Where the way of one operand passes a cell
  a second time, by another origin, and the cell holds a `$` (a ring of `$` through a reference made from
  `%`), the second load places a new reference in the cell. The way goes on from an object of its own, which
  holds a second token for that reference, at the same referent (`TraceSem.cut_evs`, `TraceSem.own_p`). What the
  statement makes is made from the references read before that point as well (`Trace.before`,
  `VouchedPlaces.ring_ref_made`).
- **§8.1.2, "shall stay where it is".** The IR finds the place at the store. In a
  conforming programme no exclusive reference on the way has moved, so the place
  is the one found at the leading operand; a programme that breaks the constraint
  is not refused (`RuleExamples.exStay`, `exStay2`). So more programmes are
  accepted here than by the text, and the theorems hold of them too. Safety is not lost by it: the theorems speak of every programme that the rule accepts, with its run as the model performs it.
- **An object emptied whole.** Behind the item after which, by §8.1.2, the object of a binding ceases to be a holder, `SKill o` stands as an item of
  the same scope, for the object `o` of the binding (`SObj`); where §8.1.2 has no such item, none is written. The walk ends there what the object
  holds and notes the place (`Rule.end_obj`, `Rule.Ends`), and has an access to all of the object as by a transfer, which disturbs a reference into it
  that is still used. It refuses an `SKill o` that is no item of the scope in which `o` is declared, and one behind which an item of that scope mentions
  `o`. In the run and in its trace `SKill` of an object is no event: nothing is emptied, and nothing is asked of an honest run for it. That the
  object is read no more, by its name or through a reference made by its name, is proved (`EndedNames.sokn`, `EndedUse.no_read`). So
  `let s = S{ .0 = $mut x }; drop(s); x = 0;` is accepted here as by the text (`CeaseExamples.object_ceases`, `object_kept`, `object_laps`).
- **The `$` half of safety** is stated on the trace recorded beside the run
  (`Trace.S2`). On the run's own records it is false: `Sem.viol` takes a stored reference for the same one
  whatever loads it, where M.4.5.2 has a load by another origin yield a new one (`RunRecords.stored_viol`, a
  run that is accepted, vouched for and safe). `Sem.ViolX` is therefore no statement of the annex.
- **Immortal references.** A literal, constant or crossing that yields a
  reference to an immortal object of reference-bearing referent type is written
  as a reference made from a static object, at each place that names it
  (M.4.1.5, second sentence: the reference takes what `Z` holds at its own depth
  and behind it; `AnnexExamples.literal_both_depths`). Where the referent type is not reference-bearing,
  the object is a static object of its own type that no statement stores to, and
  the reference is made from that (see "Static objects that hold no reference").
  `SLit` writes only a `&` to struct 0, and is for that where struct 0 holds no
  reference; it is a reference to no static object (`StaticExamples.lit_not_int`,
  `lit_elsewhere`).
- **M.4.1.8** is added by the model only at invocations judged by signature.
  The lowering writes a call without arguments, result and routes at the head of
  a body; that call adds the dependences of M.4.1.8 to the whole body.
- **Temporaries** are named objects in a block of their own, which ends after the
  last operation that uses the value, a value loaded from it, or a reference into
  it, where §8.1.2 lets the temporary cease to be a holder there; otherwise it
  ends with the full expression. §8.1.2 does not name a reference into it: the
  holder of such a reference has behind it all that the temporary holds
  (M.4.1.5), so the same references are still used either way. Intermediate variables that the lowering makes
  are emptied by `SKill` after their use.
- **Partial transfers.** A transfer from a part of an object is written with an
  access to the whole object (`SAcc`), as §8.1.2 has a transfer disturb every
  reference made from that object. The object stays initialized, and a holder.

## How constructs are written in the intermediate language

This translation is part of the model and is not proved.

| Construct | In the model |
|---|---|
| declarations, scopes, shadowing | `SObj`, `SDecl`, `SBlk` |
| reference expressions, decay | `SRef`, `SCopy`, `SLoad` into a weaker kind |
| `as!` on a managed reference | `SUnm` and `SMng` |
| copy, transfer, load, store | `SCopy`, `SLoad`, `SStore`, `SKill` |
| reads and writes of values without references | `SRead`, `SSetk` |
| `express`, `break`, `continue` | `SExit`, and `SLab` round what they leave |
| `if`, `match`, loops | `SIf`; `SLoop` without a condition (every choice, every count); a `loop` is `SLab`, `SLoop` and an `SExit never_lab` |
| `return`, calls, recursion, routes | `SRet`, `SCall`; behind a call of a subroutine that returns `!`, `trap()` included, an `SExit never_lab` |
| struct and variant values | one object; a load or store for each reference constituent, and `SAcc` for the whole place |
| a value of a tracked type that has no managed reference constituent | one more constituent, see "Tracked types" |
| arrays, slices | all elements are one |
| parameters and results with several reference constituents | one for each |
| destructors | calls written at the end of the scope and behind the label that a way out leaves (see "Scopes with destructors"), at each replacement and at the destruction of a composite; destroying a value of a variant type, a call for each of its variants (§8.1.3) |
| static objects | objects of the table's types; nothing is transferred out of them; for one of a type that holds no reference, see below |
| a load from a cell that was last filled with bytes or with a `%T` | a call before the load, see below |
| `%`: casts, making a managed reference, loads and stores | `SUnm`, `SRaw`, `SMng`, `SRSet`, `SRPut`, `SRTake` |
| immortal storage, literals, constants | `SGld`, `SGst`; a static object (`SLit` for struct 0), see below |
| atomics in one context | loads and stores |
| type parameters | a value of an uncopyable parameter is one `$mut`, of a copyable one one `&`, to a referent type of its own; instances below |
| a value without references that a signature, a field or a type argument has | one `%` constituent, which stands for the datum and on which nothing depends (`KurtTypes.lty`) |
| a call through a pointer or protocol descriptor | a call of a dispatcher with the pointer type's signature (`Indirect.lower`) |

### Loads from cells filled with bytes

By M.4.5.2 and M.4.5.3 such a load yields an unchecked reference, made at the load. In `Sem` the cell holds no reference then, and the run
stops there. So before a load the lowering writes a call, `SCall [] f []`, to a subroutine that does one of two things, by a choice: nothing,
or it makes from `%` a managed reference to any object of the referent type that lives, and puts it through `%` into any cell of that type.
What is loaded next is a reference of its own, made at the load, which M.4.5.5 vouches for under the same condition. A cell read on the way
to a place, a transfer of a `$` out of a cell, and several cells (several calls) are written so.

The put needs a cell of the reference's type. A buffer of bytes and a cell that a view shows are none (`Sem.typed_cell`, `Trace.viewfree`), so the
call cannot fill them. A load of a reference from there goes through an unmanaged reference, and is lowered as the making of a reference from `%`
(`SUnm`, `SMng`).

| Statement | Rocq |
|---|---|
| A body stays accepted with such calls before any of its statements that is no declaration, no `if`, no loop and no block | `Fill.fill_ok` |
| A programme stays accepted | `Fill.filled_accepted`; with all else, `Whole.with_calls` in `Whole.whole_safe` |
| A list made by hand, a table of registers, a `$mut` made of bytes, a cell read on the way: the runs go to their ends and are vouched for | `FillExamples.goes_on`, `table_runs`, `excl_runs`, `on_the_way` |
| A reference used after its object has ended is not vouched for | `FillExamples.ended` |

Asked: the body begins with the call of M.4.1.8; its names are its own; its calls have their subroutines; the subroutines that are called so
have no parameters and no routes. Each is decided by computation.

### Static objects that hold no reference

§8.1.1 deems one object only the immortal objects of reference-bearing type; `static COUNT: si4` is not one, and holds nothing. Such an object, and a
part of it, is **at no place** (`Rule.plain_op`): a reference expression whose operand names it takes nothing from behind it (`Rule.behind`). The
reference depends on nothing that the operand holds, and nothing that is put behind the reference reaches the object. For protection nothing differs:
its locus is that of any static object, so conflicts, the refusal of `$`, and stores are as for the others. A static object of a reference-bearing
type, one with a `%` field included, is as before.

§2.2.6: "A type is **reference-bearing** where it is a reference type or a protocol type, where it has a reference-bearing type as a constituent (§8.7)
or, being a composite type, as a type argument, or where it is a type parameter (§4.10), whatever type argument the parameter denotes." The model calls a type reference-bearing (`Syntax.is_ref`) where
it has a constituent of a reference type, `%` included; no theorem asks which types those are, beyond that. So the reading gives a composite type
that is reference-bearing by a type argument alone **one more field**, the last one: the `&` of "Tracked types" where it is tracked
(`slot[&si4]`), and a `%` otherwise (`slot[%ui1]`). Without the field a static object of such a type would receive none, and what a route puts into
it would be lost (`TrackedExamples.slot_was_accepted`).

In the proof the ghost gives such an object a slot that no fact mentions (`OriginGhost.nowhere`); what `OriginInv.good` asks of the holder of a
reference (J2) is not asked for a reference whose origin is such an object. No managed reference is ever stored in one: by the types of a run
(`RunKinds.TyH`, `OriginInv.plain_cell`), which `wf` gives. No premise is added.

| Case | Rocq |
|---|---|
| `static S: slot[&si4]`, `slot[%ui1]`: a route puts into it, and it is read after the element has ended: refused | `TrackedExamples.slot_refused`, `slot_percent_refused` |
| `static COUNT: si4`, `static A: [si4; 4]` are at no place; a struct with a `%` field is not | `TrackedExamples.at_no_place`, `AnnexExamples.int_array_bears_none` |
| `static mut A: &si4; static mut B: &si4; A = B;` needs no route (M.4.1.8) | `TrackedExamples.static_to_static` |
| `fn get() -> &si4 { return &COUNT; }` needs no route, and a programme without `%` that calls it is safe on every run | `StaticExamples.get_accepted`, `get_safe` |
| no route puts anything into it: a recursive call with `routes(y -> *m)` at `m = &mut COUNT`, accepted by subroutine and unfolded | `StaticExamples.route_accepted` |
| `&mut COUNT`, stores through it and by the name, a load after a store by another subroutine | `StaticExamples.mut_accepted`, `mut_touched` |
| one static object in two subroutines | `StaticExamples.two_accepted`, `two_touched` |
| `$COUNT`, `$mut COUNT`, `$*(&mut COUNT)` | `StaticExamples.dollar_refused`, `dollar_mut_refused`, `dollar_through_ill` |
| a struct without references, and a field of it | `StaticExamples.struct_accepted`, `struct_touched` |

### Tracked types

§8.1.1: "A managed reference type is **tracked**, and so is each type from which one is reached through constituents (§8.7), the type arguments of
composite types, and, from a composite type on, the referent types of unmanaged references." M.4.1.6 makes a load, a copy, a
transfer and a store of a value of a tracked type a put, and §8.1.4 and M.4.4.1 give a signature without `routes` its route where the result type is
tracked. For the chain rules a type parameter stands for a type with a managed reference constituent (§8.1.1), so it is tracked.

A type with a managed reference constituent needs nothing: the model has it. A composite type that is tracked and has none is read with **one more
field**, a `&` to struct 0, the last one: `struct vec[T] { data: %mut T, len: uaddr }` at `T = &si4`, or `struct vec[T] { data: %mut ui1 }` at the
same, which is tracked by its type argument alone. No name of a programme reaches the field and nothing depends on what is first written there
(`SLit`). The rule, the semantics and the theorems are unchanged; this is part of the reading, which is assumed, and no Rocq function computes it.
A `%T` is not tracked, whatever `T`.

| Where | The added field |
|---|---|
| the table | the struct of the type has it; a struct that contains such a type has it as that type's field, so it is a constituent of the outer one; all elements of an array share one |
| which types | go from the type through constituents and the type arguments of composite types, and, once a composite type has been passed, through the referent types of unmanaged references too, however nested (a type that was passed is not passed again), until a managed reference type or a type parameter is found. So `struct { rows: %mut %mut &si4 }` and `struct { p: %mut [%mut &si4; 4] }` are tracked; a field that is a function pointer or `%dyn p` reaches nothing; a bare `%&si4` and `[%&si4; 4]` are not tracked |
| construction, by a literal, a constructor or writes through `%` | a literal is written into it (`SLit`, then the store; `SRPut` where the value is built through `%`) |
| a static object | the evaluation root writes it first, as for any reference that a permanent object holds before the execution |
| copy, transfer, replacement, matching | loaded and stored as every reference constituent is |
| parameters, results, arguments | one more parameter, one more result variable and receiver |
| a container of containers | the storage behind the `%` has the fields of the element, its added field included; a body that puts an element there puts both |
| a decay to `%` | no put: a `%T` is not tracked |
| a generic declaration | a type parameter is tracked, so `vec[T]` is, and its body and signature have the field |
| a type that is not tracked, at a generic declaration where it is (`vec[si4]` where `vec[T]` is used) | the code of the declaration's struct is used; where the field would be read from a value, a literal is written instead; a field received from a call is received into a variable of a block of its own and not stored (`TrackedExamples.plain_accepted`, `kept_refused`) |

A value built through `%` without its added field, and then loaded through a managed reference, stops the run of the model as any unwritten cell
does; see "Loads from cells filled with bytes".

| Case | Rocq |
|---|---|
| a vector whose storage is bytes, tracked by its type argument | `TrackedExamples.bytes_refused`, `bytes_was_accepted` |
| a vector whose storage is a `%` to `%`s, `struct { rows: %mut %mut &si4 }` | `TrackedExamples.rows_refused`, `rows_was_accepted` |
| a moved vector, a vector made from an element, two exclusive references out of a moved vector, a cursor over a vector | `TrackedExamples.move_refused`, `make_refused`, `excl_refused`, `iter_refused`; without the field all four are accepted (`*_was_accepted`) |
| a subroutine that returns a vector with an element that it was given: `routes(x -> return, *x -> *...x)` is written | `wrap_spelled_ok`, `wrap_spelled_bad`, `wrap_default_refused` |
| a vector used, moved, passed on and returned; the run is honest, and every honest run is safe | `safe_accepted`, `safe_vec_safe` |
| plain `%` data is read as before and needs no route | `firmware_unchanged` |
| vectors stored by value in a vector | `vv_accepted`, `vv_refused` |

### Translation-time expressions

§8.1.4: "A translation-time expression is judged as a body with no parameters and the one route `static -> return`. What it yields is judged as
crossed (§6.11.5), so it may refer to each object of that expression that is not destroyed before the evaluation of the expression determines
what it yields." It is read as a subroutine without parameters, with `Some [(SlStatic, SlRet 0)]`,
which the evaluation root invokes. The body reads what it yields, and returns in its place a reference to the immortal copy, a static object; what a
copy holds the root stores before the execution. So the body is judged as any other, the theorems hold of the evaluation and of what execution does
with the copies, and nothing new is proved. By hand, and not checked by any Rocq function: that the copies have the shape of what was yielded, one
static object for each object that crosses, holding the counterparts of its references; and that the copying reads only what the yield reaches.

| Case | Rocq |
|---|---|
| the yield refers to an object of the expression; every run is safe | `AnnexExamples.crossed_accepted`, `crossed_safe` |
| the same with the yield returned as it is | `AnnexExamples.uncrossed_refused` |
| the body is judged; a yield that is a static object | `AnnexExamples.body_judged`, `static_yield` |

## Beyond the annex

| Statement | Rocq |
|---|---|
| A dispatcher is accepted whatever its targets, if each has the parameter and result types of the pointer type and no route that the type lacks (`Dispatcher.target`, which also asks that the two agree on routes to what is further behind the result) | `Dispatcher.dispatcher_ok` |
| Safety with calls through pointers, from acceptance of the programme's own bodies | `Dispatcher.indirect_soundness_own` |
| A body accepted against a pointer type's routes is accepted against a target with the same routes | `Monotonicity.pointer_mono_same` |
| A generic subroutine with its type arguments written in, as a function | `InstanceWritten.write`, on `InstanceWrite.ins` |
| It is accepted where the generic body is | `InstanceWritten.write_ok` |
| A programme whose subroutines are accepted as they stand or written so is accepted, and every initial part of a run of it is safe | `InstanceWritten.written_accepted`, `written_safe` |
| A variable that stands for data in the instance is behind no reference, so its lifetime asks nothing of the generic body | `DataVars.data_behind` |
| The relation of the two bodies in general | `InstanceAccept.instance_rel_ok`; the same with sound tests by computation, `InstanceAccept.instance_frame_ok`, `InstanceAnyKind.instance_any_ok`, `InstanceData.instance_data_ok`, `InstanceDecide.instance_of_b_sound`, `WeakenDecide.weakening_b_sound`, `InstancePrograms.instances_sound` |

### Generic subroutines

`write_ok` asks nothing of the instance. It asks:

- of the generic body, `gen_ok`, a boolean: each declaration has a name of its own and stands before what defines the variable; every
  variable is of a reference type; a value of a type parameter is moved whole, between places, variables, parameters and results of its own
  type; a transfer is followed in its block by the `SKill` that the lowering writes, with no exit from the block between them;
- of the type arguments, `targs_ok`, which says what writing them in is: the fields of a struct with the arguments in them, and the
  references that a value of the argument holds. An argument may hold references of every kind;
- of the names, that no constituent has the name of an object of the body (`apart`);
- of each subroutine that the body invokes, that it has the heading of the callee with the arguments written in (`head_ok`). The callee
  may be generic, at arguments that contain the parameter, or a method that a bound gives: the body is judged with the headings as it
  writes them. Its routes are the product of those of the generic signature over the constituents.

The instances that a Kurt programme has (§4.10) are written so, at every argument: `KurtInstances.instance_written`. A type is an integer or
the like, a reference, a struct with its arguments, or a parameter (`KurtTypes.kty`); an instance is the generic subroutine with types written
for its parameters (`KurtInstances.is_instance`). A value without references is one `%` constituent, so no argument makes a constituent
vanish: `wrap[T](x: T) -> box[T]` at an integer returns a struct with one constituent. What `write_ok` asks of the arguments and headings
follows (`KurtTypes.subst_ok`, `subst_ret`, `head_types`).

**Calls.** A call of a generic body is judged by a signature over type parameters, at the types that the call writes. In an instance it goes to
any subroutine that has this signature with the types composed (`linked`, `meets`), which can be another one for each instance:

| Callee | Rocq |
|---|---|
| the instance of a generic subroutine | `KurtInstances.instance_meets` |
| a method through a bound: the signature is that of the protocol, `selftype` being a type parameter; the callee is the subroutine of the implantation that the argument selects, generic or not, or a default of the protocol (§9.3.2). By §9.4 it has the parameters, the result and the routes of the protocol's declaration with the target written in (`provides`) | `KurtInstances.implantation_meets` |
| a pointer to a subroutine whose type names a type parameter: the signature is that type; the callee is the dispatcher of the type with the argument written in | `KurtInstances.pointer_meets`, `meets` |

An associated type is a type parameter of its own, for which the instance writes the type that the implantation declares. An associated
constant is a constant of the instance; its evaluation is judged by itself. Each callee's own body is judged by itself.

**Shared references to a type parameter.** §8.1 has no exclusive constituent in the referent type of a shared reference that a text writes or an
expression forms. A generic body makes `&box[T]`, and its instance at `$mut si4` has a reference to a struct with a `$mut`. The theorems hold of
it: neither the table nor `Wf.wf` asks anything of a referent type. `Wf.x_cells` and `x_seen` ask of a place that it does not lead to a `$`
through a `&` or `&mut`: no load, store or reference expression goes there. In a generic body none can: `T` has no known constituent, and a load
of a `T` through a managed reference transfers no value (§8.7). In other bodies none can, as the types are not to be written or formed.
A test of 3,825 small texts that go there, with stores, found no run that is accepted, vouched for and unsafe; it is no theorem.

Asked:

- `represents`: the table is that of the programme's types; `KurtTable.tab_represents` gives it for a list of types from a boolean;
- `fits`: the programme has the types that come of the arguments; and no exclusive constituent is written for a copyable parameter (§8.7);
- `sound_sig`, once for each signature: its parameters have different names, and its routes name its parameters;
- `sound_sub`, once for each generic subroutine with a body: its calls name signatures of the programme, `gen_ok`, and that it is accepted;
- that the evaluation root is not generic.

For a programme given by finite lists all of it is one boolean (`KurtDecide.decided`). `KurtInstanceExamples` has a programme with results at an
integer, `&`, `$mut`, a struct without fields and a struct with a `$mut`; with `&box[T]` at both of the latter two kinds; with a method that
`$mut int` and a struct with a `$mut` provide each by its own subroutine; and with a pointer whose type names a parameter.

A subroutine may invoke itself at other arguments (`WrittenExamples.deep`). Where that goes on without end, an initial part of a run enters
finitely many of the instances; the programme is written out as far as those, and a subroutine that is not entered has any accepted body
(`WrittenExamples.stop`).

The instance transfers what the generic body transfers: §8.7 has a type parameter without `copyable` uncopyable in semantic analysis, for every
argument. The text of the body with a copyable type in the place of the parameter copies there, and is another programme: it can be refused where
the generic body is accepted (`WrittenExamples.two_programmes`).
