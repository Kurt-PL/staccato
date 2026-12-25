# Staccato

Staccato is a model of the chain rules of the Kurt programming language, the
rules that govern managed references, stated and proved in Rocq. The rules are
those of the Kurt specification 0.1, §8.1.1 to §8.1.4; annex M.4 states part of
them as formulas.

The model states the rule on a small intermediate language and gives that
language a semantics. That Kurt source is read into it faithfully is an
assumption, not a theorem. [MAP.md](MAP.md) sets the specification against the
Rocq names and lists what the theorems assume and leave out.

## What is proved

For programmes of the model that are well-formed (`Wf.wf`) and accepted
subroutine by subroutine:

- **Safety** (`Statements.soundness`): no honest run accesses, through a managed
  reference, an object that has ended, or writes what overlaps the referent of a
  `$` reference still used, other than through it. A run is honest
  (`Honest.honest`) where each managed reference made from `%` is one that its
  maker could vouch for. A programme that makes none needs no such condition
  (`NoPercent.no_percent_soundness`).
- **Initial parts** (`Prefix.prefix_soundness`): the same holds of every initial part of
  a run, where that part taken alone is honest, whatever follows it.
- **Invocations** (`Statements.module_below_inline`, `call_contract`): what is
  accepted subroutine by subroutine is accepted with the callees unfolded, and
  an unfolded body makes no dependence that its invoker can see beyond its
  routes.
- **Calls through pointers** (`Dispatcher.indirect_soundness_own`): safety, where
  the subroutines a pointer may hold meet the signature of its type.
- **Generic bodies** (`InstanceWritten.write_ok`, `written_safe`): a generic
  subroutine is judged once; written with any type arguments, it is accepted.
  Each instance that a programme has is written so (`KurtInstances.instance_written`),
  a shared reference to a value of a type parameter, methods through a bound and
  pointers whose type names a parameter included.
- **References made of bytes** (`Fill.fill_ok`, `filled_accepted`): a load from a
  cell that was last filled with bytes or a `%T` yields a new unchecked
  reference, and safety holds of what follows.
- **All together** (`Whole.whole_safe`): the safety of every initial part, with
  exits, calls through pointers and generic subroutines. `break`, `continue`,
  `express` and `return` are statements of the model.
- **The prepared programme** (`Prep.prep_safe`): what cannot be reached is
  dropped, and a variable that is left uninitialized ends after its last
  mention. The traces are the same (`Prep.tr_of_prep`), so it is enough that the
  prepared programme be sound.

`examples/NonVacuity.v` gives an accepted programme with an honest run and a
refused programme with an unsafe one.

A run is what one execution context performs. There is no `Admitted` and no
`Axiom`.

## Build and check

Requires the Rocq Prover 9.3.0 and its standard library (`Stdlib`).

    ./build          # rocq makefile, then make -j3
    ./check pa       # Print Assumptions: every theorem closed under the global context
    ./check chk      # rocqchk on every module

Run `./build` first; it takes about 5 CPU minutes, and `./check chk` about 4. A
part exits with status 0 only if it passes. `chk` names each module of this
project with `-norec`, so the report of `rocqchk` lists some constants of the
standard library, which it did not recheck, under "Axioms"; none of them is of
this project.

## Layout

One project with the logical name `Staccato` (`_CoqProject`).

`theories/`: what the theorems need.

| Files | Contents |
|---|---|
| `Syntax`, `Lower`, `Wf`, `Resolve` | the intermediate language and well-formedness |
| `Rule`, `Check`, `CallContract` | the rule and its executable checker |
| `Sem`, `Trace*`, `Honest` | the semantics, the trace of a run, honesty |
| `Branches`, `Ways`, `Stops`, `WayRun`, `LeadsMap` | the ways of control that the walk notes and the traces over them, and the ways in which a run leaves a statement |
| `FrameNames`, `NamedLoci`, `RunLap`, `EndedNames`, `EndedUse` | an object whose end is written within its scope is not read afterwards, by its name or through a reference made by its name |
| `Kill`, `Prep` | the prepared programme: where a variable is left uninitialized, and safety through the preparation |
| `Statements`, `NoPercent`, `Prefix` | the main theorems |
| `ModuleInline`, `UnfoldedFacts`, `DepthInduction` and the files they import | accepted by subroutine, then accepted unfolded |
| `Record*`, `Walk*`, `Lockstep*`, `Loop*`, `ObjectEnd*`, `OriginInv*` and others | the proof of safety: what the rule records of a run, and the invariant along it |
| `Monotonicity`, `TypeParamWeakening`, `Instance*`, `Kurt*`, `Fill`, `FactMaps`, `Images`, `Cross*` | monotonicity and generic bodies |
| `Indirect`, `Dispatcher` | calls through pointers |
| `OwnNames`, `DataVars` | a subroutine with names of its own, and variables that stand for data |

`examples/`: programmes accepted and refused, instances of definitions, and
counterexamples that show why a condition is there.

`LICENCE`: the Non-assertion pledge.
