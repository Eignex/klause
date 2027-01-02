# 15. Library and command line

Klause is used in two ways: as a Kotlin library inside an application, and as a command
that solves files. Both go through the same preparation and the same engines. The command
line adds input detection, output formats and defaults, and no solving behavior of its
own.

## A model in Kotlin

This is the plant from [chapter 1](01-introduction.md), with flows in whole units to keep
the example short.

```kotlin
class Plant : VariableSchema() {
    val a by boolVar()
    val b by boolVar()
    val x by intVar(0, 10)
    val y by intVar(0, 10)
    val cost by intVar(0, 39)

    val idleA by constraint { !a implies (x eq 0) }
    val idleB by constraint { !b implies (y eq 0) }
    val demand by constraint { (x + y) ge 12 }
    val price by constraint {
        cost eq ifThenElse(a, 5, 0) + ifThenElse(b, 4, 0) + x + 2 * y
    }
}

val plant = Plant()
val compiled = plant.compile()
val solver = BacktrackSolver(compiled.problem.bake())

when (val best = solver.minimize(compiled.minimize(plant.cost))) {
    is MinimizeResult.Optimal ->
        println("x=${compiled.decode(plant.x, best.sample)} cost=${best.objective}")
    else -> println("no proven optimum: $best")
}
// x=10 cost=23.0
```

Compiling turns the schema into a source model, and baking prepares it for the finite
engine by propagating everything that follows without a decision. Both are done once. The
compiled schema also translates in the other direction, from a solution to the values of
`x` or `a`.

The result type forces the caller to say what should happen in each case. "Optimal", "best
found so far" and "unknown" are different types, so code cannot mistake an unproven answer
for a proven one.

## Ways to ask

Once a model is compiled, it can answer several kinds of questions.

- **Solve** returns one solution, a proof that there is none, or an unknown with its
  reason.
- **Minimize** takes the objective with the call, so one model can serve several
  objectives. A variant streams each improvement as it is found.
- **Enumerate** produces distinct solutions lazily. The plant has 45 feasible plans in
  whole units.
- **Sample** draws solutions, either quickly or, when the counting step behind it
  succeeds, close to uniformly.
- **Count** gives an exact number or a range with a stated confidence.

A **session** is for repeated questions about one model. It holds a stack of assumptions
and keeps learned constraints between satisfaction calls:

```kotlin
val withoutB = Assumptions(bools = mapOf(compiled.sourceId(plant.b).index to false))
solver.session().use { session ->
    session.push(withoutB)
    session.solve(BacktrackParams())   // Unsat: pump A alone cannot deliver 12
    session.pop()
    session.solve(BacktrackParams())   // Sat
}
```

[Chapter 12](12-budgets-and-sessions.md#sessions) explains what a session keeps and why.
Searches can also be opened as handles that run for a slice of work, pause, and continue
later, for applications that schedule solving alongside other tasks.

The solver above handles models whose decisions are finite. Models with open integers or
nonlinear real arithmetic use `BacktrackSolver.source(...)` or
`LocalSearchSolver.source(...)` instead. These accept any source model, run the full
routing described in [chapter 4](04-presolve.md#closing-open-bounds-and-choosing-a-route)
and return exact values, including integers of any size and irrational numbers. They solve
and optimize, and do not offer sessions or enumeration, which depend on the finite engine.
They also accept a scoring function as the objective. That search is finite, so a model
that needs an arithmetic theory is answered "unknown" as unsupported.

Applications that read files use the same setup step as the command line: parse a
document, prepare it for an operation, and execute it, with a separate budget for each
step if wanted.

## Extending the solver

The parts of Klause meet at a small number of interfaces, and applications can supply
their own implementation at most of them.

| Extension | What it provides | What it must guarantee |
|---|---|---|
| Constraint | A new relation, with propagation and optionally a local search score | Never remove a value that a solution needs; accept only true assignments |
| Projection provider | A different mechanism for an existing relation | Declare honestly whether it enforces the relation or only helps |
| Theory or search component | A reasoner that joins the search, checks fragments and explains conflicts | Explanations that really imply the conflict; "undecided" when unsure |
| Objective | A score for each assignment | The same score for the same assignment throughout a solve |

A constraint is the common case. An application that knows a domain-specific rule can
write its propagation once, and the constraint then takes part in search, clause learning
and portfolios like any built-in one. A projection provider is the right choice when the
relation exists but its treatment should change, for instance to try a new propagation
algorithm. To be stored as JSON, a custom constraint also registers how its data is
written.

None of these guarantees can be checked by the compiler, and a mistake can produce wrong
answers. This is why a component may answer "undecided": an incomplete reasoner is useful,
and an overconfident one is harmful. A plain scoring objective is the safest extension. It
affects which solution is preferred and never whether one is valid.

The library also exposes types for composing searches by hand and tuning strategies. Those
follow the implementation and may change with it.

## The command line

```sh
klause model.fzn                      # solve one file
klause -t 30s -p 4 model.mps          # 30 seconds, four cores
klause --exact -s plant.lp            # exact arithmetic, with statistics
klause -o json model.xml              # one JSON object instead of the format's own output
klause --format smtlib - < script.smt2
```

`klause <file>` is short for `klause solve <file>`. The other subcommands support it:
`params` lists the public solver parameters with their defaults (internal per-engine
tuning constants stay separate from the public option surface), `formats` lists input and
output formats, `minizinc install` registers Klause with MiniZinc, and `completions`
prints a shell completion script. `klause solve --help` describes all flags.

**Formats.** The file extension selects the format, after removing a compression suffix
such as `.gz` or `.zst`. `--format` overrides it and is required when reading standard
input. Decompression may use the matching tool from the `PATH`. Results are printed in the
conventions of the input format by default, so existing tools for that format can read
them. SMT-LIB input is a script rather than a single problem. Commands run as they arrive,
which lets another program hold a conversation with the solver over a pipe.

**Engines.** The default is a mixed [portfolio](13-portfolio.md) and suits most problems.
`-e` selects another:

| Engine | Use it when |
|---|---|
| `mixed` | There is no reason to choose |
| `backtrack` (`cp`) | A proof matters more than an early solution |
| `localsearch` (`ls`) | Any good solution will do and proofs are out of reach |
| `alns` (`lns`) | There is a decent solution to improve and the problem is large |
| `fixed` | The model's own search annotation should decide the branching order |

`fixed` follows the annotation's variable and value order, also when optimizing. Neither
local search nor `alns` proves optimality on its own, although presolve may already have
settled the problem before they start.

**Numbers.** `--exact` sets the tolerances to zero and selects [exact
arithmetic](08-numbers.md). It is the thing to try when a numerical solve ends undecided
or when the last digit matters. `--numerical` is the opposite choice for a format that is
exact by default, such as SMT-LIB: its real constraints may then be missed by the usual
tolerance, and strict ones keep a [small margin](03-formats.md). It refuses a file that
combines real numbers with functions, arrays, datatypes or bit-vectors, whose rules need
exact values. Other flags replace the format's tolerance and the ranges of undeclared
variables. Every output labels an answer obtained that way with the interpretation used,
so a program reading the result can tell it from an answer to the file as written. In the
default output, a conclusion that need not hold for the format's own ranges is also stated
in a comment instead of the usual closing line. The `json`, `human` and `status` outputs
give the verdict beside the label.

**Limits.** `-t` sets a time limit. It counts from before the file is read, so a long parse
leaves less time to solve. The parse itself is not interrupted, and a run whose limit passes
during it ends undecided. `--param node-limit=N` limits search effort instead,
and together with `--reproducible`, a fixed seed and a single core it makes runs
repeatable. `--presolve` and `--lp` set how much effort goes into those parts. They accept
a level and individual techniques to add or remove, as in `--presolve default,-symmetry`.

**Statistics.** `-s` prints what the solver did: which route was taken, how much presolve
removed, how the workers spent their turns and why the run stopped. The time is given as
parse time, solve time and their total. In an SMT-LIB script each answered check has its own
three times, counted from the answer before it, so work between two checks, such as
extracting an unsatisfiable core, counts for the later one. A check that calls the solver
several times counts everything after its first parse as solving. The keys follow the
implementation, so scripts should rely on the verdict and the objective instead.

A few behaviors are easy to miss because the flag list does not mention them:

| Behavior | Detail |
|---|---|
| Exit status 0 | The run finished, whatever the verdict. Read the output to learn the answer |
| Exit status 2 | Bad usage, an unreadable file or a malformed model |
| Exit status 3 | A check refuted one of the solver's own claims. This is a bug in Klause; please report it |
| `KLAUSE_CLI_OPTS`, `JAVA_OPTS` | Extra options for the Java launcher, such as `-Xmx` for a larger heap |

## Java or native

The command is available as a Java distribution, which needs JDK 25 or newer, and as a
native executable, which needs nothing else.

Most command line runs are short, and a Java program normally spends its first moments
loading classes and compiling them. The Java distribution reduces that in two ways. It
includes a startup cache recorded from a training run, which works with the exact JDK
build that created it and is skipped otherwise. It also stops at the fast compiler,
because in a run of a few seconds the optimizing compiler would compete with the solver
for the processor and never earn back its cost. For runs of many minutes that choice is
wrong, and `KLAUSE_CLI_OPTS=-XX:TieredStopAtLevel=4` restores full optimization.

The native executable is the simplest to install and to ship inside another tool. It is
built for fewer platforms, and it runs the same solver code.

---

Previous: [14. Results and evidence](14-results.md) · [Contents](README.md)
