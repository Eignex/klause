# 1. Introduction

Klause solves constraint problems over Booleans, integers and real numbers. Problems of
this kind come from communities that rarely share a solver: SAT and MaxSAT, constraint
programming, mixed-integer programming, and satisfiability modulo theories. Each has its
own strong technique, and each technique is weak where another one shines. Klause puts
them behind one model, one search and one definition of what counts as an answer.

This book explains how the parts fit together and why they were built that way. It assumes
some familiarity with solvers, but not with the code.

## A running example

A plant has two pumps. Pump A costs 5 to start and 1 per unit of flow. Pump B costs 4 to
start and 2 per unit. Each can deliver at most 10 units, and the plant needs 12.

```text
minimize    5a + 4b + x + 2y
subject to  x <= 10a
            y <= 10b
            x + y >= 12
            a, b Boolean;  x, y real in [0, 10]
```

The best plan runs both pumps with `x = 10` and `y = 2`, at cost 23. Small as it is, the
problem shows most of what follows:

- **Propagation** sees that without pump A the flow `x` is zero, so `y` would have to
  reach 12, which is impossible. Pump A must run.
- **Learning** keeps the reason for that dead end as a new constraint, so the search never
  has to find it again.
- **Linear programming** ignores that `a` and `b` are yes-or-no and finds a cost of 19.8.
  No plan can be cheaper than that.
- **Local search** starts from some plan, repairs what is broken and lowers the cost. It
  may reach 23 quickly, but it cannot know that 23 is the best.

No single one of these settles every problem. Most of the architecture is about letting
them work on the same problem without trusting each other more than they deserve.

## The path of a solve

```mermaid
flowchart LR
    A["Model file or<br/>Kotlin schema"] --> B[Source model]
    B --> C[Presolve]
    C --> D{Route}
    D --> E[Finite search]
    D --> F[Arithmetic theories]
    D --> G[Local search]
    E & F & G <--> H[("Shared solutions<br/>and bounds")]
    H --> I["Result in the terms<br/>of the source model"]
```

1. **Read.** A [frontend](03-formats.md) turns a file or a Kotlin schema into a [source
   model](02-models.md). It keeps names, constraints, objective and the rules for reading
   numbers. It does not choose how to solve anything.
2. **Prepare.** [Presolve](04-presolve.md) shrinks the model and remembers how to undo
   each step. Preparation then decides which mechanism is responsible for each variable
   and each constraint.
3. **Solve.** A [portfolio](13-portfolio.md) of workers attacks the prepared model. Some
   are complete searches that can prove things, others are heuristics that only find
   solutions. They share what they discover.
4. **Answer.** Solutions are translated back to the original variables. A claim is
   reported only when something with the [authority to make it](14-results.md) stands
   behind it.

## What an answer means

Every part of the system follows the same rules for what may be claimed.

| Answer | What must stand behind it |
|---|---|
| Satisfiable | A complete assignment that satisfies the source model |
| Unsatisfiable | A finished, sound refutation that covers the whole source model |
| Optimal | A feasible assignment, plus a proof that nothing is better by more than the declared gap, which may be zero |
| Unbounded | A proof that the objective can improve forever, not just one good point |
| Best found | A feasible assignment with no proof of optimality |
| Unknown | None of the above, together with the reason the solver stopped |

`UNKNOWN` is a normal answer. A solver that runs out of time, meets a fragment it cannot
decide, or loses too much precision says so. Failing to find a solution is never evidence
that none exists.

In exact mode Klause certifies the linear programming results it relies on. It does not
write a proof file for a whole solve that a separate checker could replay.

## Principles

A few decisions explain much of the design. Later chapters return to them.

**The source model is the authority.** Presolve, relaxations and private reformulations
all exist to help. None of them may change what the user asked. When a rewritten model and
the original could disagree, the original wins.

**Keep structure as long as possible.** A scheduling constraint stays a scheduling
constraint rather than dissolving into thousands of clauses. Each mechanism then takes the
view of it that it can use best.

**A weaker method may help but not decide.** A relaxation can prove a bound but cannot
declare a point feasible. A heuristic can supply a solution but cannot rule one out.

**Never guess a bound.** An integer without limits stays without limits. Inventing a large
range would make the problem finite, and would quietly turn some satisfiable problems into
unsatisfiable ones.

**Exact or numerical, never a mix.** The user's tolerance picks one arithmetic for the
whole solve. A numerical solve that cannot decide something answers `UNKNOWN` instead of
quietly switching to exact arithmetic. [Chapter 8](08-numbers.md) explains why.

**One budget for everything.** Time and work limits cover preparation, search and nested
subproblems together. Starting over or delegating never buys more. [Chapter
12](12-budgets-and-sessions.md) covers the accounting.

## How the code is divided

| Module family | Role |
|---|---|
| `klause-core` | The shared vocabulary: models, constraints, semantics, budgets, results and extension interfaces |
| Engine and theory modules | Separate artifacts for finite search (`klause-cp`), discrete presolve (`klause-presolve`), local search (`klause-localsearch`), portfolio and ALNS (`klause-portfolio`), simplex and LP (`klause-simplex`, `klause-simplex-exact`, `klause-lp`), numerical continuous search (`klause-numerical`), exact linear theories (`klause-exact-linear`), nonlinear arithmetic (`klause-polynomial`, `klause-transcendental`) and SMT (`klause-smt`) |
| `klause-solver` | Multi-engine LP presolve, full portfolio assembly and source routing |
| Frontend modules | Separate artifacts for the Kotlin schema DSL (`klause-dsl`) and file formats (`klause-format-discrete`, `klause-format-math`, `klause-format-flatzinc`, `klause-format-smtlib`) |
| `klause` | All-in-one umbrella artifact combining the library modules for callers that want everything |
| `klause-cli` and `klause-cli-*` | The full command line, shared CLI plumbing and specialized single-domain executables (such as a standalone discrete CP/SAT binary without LP or continuous dependencies). They add no solving behavior of their own |
| `klause-mzn-lib` | The MiniZinc integration ([README](../klause-mzn-lib/README.md)) |
| `klause-bench` | Unpublished tooling for experiments ([README](../klause-bench/README.md)) |

Inside the library, dependencies point from policy to mechanism.

```mermaid
flowchart TD
    F["Frontends<br/>schema DSL, file formats"] --> M["Core<br/>variables, factors, semantics, contracts"]
    P["Orchestration<br/>pipeline, portfolio, presolve"] --> S
    P --> M
    S["Engines and theories<br/>CP, local search, LP relaxation,<br/>numerical, exact linear, nonlinear, SMT"] --> M
    S --> K["Kernels<br/>float and exact simplex,<br/>polynomials, difference graphs"]
```

The kernels at the bottom know nothing about constraints, variables or search. The simplex
modules see a matrix, and the polynomial package sees polynomials. That keeps each one
testable alone and replaceable, and lets callers link lighter engines without pulling in
heavier ones — finite search runs without LP or continuous arithmetic. Frontends sit at the
other end: parsers lower input into core models rather than choosing a solver, so adding a
file format never involves deciding how it will be solved, and improving a solver helps
every format at once.

---

[Contents](README.md) · Next: [2. Models and meaning](02-models.md)
