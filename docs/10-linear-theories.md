# 10. Theories and linear arithmetic

Constraint propagation works by shrinking domains, and an integer without bounds has no
domain to shrink. A real variable has infinitely many values between any two bounds. For
both, Klause reasons about the constraints themselves instead of about sets of values. The
components that do this are called *theories*, a term from satisfiability modulo theories
(SMT).

This chapter describes how a theory takes part in the search, and then the linear family:
real, integer and mixed arithmetic, difference constraints, and equality with functions,
arrays and algebraic datatypes. [Chapter 11](11-nonlinear-arithmetic.md) covers the nonlinear family.

## The contract with search

Search decides which constraints are in force, and a theory decides whether they can hold
together. If a plant model says "if the backup line runs, then its flow exceeds the main
flow by 3", the search chooses whether the line runs. Only when it does is the inequality
handed to the theory.

```mermaid
flowchart TD
    S["Search<br/>decides Booleans and finite integers"]
    S -->|constraints in force| T["Theory check"]
    T -->|consistent so far| S
    T -->|conflict, with the<br/>constraints involved| L["Learned clause"]
    L --> S
    T -->|needs a case split| S
    T -->|everything decided| V["Values for the<br/>open variables"]
```

A theory makes three promises.

- **A partial check may find a contradiction early.** "Consistent so far" promises nothing
  about the rest of the search, and a theory may skip partial checks to save time.
- **A conflict comes with a reason.** The theory names the constraints that contradict
  each other, and search turns them into a [learned clause](06-learning.md) like any
  other. A conflict without a reason is still sound. It closes the current branch and
  teaches nothing about others.
- **A complete check delivers values or admits defeat.** Once every choice is made, the
  theory must produce values that satisfy all the constraints, prove there are none, or
  say that it cannot tell. The last answer keeps the whole search from claiming that the
  model is unsatisfiable.

A theory can also ask for a split, for example `n <= 3` or `n >= 4` for an integer. The
two halves become ordinary decisions, and conflicts can cite them.

## The family

| Theory | Handles | Main idea |
|---|---|---|
| [Linear reals](#linear-reals) | Linear constraints over reals | Simplex with checked results |
| [Linear integers](#linear-integers) | The same over integers, possibly unbounded | Real relaxation, splits, cuts and lattice reductions |
| [Mixed](#mixed-problems) | Integers and reals in the same rows | Integer reasoning, with reals completed by LP |
| [Differences](#difference-constraints) | `x - y <= c` | Shortest paths in a graph |
| [Equality, functions, arrays and datatypes](#equality-functions-and-arrays) | Terms, `f(x)`, arrays and inductive datatypes | Congruence closure, lazy array/datatype lemmas and equality sharing |
| [Nonlinear integers](11-nonlinear-arithmetic.md#nonlinear-integers) | Products and powers of integers | Branching over a real relaxation |
| [Polynomial reals](11-nonlinear-arithmetic.md#polynomial-reals) | Polynomial constraints over reals | Cylindrical algebraic decomposition |
| [Transcendental functions](11-nonlinear-arithmetic.md#transcendental-functions) | `exp`, `log`, `sin` and similar | Refinement of certified enclosures |

The next sections describe [exact mode](08-numbers.md#two-modes), as used for SMT-LIB. The
numerical counterpart has [its own section](#open-problems-in-numerical-mode).

## Linear reals

The simplex engine of [chapter 9](09-linear-programming.md) doubles as a decision
procedure. The adaptation, due to Dutertre and de Moura (2006), is that constraints are
turned into bounds. A term such as `x + 2y` gets a helper variable `s`, defined once by
the row `s = x + 2y`. Any constraint on the term is then a bound on `s`. When the search
asserts `x + 2y <= 7` it lowers the upper bound of `s`, and when it backtracks it raises
the bound again. The matrix never changes, so the basis stays warm, and several
constraints over the same term share one row.

If the bounds contradict each other, the LP's infeasibility certificate lists the bounds
involved. Each bound remembers which decision asserted it, and that list is the reason for
the conflict.

**Strict inequalities** need extra care, because a simplex solution likes to sit exactly
on a boundary. For `x > 0` and `x < 1` it may well return `x = 0`. Klause adds one shared
margin to all strict constraints and asks for the largest margin possible. If a positive
one exists, the point found is strictly inside. If a bound proves that the margin cannot
exceed zero, the strict system has no solution.

**Disequalities** cut a hole in the space, which a linear program cannot express. `x != 5`
holds on either side of 5, so it becomes a split: `x < 5` or `x > 5`. No split is needed
when other bounds already exclude one side.

**Objectives** over open variables can end in ways that finite optimization does not know.
Minimizing `x` subject to `x > 0` has the limit 0, but no solution attains it. Klause
reports the limit as unattained, together with a solution from which one can approach it.
An objective can also improve without end. That claim needs a feasible point and a
direction in which every constraint keeps holding while the objective improves.

## Linear integers

Integers make the problem much harder. The theory first ignores integrality and checks the
constraints over the reals. If that fails, no integers can succeed. If it succeeds with a
fractional value, say `n = 3.5`, the search splits into `n <= 3` and `n >= 4`. Klause also
tries [cuts](09-linear-programming.md#cuts) at such points, since one cut can replace many
splits.

An incumbent can make the remaining search finite. For example, when minimizing
`x + y` over nonnegative integers, a solution worth 20 lets the next round impose
`x + y <= 19`. Each variable is then at most 19. In an exact integer descent, Klause
can propagate the first local improvement cutoff through unconditional rows. If
every range closes and the finite propagators can enforce the whole round, the
next search session uses finite domains. Guarded rows still apply during search.

The narrower domains belong only to that improving search and its stricter local
cutoffs. The original model keeps its open sides. A failed closure leaves the theory
in charge, and a proof that no improvement exists establishes optimality for the
incumbent. All rounds share the solve's remaining work and decision allowances.

Splitting alone does not always end. Consider

```text
1 <= 3n - 3m <= 2        n, m unbounded integers
```

The difference `n - m` would have to lie between 1/3 and 2/3, so there is no integer
solution. Yet for every value of `m` there is a real value of `n` that fits, and a search
that splits on `n` and `m` runs along that strip forever.

Bromberger's *double-bounded reduction* addresses this. It looks for integer combinations
of variables that are bounded from both sides, here `n - m`. A change of variables that
maps integer points to integer points and back makes such combinations into coordinates of
their own. The new coordinate has a finite range, so branching on it terminates. In the
example the range is empty and the contradiction is immediate. Variables that remain
unbounded are filled in afterwards, using the freedom they have.

On a large model the reduction can cost much more than a split, so it may spend only about
as much work as the search around it. Plain splitting continues until that is enough.

### Difference constraints

Many scheduling and ordering problems consist only of constraints of the form `x - y <=
c`: one task starts at least 5 minutes after another. Each is an arrow in a graph with `c`
as its length, and a set of them is contradictory exactly when the graph contains a cycle
of negative total length. For instance

```text
a - b <= 3        b - c <= -5        c - a <= 1
```

add up to `0 <= -1`. The arrows on the cycle are the reason for the conflict. If there is
no negative cycle, distances in the graph give a solution directly.

For pure integer and pure real problems of this shape, Klause uses the difference graph
directly, without building a simplex tableau. One engine serves both. It keeps a solution
of the arrows in force, and when the search adds an arrow that the solution breaks, it
shifts only the variables the arrow pushes. A shift that comes back around to where it
started has found a negative cycle. The solution also tells which undecided constraints
cannot hold, namely those whose arrow would close such a cycle.

The two kinds of number differ in what surrounds the engine. Over the integers `x - y < c`
is `x - y <= c - 1`, so every arrow is an ordinary one and every solution is integral. Over
the reals a strict inequality carries an infinitesimal shift, which rejects a zero-length
cycle with a strict arrow in it, and disequalities are resolved by moving the solution
slightly. In a persistent session the graph tracks difference rows and dynamically created
interface equalities as search proceeds. When every constraint in the query is a difference
constraint, the graph refutes conflicts along the trail and supplies the exact leaf model
directly from its potentials, without building or solving a simplex tableau; disequalities
that cannot be separated integrally fall back to difference splits within the same graph.
When only some rows are differences, the graph still rules out contradicted guards at the
root and checks conflicts along the trail while deferring LP solves after the root until an
integer split or a leaf model is needed.

A short probe for a nonlinear query makes a different trade-off. The linear relaxation
can satisfy the bounds on `x`, `y` and `p` while missing `p = x * y`. Deciding the open
comparisons and checking the full relaxation as the search proceeds can pin down the
factors before the probe spends its budget refining such points.
Once every comparison is decided, fixing one of two real factors makes their product linear,
so the session looks for a model there before it refines at all.

## Mixed problems

When integers and reals appear in the same constraints, the same splits apply, but only to
the integers. The reals are determined by the LP once the integers are fixed.

The practical difficulty is to turn an approximate floating-point solution into an exact
one. The integers of such a point are easy to guess by rounding. With those fixed, the
reals must satisfy the remaining equations exactly. Klause eliminates the equations with
rational arithmetic, solves for the reals, and checks every original row. If the guess
fails, the elimination often shows why: some combination of the rows leaves an inequality
over the integers alone that the guess violates. When the current integer bounds make that
inequality impossible, the branch is refuted. Otherwise it suggests a split next to the
guess.

## Equality, functions and arrays

Incremental SMT sessions — both from Kotlin directly and from the
[SMT-LIB command session](03-formats.md#smt-lib) — drive these components together on one
persistent shared search alongside incremental linear arithmetic, sharing the same exact
linear-integer core (including Gomory cuts, mixed-point completion and lattice reduction)
used by standalone linear theories. When a script uses features outside this live fragment, or
when its session leaves it open for the workers of the [portfolio](13-portfolio.md) it then goes
on in, the same kind of session states functions, arrays, datatypes and bit-vectors as ordinary
constraints and hands them over instead of searching them.

Some reasoning needs no arithmetic. If `x = y`, then `f(x) = f(y)` for any function `f`,
even when nothing else is known about `f`. *Congruence closure* keeps terms in classes of
equals and merges classes as equalities arrive. A merge can make two applications of `f`
equal, which causes further merges. Each merge records its cause, so a contradiction can
be traced to the few equalities behind it (Nieuwenhuis and Oliveras, 2007).

Arrays build on this. Reading index `i` after writing `v` there gives `v`, and reading any
other index gives what was there before. There are too many combinations of reads and
writes to write all these facts down in advance, so they are added lazily as permanent
lemmas, when two terms come together in a way that makes one relevant.

Algebraic datatypes sit alongside arrays on the same congruence graph (Barrett, Shikanian
and Tinelli, 2007). Constructors are distinct and injective, selectors project matching
fields while staying unconstrained and congruent on mismatched constructors, testers split
constructor cases and collapse terms to constructor witnesses, and an on-demand occurs
check over the constructor graph refutes cycles with minimal conflict clauses. Finite
datatypes enforce their exact cardinalities through collapse without upfront enumeration.

When arithmetic is involved as well, the two sides must agree on which shared terms are
equal. The equality side reports each equality it derives. If arithmetic happens to give
two shared terms the same value, and equality has not settled whether they are the same,
the question is put to search as a split.

The number a word stands for is a sum of its bits, each weighted by a power of two. A
comparison over nothing but such sums is therefore a
[pseudo-Boolean row](06-learning.md#pseudo-boolean-rows), and the session states it as one
beside the arithmetic. From `4a + 2b + c >= 5` the row concludes `a` at once, where the
arithmetic alone would first have to see a wrong choice fail.

A clause needs just one true literal. Once every permanent clause has one, the session
can try completing the model without deciding every remaining bit. It reads unassigned
arithmetic comparisons from the exact point and evaluates deferred word operations in
dependency order. For example, if only the low bit of a sum is constrained, a mismatch
can be explained by the two low input bits alone. Guessed inputs stay in the resulting
clause so search can change them. The equality check and the returned model use the
same completed words.

Looking at a completed model is expensive, so one look reports everything of a kind that it
finds wrong: every read that disagrees with a write, every deferred word with a wrong bit,
and every group of equal words that the equality side still keeps apart. The search then
propagates once. A question that only a split can settle is asked alone, and only when there
was nothing to report.

A persistent term session sits directly above these components and unifies `push`/`pop`,
named assertions and temporary query assumptions around activation Booleans. Popping a
scope permanently disables its guard at root while Tseitin definitions, theory atoms, pure
theory lemmas and base-level learned clauses stay alive for later checks.

## Open problems in numerical mode

An MPS or FlatZinc model can also have unbounded integers and reals. Under a positive
tolerance they are solved by branch-and-bound over floating-point LPs, with the same split
into `n <= 3` and `n >= 4`. Branching variables are chosen by how much earlier branches on
them moved the bound, with trial solves for variables that have little history. Cuts are
added at the root.

Node bounds and infeasibility follow the engine's tolerances, and a solution must pass the
check against the source model. Optimality requires that every branch is accounted for, so
one unsettled branch leaves the final answer incomplete. An objective without a limit is
reported once a solution has a direction that improves it forever. The LP may first show
such a direction at a fractional point, and splitting then continues until the point is
integral. Rows over integers alone are first
divided by their common factor and rounded, which already refutes `1 <= 3n - 3m <= 2`. The
lattice reduction and the exact completion described above belong to exact mode.

## How theories work together

A single model can combine a scheduling constraint over bounded start times, an unbounded
counter and a real-valued energy balance. No single mechanism handles all three well, so
Klause divides the work by ownership.

Every variable and every constraint has exactly one
[owner](02-models.md#one-relation-several-views) that is responsible for it. Bounded
integers and combinatorial constraints belong to finite propagation. Open integers and the
constraints that read them belong to a theory. Reals do too, except that when every
integer is bounded they are often completed by the LP inside finite search. If one
constraint touches both sides, the arithmetic side gets a complete encoding of it. If no
such encoding exists, Klause proves nothing about the model as a whole, because an
unenforced constraint could lead to a wrong answer. It may still search for a solution in
exact mode and check it. The two sides meet in the shared search:

- **Decisions and bounds are shared.** A bounded integer that appears in a linear row is a
  column in the LP as well. When propagation narrows it, the theory sees the new bound,
  and a bound that a theory proves can narrow the domain in return.
- **Explanations use one language.** A learned clause may combine a decision, a bound
  derived by the scheduling constraint and a split made by the theory.
- **Completion comes last.** When the finite choices are made, each theory completes its
  own variables with those choices held fixed. The assembled solution is then checked
  wherever propagation has not already guaranteed the constraints.

"Unsatisfiable" requires every branch to be refuted. If finite propagation has exhausted
its choices but one theory check came back undecided, the answer is `UNKNOWN`. Heuristic
workers use the same completion to test their candidates, and their failures say something
about those candidates only.

When a finite or linear model splits into parts that share no variables, the parts can
usually be solved separately. Their solutions are joined, their bounds are added, and one
impossible part is enough to refute the whole.

---

Previous: [9. Linear programming](09-linear-programming.md) · [Contents](README.md) · Next: [11. Nonlinear arithmetic](11-nonlinear-arithmetic.md)
