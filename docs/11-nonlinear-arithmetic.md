# 11. Nonlinear arithmetic

A linear constraint has a flat boundary, and a single linear program can reason about any
number of them at once. Products, powers and functions such as `exp` bend the boundary,
and no single method handles all of them well. How hard the problem is depends on what the
variables range over.

| Problem | What theory says | What Klause does |
|---|---|---|
| Polynomials over the reals | Decidable, at a cost that explodes with the number of variables | A complete procedure, with cheaper methods tried first |
| Polynomials over the integers | Undecidable in general (Matiyasevich, 1970) | A sound search that may not finish |
| `exp`, `sin` and similar | Undecidable with `sin`, an open question for `exp` | Certified enclosures, refined until they decide or the budget ends |
| Any of these with a tolerance | A question about approximate solutions | Branch-and-bound over boxes in floating point |

It may look odd that the reals are easier than the integers. A polynomial has finitely
many real roots, so the real line falls into finitely many intervals in which nothing
changes. The integers offer no such structure.

The last row is [numerical mode](08-numbers.md#two-modes). The others are exact mode. Most
of them share one idea: enclose the curve in something linear, use the
[LP](09-linear-programming.md) on that, and refine where the enclosure is too loose. The
complete procedure for polynomials works differently and has its own section below.

## Enclosing a curve and splitting the box

Take `w = u * v` with `u` and `v` between 0 and 10. The product is not linear, but four
linear inequalities enclose it (McCormick, 1976):

```text
w >= 0        w >= 10u + 10v - 100        w <= 10u        w <= 10v
```

At `u = v = 5` they allow `w` anywhere between 0 and 50, while the true value is 25. The
enclosure is that loose because the box is large. Split the range of `u` at 5 and write
new inequalities for each half. In both halves they now give exactly `w = 5v` at `u = 5`.
The smaller the box, the tighter the enclosure.

*Spatial branch-and-bound* turns this into a complete search over boxes.

```mermaid
flowchart TD
    B["A box: a range<br/>for each variable"] --> N["Narrow the ranges<br/>through each operation"]
    N --> E["Write linear envelopes<br/>for this box"]
    E --> L["Solve the LP"]
    L -->|infeasible, or no better<br/>than the best known| C["Close the box"]
    L -->|the point satisfies<br/>the source model| A["Accept the solution"]
    L -->|the point violates<br/>a curve| S{"Box still<br/>splittable?"}
    S -->|yes| P["Split into two boxes<br/>that cover it"] --> B
    S -->|no| U["Leave it unresolved"]
```

Each nonlinear expression becomes a network of elementary operations. Every operation
offers the same three services: the range of its result given its inputs, the ranges its
inputs may have given the result, and linear envelopes over the current box. Adding a new
function mostly means adding those three.

The tree is shared with the other decisions. A split on a real range, a Boolean choice and
an integer split are all branches in one tree, taken in whatever order looks most useful.
The search does not have to fix all integers before it looks at the reals, and a split of
a real range can rule out a whole family of integer choices. Real variables that occur
only linearly are never split, because the LP already handles them.

On several cores, a model with real source variables can give distinct branches to idle
workers from the same solve. With discrete choices the tree stays on one worker if the
budget cannot fund one ordinary plunge per lane. Otherwise the first worker finishes
its preferred path before distributing siblings. With a node limit it first gets half
the budget, capped at one full pre-incumbent plunge per lane, and finishes the current
path at the handoff. The mixed portfolio can still run local search alongside it.
Each worker rebuilds the path in its own relaxation and propagation session.
The workers share the open branches and the best checked point. The coordinator counts
the work of the entire group before it starts another round.

In numerical mode, source presolve and a nonlinear expression presolve — combining outward
range propagation with zero-rounding linear-equality substitution — run first to shrink the
model before entering the box search. Purely continuous models skip finite-domain propagation
setup altogether. Range computations round outward, so that rounding widens a box and never
cuts a solution from it; once an incumbent is known, non-root nodes also propagate the
objective cutoff through the expression graph alongside reduced-cost fixing on discrete and
bounded real columns. Envelopes and LPs are in floating point, filtered by operator
monotonicity so one-sided terms emit only the bounding direction they need; large bilinear
graphs separate violated envelopes lazily across cut rounds instead of adding all four planes
for every product up front. Along the search tree, box-dependent envelopes are updated
incrementally only for operators whose operand boxes meaningfully narrowed, keeping the live
simplex basis across plunges, while globally valid convex tangents are retained permanently
across backtracks. At the root, discrete models also separate mixed-integer cuts and
optimization-based bound tightening narrows bounded nonlinear variables before branching;
when a relaxation is unbounded, indicator guards are branched first and open nonlinear
variables are tightened before splitting. Continuous splits record and consult pseudocosts
alongside discrete variables. Because floating-point rounding can make a box look empty when
it is not, the LP's infeasibility claim is checked against the envelopes in floating point
before the box is closed. If the check fails, the box stays open, keeps its inherited dual
bound, tests its midpoint and is split.

When two rows share a sum, combining them can tighten several products at once. For
example, `a + b ≤ x` and `a + b = 2y` imply `2yz ≤ xz` for any nonnegative `z`. The LP
can use that cut even when it has no columns for `az` or `bz`. The cut allows for the
tolerances of both rows over the original box.

The LP's point can lie on the envelopes yet miss the curves. A few Newton steps move the
point towards the equations together. For a product used only in a row, the step can move
the factors and recompute the product. With an objective, the search also tries to descend
along the active constraints.

Suppose two streams must split in the same proportions. Separate envelopes can send most
of one stream left and the other right. When fixing the shares makes every product linear,
the search tries equal shares at the root and moves them towards the LP's split if needed.
A separate LP finds the remaining flows. Its bounds apply only to the trial split, so it
cannot rule out a box. Either repair supplies a solution only if the source model accepts
the point within its tolerance.

There are three situations where the search gets stuck. A box can become so small that
splitting it means nothing at the given precision. It can lie past the largest number
floating point can hold. Or a variable can have no finite bound and nothing can be found to
supply one. Such a box is marked unresolved. The solver can still report the best solution it
has, but it will not claim that the solution is optimal or that none exists.

Exact mode uses the same machinery with rational enclosures and certified LPs. For
polynomials it is mainly a fast filter in front of the complete method below. For
functions such as `exp` it is the main search. Because its boxes have rational endpoints,
it has no floating-point width floor and can split any non-point box until the budget ends.

## Nonlinear integers

Products of bounded integers are handled by [propagation](05-search.md), like any other
finite constraint. When some integers are unbounded, Klause relaxes integrality and works
on the resulting real problem, just as in the linear case. If the polynomial constraints
have no real solution, they have no integer solution either. If the real solution found is
integral, it solves the problem. Otherwise the polynomial solver gives the search tree
the exact floor of each fractional integer coordinate. The tree can use approximations
to choose a coordinate, but the two branches always use the exact floor and its successor.
Even when these two integers round to the same floating-point number, the split covers
every integer exactly once.

For exact satisfaction the workers share a single tree. The first worker prepares the root.
After a split each worker can take a different child, with its own arithmetic, query and
cache. A paused query stays with its owner and still counts as unfinished. A refutation
requires both an empty queue and no active or paused children.

For example, `x*x + y*y = 3` has real solutions but no integer ones. The constraint itself
limits both variables to -1, 0 and 1. A few splits exhaust those values, and every case
fails. That is a complete proof.

When nothing limits the variables, the same process may go on forever, and no method can
remove that risk in general. Klause does not hide the problem behind an artificial range.
It searches until the caller's [budget](12-budgets-and-sessions.md) ends and then answers
`UNKNOWN`. Constraints often bound a variable indirectly or forbid integer solutions by
divisibility alone, so each node tightens pure-integer inequalities inward, runs exact
interval, power-root, factor-divisibility and LP bound reasoning, reuses learned conflict clauses,
polynomial subresultants and root reductions across the tree, excludes integer-empty real gaps directly
inside single-cell algebraic search, and runs work-funded modular and congruence refutation —
using greatest common divisors, squeezed inequalities and prime-power residues interleaved with
the real solver. When exact algebraic search stalls on a node, a work-funded cutoff falls back
to an exact Boolean, finite-domain, or sign partition split and grows the allowance on the
resulting children so no deduction is lost given enough budget.

Satisfiable instances are often easier to guess than to derive. Alongside the systematic
branching, rounding a real solution or running concurrent local search and adaptive large
neighborhood arms in a mixed portfolio — exploring discrete and continuous assignments with
exact polynomial completion — can find a solution early. A rounded or completed candidate is
simply checked, and a failed guess rules out nothing beyond that guess.

In numerical mode, open nonlinear integer models — including quadratic objectives over
factor models — use the box search of the previous section, where the final check still
computes the integer part exactly. That route also optimizes linear and quadratic
objectives, with the bounds and gap of that search. In mixed search, the tree and
[local search](07-local-search.md) can each use a feasible point found by the other.
For optimization, adaptive large neighborhood search can also solve bounded box
subproblems around the incumbent. Every candidate must pass the source checks before
it can tighten the objective bound. Only the full box search can prove a result.

On one core the tree gets a short turn first, so a quick proof can finish before
the walk starts. If the tree finds a feasible point with continuous coordinates,
the walk can start there and polish it. The walk needs auxiliary product values
that the published solution omits, so the solver keeps the point in the coordinates
the searches share. Purely discrete walks and parallel workers start independently.
A walk without pinned decisions can use a better shared point on restart. Explicit
backtracking runs box search alone. Requesting local search or ALNS directly runs
that heuristic alone without claiming proofs.

## Polynomial reals

Polynomial constraints over the reals can be decided completely, by a method called
*cylindrical algebraic decomposition* (Collins, 1975), or CAD.

Start with one variable and the polynomials `x^2 - 2` and `x - 1`. Their signs change only
at their roots: `-sqrt(2)`, 1 and `sqrt(2)`. Those three points and the four intervals
between and around them are seven cells. Within a cell every polynomial keeps its sign, so
every constraint is either true throughout the cell or false throughout. Testing one
sample from each cell answers the question for all infinitely many real numbers.

With two variables the cells are regions of the plane. Take the circle `x^2 + y^2 = 4` and
the curve `x*y = 1`. Move along the `x` axis and look at where the vertical line crosses
the curves. The pattern of crossings changes only at certain places: where the circle
begins and ends (`x = -2` and `x = 2`), where the second curve runs off to infinity (`x =
0`), and where the two curves cross. All of these are roots of polynomials in `x` alone,
which can be computed. The crossings, for instance, are roots of `x^4 - 4x^2 + 1`. This
step, called *projection*, removes one variable at a time until one is left. Then
*lifting* goes back up: pick a sample for `x`, substitute it, find the roots in `y`, and
take samples there.

The samples are often irrational, which is why the solver needs [algebraic
numbers](08-numbers.md#algebraic-numbers) with exact comparison. A solution such as `x =
sqrt(2)` is reported as that root and not as a decimal.

The weakness of projecting every curve up front is size: the number of cells can grow doubly
exponentially with the number of variables. Klause therefore builds cells lazily and only on
conflict, following *conflict-driven single-cell CAD* (Jovanovic and de Moura, 2012; Brown and
Kosta, 2015). Before reaching CAD, it simplifies the formula, substitutes variables defined by
equations, tries simple candidate solutions, looks for sign contradictions, and uses linear
envelopes to refute what they can. The [search engine](05-search.md) follows the Boolean
choices on a trail. As soon as enough literals hold to make the formula true, it hands
the corresponding conjunctions to the algebraic search. In `p or q`, a witness for `p`
can leave `q` undecided. A contradiction among just a few signs rules out every choice
that repeats them. A contradiction that depends on an assumption identifies the part of
the query that caused it.

Inside a conjunction, the search constructs a sample point one coordinate at a time, preferring
simple rationals (snapping isolated roots to exact integers when one fits) and checking equations
before isolating inequality roots. When a coordinate has no feasible value over the current
partial point, a minimal covering of the infeasible intervals identifies the participating
polynomials. Only those polynomials are projected—using exact subresultants and point-localized
reducta so vanished leading coefficients, nullifications, and multiple roots stay exact—to
generalize the failing partial point into a single cylindrical cell that excludes an entire
region around it. The solver records that cell and jumps directly back to the highest variable
that actually contributed to the conflict, skipping irrelevant coordinates and returning the
participating constraints as a conflict core to the Boolean search.

In principle the procedure always answers. In practice it runs against the caller's time
and work budget — with large exact matrices switching to sparse elimination rather than
hitting a fixed polynomial-size cap — and when that budget ends or representation limits
overflow, the answer is `UNKNOWN`. In mixed search, [local search](07-local-search.md)
with continuous polish and rational or isolating-box snapping runs alongside CAD whenever
free variables exist, certifying witnesses through the exact solver while leaving all
refutations to CAD.

## Transcendental functions

Functions such as `exp`, `log` and `sin` are not polynomials, and for them no general
decision procedure is known. Klause encloses them instead, running the same spatial
branch-and-bound engine over certified rational envelopes interleaved with exact
polynomial completion. The approach is known as *incremental linearization* (Cimatti et
al., 2018).

At first the solver knows little about `y = exp(x)`: that `y` is positive and that
`y >= x + 1`, the tangent at 0. The LP returns a point, perhaps `x = 1`, `y = 2`. That is
wrong, since `exp(1)` is about 2.72, so the solver adds a line that separates the point
from the curve. The exponential is convex, and its tangent at any point stays below it
everywhere, so a tangent will do. From above, a line between two points on the curve
bounds it on that interval. For functions that are neither convex nor concave, the range
is split first. Every line has rational coefficients and is [proved to lie on the correct
side](08-numbers.md#transcendental-values).

This works well for refutation. Once the enclosing lines contradict the other constraints,
the original constraints are contradictory too. Finding solutions is harder. A relaxed
point almost never lies exactly on the curve, however many lines are added, and exact mode
accepts nothing less. So candidates are repaired symbolically. For `exp(x) = 3` the solver
sets `x` to the exact value `log(3)`, and then checks every constraint with that
expression in place. When several equalities share variables, each is solved for a variable
that the later ones do not read: `y = exp(x)` and `y - z = 0` keep `x` and give first `y`,
then `z`. Inequalities with some room are easier, because the interval around the value
decides them.

A gap remains. Two symbolic expressions may be equal in a way the solver does not
recognize, and then neither equality nor inequality can be shown. Being close never counts
as being equal. Regions are split and comparisons are refined to a small limit first and
deeper in each new pass, so a hard region or an undecided equality does not keep the
search from the others.

## Quadratic objectives

Quadratic objectives appear in least squares, portfolio selection and energy models. In
numerical mode — both for nonlinear formats and for factor models with a quadratic
objective — purely continuous convex quadratic programs with linear constraints are tried
first by a floating-point primal-dual interior-point solver (Mehrotra, 1992). Convexity is
checked per connected Hessian block by complete-pivoting LDL^T factorization with outward
residual accounting, and a candidate optimum closes the problem directly only when the source
model accepts the point and a floating-point Lagrangian lower bound closes the declared
optimality gap. If the model is non-convex, has discrete variables or fails to close directly,
any accepted point is kept as an incumbent and the solve enters the box search.

Before the box search starts, numerical quadratic blocks in the objective and in one-sided
quadratic constraints are reformulated when possible: non-binary positive-semidefinite blocks
factor into univariate convex squares (whose tangents bound the objective even on unbounded
variables), and dense bounded continuous indefinite blocks decompose by symmetric
eigendecomposition into a linear number of squares instead of quadratically many bilinear
products. Binary product blocks stay untouched so Boolean quadric and linear-product cuts
remain available. Exact mode has two routes.

**A certificate.** If the constraints are linear and the objective is convex, a solution
can be verified by exact linear algebra. Floating point suggests which constraints are
tight, a rational system gives the point, and exact checks confirm that the objective is
convex and that no direction improves it.

**Climbing the objective.** Otherwise the objective value becomes a variable `t` of its
own, placed first in the decomposition. Projection divides the `t` axis into cells, and
the solver visits them from the best value onward, checking each fibre with
conflict-driven single-cell CAD. When the first feasible cell is a single value, that
value is the optimum. When it is an open interval with a finite end, the objective has a
limit that no solution reaches. When it stretches to infinity, the objective is unbounded.

The middle case does occur. Minimize `y` subject to `x*y = 1` and `y > 0`: every positive
value is possible and 0 is not. Klause reports an unattained limit of 0 and does not
present some tiny positive number as optimal.

Integers are handled by branching, with the real optimum as a bound, on the
[best-bound frontier](05-search.md#the-best-bound-frontier). A branch may hold real points
without end and no integer one, and a search that had to finish it first would never reach
the others. A solution found elsewhere closes such a branch once its bound is no better.

Unboundedness needs care here. With the constraint `x*x = 2*y*y`, `x` can grow forever over
the reals, but the only integer solution is `x = y = 0`. An unbounded relaxation therefore
proves nothing about the integer problem by itself.

In numerical mode the box search looks for a straight ray from a solution. Minimize `z` with
`x*y = z` over unbounded integers. At `x = 1`, `y = 0`, `z = 0`, holding `x` fixed makes the
product linear, and lowering `y` and `z` together by 1 keeps it true forever. A small
floating-point LP — together with work-funded negative-curvature probes for quadratic
objectives — proposes the direction, and steps along it are confirmed numerically against
the constraints. A curved path that cannot follow a straight ray gets no such answer:
maximizing `z` with `x*x = z` ends with the best solution found.

## What each method may claim

| Method | A solution is | "No solution" requires | "Optimal" requires |
|---|---|---|---|
| Convex QP, numerical | Checked against the source within tolerance | Handed to the box search | The gap closed by a floating-point Lagrangian bound |
| Box search, numerical | Checked against the source within tolerance | Every box closed | The gap closed over all boxes |
| Nonlinear integers | Exact | Every split refuted, which may never happen | The same, for quadratic objectives |
| Polynomial reals | Exact | Every region covered; possible in principle for every problem | All better cells refuted |
| Transcendental | Exact, with symbolic values | Enclosures that contradict each other in every case | A refutation of anything better |

The transcendental optimizer works by improvement. It finds a solution, asks for a
strictly better one, and is done when that request is refuted. It can prove attained
optima this way but does not derive unattained limits.

---

Previous: [10. Theories and linear arithmetic](10-linear-theories.md) · [Contents](README.md) · Next: [12. Budgets and sessions](12-budgets-and-sessions.md)
