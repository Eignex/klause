# 9. Linear programming

A linear program (LP) asks for the best point that satisfies a set of linear inequalities,
when every variable may take fractional values. Such problems can be solved reliably even
with many thousands of variables. A constraint solver can use this by relaxing its model:
drop the demand that variables be whole numbers, replace each nonlinear or combinatorial
constraint by linear inequalities it implies, and solve what remains. Every real solution
satisfies the relaxation, so anything the relaxation rules out is truly impossible.

For the [two pumps](01-introduction.md#a-running-example), the relaxation lets `a` and `b`
be fractions between 0 and 1. It runs pump A fully (`a = 1`, `x = 10`) and starts a fifth
of pump B (`b = 0.2`, `y = 2`), for a cost of 5 + 0.8 + 10 + 4 = 19.8. Nobody can start a
fifth of a pump, but the number is useful. No plan can cost less.

## What the LP contributes

Propagation looks at one constraint at a time. The LP looks at all of them together, and
it contributes five things.

**A bound.** If the relaxation of a search node costs at least as much as the best known
solution, the node cannot lead to anything better and is dropped.

**Infeasibility with an explanation.** When the relaxation has no solution, some weighted
combination of its rows adds up to a contradiction. Only the rows and variable bounds with
a nonzero weight took part. Those that came from search decisions become a [learned
clause](06-learning.md), which rules out every other node with the same flaw. For example,
with pump A off the rows give `x <= 0` and `y <= 10`, so `x + y` cannot reach 12. The
learned clause says that pump A must run, and it does not mention pump B.

**Fixed variables.** The solution of an LP comes with a *dual* solution, a weight for each
row. For the pumps the weights 2.4, 0.4 and 1.4 rewrite the cost as

```text
5a + 4b + x + 2y  =  2.4 (x + y)  +  0.4 (10b - y)  +  1.4 (10a - x)  -  9a
                  >=  28.8 - 9a
```

because `x + y` is at least 12 and the other two brackets are nonnegative. With `a` at
most 1 this is the bound 19.8. It also says that turning pump A off costs at least 28.8.
Once a plan of cost 23 is known, `a` can be fixed to true without searching. The factor 9
is the *reduced cost* of `a`, and this deduction is reduced-cost fixing.

**Guidance.** The relaxed point suggests where to look. Rounding it often gives a good
first solution, and a variable at 0.2 is a natural one to branch on. Guidance changes the
order of the search and never removes an alternative.

**Values for real variables.** In a linear model the search never branches on a real
variable. When all Booleans and integers are decided, what is left is a linear program
over the reals, and solving it completes the solution.

The LP cannot declare a relaxed point to be a solution. A point that happens to be
integral still has to pass the check against the original constraints.

## Building the relaxation

Each [factor](02-models.md#one-relation-several-views) contributes the linear inequalities
it implies. For a linear constraint that is the constraint itself. Global constraints are
more interesting, because their structure gives inequalities that would be hard to recover
from a decomposition.

| Factor | What it adds to the LP |
|---|---|
| All different | The sum of a group is at least the sum of the smallest distinct values available |
| Array selection | One fraction per position; the result is the weighted average of the entries |
| Cumulative | If the model has a variable for the finishing time: the energy of the tasks (duration times demand) must fit under the capacity up to then |
| Circuit | One arc enters and one leaves each stop; closed subtours are cut off when they appear |
| Regular | A unit of flow through the automaton, one layer per position in the sequence |
| Product | Four planes that enclose `a * b` over the current bounds |

These rows describe the constraint from the outside and may be loose. Leaving a row out
only makes the bound weaker. The built-in relaxations rely on this. A scheduling row
counts only the tasks whose contribution is proved and skips the rest.

A constraint can be conditional. "If the pump runs, its flow is at most 10" binds only
when its Boolean is true. In an optimization the relaxation represents such a constraint
even before the decision, with a coefficient that can switch it off, as `x + 90a <= 100`
does for `x` up to 100. With no objective a loose row costs more than it refutes, so the
node LP keeps only rows already in force.

Some formulations are expensive. A selection over a large table can add more columns than
the rest of the model has together. The relaxation is therefore layered. The cheapest
layer uses combinatorial bounds without any simplex, the middle one adds the ordinary LP
and a few rounds of cuts, and the most expensive one adds the large formulations and the
specialized cut families. The [portfolio](13-portfolio.md) gives different workers
different layers, and the large formulations also have a size budget. That budget never
disables the basic LP.

## Cuts

A cut is an extra inequality that every integer solution satisfies and the current relaxed
point does not. The pumps show how one arises. Since `x` is at most 10, `y` must be at
least 2. With `y <= 10b` this gives `b >= 0.2`, and because `b` is a whole number, `b >=
1`. Adding that row and solving again gives a cost of 23, which is the true optimum. The
gap is closed without a single branch.

Klause has general cuts of this kind (Gomory and mixed-integer rounding), which combine
rows and round. It also has cuts that recognize a structure: covers for knapsack
constraints, cliques of mutually exclusive Booleans, fixed-charge flows, and some global
constraints such as all-different, circuit and cumulative. Candidates come from many
places, so a common pool removes duplicates and picks rows that cut deep and point in
different directions. More cuts give better bounds but make every later solve slower. By
default cut separation is therefore concentrated in a bounded number of root rounds under
a per-root work cap charged to the solve's LP budget. Operations needed to decide a model
— source LPs, ray searches, primal recovery and exact certification — draw directly from
the solve's work budget rather than stopping at fixed internal ceilings.

A cut carries a record of what it assumed. One derived from the original model holds
everywhere. One that used a bound from the current branch is dropped when the search
leaves that branch.

## Warm starts

A complete search may solve an LP at every node, and consecutive nodes differ by a handful
of variable bounds. Solving each from the beginning would waste nearly all of the work.

The simplex method makes reuse possible. It describes a corner of the feasible region by a
*basis*, a choice of which variables rest on a bound and which are determined by the rows.
After an optimal solve, tightening a bound may push the point outside the new region, but
the basis still satisfies the optimality conditions. The *dual* simplex method starts from
exactly that situation and usually needs a few steps to become feasible again.

```mermaid
flowchart LR
    D["Search changes<br/>some bounds"] --> S["Dual simplex from<br/>the previous basis"]
    S --> I["Infeasible"] --> C["Explain and learn"]
    S --> B["Bound"] --> P["Prune, or<br/>fix variables"]
    S --> X["Relaxed point"] --> G["Guide branching<br/>and rounding"]
    C & P & G --> D
```

When the search backtracks, bounds are restored and rows added for the abandoned branch
are switched off, but the basis and its factorization stay. If the model falls into
independent blocks, each block keeps its own basis, and a change in one leaves the others'
results valid.

Even a warm LP costs much more than propagation at the same node. LP work is therefore
metered. A worker that spends too much on LPs per node it explores is moved to a smaller
allowance, and successful pruning renews its credit. This meter counts arithmetic work
rather than seconds, so its decisions are the same on a fast and a slow machine. LP work
at the root has a limit of its own, counted the same way.

## The simplex engine

The engine is a revised simplex in floating point. "Revised" means that it keeps the
original sparse matrix and a factorization of the current basis, instead of rewriting the
whole matrix at every step. The factors peel singleton columns in waves, switch to a dense
completion when the active kernel fills in, update as the basis changes and rebuild when
they become too large or too inaccurate.

On a continuous model the solve can lend idle lanes to a wide pricing scan. Each lane
looks for the best entering column in its own range. The owner compares the winners
in column order, so an equal score still picks the first column. It alone changes the basis.
When the pivot rule asks for the first improving column, the owner scans in order and
stops there.

On a large dual simplex pivot the entering column and the combined change from flipped
bounds use the same basis. Two lanes can solve these systems together. Each keeps its
own scratch space. Both finish before the owner changes the factors. If the entering
column changes the choice between sparse and dense traversal, the owner repeats the
second solve with the original right-hand side and the serial traversal.

Much of the engineering goes into staying accurate. Rows and columns are scaled by powers
of two, which changes no digits. Pivots that are too small are refused. When progress
stalls on a degenerate corner, costs are perturbed slightly, and the perturbation is
removed before a result is reported. If a solve fails numerically, the engine retries from
a repaired basis or without scaling. A long stall switches it to a slower pivoting rule
that avoids cycling, and a stalling node LP inside spatial search can yield to branching
under a bounded pivot-and-restart allowance rather than hanging one branch.

## Checking the result

A floating-point simplex can be wrong. What happens next depends on the [arithmetic
mode](08-numbers.md#two-modes).

### Exact mode

The straightforward route would be to run the simplex in rational arithmetic, but numbers
grow at every pivot and the solve becomes very slow. Klause uses a property of linear
programming instead: an answer is much easier to check than to find.

The dual weights for the pumps show why. Someone who is handed the numbers 2.4, 0.4 and
1.4 can confirm the bound of 19.8 with a few multiplications, without knowing where they
came from. The argument works for any weights with the right signs. Weights that are
slightly off give a slightly weaker bound, and it is still a valid one (Neumaier and
Shcherbina, 2004). The same holds for infeasibility. A *Farkas certificate* is a set of
weights under which the rows add up to a contradiction such as `12 <= 10`, and verifying
it takes one pass over the rows involved.

So the floating-point engine proposes the weights, and rational arithmetic computes what
they prove. If rounded weights prove too little, there are stronger steps:

1. Guess the simple fractions behind the floating-point values and check them.
2. Solve a rescaled problem for the remaining error, again in floating point, and add the
   correction. Each round contributes more correct digits (Gleixner, Steffy and Wolter,
   2016).
3. Take only the final basis from the engine and solve its equations exactly.
4. Continue from that basis with an exact simplex.

A later step runs only when the earlier ones fail. Checking and reconstructing a
certificate draw from the same counted work budget as the LP solve that produced the
candidate — whatever work remains at the root, at a search node, or in a standalone
exact solve — with no separate cap on the size of the model. If the solve itself has no
work cap, checking runs until it succeeds, exhausts its attempts, or the solve is stopped.
If all steps fail or run out of budget, the LP result is unknown. The search goes on
without it, unless it needed the LP to supply the final values.

Each kind of claim needs its own evidence. A bound needs weights and no point. A solution
needs a point that satisfies every row exactly. An attained optimum needs both, with equal
values. Unboundedness needs a feasible point and a direction that can be followed forever
while the objective improves.

### Numerical mode

Numerical mode never builds a certificate. An LP is optimal or infeasible when the engine
says so under its tolerances. Objective bounds are still computed from the dual weights,
but in floating point, and then lowered by an estimate of the rounding error and a small
margin. That keeps a bound of 22.0000000001 from being rounded up to 23, the accident
described in [chapter 8](08-numbers.md#what-rounding-does-to-a-solver).

Learned explanations get similar care. When a node is declared infeasible, the node is
closed, but a clause is learned only if the engine's weights actually support it. Any
point that is to become a solution is checked against the source model and its tolerance.

If the engine cannot reach a conclusion, nothing is concluded at that node and the search
branches further. If nothing is left to branch on, the answer is `UNKNOWN`. No exact step
is tried.

## Why the engine stands alone

The LP code has two halves. One half knows about factors, search and presolve. It builds
relaxations, separates cuts and turns results into clauses. The other half is the engine,
which sees a matrix, bounds and costs, and returns points, weights and certificates. The
engine may not depend on anything from the first half.

The separation serves three purposes. The numerically delicate part can be tested on plain
matrices. It can be replaced without touching the rest of the solver. And several very
different users can share it: finite search uses it for bounds, the [linear
theories](10-linear-theories.md) use it as their decision procedure, and [nonlinear
reasoning](11-nonlinear-arithmetic.md) uses it on the linear envelopes it builds around
curves. Each of them translates the result back into its own terms.

---

Previous: [8. Exact and numerical arithmetic](08-numbers.md) · [Contents](README.md) · Next: [10. Theories and linear arithmetic](10-linear-theories.md)
