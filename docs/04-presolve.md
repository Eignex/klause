# 4. Presolve

Models are rarely written in the form that is easiest to solve. They contain variables
that can take only one value, constraints that follow from others, and quantities that are
just another name for something else. Presolve removes what it can before the search
begins. Every simplification made here is one that the search would otherwise pay for at
each node.

The plant from [chapter 1](01-introduction.md) shows how far this can go. The demand is
`x + y >= 12` and `y` is at most 10, so `x` must be at least 2. Then `x <= 10a` forces `a`
to be true, and pump A runs. The same argument applies to pump B. Both yes-or-no decisions
are settled without a search, and what remains is a small linear program.

## Rounds over one matrix

Reductions feed each other. Fixing a variable shortens a row, the shorter row turns out to
be a duplicate, and dropping the duplicate leaves a variable that occurs only once and can
be eliminated. A single pass through a list of techniques would miss most of this, so
presolve works in rounds until nothing changes.

```mermaid
flowchart TD
    A[Source model] --> B[Load the matrix]
    B --> C["Simplify changed rows<br/>and tighten bounds"]
    C --> D["Merge and eliminate<br/>rows and columns"]
    D --> E["Boolean reductions,<br/>symmetry, probing"]
    E --> F{Worth another round?}
    F -->|yes| C
    F -->|"no, or out of budget"| G["Reduced model<br/>and undo list"]
    C & D & E -->|contradiction| H[Infeasible]
```

All reductions work on one shared, mutable matrix. It holds the bounds of every variable,
the linear rows, the other constraints, the objective, and an index from each variable to
the places where it occurs. Models elsewhere in Klause never change after they are built,
which is what makes them safe to share between workers. Presolve is the exception for a
practical reason: it may apply thousands of small edits, and building a new model after
each would dominate the cost.

The matrix also keeps a log of its changes, and each technique remembers how far it has
read. On its first visit a technique looks at everything. After that it looks only at what
has changed since, so later rounds are cheap. Edits that belong together are applied as a
transaction. If the budget runs out halfway through, the finished reductions are kept and
the unfinished one is rolled back.

Rounds escalate by cost tier: cheap reductions iterate to a fixpoint first, moderate
reductions run once the cheap tier stalls and drop back to the cheap tier whenever they
shrink the model, and exhaustive reductions run only after both cheaper tiers stall. Each
technique carries its own deterministic work limit — bounded further by an optional overall
presolve limit or the solve's deadline — so a dense pass interrupts cleanly and keeps its
finished reductions without scaling presolve behavior to the solve's time limit. Rounds stop
when the model barely shrinks over consecutive cycles or after a cycle limit. A presolve
level chooses which tiers are enabled, from off and conservative through the default (cheap
and moderate techniques, plus bounded Boolean equivalence merging, variable elimination,
blocked-clause elimination and probing on pure clausal models) to aggressive, which extends
exhaustive probing and Boolean reductions to mixed models as well. When presolve makes no
change beyond root propagation, the initial root state is reused directly instead of being
built twice.

## What the reductions do

**Tighten.** Bounds are pushed through rows, as in the pump example. Integer rows allow
more: `4x + 6y <= 13` can be divided by 2 and rounded down to `2x + 3y <= 6`, and
`4x + 6y = 13` has no solution at all, since the left side is always even. In
`5x + 3y = 7`, `x` must leave remainder 2 when divided by 3, which removes two thirds of
its values when its range is small enough to list. Coefficients can be tightened too. For
Booleans, `5a + 3b >= 3` says no more than `a + b >= 1`, and the second form gives a
stronger linear relaxation (Savelsbergh, 1994).

**Remove what is implied.** Duplicate rows go, and parallel rows are merged into one with
the tighter limits. If `x + y <= 12` meets `x + y >= 12`, the result is an equation, which
opens the way for the next family. Equations that follow from a combination of others are
found by exact elimination. A combination that adds up to `0 = 1` refutes the model.

**Eliminate variables.** An equation between integers such as `x + y = 12` defines `y` as
`12 - x`. Presolve substitutes the definition everywhere and drops the variable, as long as
the domain of `y` is still enforced and each constraint that mentions `y` can state the
substitution exactly. A linear row adjusts its coefficients and a lookup table can translate
its entries. A scheduling constraint has no such form, and its variables are kept. Under a
positive feasibility tolerance, numerical presolve also eliminates free, implied-free, slack,
and doubleton real columns in floating point (rewriting mixed real, integer, and Boolean
objectives when exact) while rejecting substitutions that would widen any row's tolerance
scale. Substitution can also fill the matrix, so equations and variables are chosen to keep
the number of new entries low (Markowitz, 1957).

**Fix by dominance.** Suppose a variable costs money and every constraint is at least as
easy to satisfy when it is small. Then its lower bound is a safe choice. This is known as
dual fixing. Other solutions may exist, but some best one looks like this.

**Simplify the logic.** A clause contained in another makes the longer one redundant. On
pure clausal models at the default level, and on mixed models at the aggressive level,
Booleans that imply each other in both directions — with the same or opposite polarity —
are merged, blocked clauses are dropped, and a Boolean that occurs only in clauses and
carries no cost can be eliminated by combining those clauses, if the result is no larger
than what it replaces.

**Break symmetry.** If two pumps were identical, every plan would have a mirror image with
the pumps swapped, and search would explore both. Presolve looks for such swaps, verifies
that the constraints and the objective are unchanged by them, and adds an ordering that
leaves one representative. It does not do this when the model says it already has its own
symmetry breaking, because two orderings can contradict each other.

**Probe.** Assume that a binary variable is true and propagate. A contradiction proves it
false. Whatever follows from both values holds regardless, and single-branch implications can
be lifted into implied binary conflict constraints and variable-bound rows that tighten the
linear relaxation and feed clique extraction. Probing finds facts that no single constraint
shows, but it costs one propagation per guess. Pure clausal models run bounded probing at the
default level; on mixed models general Boolean probing belongs to the aggressive level. By
default a limited number of integer bounds is probed when there is no objective, and binary
variables are probed when the model has reals or open integers.

**Recover structure.** Some models arrive with their structure already flattened. A
complete set of pairwise disequalities is recognized as an "all different", and an integer
that only takes the values 0 and 1 becomes a Boolean when its constraints are linear rows
over such integers. Clause learning works better there. The original rows are dropped only
when the recovered constraint covers them completely.

## Preserving the question

Whether a reduction is allowed depends on what was asked. Dual fixing keeps some optimal
solution and discards others. That is fine for optimization and wrong for counting. Each
technique therefore declares what it preserves.

| Reduction | Find one | Optimize | Count or list all |
|---|---|---|---|
| Tightening, removing implied rows, clause subsumption, probing | yes | yes | yes |
| Substituting an equation, merging equivalent Booleans | yes | yes | no |
| Dominance, symmetry breaking | yes | if the objective agrees | no |
| Eliminating a Boolean from its clauses | yes | if it carries no cost | no |

The second row may look overly strict, since substituting `y = 12 - x` loses nothing.
After the substitution, however, `y` is a variable that no constraint mentions. A counting
search would see it as free and count every value it could take. Klause asks for a
one-to-one correspondence between solutions before and after, and turns off everything
else for counting, enumeration and sampling. An explicit request on the command line does
not override this. Pure local search also leaves out the reductions that discard
solutions.

Objectives get similar care. A variable in the objective is protected unless the objective
can be rewritten exactly along with the constraints. Any scaling or constant shift is
recorded so that bounds and costs can be reported in the original units.

An objective known only as a [scoring function](05-search.md#optimizing) offers nothing to
protect, because any solution may turn out to be the best. Presolve then keeps to
reductions that can restore every solution: the first two rows of the table. An explicit
request does not override this either. Substitution stays available because each value the
search could give the unused `y` would restore the same solution, so `y` is held at a
single value and every solution is scored once.

## Undoing it

The user asked about the original variables, so every reduction that removes something
leaves an instruction for restoring it. For a substitution this is the formula, `y = 12 -
x`. For two merged columns it is a rule that splits their sum back into two values within
their bounds. For an eliminated Boolean it is the set of clauses that were removed, from
which a suitable value can be read. The instructions are replayed in reverse order,
because a formula may refer to a variable that was itself eliminated later.

An undo list belongs to one particular pair of models. It restores solutions and carries
no authority for claims. Whether "optimal" for the reduced model means optimal for the
original depends on what each step preserved, and [chapter 14](14-results.md) describes
the checks made before anything is reported.

## Presolve under a tolerance

A [tolerance](08-numbers.md) is an error Klause may make. It adds no solutions that
presolve has to keep. Substitution, combinations of rows and symmetry breaking therefore
read each row as written in numerical mode too. Take a slack of `0.0000001` on every row
and the constraints

```text
x = y        y = z        z - x >= 0.0000003
```

The point `x = 0`, `y = 0.0000001`, `z = 0.0000002` misses each row by no more than its
slack. Substituting the equations turns the last row into `0 >= 0.0000003`, and presolve
reports a contradiction. A model that is feasible only within the slack may be reported
infeasible, and whether it is depends on which reductions run.

The slack still matters where floating-point error enters. Bound tightening rounds outward
and widens by the slack. Rounded decimals need more care when rows are combined: `x = 0.1`,
`y = 0.2` and `x + y = 0.3` agree on paper and contradict each other in binary. Under a
tolerance, the search for dependent equalities keeps exact elimination only for unrelaxed
integer rows and runs a floating-point elimination on every tolerance-relaxed row, dropping an
equality whose residual stays within its slack and refuting one whose residual exceeds the
combined slack. Parallel rows are contradictory only when they cross by more than their slack.

The last limit runs the other way. A row reads its slack on its own scale, so replacing it
with a bound, or with a multiple of another row, can loosen it. The reduced model could
then accept a point that the check against the original rows refuses. Klause keeps rows
over a single real variable, and merges parallel rows only where the surviving row is at
least as strict.

## Closing open bounds and choosing a route

Presolve and routing also decide which variables can join the [finite
search](05-search.md). An integer with a missing bound cannot, so preparation first tries
to prove one. Pushing bounds through single rows is the cheap way and often enough. It
fails for

```text
x + y <= 10        x - y <= 2
```

with both variables open, because each row alone says nothing. Adding them gives `2x <=
12`, so `x` is at most 6. An LP that maximizes `x` finds this combination, and Klause uses
one for bounds that rows cannot close on their own. Once the inputs of a product are
bounded, so is its result, which may in turn close another row.

```mermaid
flowchart LR
    A[Reduced model] --> B{"All integers<br/>bounded?"}
    B -->|yes| C[Finite search]
    B -->|no| D["Try to prove bounds<br/>rows, LP, products"]
    D -->|closed| C
    D -->|still open| E["Arithmetic theory, or<br/>numerical branch and bound"]
    D -->|contradiction| F[Infeasible]
```

A bound that cannot be proved is left missing. Running out of budget here costs speed and
does not change the meaning of the model. Under a positive relative row tolerance,
numerical bound closing skips LP probing and keeps to outward-rounded interval tightening.
Klause then settles two things together: the route the model takes and the
[arithmetic](08-numbers.md) that decides it there. In exact mode the open variable goes to
an [arithmetic theory](10-linear-theories.md), and the bounded part of the model can still
use finite propagation. In numerical mode it goes to a branch-and-bound over
floating-point LPs, and numerical nonlinear models run source presolve before entering
spatial branch-and-bound. A route without numerical machinery for the model answers
`UNKNOWN`. Real variables take part through LP or a theory in either case.

## Independent blocks

A model sometimes consists of parts that share no variables: two plants that happen to be
in the same file. Solved as one problem, each decision in the first plant multiplies the
work in the second. Lowering keeps a separable linear objective directly on the variables
rather than introducing a defining equality row that would tie unrelated plants together.
Preparation detects independent blocks — including after source presolve reduces rows and
substitutes dependent columns, and across both hard constraints and soft clauses for
weighted clause models — and, for satisfaction, linear optimization and weighted clause
optimization across both finite and open models, solves them separately under the same
budget while keeping the original row scaling and whole-source checks. Blocks that are
already settled at the root or satisfied outright are verified in batches, and tiny open
blocks are grouped together so preparation does not launch a separate search for each
trivial piece.

One infeasible block makes the whole model infeasible, so the search can stop at once. The
other direction needs every block. A combined solution exists only when each block has
one, and the combined bound is the sum of the block bounds. If one block has no bound yet,
neither does the whole. In a finite search blocks take turns, short ones at first, so that
a complete solution appears early and one hard block does not hold back the others. In an
open model each block gets one turn on an even share of the budget that is left. An exact
nonlinear model then spends any rest on a second turn for the blocks still undecided.

---

Previous: [3. Input formats](03-formats.md) · [Contents](README.md) · Next: [5. Search and propagation](05-search.md)
