# 5. Search and propagation

Complete search is the part of Klause that can prove things. It tries a choice, works out
what follows, and undoes the choice when it leads nowhere. When every alternative has been
covered, what remains is a proof: the model has no solution, or none better than the one
already found.

This chapter follows that loop. [Learning](06-learning.md), which decides how much is
remembered from each dead end, gets a chapter of its own.

## The loop

```mermaid
flowchart TD
    P["Propagate until<br/>nothing changes"] --> C{"Conflict?"}
    C -->|yes| B["Learn from it<br/>and go back"]
    B --> P
    B -->|"nothing left to undo"| X["Exhausted"]
    C -->|no| F{"Everything<br/>decided?"}
    F -->|no| D["Split on<br/>one variable"]
    D --> P
    F -->|yes| L["Leaf: every owner<br/>checks its part"]
    L -->|accepted| S["Record solution,<br/>tighten the cutoff"]
    S --> P
    L -->|rejected| B
    L -->|undecided| U["Set aside<br/>for a retry"]
    U --> P
```

One engine runs this loop with two ways to keep the unfinished work. A depth-first
frontier keeps the choices still to try at each level of the current path. A best-bound
frontier keeps open nodes explicitly and can give a promising sibling to another worker.
Both give the engine one region at a time. A region stays with its worker while it checks
a candidate and decides whether to split. If a slice ends partway through, the region
stays available for the next slice. Only when every region has been accounted for can
the engine decide what exhaustion proves.

Depth-first search records decisions on a *trail*, an ordered log of everything decided and everything
deduced, with the reason for each deduction. Every decision opens a new level. Undoing a
level takes the log back to where it was, so nothing has to be copied when the search
moves between branches.

Whatever the split, its alternatives must cover all remaining cases. A Boolean is tried
true or false. An integer is split at a threshold, into `x <= 5` and `x >= 6` for example.
The heuristics choose which split to make and which side to try first, but they cannot
drop a side. That separation is why a poor heuristic can make the search slow and never
wrong.

## Several mechanisms, one trail

Finite propagation is only one of the participants. A model may also need an [LP
relaxation](09-linear-programming.md) for bounds and an [arithmetic
theory](10-linear-theories.md) for integers without limits or real equations. Running
these as separate solvers that exchange finished answers would waste most of their
insight, because each knows something useful about every partial assignment.

Klause lets them share one trail instead. They all see the same decisions, are undone
together, and publish what they deduce where the others can use it. The vocabulary for
this exchange is deliberately small: a Boolean literal, a bound on an integer, or a named
decision that only one theory understands. A theory never reads a propagator's domains and
a propagator never sees a simplex tableau. In a plant model, a scheduling constraint can
fix a start time, a linear row can turn that into a bound on energy use, and the resulting
conflict can be traced back through both.

Taking part does not make a mechanism an authority on everything. Each one answers for the
variables and factors it [owns](02-models.md), and a leaf counts as a solution only when
all owners have accepted it.

## Propagation

A finite variable has a *domain*, the set of values still possible. A propagator belongs
to one constraint. It looks at the domains of its variables and removes values that cannot
be part of any solution to that constraint. Each removal may give another propagator
something to do, so the affected ones join a queue, where each waits at most once. When
the queue is empty the domains have reached a *fixpoint*, and only then does the search
decide again.

Take the pumps, with flows in whole units. Pump B can deliver at most 10, so the demand of
12 forces `x >= 2`. The row `x <= 10a` then forces `a` to be true. The same reasoning with
the pumps swapped forces `b`. Both pumps are running before a single decision has been
made.

Propagators subscribe only to the events that can matter to them. A clause watches only
two of its literals. As long as neither becomes false the clause can neither fail nor
force anything, however many of its other literals change. A clause with a hundred
literals then costs little more than one with three. Weighted Boolean sums follow the same
principle: unit-weight sums equivalent to a disjunction rewrite into plain clauses, while
general base sums track their remaining slack along the trail through compact watch lists
and wake only when a falsified literal threatens that slack. Two-variable equalities
mirror domain holes as well as bounds across their variables.

### Global constraints

The reason for [keeping structure](02-models.md) in the model shows up here.

**All-different.** Let `u` and `v` have the values `{1, 2}` and `w` the values `{1, 2,
3}`. No pair of them is in conflict, so three separate disequalities deduce nothing.
Together, `u` and `v` use up 1 and 2, so `w` must be 3. The propagator finds every such
deduction by treating the constraint as a matching between variables and values (Régin
1994). Where domains are too large to list, it reasons about intervals instead: a range of
values that is exactly full must be left alone by everybody else. That is weaker but
remains cheap.

**Cumulative.** Tasks share a resource with limited capacity. A task of length 5 that must
start between time 3 and time 5 is certainly running from 5 to 8, even though its start is
open. Adding up these compulsory parts gives a minimum load profile, and tasks that do not
fit under the capacity are pushed aside. A second argument counts energy: three
unit-demand tasks of length 4 cannot all run between 0 and 10 on a resource of capacity 1,
since that takes 12 units of work. A third asks which task must come first or last in a
group that is too crowded for the alternatives.

**Box packing.** Three unit cubes in a strip two units long and one unit wide and high
fit in pairs. Together they need three units of volume where only two are available.
Keeping the axes of each box together lets the solver compare the minimum occupied
volume with the enclosing space. For each pair it also checks which axes can still
separate the boxes. If only one ordering survives, it can tighten the positions and sizes.

Propagators for routes, tables, automata and counting follow the same pattern.
Not all of them remove every impossible value. They do guarantee that whatever they remove
is truly impossible, and that the relation is checked in full once all its variables are
fixed.

### Reasons on demand

Learning needs to know why something was deduced. Most deductions are never questioned
though, since only those involved in a later conflict get looked at. Propagators therefore
usually record a small note about what happened and build the full explanation if somebody
asks.

By then the domains have moved on. An explanation must describe the state at the moment of
the deduction, because citing something that became true later would make the argument
circular. The trail keeps enough history to answer "what was the lower bound of `x` at
that point", and explanations are written against that.

## Choosing where to branch

The heuristics follow a few well-tested ideas.

- **Go where the trouble is.** Variables that take part in conflicts gain activity, and
  older activity fades (Moskewicz et al. 2001). The search stays with the hard core of the
  problem. On models with integers, conflict analysis also tracks activity and saved
  polarity on the individual bound and equality facts that appear in learned clauses, so
  the search can split directly on an active conflict threshold or value instead of picking
  an unrelated cut of the variable's domain. When a stored fact is already decided in the
  current domain it is skipped and restored on backtracking, falling back to the variable's
  value ordering whenever no tracked conflict literal remains open. A variant puts weights
  on constraints that often fail and relates them to domain size.
- **Fail early.** Picking the variable with the smallest domain keeps the tree narrow near
  the top.
- **Return to what worked.** In optimization, trying the values of the best known solution
  first makes the search explore its surroundings.
- **Listen to the others.** A relaxed LP solution, a solution found by another worker or a
  search annotation in the model can all suggest a value.

No heuristic is best everywhere. Klause does not try to predict the right one. It runs
workers with different heuristics in a [portfolio](13-portfolio.md), and one kind of
worker switches between several and measures which pays off.

## Restarts

An early unlucky decision can lock the search into a hopeless region for a very long time.
A restart undoes all decisions and begins again from the root. Little is lost, because
learned constraints and activity scores survive. The search usually returns quickly to
almost the same place, minus the bad decision.

*Phase saving* helps it return: each variable is first given the value it last had
(Pipatsrisawat and Darwiche 2007). Parts of the problem that were already solved are
thereby restored instead of solved again. Some workers also aim for the deepest
conflict-free assignment seen so far, and from time to time switch to other sources of
values so that the search does not keep rebuilding the same dead end.

Some workers restart on a fixed pattern of mixed short and long runs (Luby et al. 1993).
Others watch the quality of what they learn and restart when it drops, unless the search
is unusually deep and may be about to complete a solution.

## Cleaning up along the way

The root, with no decisions in force, is the one place where a deduction holds
unconditionally. Klause uses it for *inprocessing*. Searches look for parity equations
that were written as clauses, so that they can be solved by elimination. One kind of
worker also stops at some restarts to shorten learned clauses, by testing whether part of
a clause already implies the rest, and to delete clauses made redundant by stronger ones.

Two limits apply. No pass may remove variables, because workers exchange learned clauses
and must agree on what each variable means. Eliminating variables is left to
[presolve](04-presolve.md). And a search running under temporary assumptions skips these
passes, since its simplifications would be true only for that query.

## Optimizing

To minimize, the search looks for any solution, then demands a better one, and repeats
until that is impossible. Suppose the pump search first finds a plan at cost 24. With
whole units, everything from then on must cost at most 23. The next plan costs 23, the
demand becomes 22, and the search fails. That failure is the optimality proof.

For a discrete objective the demand is itself a constraint, the *cutoff*. It propagates
and explains itself like any other row, so expensive choices are ruled out early and the
reasons end up in learned clauses. The cutoff only ever gets tighter, and it is tightened
at the root. Changing it below a decision would leave deductions on the trail whose
reasons were computed for a different row. A good solution from another worker tightens it
the same way.

Optimization can stop before the proof is complete. When the model or the caller allows a
[gap](02-models.md), any part of the tree whose bound lies within that gap of the
incumbent is skipped. The search keeps track of the lowest bound it skipped this way and
never claims a tighter one.

An objective known only as a scoring function gives the search nothing to propagate. It
then enumerates feasible models, scores each and excludes it. If the function can supply
bounds, those are used to skip branches.

The function always reads complete solutions of the original model, although the search
works on the [reduced one](04-presolve.md#undoing-it). Each candidate is restored before it
is scored. When the function bounds a branch, the ranges it sees are computed from the
remaining ones through the same undo list, so a substituted `y = 12 - x` has the range that
`x` leaves it.

## At a leaf

Propagation works on whole numbers. A row over integers with fractional constants, such as
`0.5 x > 0.5`, therefore waits for the leaf, where the finished assignment is put into it and
a violation refutes the leaf like any other conflict. Exact mode evaluates the row exactly
and numerical mode allows it the model's tolerance.

When all Booleans and integers are decided, a model with real variables still needs values
for them. This search does not branch on real numbers. The leaf fixes the discrete part
and hands the remaining rows to a small LP. If the LP has a solution, the assignment is
complete. If the objective has a real part, the LP minimizes it.

The LP can also fail to decide, for instance when the numbers are too delicate for the
tolerance. The discrete assignment is then neither accepted nor blocked. It is set aside,
the search goes on elsewhere, and the leaf is tried again after everything else has been
exhausted. If it is still undecided, the search cannot claim to have covered the whole
space. In numerical mode the answer may then be `UNKNOWN`. It does not trigger an exact
computation.

## The best-bound frontier

Conflict-driven search is depth-first and trusts learning to keep it from returning to old
mistakes. That works well when conflicts are frequent and explain a lot. In a purely
linear model the typical bottleneck is a fractional relaxation or a branch that is
feasible but too expensive. What matters there is a strong global bound and LP-guided
branching.

Branch and bound keeps unexplored nodes explicitly. At each node a theory can refute the
remaining choices or supply a bound, a candidate and a split. These can coexist. A
feasible point costing 12 improves the incumbent, but a lower bound of 9 leaves room for
improvement. The engine keeps the split open until it can rule out that improvement.

On closed linear models the worker solves an LP and splits on variables that came out
fractional. Optimization favors the node with the lowest bound, since the lowest bound
among all open nodes is a bound for the whole problem. Feasibility search breaks ties
depth-first so a first solution turns up quickly. The worker estimates how much each split
will raise the cost from earlier splits on the same variable, and tests candidates by
brief trial solves while that experience is thin.

On the pumps, the root LP costs 19.8 with `x = 10`, `y = 2`, `a = 1` and `b = 0.2`. The
only fractional choice is `b`. With `b = 0` the demand cannot be met, and with `b = 1` the
LP gives 23 with every choice whole. One split settles the problem.

Moving to a different open node changes only the part of the path below the last
common ancestor. Propagation and the LP both undo the old suffix and replay the new
decisions in order. Each keeps its own place on the path. If propagation finishes a
step but the LP pauses while adding a row, the LP can resume from its last completed
step without repeating the propagation or taking a row into a sibling branch.

The engine still learns from dead ends. Both LP infeasibility proofs and propagation
conflicts produce learned clauses that are flushed at the root and shared with peer
workers alongside cuts, variable bounds and incumbents, while keeping cutoff-relative
deductions isolated. An in-root restart returns the active plunge to the pool of open
nodes without losing the global bound, then re-runs root-level propagation, bounded
probing, and additional cut rounds using clauses and bounds discovered during early
search; open nodes contradicted by the tightened root bounds are pruned and the remaining
frontier lifts its dual bound. Shared LP primal heuristics — directed rounding, diving,
crossover, restricted sub-LP neighborhoods around the incumbent and a root feasibility
pump — supply early solutions.

When multiple cores run compatible LP workers, they cooperate on one open-node frontier
instead of duplicating the top of the tree: each worker plunges locally for warm-started
simplex solves while idle workers steal unexplored best-bound nodes and share pseudocosts,
incumbents, root bounds and global cuts. A continuous linear model without discrete choices
has just the root. Repeating the same LP strategy there gives the root a single owner.
The price of the design is memory for the open
nodes. A conditional row joins the LP once its Boolean is fixed, and an integer
disequality is split into its two sides. Variants of the engine handle open integers and
numerical [nonlinear problems](11-nonlinear-arithmetic.md). A model with scheduling or
other combinatorial constraints stays with the conflict-driven search, which can still use
LP bounds and the same primal heuristics at its nodes.

## What exhaustion proves

"The search finished" and "the claim is proved" are separate facts. Exhaustion counts as
unsatisfiability or optimality only if every leaf was decided, every skipped branch had a
valid reason, and no required check was cut short. Assumptions make the claim conditional
on them: the shared search can assert temporary Boolean assumptions at conditioned levels,
retract back to root afterward while retaining learned clauses, and resolve a refutation
back to the subset of assumptions that caused it. A cutoff received from another worker
makes it relative: this worker has shown that nothing beats a solution it did not find
itself, and the [portfolio](13-portfolio.md) combines the two halves into an optimality
result.

---

Previous: [4. Presolve](04-presolve.md) · [Contents](README.md) · Next: [6. Learning](06-learning.md)
