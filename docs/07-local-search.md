# 7. Local search

[Complete search](05-search.md) builds an assignment piece by piece and keeps it
consistent on the way. Local search starts at the other end. It takes a complete
assignment, usually a bad one, and changes a few values at a time until nothing is
violated and the cost is low.

It gives up any hope of a proof in return. It keeps no record of where it has been, so it
can never say that a region is empty. What it offers is speed on large models: a step
touches only the constraints around the changed variables, and a good solution can turn up
long before a complete search would get there. That solution then gives the complete
workers a [cutoff](05-search.md) to prune with.

## The walk

```mermaid
flowchart LR
    G["Generate<br/>candidate moves"] --> S["Score each<br/>by its effect"]
    S --> C["Select one"]
    C --> A["Apply it and<br/>update scores"]
    A --> T{"Stalled?"}
    T -->|no| G
    T -->|yes| R["Raise weights,<br/>perturb or restart"]
    R --> G
    A -.->|"nothing violated"| V["Complete, check,<br/>publish"]
    V -.-> G
```

A move changes one variable or several at once. Scoring must be exact, because a wrong
score leads the walk somewhere it did not mean to go. Each constraint therefore keeps a
running summary of its state, such as the current sum of a linear row, and can say what a
proposed change would do without recomputing everything. When several variables move
together, the whole move is tried, measured and rolled back before it is compared with the
others.

For a clause, a single flip can break it only when exactly one literal is true. The walk
counts true literals and keeps the XOR of their variable identifiers. If variables 3
and 5 supply the two true literals, the XOR is 6. Flipping variable 3 removes it from
the count and leaves 6 XOR 3, or 5. The walk knows which flip would break the clause
without searching it again.

## Violation as a slope

The simplest measure of progress is the number of violated constraints. It gives very
little guidance. A demand row that is short by 12 and one that is short by 1 both count as
one violation, and going from the first to the second would look like no progress at all.

Klause gives each constraint a *degree* of violation: zero when satisfied, and larger the
further away it is. For a linear row this is the amount missing. For a resource constraint
it is how much the tasks overload the capacity. Very large degrees are compressed so that
one hopeless row does not drown out all the others. The sum over all constraints is what
the walk tries to bring to zero, and it nearly always has a slope to follow.

A slope can still be flat. Start the two pumps with everything off and nothing flowing, in
whole units. The demand is short by 12, so the total violation is 12. Raising `x` to 10
leaves the demand short by only 2, but now `x <= 10a` is violated by 10. The total is 12
again. Turning on pump A first does not change the total either, and only adds cost. Every
useful first step looks worthless.

Once pump A is on, raising `x` to 10 brings the total down to 2, and turning on pump B and
adding two units finishes the job at cost 23. Most of the design of a local search is
about getting past that first flat step.

## Where moves come from

Trying every change to every variable would be far too slow in a large model. Moves come
from *sources*, each with an idea about what might help.

- **Repairs.** A violated constraint knows its own problem and proposes fixes. A clause
  offers one of its literals to flip, a linear row offers the value that would satisfy it,
  an overloaded resource offers to shift one of the tasks on the peak.
- **Jumps.** For one troublesome variable, find the value with the least total violation
  across all constraints it appears in. For linear rows the total only changes slope at a
  few points, so even an unbounded or real variable needs just a handful of candidates
  (Luteberget and Sartor 2023).
- **Structured moves.** A satisfied constraint proposes changes that keep it satisfied.
  All-different swaps two values, a route moves a stop to another place, a schedule closes
  a gap. The walk can then move among valid permutations or tours without breaking and
  repairing them each time.
- **Objective moves.** Once everything is satisfied, push cost variables in the direction
  that pays.
- **Continuous polish and manifold moves.** On models with real variables, project coupled
  linear and nonlinear constraints together with damped Newton steps, slide along the
  tangent nullspace of active constraints to lower a continuous objective, and follow
  feasible ridges across equation-coupled real columns.
- **Escapes.** When progress stops, look also at variables next to the violated
  constraints, and at exchanges between pairs of variables that no single change can
  imitate.

This is another return on keeping constraints intact. If an all-different were broken into
pairs, a swap would be two unrelated changes, and the state in between would look worse
than either end.

## Getting off a plateau

No single trick handles every plateau, so a strategy combines several.

**Weights.** Every constraint has a weight, and when the walk stalls, the constraints that
are still violated get heavier. In the pump example the demand row soon counts double.
Raising `x` to 10 then removes 20 units of weighted violation and adds only 10, and the
walk moves. Weights turn a flat place into a slope, and they remember which constraints
are hard. They can fade over time so that old troubles do not dominate forever.

**Tabu.** A variable that has just changed is left alone for a while, normally ten
changes. This prevents the walk from undoing what it just did. A move that is clearly an
improvement is allowed anyway in the main strategies.

**Configuration checking.** A variable may not be flipped again until something around it
has changed (Cai and Su 2012). If nothing has, the reasons for its current value still
apply. This is a finer version of the same idea and is available as an option.

**Randomness.** Always taking the best move gets stuck. Some strategies take a random
repair now and then, and more often while stalled. Others pick moves with probabilities
based on how many satisfied constraints they would break (Balint and Schöning 2012).
Accepting worse moves at a rate that falls as the search cools down is available as an
option.

**Restarts.** When all this fails, begin elsewhere. That can be a random assignment, a
perturbed copy of the best one, or a mix of two good ones. The weights survive, since what
was learned about the constraints is still true.

Three families of strategies come out of these parts:

| Family | Looks at | Escapes by |
|---|---|---|
| Constraint-based | The weighted violation of the whole model | Weights, tabu, extra move sources |
| Feasibility jump | The best value for each troubled variable | Weights, an occasional random jump |
| Focused walks | One random violated constraint at a time | Randomness |

The [portfolio](13-portfolio.md) runs several. Focused walks suit models made of clauses,
jumps suit linear rows, and the constraint-based family handles rich combinatorial models.

## Variables that are defined, not searched

Models often introduce variables that merely name something: the end of a task is its
start plus its length, the makespan is the largest end, a Boolean says whether a machine
is used. If the walk could set those freely, almost every step would break a definition,
and most of its time would go to restoring consistency.

Klause treats such variables as outputs. When an input changes, they are recomputed in
order, like cells in a spreadsheet, and the move is scored with all consequences included.
The definitions come from the hints that some [formats](03-formats.md) carry, and others
are recognized in the constraints. If two constraints define the same variable, or a
definition goes in a circle, that variable is searched like any other.

Sometimes a constraint wants an output to change. "The makespan must drop to 40" cannot be
carried out directly, so the request is translated backwards to the inputs, in this case
to the tasks that end after 40. This works for sums, extremes, products, array lookups and
logical combinations, among others. When no such translation is found, the request is
dropped, and the other moves remain.

## Improving a feasible solution

Reaching zero violation solves a satisfaction problem. For optimization it is where the
second half begins, and the strategies handle it in two ways.

The constraint-based family *descends*. It stays feasible and looks for moves that lower
the cost without breaking anything, using structured moves and exchanges. When it keeps
finding none it restarts, often from a disturbed version of a good solution.

The other families know only how to repair violations, so they are given one. Each time
they reach a solution, a linear row demanding a lower cost is tightened below it. This
*ratchet* makes the current solution violated again, and repairing it means finding a
better one. Any method that can find feasible points can be made to optimize in this way.

If the objective is a caller's own scoring function there is no row to tighten. Only
descent is available then, comparing feasible candidates by their score.

## Real variables

A walk carries floating-point values for real variables and scores continuous linear rows,
nonlinear operators, elementary functions and finite real domains directly. When an acyclic
nonlinear operator or linear equality defines a real variable from others, the walk treats
it as a maintained output—recomputing it in topological order after every change and
translating repair requests backward to its searched inputs—just like discrete definitions.

Changing one real coordinate at a time still stalls on coupled equations and curved
surfaces. Two coordinated move sources handle continuous coupling inside the same walk:

- **Continuous polish.** Periodically, and immediately on reaching feasibility, the walk
  linearizes every active real linear row and nonlinear operator at the current discrete
  assignment and solves the normalized sparse least-squares Newton step by conjugate
  gradients with bound-constrained fallback and damped backtracking. Once constraint
  residuals are small, it projects the negative objective gradient onto the tangent
  nullspace of active constraints and backtracks with nonlinear re-projection to descend
  the continuous objective.
- **Manifold descent.** At feasibility, free real columns move together with the columns
  determined by active linear equations and nonlinear relations, sliding along ridges and
  stopping at variable bounds or inequality faces.

Every real move is only a proposal scored by the walk. Before any solution is published, it
passes through the route's completion and final validation: on linear mixed models, an LP
completes the real coordinates from the walk's discrete choices under the model's arithmetic
mode (floating point under a tolerance or [exact](08-numbers.md)); on nonlinear and
caller-scored models, the candidate's real coordinates are kept and checked directly against
the source constraints and tolerance. If completion or validation rejects the candidate, it
is dropped and the walk continues without claiming anything about other assignments.

## Large neighborhoods

Local moves are small, and some improvements need twenty variables to change together.
Complete search can find such changes, but the full problem may be too large for it. Large
neighborhood search uses each where it is strong.

1. Take the best known solution.
2. **Destroy** part of it: release some of the variables and keep the rest fixed. By
   default between 10 and 40 percent are released.
3. **Repair** it with a short complete search, with propagation and learning, that has to
   beat the current cost.
4. If that succeeds, continue from the better solution. Either way, release another part
   and try again.

The fixed variables make the subproblem small, and propagation makes it smaller. The
choice of what to release matters most. Klause has several methods (Shaw 1998; Ropke and
Pisinger 2006):

- a random selection;
- the variables with most room to lower the cost;
- a cluster of variables connected through shared constraints, which can only improve if
  they move together;
- the variables whose values disagree with the LP relaxation, on the assumption that where
  the two agree there is little to gain (Danna, Rothberg and Le Pape 2005).

Neither the method nor the length of the repair is decided in advance. The search keeps
score of which choices have led to improvements and uses those more often. This is the
*adaptive* in adaptive large neighborhood search (ALNS).

Learning from a repair is [discarded when the neighborhood changes](06-learning.md) and
never exported, because it was derived with most of the model fixed. A repair still
imports globally valid clauses from the portfolio pool so it steers clear of dead ends
already proved by peer workers. On finite models the method needs a solution to improve,
so it has no role in pure finite satisfaction problems.

Related workers apply the same principle to models dominated by arithmetic. For linear MIP
models solved numerically that mix real variables with integers or Booleans, one releases a
group of discrete variables linked through common rows, leaves all real variables free and
searches that neighborhood with the LP. Where an exact theory decides every variable, the
repair asks the theory for a feasible or better point within an expanding window around a
seed point, running alongside complete branching on both optimization and mixed nonlinear
integer satisfaction problems.

## What local search may claim

A solution found by a walk counts exactly as much as one found by proof. Before it is
published, every constraint that the walk could not score exactly is checked, and real
values must come from an accepted completion. Being approximate along the way is harmless
as long as the final check is not.

Everything else it observes stays private. Running out of moves is not infeasibility, a
failed repair says nothing about the rest of the model, and a long time without
improvement is no sign of optimality. The one exception comes from outside the walk:
before starting, it propagates the constraints once, and if that alone gives a
contradiction the model really has no solution.

---

Previous: [6. Learning](06-learning.md) · [Contents](README.md) · Next: [8. Exact and numerical arithmetic](08-numbers.md)
