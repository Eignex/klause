# 6. Learning

When the search runs into a contradiction, some of its earlier decisions were to blame,
and usually not all of them. Simply undoing the last decision throws that information
away, and the search may repeat the same mistake in thousands of other branches. Learning
works out which facts caused the conflict and keeps them as a new constraint.

This is what makes complete search practical on large problems. It is also where the most
care is needed, because a learned constraint that does not truly follow from the model can
make the solver miss solutions.

## Walking back from a dead end

Take the two pumps with flows in whole units, and suppose the search has decided `a =
false` before anything was propagated. Perhaps ten unrelated decisions came first. (With
full [propagation](05-search.md) at the root this guess never happens, but the reasoning
is the same as in larger models where it does.)

```mermaid
flowchart LR
    U["10 earlier decisions<br/>about other things"]
    A["decision:<br/>a = false"] -->|"x ≤ 10a"| X["x ≤ 0"]
    X -->|"x + y ≥ 12"| K(("conflict"))
    R["y ≤ 10<br/>always true"] --> K
    K -.->|"learn"| L["x ≥ 1<br/>pump A must run"]
```

Without pump A there is no flow through it, so `y` would have to reach 12, and it can
never exceed 10. Every deduction carries its reason, so the arrows can be followed
backwards from the conflict. The first stop is `x <= 0`: given that, the contradiction is
unavoidable whatever else was decided. The negation, `x >= 1`, must therefore hold in
every solution. One step further back stands `a = false`, whose negation is slightly
weaker and easier to read: pump A must run.

The walk stops at the first place where a single fact from the current decision level
carries the whole conflict, the *first unique implication point* (Marques-Silva and
Sakallah 1999). Stopping there is cheap and tends to give the stronger statement. Here
`x >= 1` implies `a`, but not the other way around.

The ten earlier decisions never appear in the graph. The search can therefore jump back
past all of them, to the level where the learned fact first applies, and assert it there.
In this case that is the root. Had the demand only applied at peak hour, marked by a
Boolean `p`, the explanation would have included `p`, and the learned constraint would
read "not `p`, or `x >= 1`". It would be asserted right after the decision on `p`, long
before anyone tries `a`.

Before a clause is stored it is shortened, by dropping facts already implied by the others
in it. A shorter clause applies in more situations.

## Integers without a cost up front

SAT solvers learn over Booleans, but most of the interesting facts in a planning model are
about integers. One could give every possible bound its own Boolean, "x is at least 1", "x
is at least 2" and so on. For a variable with a million values that is hopeless.

Klause uses *lazy clause generation* (Ohrimenko, Stuckey and Codish 2009). Domains remain
ordinary domains. A Boolean literal for a fact such as `x >= 1` is created only when an
explanation needs to mention it. From then on it is tied to the domain: when the bound
passes 1 the literal becomes true, and if a learned clause makes it true the bound moves.
Propagators work with the domains and never see the literals, while conflict analysis sees
one uniform graph and never needs to know that some of its facts are about integers.

This is what lets a scheduling constraint take part in learning. The
[cumulative](05-search.md) propagator can explain why a task could not start before time
40 by naming the few tasks that blocked it and the bounds that made them do so. The result
is a clause over start times that no user would have written.

Good explanations are as weak as they can be. If a deduction needed `y >= 7` and the bound
happened to be 9, citing 7 rules out more in one go. Linear rows loosen bounds that were
set below the conflict's own level in this way, scheduling explanations cite only as much
of each bound as they need, and propagators for symmetry breaking, absolute value and
two-variable equalities supply direct explanations for both bound changes and excluded
values.

## Three kinds of learned fact

### Clauses

A clause, "at least one of these must hold", is the common currency. Any deduction can be
explained with one, propagating it is very fast, and workers can exchange them. It is also
a weak language for counting.

### Pseudo-Boolean rows

Put eleven items in ten slots, at most one per slot. The impossibility is obvious from
adding up: eleven needed, ten available. A solver that can only combine clauses needs a
proof that grows exponentially with the number of items (Haken 1985).

When a model is purely Boolean and a conflict involves counting constraints or a Boolean
objective cutoff, Klause combines the constraints as inequalities. Two rows are added so
that a variable cancels, and because all coefficients are whole numbers the result can be
divided and rounded: `3a + 3b + 3c >= 4` becomes `a + b + c >= 2`. The learned row can
state in one line what would take many clauses. If the combination does not work out, or
would become too expensive, the ordinary clause is learned.

The method is on by default for pure Boolean models. Conflicts that walk only through
clauses skip it, since combining clauses as inequalities would derive the same clause more
slowly.

### Integer rows

The same idea extends to integers, and to models that mix integers with Booleans. From
`x - z >= 3` and `y + z >= 10` follows `x + y >= 13`. As clauses, that is a separate
statement for every way to divide 13 between `x` and `y`.

Combining integer rows during conflict analysis is harder than in the Boolean case. The
result must still be violated by the current bounds, otherwise it says nothing about this
conflict, and rounding easily loses that property. Coefficients can grow with every step.
When the exact combination gets too large, Klause divides one of the rows first and
accepts a slightly weaker result. A learned integer row is stored together with the clause
from the same conflict, as each may prune where the other does not.

Integer row learning is on by default for models with integer variables, across both
complete search and mixed portfolios, while pure Boolean models use pseudo-Boolean rows
instead. Conflicts that cannot combine linear reasons, or that exceed their per-conflict
allowance, fall back to the clause alone. When repeated conflicts admit no integer rows,
Klause backs off and probes only at widening intervals, resuming immediately if a probe
admits a row.

## Dedicated and shared clause engines

If every constraint is a clause — including pseudo-Boolean models whose unit-weight sums
rewrite into clauses — there are no domains to maintain, no global propagators to wake
and no integer facts to name. Klause detects this and uses a dedicated engine that does
only one thing, propagating clauses, in compact arrays that all workers read from. It
shares conflict analysis with the general engine, so the difference is one of speed and
memory.

Weighted MaxSAT problems qualify too. The bound on total cost is checked alongside clause
propagation and can seed pseudo-Boolean learning, so the dedicated engine also stores and
propagates learned pseudo-Boolean rows over its compact clause store.

In models with integer domains or global constraints, learned clauses over both Booleans
and lazy integer atoms run in a flat two-watched-literal store with inline blocker literals
alongside the domain propagators. Clauses drain along the shared trail before more expensive
global propagators fire, and supply their explanations directly from the clause slabs without
per-clause propagator objects.

Open-theory search, incremental SMT sessions and polynomial real search run their Boolean
layer on a unified flat-array two-watched-literal core with blocker literals, recursive
clause minimization, tiered activity scoring (keeping original Booleans ahead of
dynamically introduced theory atoms), phase saving, adaptive restarts and a shared
clause-exchange bridge. That keeps clause learning uniform across theories without
reimplementing the search core in each one.

## Conflicts from elsewhere

A dead end can also come from the LP or from an arithmetic theory. When the LP at a node
has no solution, its proof is a combination of rows and variable bounds. The bounds in
that proof are ordinary facts on the trail, so their negations form a clause. In the pump
example with real-valued flows, the LP reaches the verdict that propagation reached above,
and the bound it blames is `a = 0`.

Theories explain their conflicts in the same currency. A cycle in a set of difference
constraints, for example, is explained by the decisions that switched on its edges. All of
these go through the same analysis, so a clause can combine a scheduling argument, an LP
bound and an arithmetic contradiction without any of the three knowing about the others.

Sometimes an explanation cannot be put into the shared vocabulary. The search then takes
back one decision and moves on, which is slower but still sound. A partial explanation is
never used, because a clause with a missing premise would forbid too much.

## What a learned fact may be used for

A learned constraint is as general as its premises. Keeping track of that is what allows
facts to be reused safely.

**Always true.** What was derived from the model alone holds everywhere. It survives
restarts and backtracking, and other workers on the same model can use it.

**True under assumptions.** A query such as "is there a plan without pump B" starts from
an assumption. Assumptions are treated as decisions, so they appear in the learned clauses
as premises. The clauses remain valid after the assumption is gone, which lets an
[incremental session](12-budgets-and-sessions.md) keep its learning between queries.

**True below the cutoff.** During optimization, the demand for a better solution is one of
the constraints. Clauses that depend on it may exclude feasible plans, but only ones no
better than a solution already in hand. They can be exchanged between workers minimizing
the same objective, as long as nobody mistakes the final "no more solutions" for "no
solutions".

**True in one neighborhood.** [Large neighborhood search](07-local-search.md) fixes most
variables and searches over the rest, again and again. Here Klause leaves the fixed
variables out of the learned clauses. The clauses stay short, but they hold only for that
neighborhood, so they are discarded when it ends and never exported. Conflicts that depend
on the objective cutoff step back chronologically without learning, so a short repair keeps
cutoff propagation without explaining the cutoff row or filling the store with cutoff
clauses. The repair still imports globally valid peer clauses from the portfolio pool so
it avoids dead ends already ruled out elsewhere.

Of these learned facts, short tightly linked clauses and pseudo-Boolean rows travel
between backtracking, branch-and-bound, core-guided (restricted to original Booleans) and
open-theory workers; longer tightly linked pseudo-Boolean rows can also contribute a short
implied clause from their heaviest terms. Workers flush newly learned clauses on
cooperative pauses as well as at restarts. Integer rows stay in the session that derived
them. [Chapter 13](13-portfolio.md) describes the exchange.

## Forgetting

Every learned constraint must be watched and propagated, so keeping all of them would
eventually slow the search to a crawl. Most are never useful again. The question is which
ones to drop.

A good predictor is the number of different decision levels a clause touches when it is
learned (Audemard and Simon 2009). A clause that spans two levels links decisions tightly
and will fire often. One that spans thirty needs thirty separate things to go wrong. When a
learned clause participates in a later conflict, its current level count is recomputed and
lowered whenever it tightens, allowing useful clauses to climb into a stronger group. The
clause-learning engines — both the finite search and the shared theory core — sort clauses
into three groups:

| Group | Levels touched | Treatment |
|---|---|---|
| Core | up to 2 | Kept |
| Middle | up to 6 | Kept while in use |
| Local | more than 6 | Dropped first, promoted if used in a conflict |

Workers with a limited store clean it in passes counted in conflicts, whose spacing
increases, so the store can grow slowly as the search gets deeper into the problem. A pass
drops most of the local clauses that went unused since the previous one, worst first, long
before the store reaches its limit: a store left to fill up makes every step pay for
watching clauses that stop helping. The limit is a ceiling, and a restart over it cleans
as well. Both finite engines and the shared theory core follow this tiered retention
schedule. The pure SAT engine runs clause cleaning only once the search is back at the
root, where the trail holds no reasons a learned clause could be supplying; its learned
pseudo-Boolean rows can be retired at any level while keeping every row that serves as a
trail reason, and compacted at the root. The SAT-style and conflict-driven workers have a
limited store; the other tree-search workers have none and never clean.

Whatever the policy says, a clause that currently serves as the reason for something on
the trail has to stay, since a later conflict may need to walk through it. When
such clauses alone exceed the limit, the store stays above it until the search backs up.

Learning itself also has a budget. Combining rows with large coefficients can cost more
than the search it saves, so each conflict has an allowance of work for it. When that runs
out the clause is used, and the search continues.

---

Previous: [5. Search and propagation](05-search.md) · [Contents](README.md) · Next: [7. Local search](07-local-search.md)
