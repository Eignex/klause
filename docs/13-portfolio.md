# 13. The portfolio

Solving methods for hard combinatorial problems have heavy-tailed running times. A
strategy that settles one scheduling instance in a second may run for hours on the next,
and nobody can reliably tell which in advance. The practical answer is to run several
different strategies and let them help each other. Even on one core, dividing time between
methods that fail on different problems usually beats betting everything on one.

The portfolio is the part of Klause that does this. It chooses a team of workers for the
model, divides effort between them, passes discoveries around and decides when the
combined result is an answer.

## The workers

Workers come from three families.

- **Backtracking workers** search completely, in the sense of [chapter 5](05-search.md).
  They differ in how much they rely on learning, on LP bounds, or on a particular
  branching order. They are the ones that can prove things.
- **Local search workers** walk through complete assignments ([chapter
  7](07-local-search.md)). They tend to find solutions quickly.
- **Large neighborhood search** alternates between the two. It fixes most of a good
  solution and searches the rest thoroughly.

The portfolio chooses how a complete worker keeps its unexplored branches and which
theories it consults at a node. A finite worker can trail decisions in place or revisit
the most promising open bound. An arithmetic worker can ask a relaxation for a point
and check it against the original equations. The same search loop advances these
workers, so a pause leaves the unfinished branch available for the next turn.

## Choosing a team

More variety is not free. On a single core each extra worker takes time from the others,
and a worker that suits no part of the problem only delays the first solution. The default
team for one core has six members, five for a linear mixed-integer or pseudo-Boolean
optimization problem, four for a pseudo-Boolean satisfaction or clausal optimization
problem, two for a pure satisfiability problem, and one for a pure continuous
problem. What matters most is that they cover different jobs.

| Role | What it contributes |
|---|---|
| First solution | Local search that heads straight for feasibility |
| Learning proof | Conflict-driven search, the most likely to finish a proof on logical problems |
| LP bounding | Search guided and pruned by the linear relaxation |
| Objective cores | Raises the lower bound by showing which costs are unavoidable |
| Selector diversity | A different branching order, including the one the model author suggested |
| Neighborhood improvement | Turns a good solution into a better one |

The model's structure decides which roles are needed. Bounding with an LP makes sense only
when the relaxation says something. Core-based reasoning needs costs on Boolean choices and
is omitted on linear mixed-integer and pseudo-Boolean models whose LP relaxation already covers
the whole model. Pseudo-Boolean models pair a cutting-planes worker with a pure clause-learning
worker, and pure continuous problems use a single dedicated LP arm even when multiple cores are
available. A model that comes with its own search instructions gets a worker that follows
them. Each needed role is filled by the best suited worker, a role can be needed twice,
and any remaining places go to the highest ranked workers left.

The order counts too. For a satisfaction problem, local search goes first because its
first solution ends the run. For clausal optimization, the core worker goes first and retains
half of the single-core schedule alongside conflict-driven search, Boolean local search, and
neighborhood improvement. For linear mixed-integer optimization, the LP-bounded complete worker
goes first and normally keeps at least half the schedule. Before the first solution the scheduler
allows startup probe work and lends that reservation to a complete worker without LP if
an opening relaxation stalls past its probe allowance, or if completed relaxations spend
at least a turn per solve without fixings, pruning, peer-used cuts or bounds, or reward.
Conversely, once the reserved LP worker proves LP progress and stays responsive on a single
core, its pre-incumbent share rises to the complement of the backup complete-peer floor and
the active local-search feasibility floor, and discretionary complete-search turns go to the LP
worker so its reservation does not cap a productive branch-and-bound feasibility descent before
the first witness (while actively descending local search keeps its feasibility floor). The LP worker still gets regular turns and regains its share as soon as it helps; on
pure integer models, sustained zero-reward, zero-prune turns alongside a complete peer
eventually retire the LP worker and free its share.
For other optimization models,
conflict-driven and LP-bounded complete workers go before local search so easy optima settle
without waiting on heuristic walks and the relaxation can publish a root point and dual bound
early; neighborhood search joins once an incumbent exists. Workers are built
lazily when a lane first claims them, so heuristic hints and unused standby workers do not
delay complete search on either one core or several. On a single core, the opening worker starts alone: its one-time preparation does
not count against its initial window, and it stays on the core through a short fast-start grace
window that extends while it makes rapid progress. If the problem is still open afterwards, the
remaining cold workers wake one at a time, interleaved with turns among the already-warm workers,
so near-complete solves do not pay upfront preparation for every arm in the roster.

Callers can replace the team with a named preset or a single strategy, and an explicit
choice is respected as given.

In exact nonlinear integer satisfaction, one complete worker can use several cores even
when it runs alone. In a mixed team it draws helpers from the same pool as local and
neighborhood search. All branches spend the complete worker’s allowance. A helper that
finishes a branch can take another without starting a second copy of the root.

## Dividing the effort

When there is a core for every worker, homogeneous teams run straight through on dedicated
cores, while mixed teams with LP bounding or heuristic workers still take turns so
unproductive LP lanes can retire (and a standby complete worker can backfill the freed
lane) and stalled heuristic lanes can retire rather than contending with surviving proof
search. Except for pure continuous
models, the default team has at least six workers, and two more than the core count beyond
four cores. They take short turns, and each worker pauses at the end of its turn with its
state intact. Turns start small so everyone gets an early chance, then grow to let searches
go deeper. Each turn ends when it runs out of time or work; in timed runs, mature non-LP complete-search resumption
turns scale their work allowance from their measured pace (up to a bounded multiple of the default slice cap) to
fill their time slice so fast proof workers do not fragment into tiny work-capped segments, while early-phase,
unproved LP, and spatial branch-and-bound arms stay on the work ladder. When a timed run includes local
search or neighborhood search, a stalled heuristic turn gets at most the time the
least-served live peer has had in total, with room for a short probe, while a
productive turn can use a fraction of the remaining allowance proportional to its
last reward. When several local searches compete, the scheduler also uses each
walk’s latest cost per move to estimate how long the fastest active walk needs for
the next work allowance. Before
the first solution, only a new team record earns shared credit for reducing
violation. A walk with just one peer ahead can still earn a longer next turn
by reducing its own best violation. The fraction it removes earns the same
fraction of the remaining turn. For both walks the turn stays within the
time the fastest walk has had, with room for a probe.

A walk that removes at least as much violation as remains could reach a
solution in one more turn at the same pace. It gets the next local search
turn if the other available walks have had more time between them. To keep
that priority, the walk must make another such advance.

Choosing who goes next is a bandit problem: spend turns on what has worked, but keep
checking whether something else has started to work better. Klause uses Thompson sampling
in two steps. It first draws a family and then a worker within it, so a family does not
gain influence by having more members (before a first solution exists, complete-search
workers within their family are picked by least elapsed effort — elapsed time in timed
runs, work in reproducible runs — except when a single-core reserved LP worker has proved
active LP progress and its non-LP peers have met their backup floor).

The reward measures progress per unit of work. When a timed run includes local
search or neighborhood search, the pool compares progress per second instead, and every
arm's turn carries an observation weight equal to the fraction of its full timed turn it
spent.
Each arm contributes at most one observation per turn so an uninterruptible overshoot
cannot erase peer evidence. Reproducible runs keep both rates and turns in work units.
Workers also earn credit when others use their learned clauses, cuts or bounds. Old
evidence fades, since what helps before the first solution is often useless after it.

A pure bandit has a blind spot. A complete search that is halfway through a proof shows no
progress at all until the moment it finishes. Judged by visible results, it would be
starved exactly when it matters. The scheduler therefore works with guarantees first and
rewards second:

- Every worker gets an initial turn once it wakes, with cold arms staggered onto the core after the
  opening worker's fast start on a single core.
- A model may bring a search of its own, as an SMT-LIB script does with its
  [session](03-formats.md#smt-lib). That search settles many scripts quickly or not at all, so it
  goes first and is held to a far smaller share afterwards. An SMT session has its first turn before
  the other workers exist, and that turn counts. Whenever the search is ahead of its share it waits,
  unless no other worker can use the turn. While the best solution so far is its own, it is not held
  back and competes by reward like the others.
- Until there is a first solution, complete search keeps a minimum share of the time.
- Once there is a solution, each complete search that never restarts is guaranteed its
  share of the proof budget since the last improvement, starting at half and growing as
  stalled heuristic search tapers, divided across the active complete proof workers. Most
  of the standard workers do restart, and compete by reward instead.
- When complete proof workers are available and local or neighborhood search runs several
  consecutive turns without improving the best solution (or, before a first solution, without
  lowering its own constraint violation), stalled heuristic arms taper geometrically toward a
  small combined floor so complete search receives the bulk of remaining optimality and
  refutation time, while any walk still reducing its own violation remains untapered. Before a
  first solution, a walk that has substantially reduced constraint violation and continues
  making progress keeps a guaranteed feasibility floor so near-feasible walks are not
  starved by backtrack internal learning rewards, while stalled walks still taper cleanly
  for UNSAT proofs. Only heuristic progress (an improvement or lower violation from
  local or neighborhood search) resets the taper, so steady complete-search improvements do
  not restore stalled heuristics; conversely, a strongly reserved complete proof worker
  earning zero post-incumbent reward does not taper neighborhood search further, and lends
  its reservation down while an active heuristic is finding improvements until the complete
  worker earns post-incumbent reward or the heuristic stalls.
- Whatever remains is assigned by reward.

A heuristic worker that makes no headway for several turns may be restarted from a fresh
point, often the current best solution. Complete workers are left alone, because
rebuilding one discards its traversal, learned clauses, and search heuristics while
non-improving turns are advancing an optimality proof.

## Working together

```mermaid
flowchart LR
    LS[Local search] -->|solutions| P[("Pool:<br/>solutions, bounds, clauses, cuts")]
    LNS[Neighborhood search] -->|solutions| P
    CP["Complete search<br/>(learning, branch and bound)"] -->|"solutions, bounds, clauses, cuts"| P
    CORE[Core-guided search] -->|"solutions, bounds, clauses"| P
    P -->|"cutoffs, bounds, clauses, cuts"| C2[Complete workers]
    P -->|"incumbents, root LP, clauses"| H2[Heuristic workers]
```

The most valuable thing to share is the best solution. For a local search it is a new
starting point. For a complete search it is a cutoff, because everything at least as
expensive can now be pruned. In the plant example, a local search that stumbles on cost 23
lets the tree search discard every branch whose LP bound reaches 23. One proposes, the
other proves, and neither could finish as fast alone.

Complete workers — both conflict-driven and branch-and-bound — also exchange learned
clauses, short pseudo-Boolean rows, globally valid LP cuts, proved bounds on variables and
on the objective, and the root LP point. Core-guided workers share incumbents, lower bounds
and learned clauses over original Booleans (withholding clause exports once weight
hardening is active). Neighborhood repairs import a bounded set of globally valid unit clauses from the pool
while keeping neighborhood-local learning private. Clauses are kept to the short and
promising ones, because each import costs the receiver a little on every later step, and
workers flush new exports on cooperative slice pauses as well as at restarts.

### What may be shared

Sharing is where a portfolio can become unsound, since a fact that is true in one worker
may be false in another. Suppose a repair subproblem fixes pump B to be on, and learns
something under that condition. Handed to the others as a general truth, it could cut off
every solution where pump B is off.

Each worker is therefore bound to a description of the question it is answering: which
model, which objective, under which conditions. A bound or clause is imported only when it
was derived for the same question the receiver is answering. Solutions travel more freely,
because a solution of a more restricted problem is a solution of the general one.

Cutoffs need the same care. A complete search that exhausts its tree while pruning against
a shared cost of 23 has proved that nothing is cheaper than 23. Together with the solution
of cost 23, that settles optimality. Without a solution it would prove much less than
"infeasible", even though its tree is empty in both cases. The portfolio remembers which
cutoffs a search has relied on and draws only the conclusion that follows.

## Raising the floor with cores

One worker deserves separate mention because it approaches optimization from the opposite
side. Instead of finding solutions and improving them, it assumes that the heaviest
remaining costs are avoided and asks whether that is possible.

Usually it is not, and the refutation names a *core*: a set of costs that cannot all be
avoided. Suppose three penalties of 5, 4 and 7 form a core. At least one of them must be
paid, so the total is at least 4. That amount is moved into the lower bound, which leaves
1, 0 and 3 on the three penalties. On a clausal model the worker can try avoiding just
some of the costs in the same SAT session. If propagation alone refutes that attempt,
the smaller core suffices. A turn can end between probes. When the refinement budget
runs out, the worker keeps the smallest core it has proved.

The worker sets each core aside to look for disjoint ones. In the last weight band it
collects only those that propagation can prove before branching. Otherwise it could
spend the whole search ignoring costs shared with an earlier core. It installs a
counter for each core to charge for violations beyond the first, keeping learned
clauses across these updates.

When costs have different weights, the worker works from the largest weights down in
strata. A satisfiable stratum yields a feasible candidate whose cost can still sit above
the accumulated lower bound; that candidate tightens the best known solution and lets any
remaining penalty at least as large as the remaining gap be *hardened* to avoided. The
worker then lowers the weight threshold to bring in smaller penalties. Once the lowest
stratum is satisfied at the accumulated bound, or the hardened model itself becomes
unsatisfiable so no strictly cheaper solution can exist, the best solution is optimal.
Eligible models have no artificial cap on the number of active objective variables, and on
decomposed models the worker sums lower bounds across independent blocks.

The method excels when the optimum breaks only a few preferences, as in many MaxSAT
problems, and it can be hopeless when costs are spread thinly over many variables. On
clausal optimization models, the core worker runs from the start alongside Boolean local
search and complete search. On other mixed optimization models, it joins after there is a
first solution and receives an initial trial that extends whenever it completes productive
cores; Boolean problems with differing weights get an early trial.

## When the run ends

A run ends when a complete worker finishes a proof that covers the original question, when
the shared bound meets the best solution within the [optimality
tolerance](02-models.md#exact-and-approximate-meaning), when one solution is all that was
asked for, or when the budget is gone.

Workers may fail or step aside individually. If one cannot represent the model, hits an
error, or its linear relaxation produces no bound progress or pruning alongside another
complete worker, it retires and the others carry on — promoting a standby complete worker
when retiring the LP lane leaves an idle core on a multi-core run. Where the portfolio checks solutions itself — for
arithmetic theories, weighted MaxSAT and caller-scored objectives — or when any worker
fails an evidence or soundness check, that worker is quarantined and its later claims are
ignored. For ordinary finite models it relies on the worker's own propagation and checks.
If every worker retires without a conclusion, the result is the best solution found so
far, without a proof, or `UNKNOWN` if there is none. Either way the reason is given.

---

Previous: [12. Budgets and sessions](12-budgets-and-sessions.md) · [Contents](README.md) · Next: [14. Results and evidence](14-results.md)
