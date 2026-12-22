# 12. Local search

Local search changes assignments to reduce constraint violations and improve an
objective. Incremental scores guide moves; maintained definitions keep functional
outputs consistent. Before publication a zero-violation candidate passes
[source validation](08-presolve-reductions.md#source-witness-validation) of the relations the walk
cannot score and arithmetic completion. Unsuccessful search supplies no
refutation or optimum proof.
Root propagation over the declared finite domains can prove infeasibility before
the walk starts. Satisfaction and optimization retain that proof even in a pure
local-search portfolio. FlatZinc float sources retain original real relations
under the declared tolerance or exactly; unsupported source operations remain undecided.

Optional phase timing partitions active preparation, seeding, selection,
application, publication and other time. Publication includes synchronous offers
to the incumbent exchange, including deferred checks at a portfolio query
boundary. Pauses in the result consumer
remain outside active time.
Scoring and residual telemetry observe selection interruption and representative
violated factors. Residual capture does not confer source authority.

This chapter describes strategies, preparation and definitions.
[Neighborhoods and restarts](13-neighborhoods.md) covers scoring probes, structured
moves and continuous completion. Sessions and containing resources follow
[chapter 6](06-sessions.md).

## The walk

A run holds one complete assignment of the working model and repeats one loop:

1. **Generate.** Move sources propose candidate moves for the current assignment.
   A move is a primitive `BoolFlip`, `IntSet` or `RealSet`, or a `Compound` of
   primitives applied as one transition.
2. **Score.** Each candidate is graded by the change it would cause in the
   model's violation, and at feasibility in its objective.
3. **Select.** Tabu, configuration checking and an acceptance rule choose one
   candidate, or none.
4. **Apply.** The chosen move is committed; maintained definitions recompute
   their outputs and every affected factor reconciles its score.
5. **Restart.** When the walk stalls, a restart policy perturbs or replaces the
   assignment.

Each factor contributes an `Invariant`: a maintained constraint with a graded
**violation degree**, zero when satisfied and growing with the distance from
satisfaction. The hard cost is the sum of those degrees, not a count of violated
factors, so tight arithmetic and global constraints give the walk a gradient. A
candidate's `deltaIf*` result must equal the exact degree change the move would
cause; committed moves reconcile cost and violated membership from the exact
post-move degrees. The immutable invariant projection is shared; mutable payloads,
the assignment, weights and random state belong to each `LocalSearchState`. Its
`LocalSearchProbe` owns reversible scoring and restoration through the same
primitive mutation paths as committed moves. Sparse automata reuse two distance
layers and their active state lists within one search state. Every evaluation
starts from the initial automaton state, including after interrupted scoring.

Optimization uses two phases. While the hard cost is positive, the walk fights for
feasibility. At zero cost it descends on the objective, either through the
strategy's own feasibility-preserving moves or, for violation-native strategies, by
treating an `objective ≤ incumbent` ratchet as one more constraint. Every strategy
therefore optimizes a linear objective; a satisfaction model ends at its first
feasible point. The ratchet is a linear row, so a violation-native descent rejects an
objective known only by its score with an `IllegalArgumentException`.

### Scored objectives

`LocalSearchSolver` and `LocalSearchSession` take any `Objective` through the calls that take a
linear one, and a session keeps its learned weights and scope across both. An `Objective`
known only by its score guides the feasible phase through the score of the point each
candidate reaches. An `IncrementalObjective` supplies that change exactly; a
`BatchObjective` scores the candidates one scan holds in chunks of at most its limit;
any other objective scores them one at a time as the acceptance rule asks. Candidates that
break a constraint are not scored, and a candidate's score is kept until the assignment changes.

These scores never leave the walk. Strict descent confirms a batch improvement with the
scalar score, and an incumbent carries the scalar score of its completed sample. A point the
objective refuses to admit, or scores as non-finite, is not published. The walk may stand on
it, restart from the best refused point below the incumbent, and step from it to the best
admitted neighbour.

Continuous columns the score can depend on take a share of the same proposal window. A picked
column moves along a line whose ends are its bounds and one breakpoint per linear row, at both
ends and at geometrically shrinking steps between them; an open side is stepped relative to the
column's magnitude. Equations carry along the columns they determine. They are the linear
rows that fix their sum at the current discrete assignment and the products, powers, absolute
values, extrema and selections that compute a real. Sparse elimination solves each connected
group of them, preferring to determine columns the score does not read, and repeats only when an
activator or a slope changes. A step along a curved equation is corrected back onto it.

When a limit stops the line at once, there are two ways past it. If a column the score does not
read shares the limit, one LP per side and assignment finds how far the picked column goes with the
other scored columns fixed, and the steps follow the segment to that optimum. Otherwise other
columns are turned against the limit, and against each further limit met, so the move slides along
the rows. One line per pick mixes the visited columns with random weights. Every step is a
candidate: a relation the line does not follow can still reject it, and the held completion decides
the point. The LP is a float LP under a feasibility tolerance and exact otherwise; one that
decides nothing proposes nothing on that side. Its work spends the walk's moves.

A scored run completes its own candidates when the model has continuous columns and the caller
configured no completion; every other run then declines the model. Its restarts draw those columns
inside their bounds, and its anchors, crossovers and perturbations carry them. A point the
completion moved is valued again before it is compared, refused or retained as an anchor. Moved
points that do not beat the incumbent spend the resample allowance, so the walk restarts instead of
repeating the move its completion undoes. See
[continuous candidate completion](13-neighborhoods.md#continuous-candidate-completion).

## Strategies and moves

`SourceDrivenStrategy` collects, scores and filters candidates, then delegates the
choice to acceptance. A recipe combines move sources, scoring, acceptance and
schedule with tabu, configuration checking and optional perturbation.

### Move sources

A `MoveSource` reads the state and pushes candidates into a caller-owned
`MoveSink`; it never mutates the assignment. Sources are deterministic given the
state's random generator, and fill a reused sink without allocating per-move
objects for primitives. Each declares a **phase** and a **pool**:

- The phase says when the driver consults it: only while infeasible, only at
  feasibility, or in either phase.
- The pool says how its moves compete. Noise-eligible moves can be taken by a
  random or noise draw. Score-only moves are coordinated multi-variable escapes,
  which a random draw would turn into destructive perturbations, so they are
  selected only by score.

`MoveSourceCatalog` names the shared sources:

| Source | Moves |
|---|---|
| `violated` | Repair suggestions from sampled violated factors' invariants |
| `structured`, `elected` | Moves that keep a satisfied factor satisfied (for example a sum-preserving pair shift); `elected` samples the elected structural globals |
| `objective` | Steps on objective decision variables in their improving direction, or in both directions for a scored objective, whose continuous columns it moves too; feasible phase only |
| `frontier` | Adjacent-value steps and flips on variables of factors neighbouring a violated factor |
| `argmin` | Jumps of hot-spot Boolean, integer and continuous variables to their weighted-violation argmin, using exact linear breakpoints on wide, open and real coordinates |
| `pair-swap` | Random Boolean or integer pair exchanges for feasible objective descent; score-only |
| `partition-relocations` | Relocations within a first-occurrence partition, with canonical relabeling; score-only |
| `stall-swaps` | Value exchanges between same-shaped integer variables during the feasibility fight; score-only |

Each configured source carries a per-pick candidate cap and an enable gate. The schedule
axis gates the plateau-escape sources on its stall signal.

Every source closes its candidates through the ordinary move sink, which applies
pin, definition and implicit-owner filters. A compound touching a pin is rejected
whole; parts on defined or foreign-owned coordinates are dropped. The driver filters
and scores primitive sink entries directly without boxing candidates, materializing
only the selected move. An optional tally observes compound filtering and commitment
without changing proposals.

### Scoring

The scoring axis values a candidate, lower being better:

- **Weighted** sums each affected factor's degree change times its learned weight.
  The weights form the gradient constraint-based local search uses to learn which
  constraints resist repair.
- **Raw** uses the unweighted degree change.
- **Break** counts the satisfied factors a move would break, the focused signal of
  the WalkSAT and probSAT family, with the shaped objective folded in.

`CostShaping` decides how the objective enters the score. The default
`FeasibilityFirst` ignores the objective until the hard cost reaches zero. Linear
shaping mixes a scaled objective in from the start so descent can pass through
slightly infeasible neighbours, and saturating shaping caps the violation
contribution. Shaping steers descent only; best-feasible tracking and publication
are unchanged.

### Acceptance

The acceptance rule chooses from the noise-eligible and score-only pools:

| Rule | Choice |
|---|---|
| `Greedy` | Lowest score over both pools, ties broken uniformly |
| `GreedyDescent` | As greedy, but only a strictly improving move; otherwise none, so the engine restarts |
| `WalkSatNoise` | With probability *noise* a uniform noise-pool move, otherwise greedy |
| `ProbSat` | Roulette over the noise pool weighted by `(eps + score + shift)^(-cb)` |
| `Metropolis` | First noise-pool candidate passing the Metropolis test at the schedule's temperature |

Stochastic rules draw only from the noise pool and fall back to the deterministic
best of the score-only pool. A strategy also declares how it conducts the feasible
phase: `SelfOwned` strategies descend through their own picks, while
`RatchetAsConstraint` strategies are violation-native and receive the objective
ratchet described in the [overview](#the-walk).

### Schedules

The schedule axis bundles the tempo policies, all driven from one per-round
feedback snapshot:

- **Temperature** for Metropolis acceptance, with cooling, reheating and
  combinators.
- **Violation weights.** When the walk stalls, `WeightSchedule` bumps every
  violated factor's weight and optionally relaxes all weights toward their seeded
  baseline. CBLS escalates and then smooths with a probability; Feasibility Jump
  decays and then escalates on every bump.
- **Noise**, steered by a controller that raises it on stalls and lowers it on
  improvement, or by a bandit over bump-on-stall profiles.
- **Restart cadence**: fixed, Luby, stagnation-driven, anchored perturbation of the
  best assignment, or iterated local search over a population of feasible basin anchors.
  Learned weights survive restarts; the assignment, tabu clock and
  configuration-checking flags reset.

Stall schedules and diversification hooks measure progress across engine steps.
Weight and plateau schedules can recognize fractional repair progress at equal
integer cost, while kicks require a strict integer-cost drop.

### Tabu and configuration checking

`TabuFilter` removes moves whose variable changed within the tenure; a compound is
tabu if any part is. When every candidate is tabu, the default aspiration drops the
filter to keep the walk live. The improving aspiration also admits a tabu move that
lowers violations, or at feasibility one that strictly improves the objective
without breaking anything. Tenure can be constant, drawn from a random band, or grow
with the step count. The tabu clock advances once per committed move that changes a
coordinate; compound parts share that value, and scoring probes consume no tenure.

Configuration checking restricts candidates to variables whose neighbourhood
changed since their last flip, falling back to the full pool when every candidate
is blocked.

### Named recipes

A `LocalSearchRecipe` pairs a strategy for the feasibility fight with an optional
second strategy for the optimize phase, plus switches for per-move invariant
maintenance and implicit seeding on restart. The portfolio wraps one recipe per arm.

| Recipe | Sources | Scoring | Acceptance | Schedule |
|---|---|---|---|---|
| CBLS | Violated repairs; structured and objective moves at feasibility; elected globals; stall-gated frontier and escapes | Weighted | WalkSAT noise, raised while stalled | Weight bump and smoothing, stall signal, targeted kick |
| Feasibility Jump | `argmin` | Weighted | Greedy | Weight decay and bump, random hot-spot kick |
| WalkSAT | One sampled violated factor | Break | WalkSAT noise, optionally adaptive | Optional noise controller |
| probSAT | One sampled violated factor | Break | probSAT roulette | Optional adaptive or bandit break exponent |
| Simulated annealing | One sampled violated factor | Break | Metropolis | Temperature |

CBLS samples its sources, so a pick with no improving move at feasibility is
usually a missed draw rather than a local optimum; it resamples a bounded number
of times before restarting. Axis edits rewrite one axis of a curated recipe
consistently across both phases.

## Preparation and definitions

A run prepares an invariant projection, an initial assignment and a definition
network. Maintained outputs follow their inputs; inverse repairs turn requests on
those outputs into admissible searched-coordinate moves.

### Projections and preparation

The immutable local-search projection is prepared on demand and reused across
draws; mixed-pool arms over the same model share it, including ALNS's inner local
search. Cancellation pauses the shared cursor between batches. A throw during a
batch ends projection preparation and active callers receive the original failure.
Each variable's occurrence index lists each active factor once, so a move
updates every invariant reading the coordinate exactly once. Assignments, random
generators, weights and invariant payloads belong to each live state.

The objective ratchet is a private scoring factor. With built-in propagation it
shares the prepared root domains and deductions under a fresh factor selection
for the overlay. Built-in scoring over the same move domains also shares source
invariants and occurrence rows. The overlay appends its private scorer and extends
only the rows for coordinates with objective terms. A custom propagation provider
retains its root propagation path.

Wide scheduling horizons use event-based Cumulative grading, while dense profiles
also supply timeline-based relocation moves. Search windows bound candidate
generation and supply no source refutation.

Scoring uses indexed or incremental paths for extensional factors, Boolean objectives
and signed Boolean aggregates where supported. Other paths retain complete grading.
Each invariant must substitute a changed coordinate into all its occurrences, and
worker-private payloads reconcile the resulting degree.

Read-only extensional scoring and repair scans poll for interruption without
changing the committed assignment. Reversible compound probes restore their
saved coordinates before returning.

Retained runs apply extensional integer moves through a private operation cursor.
Table postings and interval scans, MDD distance layers, factor reconciliation and
maintained definition outputs advance between cancellation checks. A suspended
operation owns the assignment exclusively, retains its selected move, and supplies
no candidate or committed-move count until all payloads, degrees and definitions
agree. Closing the run discards its cursor and private state. Other invariant kinds,
allocations and individual definition evaluations remain cooperative atomic work.

Preparation is resumable across slices, including assignment initialization,
seeding, definition construction and factor payloads. A suspension draws no extra
random values and repeats no completed work. Partial state stays private until
all factors are scored and the initial greedy pass completes. Shared indexes are
published only when complete. Preparation consumes time but no move allowance.
Individual allocations and factor visits stay atomic.
[Portfolio preparation revisits](15-portfolio-scheduling.md#preparation-revisits)
admit every initial sibling before extra visits.

### Initialization and implicit table moves

`GreedyInit` makes a single cost-nonincreasing pass over admissible coordinates
for a low-violation start.

Implicit seeding gives elected structural globals a satisfying start. Implicit table
moves select values from a support row intersected with root domains; frozen
coordinates keep their values and an unreachable row produces no partial move.
Tables reading defined integers decline implicit seeding, because a definition could
rewrite them outside the chosen row. Built-in random restarts apply implicit seeding
and the definition sweep before costs are initialized.

An owned AllDifferent's swaps and rotations keep its occupied value set.

### Source definition materialization

Definitions come from two places. A source can supply neutral `DefinitionHint`
relations, as FlatZinc and XCSP3 do through `SourceSetup`, and the consumer can
infer native definitions from its working factors. Without hints, absolute-value,
product, power, quotient and remainder outputs are still maintained.

`PortfolioBuilder` requests the view only after composing the actual local-search or
ALNS configurations, so a complete-only pool never builds it. Each worker constructs
its own invariant network. Original coordinates map through the retained source plan
and [presolve hint mapping](07-presolve.md#guarantees-and-source-mappings), which
admits exact alias and affine reconstruction where supported. Construction spends the
containing allowance, cancellation discards the whole view, and a declined view
keeps ordinary heuristic execution.

When no move sweep survives, a functional, self-owned recipe over an explicitly
lowered WCNF model can use the complete Boolean cost sweep captured with its objective.
The worker builds its network through ordinary resumable initialization; complete
grading and the canonical objective still admit incumbents. Existing move sweeps,
other source formats, canonical guidance, ratcheted recipes and
recipes without per-move invariants retain their selected definition view.

Competing, cyclic and cycle-dependent outputs remain searched. Source bounds decide
when signed-word kernels are safe; wider intermediates use exact evaluation.
`functionalObjective(LinearObjective)` indexes the reachable definitions in their
existing order and retains the sweep nodes for evaluation. This optional gradient
view agrees with the canonical objective at every feasible assignment. Source
factors stay enforced, and hints grant no feasibility or proof authority.
Live-network scoring reads the canonical terms after the complete maintained probe,
including output-domain clamping.

The [weighted-clause source](04-finite-formats.md#wcnf) shares one soft-clause
occurrence index across local workers. Each worker tracks the exact cost of its
current assignment. Exact cost orders incumbents when floating scores coincide.

Experimental channel views can leave admitted Boolean-value, Element-value or
predicate outputs searched while retaining the other nodes in dependency order.
Removing a definition adds no inverse and relaxes no source relation. An inconsistent
searched output has a maintained counterpart only when the complete source assignment
survives reconstruction unchanged.
Native inverse-assignment role views retain both source arrays, their domains and
index offsets, and transpose the sides read by the existing repair and swap kernel.
Aliased arrays and competing native channels decline this view.

### Definitions and repairs

A maintained definition is a one-way node: when its inputs move, the network
recomputes the output in topological order. Defined outputs are not searched, and
independent constraints on a defined output still contribute violations. Requests
to change a maintained output become inverse repairs that change admissible searched
inputs; every target must lie in its root domain and pass pin, frozen and
implicit-owner filters, and the complete move is graded before acceptance.

| Definition | Inverse repair |
|---|---|
| Absolute value | Magnitude or either operand sign |
| Integer power | Every admissible exact signed root |
| Min/max | Affine input repairs and bounds on non-witness operands |
| Boolean fold | Signed source through unit folds; witness input or bounded joint compound over multi-input folds |
| Comparison / membership | Linear comparison and set-membership predicates into searched integer inputs |
| DivMod | Correlated quotient/remainder, reconstructed dividend or exact divisor repair |
| Element | Selected cell or matching index, with bounded alternatives |
| Affine | One/two-input inverse with unit output coefficient; single repairs before bounded joint moves |

Inverse repair has bounded search effort and declines unsupported inverses without
stopping the scan. Each state owns its definition traversal and evaluation caches.
Coordinate changes invalidate affected evaluations, including on probe restoration.
Blocked outputs stay pending under live assumptions, and external writes require
reconciliation before scoring.

`LocalSearchState.inspectMove` exposes the ordinary reversible probe for explicit
diagnostic consumers. It captures the candidate assignment, maintained outputs
and objective delta, then restores the committed state and activity.
It consumes no random values; assignment copies are charged to the
caller. Inspection supplies neither source validation nor proof authority.

Boolean-only clause models close native proposals under clause implications before
ranking. Conflicts reject the whole proposal. Closures are heuristic proposals.
Every clause and pin is kept for full grading.

Retained Boolean clause walks with definition repairs charge candidate-factor,
objective and implication inspections to
their [slice allowance](06-sessions.md#decisions-moves-and-slices). A completed choice
can pause the walk before its native instruction grant ends, retaining the assignment
and paying any atomic overspend from later slices. Optional phase diagnostics include
the cumulative inspection visits and their Boolean repair-graph subset. Both
operation kinds retain fractional charges across slices under their separate prices.

### Maintained literal channels

A literal channel links a Boolean indicator to a unary predicate over an integer,
such as `b ⇔ x = 3`. Inference derives one only from a unique unit equality,
disequality or ordered comparison whose other Boolean occurrences are channels.
Mixed integer and Boolean definitions are ordered together; competing or cyclic
outputs stay searched, and diversification kicks never flip maintained outputs.

Repairs into a channel change an admissible Boolean input or backsolve the predicate
into a searched integer, rounding ordered inverses toward the requested truth
through domain holes. Clause, cardinality and weighted Boolean-row repairs backsolve
through integer inputs the same way. Pinned and implicitly owned outputs are not
rewritten; their definition factors keep any resulting violation.

### Coordinated channels and tuple moves

Value-driven moves carry equality indicator flips through connected unit equality
channels, so a single `IntSet` moves its indicators with it; repeated flips are read
by their final parity. The driving move holds the first pin. Further pins
and move parts allocate their own containers independently.

Violated Table rows also offer joint tuple repairs, reconciled with affected linear
equalities through the ordinary repair sink. Protected table coordinates preserve
the chosen support row.

---

Previous: [11. Search policies and completion](11-search-policies.md) · [Contents](README.md) · Next: [13. Neighborhoods and restarts](13-neighborhoods.md)
