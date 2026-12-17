# 13. Neighborhoods and restarts

A local move can affect definition outputs and several factors. Scoring must grade
that whole transition and restore every probe. This chapter describes those checks,
structured global moves, arithmetic completion and the retained run owner.

## Scoring and probe restoration

A primitive move without definition readers is scored directly from its
invariants' `deltaIf*` results. Compounds without definition readers sum their
parts' linear objective contributions for distinct coordinates; repeated-coordinate
linear deltas use a probe of the final values.

Moves that feed definitions score the complete propagated assignment through a
reversible **probe**. Each state retains one `LocalSearchProbe`, which owns saved
coordinates, first-touch factor grades, scoring cancellation and the preparation,
application, reading and restoration phases. Assignment, payload and definition
updates stay in the state's shared mutation machinery. A probe applies all compound
inputs together, runs one definition pass over the affected cone, reads hard cost
and objective, then
restores the saved inputs and outputs directly. Feasible grading reads hard cost and
objective from the same probe, rejecting a hard violation before valuing the
objective. Probes record no activity or best-cost observations, and weighted probes
rescan only factors whose degrees change, in the order a full scan would use.
Cancellation between reconciled primitive edits or definition outputs restores the
saved coordinates before returning. A primitive probe edit and its restoration
remain atomic; read-only extensional scores poll within their scans.

A functional objective whose every cone definition is a node of the live network
scores as the linear form of its terms: the probe has already propagated the cone, so
its delta comes from the probed and restored term values. A gradient view built from
other definitions evaluates its cones after the probe against the committed value,
which the probe owner caches once per assignment change. Element-preserving
repairs read its saved selections, and Cumulative refinements compare saved and
probed fractional grades within the same lifecycle.

`ArgminJump` builds coordinated integer targets and maintained-Boolean inverse
repairs through the generic move sink before comparing their complete weighted
deltas. Each sampled coordinate contributes at most one strict improvement over
staying put. Small domains are enumerated; wider ones keep a sampled-target cap.

### Linear repairs

Linear repairs offer nearest-clamped targets in term order. Inequality repairs add
targets rounded through domain holes toward the requested truth, and reified repairs
keep body targets consistent with the retained or flipped indicator.

### Comparison clauses

Comparison-clause scores substitute a target into every matching literal and keep
the minimum saturated shortfall. Violated clauses offer admissible literal bounds as
well as neighbouring values, rounding toward the satisfying side of domain holes.

## Selected scoring projections

`ScoringProjectionProvider` selects a factor's invariant factory, scoring
participation and assignment-check authority from immutable factor data. The
factory receives the worker's move domains; built-in linear rows keep exact sums
when those domains can exceed the machine-integer range, and use compact signed-word
scoring when activity and deltas fit. A custom factory must preserve the source
relation at zero violation and supply consistent deltas for its advertised role.

An explicit inert score contributes no occurrences and needs an explicit reason; it
cannot claim an exact check, so an enforcing peer or separate source certification
must cover the factor. Unsupported scoring refuses construction, and returning
`NoInvariant` for a declared active role is rejected.

## Continuous arithmetic scores

Mixed `ExactLinear` rows scale their exact constants into a floating heuristic.
Each state owns a balanced tree of coefficient-value products. Single-coordinate
proposals replace one leaf and reduce its path without writing the tree; committed
moves and probe rollback rebuild that same path. Reinitialization rebuilds all
leaves after restarts or external writes. The fixed reduction order bounds work
to one coefficient and a logarithmic number of additions per proposal and avoids
history-dependent drift, so no periodic drift correction is needed by this score.
Its rounding can differ from a sequential row sum. Strict boundaries, reification
and integer indicators use the resulting activity; nonfinite enabled activities
remain violated. These degrees grant no source acceptance authority.

`ContinuousProduct`, real `Power`, `RealProduct` and `RealAbs` grade floating
assignments with native invariants while retaining their exact source relations.
Scores substitute every aliased role together, repairs respect declared real bounds
and keep both inverse signs, and nonfinite arithmetic never scores zero.
Finite-choice products also grade operand membership and guard truth and propose
the nearest declared operand. These scores are heuristic: zero violation requires
exact completion of the whole source relation in
[Completion, restarts and ownership](#continuous-candidate-completion).

## Board swap coverage

After a strict feasible descent's sampled pick misses, the reserved structural draw
cycles through every elected global from a random start. A selected AllDifferent board
retains its pair progress; other elected globals keep their ordinary structured proposals.
Each board starts at a random unordered pair and visits cyclic pair ranks
without repetition, using a random coprime stride to spread partial passes across ranks.
A pick keeps the ordinary limit of four proposals and 24
visits. Both inputs pass pin, definition, domain and proposing-owner filters before
the complete compound enters ordinary generated-move scoring and acceptance.

The live state retains its board and pair cursor across picks and suspended slices.
A cancelled selection restores ungraded pair progress. Assignment changes,
restarts, definition changes and ownership reseeding invalidate coverage.

Coverage uses the existing resample window and never delays its restart boundary.
Strict descent with a zero resample cap starts coverage directly.
An incomplete pass reports a feasible stall rather than a board local optimum.
Configuration filtering, non-improving tabu aspiration and partial continuous
completion also withhold that classification when they can hide an improvement.
ILS applies the same anchor acceptance rule to feasible stalls and completed
descents. Neither notification grants global proof authority.

## First-occurrence partition relocations

CBLS recognizes symmetry-marked FlatZinc running maxima over positive labels,
starting at zero and increasing by at most one at each position. The maxima
and their difference bounds still enforce first-occurrence order. Each move
relocates an equality class to an occupied group or creates a group, then
renumbers the groups in first-occurrence order. Repeated variables and unit
equalities move together.

Domain and pin checks apply to the final labels, prefix maxima and equality
channels. A compound sets searched outputs and lets maintained outputs follow
their definitions. Channel truth uses both final endpoints. Feasible CBLS
offers up to four such compounds in a pick and grades them against the full
model and objective before accepting a move.

## NValue neighborhoods

A satisfied NValue factor offers count-preserving coordinate moves and bounded
**value-class elimination**: remove one distinct value by moving every coordinate
holding it to surviving values its root domain admits, and reconcile the count for
the factor's mode. Frozen, maintained or foreign-owned coordinates and moves that
would change presence literals decline the whole class. Count-decreasing repairs use
the same operator when NValue is the only violation. Each call offers at most four
eliminations of at most 32 coordinates. An elimination usually breaks surrounding
constraints, so sampled eliminations are reconciled on a scratch assignment by
bounded repairs of clauses, parity, Element cells and channels, and only a complete
zero-violation proposal is offered.

## Circuit relocations

A full circuit proposes a relocation by reconnecting the predecessor of the
moved node, the insertion node, and the moved node. On finite optimization
models with guarded successor dependencies, the relocation can be completed in
private propagation state. The trial fixes the whole proposed tour under the
receiving assumptions and keeps integer coordinates owned by other factors. It
uses bounded finite choices on columns read by propagators to activate dependent
rows, then tries the resulting objective endpoint to tighten the envelope. The
resulting compound goes through ordinary move scoring, with maintained
definitions recomputed on application. Incumbent publication checks the full
witness.

## Cumulative neighborhoods

An integer move updates every task reading the coordinate as a start, duration or
demand, including aliases and coordinates shared with capacity, and deltas use the
final combined load. Overload start swaps filter on the joint profile change of
both coordinates. Dense profiles apply and restore the affected footprints. Wide
profiles grade at most 16 swaps with task events. A call offers up to four swaps
around the peak task and its partners.

Overload repair can also remove a conditional duration through its binary channel
or swap duration choices between task pairs, with per-worker cursors rotating the
starting task so early candidates cannot consume every call's budget. During
infeasibility, ranking adds a fraction below one grade unit per overloaded factor,
so moves that shrink an overload rank ahead at equal integer cost, and the weight
schedule treats a lower fraction as progress.

A satisfied resource with a dense profile offers compaction and reorder moves for
tasks of any duration.
Its latest-ending task and one sampled task move to the earliest start that every
Cumulative sharing the start coordinate admits, read from each timeline without the
task's own load. When a demand or presence is a defined channel of `x = v`, up to
three other values of `x` are tried with the start, so a task can change machine
and start in one move. The sampled task also swaps order with its successor, and up
to 32 tasks are left-justified in start order as one compound, each placed on the
timelines its predecessors already moved on. Each compound is replayed on every
timeline it reaches and kept only when none gains overload. Moves are declined when
their definitions recompute another scheduling coordinate or the start is shared
with a Diffn. Single moves and the block each stop after 32,768 timeline reads, and
a call offers at most four moves. An admitted move can reconcile up to two scalar
envelopes outside the resource, such as a makespan bound fed by task ends.

## Diffn neighborhoods

A satisfied Diffn layout offers up to four adjacency, boundary-compaction and paired
reorder or translation moves, alongside equal-footprint swaps. Relocations sample at
most eight rectangles and check at most 24 targets, reading aliased positions and
sizes at their final values and declining moves that affect more than eight
rectangles. Admitted relocations reconcile scalar envelopes as Cumulative moves do.
Geometry checks establish only the Diffn's own satisfaction; complete scoring covers
the rest.

## Anchored tours with time-dependent travel

Finite preparation recognizes an anchored successor and predecessor inverse with
strictly increasing positions and an objective at the return visit. It retains
the source tour coordinates across presolve. Mixed optimization uses a bounded
tour search to seed the incumbent. It constructs orders from travel costs and
repairs them by relocating one visit and completing the event times together.

For a fixed tour, the timing pass considers the earliest permitted departure
in each relevant time bucket. Waiting makes an earlier arrival dominate a
later one, even when travel gets faster in a later bucket. Completion observes
fixed event times, service-duration precedences and forbidden starts. The native
working search checks a completed timing against any additional factors before
the reconstructed point is checked against the original factors and exact
objective. The portfolio uses accepted points as incumbents and retains
responsibility for bounds and optimality.

## Completion, restarts and ownership

A candidate needs authoritative continuous values before publication. Completion and
restart state belong to the retained run.

### Continuous candidate completion

Finite moves change discrete coordinates; continuous coordinates are completed for
each finite candidate rather than searched. A finite projection uses
`CandidateCompletion` when the source requires arithmetic coordinates, even if its
assignment has no continuous buffer. The completion service checks the pinned
finite candidate against those constraints; a rejected or indeterminate candidate
cannot refute the source model. Completed samples carry authoritative coordinates
and source scope.

When all declarations are continuous, the first candidate requests completion
regardless of its floating score, since an exact rational solution need not have a
zero-violation floating representation. From an incumbent with a continuous
objective term, a pick admits at most two completion probes, and a finite move and
its completed reals commit as one transition. Probes are rate-limited by the
instructions they charge, and completion consumes the same move allowance.

Before the first incumbent, changed repair and restart poses can request completion
once their finite rows and integer domains hold. A run retains one unsuccessful
finite pose within its model and assumption scope to suppress unchanged retries.
Completion work limits later startup attempts. Retained runs charge eligibility
scans, snapshot copies and finite-pose comparisons to the containing inspection
meter. Cancelled completion resumes the same pose; a witness releases the
unsuccessful-pose marker. Post-incumbent admission keeps its objective
and probe rules.

Numerical completion uses the source tolerance callback when one is supplied;
otherwise it needs exact certification. A source whose acceptance admits tolerance
points selects numerical completion for every local-search and ALNS worker, including
a model whose discrete coordinates are all fixed. Numerical completion takes the float
LP point acceptance admits, the LP optimum when the objective has a continuous term, and
runs no exact search: a candidate the float LP does not settle stays undecided, as a
backtrack leaf does. Exact completion searches the choices of an absolute value or a
leaf-enforced extremum, and minimizes over the choices of the real relations when the
objective has a continuous term and the LP certifies no optimum, as a backtrack leaf
does; see [FlatZinc floats](04-finite-formats.md#flatzinc-floats). A refutation names
the rows the LP proof combined when it gave one.
Exact completion uses bounded point
recovery and sparse row repair, theory-backed linear completion keeps a worker-private
conditioned query, and polynomial completion must accept the unchanged finite point.
A completed witness is heuristic incumbent evidence, never an optimum proof.

[Theory contracts](17-theories.md) define the supported graph, linear and polynomial
checks. A propagation-only custom factor receives a private
[full-coordinate finite check](09-search.md#custom-factor-publication-checks), and an
uncovered continuous constraint declines finite local-search execution.

### Exact coordinate neighborhoods

Models whose coordinates are all decided by an exact theory use a different move
owner. The retained exact-coordinate driver proposes rational coordinate windows and
Boolean pins to a source-bound completion adapter. A coordinate repair relaxes one
pin; compound repairs relax a block, and adaptive neighborhood search weights block
sizes by accepted improvements. Completed root preparation and the center copy
positions survive slices, along with centers, radii, random state, weights and
incumbents. A rejected repair widens the windows without changing the source
domain or establishing infeasibility.

The linear adapter asserts exact rational bounds and strict objective cutoffs into
a private retained theory search and retracts them after every verdict, so sibling
conditions inherit nothing. Native work shares one allowance across repairs.

The quadratic adapter uses the same contract with exact algebraic objective ordering,
repairing finite assignments and continuous windows together
([quadratic strategy execution](19-nonlinear-arithmetic.md#quadratic-strategy-execution)).
Transcendental sources use the same move owner with original-source function
completion ([transcendental real arithmetic](19-nonlinear-arithmetic.md#transcendental-real-arithmetic)). In every case
only checked completions publish incumbents, and repair refutations or exhausted
windows carry no proof authority.

### Joint linear repair

The exact companion uses `JointLinearRepair` with the
same retained neighborhood driver. A source LP point guides the initial integer
rounding and orders fractional seed coordinates. Root center copying visits the
integer prefix of the mixed assignment. With enabled incumbent completion,
a checked external center supplies initial integer coordinates and the first
connected neighborhood without a root relaxation. An unavailable center retains
root guidance. Preparation checks spend the same cumulative LP funding as repair;
import and consumption occur when the center supplies a proposal. Later proposals
follow source row connectivity, including integer indicator triggers and paths through real
columns, to free at most 32 related integers. Each walk visits at most 8,192
adjacency entries; its index admits at most
1,048,576 coordinates, rows and coefficient entries in total. Other integers stay
pinned to the current center, while the continuous residual remains free under
every source row.

Explicit diagnostic callers can identify original integer declarations separately
from integer backings of original real columns. Backings participate in connectivity
as bridges, remain free in every residual and consume no discrete seed or freedom
quota. Ordinary callers retain canonical integer eligibility.

With supplied source roles, the diagnostic source-input pass tries a narrow
neighborhood for each eligible seed after a checked cutoff changes, before wider
nonadaptive proposals. Pending candidates and cumulative funding survive each
slice. Adaptive proposals keep their selected widths; the pass supplies no coverage
or proof authority. Production callers omit source roles and retain their ordinary
proposal schedule.

Each candidate runs the shared numerical traversal with a borrowed source LP
authority. Candidate coverage and compatible LP state survive slice boundaries;
changed pins retire candidate coverage before opening another query. Search and LP
allowances span candidates, and the driver charges native work as heuristic
instructions, including sparse preparation and bound certification. Root and
candidate consultations advance bounded quanta under the invocation's cancellation
token; a paused consultation retains its admitted operation and check allowance.
A checked center supplies a candidate incumbent; a scoped bound can close a
nonimproving neighborhood before its remaining alternatives are explored.
A completed candidate must pass the original-source witness check
before it can update the center or publish an incumbent. Local bounds, refutations
and exhausted alternatives never leave the heuristic as global claims.

Numerical MPS shares the connected integer neighborhoods and rounded root
center. Its repair worker advances a floating-point relaxation under the
neighborhood pins, splitting fractional integer columns and completing the
continuous residual with every required row enforced for the discrete pose.
The worker retains its pending floating solve and alternatives across slices.
An all-pinned pose that the nominal rows cannot complete can use the shared
absolute-tolerance leaf completion when the source provides it.
Only a point accepted under the original MPS feasibility tolerance can update
the center or publish an incumbent.

The exact repair attempt also retains its termination reason, feasible point and
conditioned bound independently of the driver's improvement verdict. A feasible
center can accompany a cutoff closure; a slice pause has no terminal reason, while
lifetime cancellation, budget exhaustion and unavailable completion remain distinct.
These observations grant no proof outside the exact candidate pins and cutoff.

### Restart anchors

The engine passes its accepted best feasible incumbent to optimization restart
policies; before the first one, random restarts diversify the feasibility walk. Anchoring and custom
policies keep the best assignment in private packed storage, updated only on a strict
improvement, and each restart receives a fresh copy so a policy cannot alter the
anchor. Fixed-cadence and Luby policies keep no copy. Anchored perturbations restore
exact pins after their random draws and clear tabu state. ILS crossover also
starts a fresh tabu epoch while preserving cumulative write activity.

ILS also receives zero-score snapshots at feasible stalls and completed descents.
Those notifications classify the working walk and supply heuristic population
anchors; they do not grant incumbent admission. The engine's accepted best remains a
separate restart input.

Retained ILS restarts over unconditional AllDifferent boards report searched-input
outcomes after ordinary preparation and the enabled greedy-repair pass. Changed
inputs pass pin, fixed-domain, definition, root-membership and implicit-owner
filters. An unchanged board explicitly declines diversification, distinguishing an
unchanged policy result, preparation erasure, repair erasure and unavailable inputs.
The outcome stays pending across a suspended repair and is omitted for an
interrupted incomplete pass. Each decline consumes the ordinary restart work unit;
the subsequent walk and anchor-adaptation rules retain their existing allowances.
These outcomes describe input changes, not feasibility or arrival in a new basin.
Immutable coordinate and owner indexes are cached per state; eligibility filters
read live assumptions, definitions and ownership. Snapshots contain one value per
distinct board coordinate and are released when
the restart transition completes or closes.

### ALNS incumbent acquisition

An interrupted repair initialization retains the checked incumbent and the work
spent opening the repair. A later slice can retry initialization under its current
allowance; interruption supplies no refutation or optimality claim.

ALNS alternates destroying part of an incumbent with repairing it. Random
destruction shuffles a primitive variable pool and takes its requested prefix.
Adjacency destruction grows breadth-first through factor occurrences. It seeds each new
component with a uniform draw from the unreached variables, discarding entries
as it draws them from a primitive pool. Cancellation discards an unfinished
proposal. Repair scopes release both ends of unit Boolean definitions, and caller
pins stay in the repair assumptions. Operator choices use the supplied ALNS
random stream. When the local-search parameters declare a seed, inner repair
seeds also draw from that stream. Unseeded ordinary invocations allow the inner
solver to choose its own seeds.

Before and during its bootstrap and before each iteration, ALNS acquires a supplied
assignment and the latest shared incumbent. A supplied assignment must cover all coordinates, satisfy the
current model and assumptions and pass the shared source witness checker. A shared
incumbent is an engine result and is checked only against the current assumptions.
ALNS re-evaluates either against its own objective. An interrupted check leaves the candidate
eligible for a later slice, adoption closes the bootstrap handles once, and seed
acquisition renews no allowance. Imported samples carry no worker state or proof
authority.

On the paid-work schedule, the retained CP bootstrap takes its caller's
node-equivalent offer, with preparation included. It keeps a paused handle across
offers. A terminal CP bootstrap settles its work and closes before local
bootstrap takes the remainder. Local bootstrap hands its incumbent off to
repair in the next slice.
The caller charges atomic CP excess when it occurs and credits later repayment
against the next offer.

When distinct variable-size rectangle factors share both origin columns of a
rectangle, the automatic ALNS worker can spend part of its existing slice on
a connected separation block. It charges the shared-origin scan to that slice
and can resume it in a later one. A pair with one realized separation induces a
directed edge on that axis. Inbound and outbound closures release the geometry
of the connected rectangles, keeping unrelated
rectangle coordinates fixed. A perpendicular order path can extend the scope
to a longer outside span. The proposal releases its endpoint rectangle and
keeps intermediate geometry pinned where its columns are unshared with the
released rectangles. An outside rectangle directly joined by a perpendicular
order with unambiguous endpoints can release its unshared origin and size on
that axis.
Source disjunctions and dependent coordinates
remain available to repair. Each scope rebinds one retained LP-first source
search with a monotone exact cutoff. LP queries read the rebound trail.
When ALNS resumes in a finite slice, a bound scope receives its grant first.
A fresh scope reserves its grant until an ordinary improvement provides a
center, or until ordinary work reaches its instruction or iteration limit.
The reservation counts against the same slice allowance. An offer that can
take the entire remaining solve-wide work allowance runs first. Any ordinary
work during a deferral can consume that containing allowance.
Numerical preparation and LP query offers use up to half of each bounded
search grant, leaving allowance for CP. Layout and atomic edits also spend
the scope's grant, with excess carried forward. The scoped
search can contribute checked improvements to the worker and supplies no
source-level exhaustion claim.

### Handles and exclusive ownership

Local-search handles retain assignment, RNG, factor payloads, restart progress and
incumbent across slices. A pause during restart preparation settles completed
instructions against the shared allowance before returning to the scheduler. The
scheduler charges each observed instruction delta once. Closing or reseeding
discards the state. A cancelled slice stays paused and keeps exclusive solver
ownership. Other searches throw until completion, failure or close. Portfolio
workers use separate solvers. [Sessions](06-sessions.md) define the outer lifetime
contract.

A selected extensional move retains its application cursor across slices. Partial
payload and definition updates stay private until reconciliation finishes. An
unfinished application contributes no move instruction and supplies no publishable
candidate.

[LocalSearchEngine](../klause/src/commonMain/kotlin/com/eignex/klause/localsearch/LocalSearchEngine.kt)
owns model preparation, exclusive acquisition, strategies and restart policies. Each
handle owns its cursor, terminal verdict and release through
[LocalSearchRun](../klause/src/commonMain/kotlin/com/eignex/klause/localsearch/LocalSearchRun.kt).
`LocalSearchRunControl` combines lifetime and segment cancellation and keeps the
instruction checkpoint; `LocalSearchProgress` owns warm-state capture and charging.
Projections and immutable indexes can be shared; run progress cannot.

### Residual diagnostics

An internal bounded repair trace records immutable centers, restart policy output,
prepared and repaired assignments, and the following walk's endpoint. A declared
descent rule and seed accompany each capture. Policy local-optimum announcements,
feasible stalls, interrupted descents and unresolved repairs remain distinct;
none grants global proof authority. Pending restart phases survive slices and close
as censored observations. ALNS records requested and effective scopes through the
same definition closure and caller-pin filtering used to build its repair pins.
Its best objective threshold, exact discrete value and immutable best witness remain
separate from a current center accepted by a non-monotone policy. A cancelled
closure leaves its effective scope explicitly unavailable.
Capture has separate coordinate accounting and consumes no search random draws.
Its default frame limit is 4096 coordinates; an explicit diagnostic allowance can
retain at most 8192 coordinates per complete frame. Oversized frames decline as a whole.

Optional residual reporting records, at each strict cost improvement, the
maintained violation degrees per factor kind and up to eight representative
factors, identified in the lowered local-search model. Workers keep the observation
at the lowest total. A zero residual establishes neither completion nor source
feasibility. The
[CLI](24-cli.md) renders these observations when requested.

---

Previous: [12. Local search](12-local-search.md) · [Contents](README.md) · Next: [14. Portfolios](14-portfolio.md)
