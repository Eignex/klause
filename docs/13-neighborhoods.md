# 13. Neighborhoods and restarts

A local move can affect definition outputs and several factors. Scoring must grade
that whole transition and restore every probe. This chapter describes those checks,
structured global moves, arithmetic completion and the retained run owner.

## Scoring and probe restoration

Primitive moves without definition readers use direct invariant deltas. Compounds
and maintained inputs require grading of their complete final assignment.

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

A functional objective maintained by the live network scores the propagated term
values. Independent gradient views evaluate their cones against the committed
assignment. The probe also retains the information needed for
Element-preserving repairs and Cumulative fractional scoring.

### Linear repairs

Linear repairs derive admissible targets from the desired row truth and receiving
domains. Reified repairs preserve agreement with the indicator.

### Comparison clauses

Comparison-clause repair moves target the cheapest satisfying literal.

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

Linear rows use three invariants: a compact 64-bit integer invariant covering
unconditional, implied and reified rows; an arbitrary-precision exact integer
invariant; and a floating-point / mixed linear invariant using compensated
double-double summation with overflow fallback. Each computes O(1) critical
breakpoints for Feasibility Jump. The floating score has no source acceptance
authority.

Real and mixed `Product`, real `Power` and real `Abs` grade floating
assignments with native invariants while retaining their exact source relations.
Scores substitute every aliased role together, repairs respect declared real bounds
and keep both inverse signs, and nonfinite arithmetic never scores zero.
Finite-choice products also grade operand membership and guard truth and propose
the nearest declared operand. These scores are heuristic: zero violation requires
exact completion of the whole source relation in
[Completion, restarts and ownership](#continuous-candidate-completion).

## First-occurrence partition relocations

CBLS recognizes symmetry-marked FlatZinc running maxima over positive labels,
starting at zero and increasing by at most one at each position. The maxima
and their difference bounds still enforce first-occurrence order. Each move
relocates an equality class to an occupied group or creates a group, then
renumbers the groups in first-occurrence order. Repeated variables and unit
equalities move together.

Domain and pin checks apply to the final labels, prefix maxima and equality
channels. A compound sets searched outputs and lets maintained outputs follow
their definitions. Channel truth uses both final endpoints. Feasible CBLS grades
each resulting compound against the full model and objective before accepting a move.

## NValue neighborhoods

A satisfied NValue factor offers count-preserving coordinate moves and bounded
**value-class elimination**: remove one distinct value by moving every coordinate
holding it to surviving values its root domain admits, and reconcile the count for
the factor's mode. Frozen, maintained or foreign-owned coordinates and moves that
would change presence literals decline the whole class. Count-decreasing repairs use
the same operator when NValue is the only violation. The operator can reconcile
surrounding clauses, parity, Element cells and channels on a scratch assignment,
where an offered completion requires zero violation.

## Circuit relocations

A full circuit proposes a relocation by reconnecting the predecessor of the
moved node, the insertion node, and the moved node. The resulting compound goes
through ordinary move scoring, with maintained definitions recomputed on
application. Incumbent publication checks the full witness.

## Cumulative neighborhoods

Cumulative overload and start-swap moves compare the joint profile change of every
affected task, including aliases. Overload repair can also change conditional
durations and swap duration choices. A fractional grade at equal integer cost
can guide improved overload repair.

A satisfied resource with a dense profile offers compaction and reorder moves,
including simultaneous machine and start changes through maintained channels.
Compounds preserve other affected timelines and can reconcile scalar envelopes
such as makespan. Definitions and shared scheduling coordinates can decline a
proposed relocation. Complete scoring still covers the model.

## Diffn neighborhoods

A satisfied Diffn layout offers adjacency, boundary-compaction, paired reorder and
translation moves, alongside equal-footprint swaps. Admitted relocations reconcile
scalar envelopes as Cumulative moves do. Geometry checks establish only the
Diffn's own satisfaction. Complete scoring covers the rest.

## Completion, restarts and ownership

A candidate needs authoritative continuous values before publication. Completion and
restart state belong to the retained run.

### Continuous candidate completion

Finite moves change discrete coordinates, and continuous coordinates are completed for
each finite candidate. A run that descends a caller's score also searches the continuous
coordinates and keeps the values it graded, as described below. A finite projection uses
`CandidateCompletion` when the source requires arithmetic coordinates, even if its
assignment has no continuous buffer. The completion service checks the pinned
finite candidate against those constraints; a rejected or indeterminate candidate
cannot refute the source model. Completed samples carry authoritative coordinates
and source scope.

When all discrete coordinates are fixed and continuous columns remain, the first
candidate requests completion regardless of its floating score, since an exact
rational solution need not have a zero-violation floating representation.
Completion runs strictly at candidate publication and startup boundaries by
solving the residual LP over continuous columns with all discrete coordinates
pinned, consuming the same move allowance.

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

A run that descends a [caller's score](12-local-search.md#scored-objectives) grades
continuous coordinates, so its default completion holds the ones the score can read,
except those the other held ones determine through an equation. Binary64 values rarely
satisfy an equation exactly, and leaving one coordinate open lets the completion do so.
The candidate's own coordinates are checked first, without an LP. If they fail and some
coordinate is not held, the held columns are fixed and the residual LP completes the
rest. A point still refuted or undecided starts a second LP, which minimizes the total
distance from the held values; so does an infeasible start, whose coordinates were never
graded. A real product or power is linear once an operand is fixed, so both LPs read it as
that row: the first when an operand is held, the second by keeping one operand's value,
in which case it refutes nothing.
Cancellation leaves the candidate undecided and starts no further LP. The model's
semantics select one arithmetic for all of these steps: exact, or the float LP judged by
the source residuals.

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
follow source row connectivity, including implied rows and paths through real
columns, to free a bounded group of related integers. Other integers
stay pinned to the current center, while the continuous residual remains free under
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
separate restart input. When a portfolio's LP arm publishes a root relaxation primal
point on `SharedPools`, local search can seed an unanchored restart from its rounded
coordinates.

### ALNS incumbent acquisition

An interrupted repair initialization retains the checked incumbent and the work
spent opening the repair. A later slice can retry initialization under its current
allowance; interruption supplies no refutation or optimality claim.

ALNS alternates destroying part of an incumbent with repairing it. Destruction
combines random selection, Shaw-randomized signed objective slack, connected
co-occurrence clusters (uniform or seeded from positive-slack coordinates), and
Relaxation Induced Neighborhood Search (fixing coordinates that agree with the
shared root LP primal point). Repair scopes release both ends of unit Boolean
definitions, and caller pins stay in the repair assumptions. Seeded ALNS draws inner
repair seeds from its own random stream.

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
and can resume it in a later one. The block follows directed realized separations and
releases connected geometry. Other coordinates remain pinned, while source disjunctions
and dependent
coordinates remain available to repair. Each scope rebinds one retained LP-first
source search with a monotone exact cutoff. The reserved grant and any preparation
or overspend consume the containing allowance. The scoped search can contribute
checked improvements and supplies no source-level exhaustion claim.

### Caller-scored ALNS

`ScoredAlns` equips ALNS for one objective known only by its score, and the ALNS rejects
any other. The driver hands both engines the `ObjectiveScorer` it reads itself, which
passes the objective one call at a time unless it is a `ConcurrentObjective`. The best point, the acceptance rule and the
shared exchange use the canonical score. A point the objective refuses never becomes
an incumbent, and a failure inside the objective reaches the caller.

Destruction reads no coefficients. Beside random and co-occurrence neighbourhoods, a
`ScopedObjective` with discrete support adds a uniform draw of the variables it reads
and a cluster grown from one of them; the inputs that define those variables count
as read. Each complete repair opens a fresh
[scored search](09-search.md#caller-scored-objectives) that must beat the score of
the point it started from; the retained repair search needs a linear cutoff row.
Batch scores rank moves inside local search only, since a complete repair takes each
score as its next cutoff. Real columns take the completion the repair engine finds.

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
Oversized diagnostic frames decline as a whole.

Optional residual reporting records maintained violation degrees and representative
factors at strict cost improvements in the lowered local-search model. A zero
residual establishes neither completion nor source feasibility. The
[CLI](24-cli.md) renders these observations when requested.

---

Previous: [12. Local search](12-local-search.md) · [Contents](README.md) · Next: [14. Portfolios](14-portfolio.md)
