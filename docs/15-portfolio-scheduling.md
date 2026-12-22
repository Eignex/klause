# 15. Portfolio scheduling and workers

The portfolio scheduler allocates bounded opportunities among admitted workers.
Worker recipes supply complementary search behavior under the shared publication and proof contracts.

## Scheduling

The scheduler assigns bounded slices, revisits pending preparation and reseeds stale
workers under the containing [allowance](06-sessions.md#resource-allowances).
Scheduling changes work order, never publication authority.

`PortfolioScheduler` runs under the coordinator's lock. It reads arm traits,
availability and retained state snapshots and returns claims, settled rewards and
retirement requests. The coordinator keeps the handles and applies those requests.

- `CoveragePolicy` tracks time, work and node charges. First-witness coverage ends
  on acceptance. Proof coverage tracks incumbent and cutoff changes separately.
- `ContinuationPolicy` rotates preparation revisits and tracks pending preparation,
  decision reservations and numerical continuations. Closing a handle releases
  its decision reservation before a replacement can run.
- `AuxiliaryTrialPolicy` caps preparation and search independently. Unproductive
  trials supply no ordinary reward evidence and leave the `SliceLadder` unchanged.
- `RewardSettlement` separates ordinary and auxiliary proof credit. Its family and
  arm policies share one random stream, drawing the family before the arm.

Checked global objective bounds and accepted incumbents close optimality under the
shared [proof and gap rules](14-portfolio.md#exhaustion-and-metadata). For a captured
exact linear objective, a verified floor reaching the conservatively rounded
incumbent upper value establishes optimality even without a positive gap policy.
The least gap floor of imported facts limits the conclusion.

The worker families are backtracking, local search and large-neighborhood search.
The [family policy](../klause/src/commonMain/kotlin/com/eignex/klause/portfolio/FamilyPolicy.kt)
divides resources using Thompson sampling independently of arm counts. A separate
discounted Thompson policy selects an arm within the chosen family. An arm's reward comes from its progress per unit of work,
including credit for shared deductions consumed by peers. `phase-retention` controls
the share of policy evidence retained across the first incumbent (default 0.25).

Selection prioritizes early core trials, initial probes, owed minimum shares,
feasibility coverage, preparation revisits and retained or auxiliary proof work
before the family and arm draw. A parallel pool with a lane per arm and no deferred
workers runs each arm on its own lane throughout the solve.

### Slice accounting and coverage

The counted schedule starts at 5000 node equivalents, grows by 1.5 after an ordinary
scheduled segment, and caps at 150000. Growth belongs to the shared schedule.
Initial probes and preparation revisits keep the base allowance. Counted segments also have elapsed caps. The CLI exposes
`slice-work`, `slice-max-work` and `slice-growth` and reports the effective settings.
On one lane, pure-real linear satisfaction with neighborhood workers assigns the
complete worker half the initial probe weight. The other workers share the remainder.
In ordinary single-lane satisfaction, an explicit minimum share uses the solve-wide
decision/move charges when the invocation has a node limit. The initial probes and
segment deadlines still apply. Without a node limit, ordinary shares use active time.

Backtrack arms charge decisions, propagation visits and LP work to their scheduler
at the [slice prices](06-sessions.md#resource-allowances); the solve-wide
decision/move cap keeps its separate currency. Slices yield before consuming an
alternative or after a completed node. An interrupted decision assertion retains or
retracts its deductions consistently with that assertion and keeps the alternative
pending. Cooperative cancellation is subject to atomic work. Local-search arms follow the
[retained handle contract](13-neighborhoods.md#handles-and-exclusive-ownership).

A single-lane backtrack search can reserve a continuation from the discretionary
share of a solve-wide decision limit after a productive slice. Owed workers and
proof and preparation priorities take precedence. Other workers can pause with
pending work intact. The solve-wide decision ledger remains shared.

The default LP worker can earn one numerical continuation per invocation after
a charged checked-history variable choice, whether applied or withheld. On one
lane outside the work diagnostic schedule, the scheduler first gives peers an
opportunity. Ordinary selection can satisfy the pending continuation. Scheduling
reads the typed commit counts from LP snapshots. Phase names are for reporting.

Retained Boolean clause walks charge scoring inspections alongside native
instructions. Backtrack and local-search operations can settle atomic overspend
from later grants. Repayment never charges the same work twice.

#### Private CP preparation

General CP optimization handles retain private construction through root deduction,
LP layout and shared-search installation. A segment deadline pauses preparation
before search. Completed work remains charged. Partial preparation cannot publish a
witness or refutation. Packed native Boolean root opening is atomic and public
satisfaction construction is eager. See [finite propagation](09-search.md#finite-propagation).

#### Polynomial root preparation

Polynomial complete workers defer component initialization into their retained
handle, as does clausal optimization with additional components. Root preparation
retains completed phases and native funding across slices. Unfinished initialization
publishes neither a point nor a refutation.

Root reduction and exact search cooperate on equivalent formulas with retained
reconstruction and shared funding. [Polynomial execution](19-nonlinear-arithmetic.md#decision-procedure)
owns reconstruction, cumulative probing and refutation authority.

#### Auxiliary incumbent evaluation

Deferred core workers receive their first bounded trial once an incumbent and
initial complete-sibling coverage admit them. Later trials require fresh complete
work. Auxiliary trials keep private preparation, debit their own search grants
without growing the shared ladder, and retire unproductive arms without an exhaustion
claim. Productive arms return to ordinary selection.

### Preparation revisits

Before the first incumbent, an optimization arm with pending private preparation, or
a local-search arm that has not executed an instruction, receives preparation
revisits after all initial siblings have been admitted. Unfinished arms rotate in arm
order at the base allowance until they enter search or terminate; no revisit delays
an unadmitted sibling.

Before the first witness, observable heuristic progress earns scheduling feedback.
Preparation and zero-work pauses supply no failure signal.

Complete workers keep an elapsed coverage floor until the first witness or refutation,
with local search and LNS treated as one family. Below-floor workers run before
ordinary selection. `reproducible=true` uses charged work for that coverage.

### Retained proof coverage

After an accepted incumbent, retained non-restarting complete workers with source
proof authority share half the active time since the last improvement. Coverage
accrues throughout the incumbent epoch because exhaustive traversal can progress
without observable improvements. Initial sibling probes, explicit minimum shares
and auxiliary trial policy retain precedence. Witness-only, improvement-only and
auxiliary arms retain their own policies.

`portfolio-proof-share=S` sets the share from 0.5 through 1 (default 0.5). Coverage
requires source proof authority and a resumable non-restarting session and excludes
witness and improvement-only workers. It applies to curated single-core finite
optimization through the solve facade, where source annotation workers stay in the
curated pool, and rejects explicit recipes, arm counts, satisfaction and parallel
execution. It changes only the floor after an incumbent; work diagnostics apply the
share to charged work.

### Phase progress and cost

`PortfolioProgress` separates feasibility, strict incumbent improvement and accepted
terminal closure. Auxiliary productivity follows accepted progress or use of shared
deductions. Worker phase and lifecycle summaries cover initialization, retained
preparation, checking and retirement. Nested timings must not be added to invocation
time. See `PortfolioPhaseStats` and `PortfolioLifecycleStats`.

`portfolio-progress=true` streams lifecycle and settled progress through the
portfolio event sink with one invocation clock. Reads, accepted imports and uses
remain distinct, and exit observations preserve native outcomes and the external
cutoff seen by each worker. Events confer no proof authority and change no selection
or funding. Timing observations do not make numerical scheduling reproducible.

### Reproducible mode

`reproducible=true` (CLI `--reproducible`) runs a single-lane portfolio in
work-scheduled mode without changing its worker composition, numerical
companions or solve-wide `node-limit` allowance. Coverage floors, minimum
shares, segment slices, incumbent checks, auxiliary trials, deferred core
limits, companion admission and companion lifetimes all read charged work
instead of elapsed time, and wall-clock rate rewards are rejected. The
containing deadline remains an emergency stop hidden from worker policy.

### Reproducible diagnostics

`portfolio-work=N` opts finite Boolean/integer portfolios into a single-lane
diagnostic schedule with a containing charged-work limit. `PortfolioDiagnostics`
provides the same control to low-level callers. Selection retains seeded reward
sampling and stable arm order, but minimum shares, feasibility coverage and retained
proof coverage use charged work. Auxiliary preparation and search retire by work, and
deferred core search uses a work allowance. Numerical companions and parallel
execution reject this mode.

The diagnostic ledger charges initialization, segment work and admission checks.
Zero-work returns without a finer counter consume their offer, and atomic work
can overspend. Uncounted non-resumable workers are rejected, and exhaustion of the
work allowance preserves incomplete results.

The caller's cancellation remains an emergency stop. Its deadline is hidden from
worker policy, segment time caps are absent, and an emergency interruption ends the
invocation before another selection. Timing statistics remain physical observations.
Reproducibility applies to completed logical work on identical source, parameters,
worker seeds and numerical platform; a clock-interrupted final segment is partial.

The optional streaming listener records logical selection, work, sharing, rewards
and worker lifecycle events without retaining a trace buffer. Finite source
invocations forward these as `SearchEvent.PortfolioDiagnostic`. CLI verbose output
renders them without a clock.

### Boolean task sharing

Boolean region attribution uses the [task coverage protocol](09-search.md#boolean-task-coverage)
with the same source, full assumptions, objective cutoff and mapping identity.
Schedule events and read, import or use counts do not establish region coverage. The
task board is separate from worker selection: it changes neither the scheduling rules
nor terminal admission and owns no retained solver state.

The executor keeps one repair handle per worker and rotates ordinary-sized bounded
slices across disjoint tasks, reusing each private session for sibling cubes. Each
lane holds its original session's exclusive owner and reports only its own work;
source bindings, seed positions and channel origins stay on the original workers.
Source exhaustion is emitted only after whole-board coverage. Closing a lane returns
its unresolved region, and idle lanes are excluded from selection. Construction,
reseeding, failed attempts and retirement keep their containing allowances and
cumulative counters; the board supplies no independent proof certificate.

Admission requires one canonical pure Boolean satisfaction model, matching source
and execution conditions, and identical supported deterministic worker recipes:
bare input-order/minimum-value search without native propagation, or native
first-fail with Luby256 restarts. Incompatible conditions, model generations,
recipes and active or opaque cut hooks decline.

In probe-first mode, a whole-source query pauses at a live decision to split the
board. Its engine can retain one region as its conditioned root while a peer opens
the opposite region. Unsupported retained state opens from the cube condition.
Source admission precedes the probe, whose work belongs to the receiving workers.
A fast completion needs no partition.

The source pipeline admits single-core clausal satisfaction portfolios with two
identical native first-fail recipes and the ordinary work schedule automatically,
polling cancellation while it checks clauses and mappings; other shapes solve
ordinarily.
`boolean-proof-tasks=false` disables admission, and `true` also permits the bare
recipe, reports declines, and rejects optimization and parallel requests. Task
statistics distinguish partitions, closures, probe effort, retained-root transfers
and declines; they confer no proof authority.

### Reseeding and arm failures

Optimization portfolios can reseed stale resumable arms after an incumbent;
`reseed-stale-threshold` defaults to 3, with 0 disabling it. Restart-configured
backtrack arms count equivalent base work segments, so short fragments cannot
destroy retained traversal; accepted improvements clear the count, and reseeding
waits while bounded preparation or interrupted root rounding owns pending work.

Complete-search arms without restarts retain their traversal because closing a
proof gap need not produce a better incumbent. Reseeding keeps a worker's accumulated
charges and results. Caller-scored complete arms are never reseeded, whatever their
restarts: the exclusions that record what they covered live in the handle.

Ordinary arm exceptions retire their producer and leave siblings running.
Unrecoverable lane failures stop the schedule and propagate after cleanup.
Output callback exceptions also propagate, as does an exception from a caller's
objective in any arm, and source-refuted claims remain quarantine faults.

### Incumbent guidance

FlatZinc search hints select tiered variable and value heuristics without the
free-search preset's phase saving or restarts. Optimization updates guidance only
after admitting a complete improving incumbent; solution-guided selectors adopt
better pooled incumbents when traversal resumes, keeping their trail and learned
state.

Non-restarting retained CP workers can import the pooled witness at the first root,
subject to their assumptions and objective, without earning discovery credit.
Restarting workers retain their ordinary startup policy.

## Numerical companions

An exact finite portfolio over a linear source can seat a numerical frontier,
placed first, and a joint-repair local search over integer neighborhoods with
residual LP completion, placed last. A numerical MPS portfolio can seat a
witness-only joint repair using floating-point residuals. The leading frontier
keeps finite workers at their original seed positions. `FiniteCompanionArms` owns
companion admission, construction, arm order, preparation telemetry and scheduler
shares. The finite portfolio only seats
the arms it returns.

### Companion admission

The two-arm companion schedule decides the exact working model. It applies to exact
linear sources and explicitly requested exact absolute-tolerance envelopes. The
single-arm numerical repair uses original-source tolerance to check its witnesses.
Automatic admission uses curated sequential mixed optimization with the default arm
count over binary integers and continuous working columns,
including an objective backing, with finite integer bounds, no Boolean columns,
within bounded structural dimensions and with LP bounding enabled. Explicit recipes
and arm counts (including an explicit default-sized count), source annotations,
parallel pools, purely integer models and the work diagnostic schedule keep their
finite composition. Complete affine capture must also be available. The ordinary
finite recipes, identities, seeds, sharing channels and completion authority apply
alongside repair.

Ordinary preparation captures the shared affine model before worker factories run.
Capture belongs to the containing solve allowance, separate from worker queries
and checks.

### Companion scheduling

The frontier's initial probe is weighted ahead of the finite workers. Joint repair
keeps a reserved time share while acquiring its first incumbent. Finite workers
retain order and seed positions. `companion-active-ms` sets each companion's active
lifetime (default 4,000 ms, maximum 60,000) within the unchanged solve deadline.
Companions keep segment, LP work and allocation ceilings across queries and slices.
The exact pair splits the containing numerical allowance. A lone numerical repair
owns it. Overspend retires the worker without an exhaustion claim.

With source-incumbent completion enabled, built-in backtrack workers see the
canonical incumbent only as the finite upper cutoff: an exact improvement with the
same cutoff bits keeps their [retained proof coverage](#retained-proof-coverage)
window, while full-point numerical consumers keep the exact-incumbent window, and a
changed or non-finite cutoff renews both. Other portfolio routes and workers keep
exact-incumbent accounting.

Native [incumbent guidance](#incumbent-guidance) in a companion portfolio comes from
the same checked canonical exchange that supplies the cutoff, read-only and for the
same model and objective, withholding non-finite floating projections. Each native
subscriber follows that exchange's version sequence, while ordinary native
publication keeps its producer exchange and source checks; root proposals drawn from
it still pass local validation, and guidance imports carry no improvement credit or
proof authority.

### Companion authority

Companions consume the finite scheduler's checked exact incumbent exchange and
publish witnesses after rechecking their complete coordinates against the captured
affine source. Joint repair has witness authority only. Its full-source check of a
completed point is an atomic publication step charged to its active lifetime. When
exact incumbent completion supplies an original-source callback, repair also checks
each completed point's exact original feasibility and adjusted objective before
publication; working-model or tolerance acceptance alone cannot admit it.

A numerical optimum or refutation completes the finite invocation only after its
typed terminal verifies against the same captured working model and objective; the
finite pipeline keeps original-source reconstruction and qualification. Other
numerical terminals and incomplete coverage carry no completion authority, and
finite workers' ordinary terminal admission stays available throughout.

The frontier retains its checked root-global bound across pauses and retirement, and
finite results carry this evidence separately from additive counters. Objective-
preserving preparation maps it through the captured positive scale and offset, and
an unavailable mapping withholds it. Linear source qualification restores original
units and direction and keeps strictness; restricted or inexact nominal views
withhold a global bound. Output labels it a native nominal-source claim: tolerance
coverage is separate, and publication confers no independent validation or terminal
status. Reading the retained bound requests no LP work.

Completed point and bound publications survive interruption of optional guidance
and preserve producer statistics through objective-coordinate conversion.

Private companion admission checks exact coordinates and source authority before
using a finite-pool point as a cutoff or center. Interrupted checks do not publish.
Recovery caches retain bounded attempts under their full source restrictions,
objective, checker and coordinate frame. Only immutable successful completion
snapshots cross workers. Receiving queries recheck their own rows and conditions.
Producer certificates and failed or pending work stay private. Lookups, recovery,
checking and retained allocation spend the consuming worker's funding.

Sharing completions grants no extra lifetime, work, bound or terminal authority.

With completion enabled, an accepted incumbent guides a depth-first numerical dive,
visiting its side of each existing integer split first. Pending alternatives and
checked global bounds retain ordinary coverage and certification. A checked pooled
center starts joint repair without a root relaxation. Fixed repair can bootstrap
rounded integers from a paid root point under the checked cutoff. Incumbent and
root-relaxation disagreement can guide private neighborhood pins and ranking,
while continuous columns remain free. A paid root relaxation
snapshot is advisory and never supplies source authority. Missing or unavailable
guidance retains the ordinary connected-neighborhood path. A checked center passed
to a receiving query remains subject to its own rows, pins and cutoff. Private
restrictions preserve the original source bounds and source aggregate rows.

Imported points remain query incumbents and centers and earn no discovery reward:
only a point the repair query produces
enters companion publication and original-source rechecking.
An improving incumbent can leave its private neighborhood query active for later
turns, retaining its branch tree, LP state and conditioned incumbent. Publication
ends the startup trial but grants no further scheduling priority or allowance.

Explicit incumbent completion reserves joint repair continuation through center
preparation and the first proposal, after owed complete-worker coverage and within
existing active and work limits. A denied center clears the request.

Joint repair progress distinguishes offered, completed and discovered objectives
from pool admission. Diagnostic evaluation uses the existing LP funding and active
lifetime. Companion statistics observe retirement, completion and publication
checks and query width without granting proof authority.

## Statistics

`SolveStats.run.wallMs` spans initialization, slices, verification and disposal for
one invocation; it replaces worker windows rather than summing them. Worker counters
merge independently, and parallel arm times may overlap. Arm `initMs` measures
handle opening; deferred preparation belongs to segment time and live counters.
`maxMs` is the longest segment, and `reseeds` counts arm reseeds. Lifecycle snapshots
retain the first incumbent-availability time; subscribed lifecycle streams retain
every accepted incumbent version. [Search statistics](11-search-policies.md#statistics) owns
propagation and conflict accounting.

## Worker recipes

Recipes select workers from model structure. Explicit pools, heuristic backtrack
edits and source annotations retain their composition. Defaults live in
[portfolio construction](../klause/src/commonMain/kotlin/com/eignex/klause/portfolio).

### Roles and the mixed roster

Every catalog arm declares the one role it covers in a roster:

| Role | Arms |
|---|---|
| `first-solution` | Local-search recipes on fixed, Luby or no restarts, and the primary-repair plateau recipe |
| `learning-proof` | The SAT guard, the conflict-driven core and the clausal proof recipes |
| `lp-bounding` | The LP recipes: default, aggressive, best-bound tree and conservative emphasis |
| `objective-cores` | The core-guided worker |
| `selector-diversity` | The source annotation and the recipes that change only the variable or value order |
| `neighbourhood-improvement` | Hybrid ALNS and the other local-search recipes whose restarts perturb their incumbents |

The model's kind and facts name the roles it needs, in seating order. A role named
twice seats its two best arms; a role no eligible arm covers seats none.

- Optimization needs a learning proof, then a first solution. Satisfaction needs them
  in the opposite order: a sequential pool warms arms in roster order, local search
  cannot close a trivial optimum, and its first solution ends a satisfaction run.
- Every model needs LP bounding, seated when its relaxation offers an LP recipe
  something to enable under the `--lp` ceiling.
- Optimization needs neighborhood improvement and objective cores. The core worker
  is eligible when every objective term is Boolean, including exact views of 0/1
  integer costs, and the model has no continuous columns.
- A source annotation needs selector diversity, and its own search order ranks first
  for it.
- Optimization with a non-continuous objective over pure integer linear rows, or
  with a binary equality objective, needs LP bounding twice, which seats the
  aggressive emphasis beside the default. The qualification preserves
  a captured binary integer objective through the Boolean and linear projection for
  roster and LP admission. See [ordinary tableau admission](20-linear-programming.md).
- A finite-CP optimization model, or a finite-CP satisfaction model over 0/1
  integers or without a relaxation, needs selector diversity.

Under a caller's score no role seats an arm that needs a linear objective: the
core-guided, best-bound tree and objective-guided recipes, and the local-search recipes
that descend through a ratcheted objective row. An explicit pool naming one is
rejected. The other LP recipes keep their seat to refute infeasible nodes, through the
backtrack search rather than branch and bound, and LP bounding is seated once.

A mixed roster interleaves local and complete search ranks, with hybrid ALNS
available to sequential optimization pools. Needed roles seat their best eligible
arms, then remaining slots fill by rank. Seated arms count toward the configured
pool size, and compatible smaller rosters are prefixes of larger ones.

Each rank comes from its engine catalog, filtered to eligible recipes. An explicit
pool supplies its own order. Catalog factories declare roles before seating, so
ranking never calls a factory to inspect a label. A custom factory has no declared
role. Each selected slot constructs its own recipe.

Single-engine pools take the prefix of their engine's rank, without the scheduling
lead; a backtrack-only pool of at least two arms gives the annotation its last slot.
A curated sequential mixed optimization pool larger than the default searches for its
first solution with the default roster and admits the remaining arms after the first
incumbent.

Portfolio statistics report each arm's seat as `role=` on its `arm.` line: the role
the arm was seated for, or `rank/` and its declared role when it filled a slot by
rank, as every arm of a single-engine pool does. A selected `WorkerAdmission` event
carries the same name.

On continuous columns with a continuous objective, single-core pools reserve half
the scheduled time for the default LP arm until the first incumbent, unless
continuous columns outnumber the discrete ones and some integer is not binary. A
default-size sequential pool over continuous columns evaluates that arm as an
auxiliary: without progress it receives a
[bounded evaluation](#auxiliary-incumbent-evaluation), and an unproductive trial
retires it without claiming exhaustion.

### Satisfaction pools

Finite CSP palettes admit `support-aware` and `propagation-guided` selectors on
bounded ground Table models. They use completed extensional support densities.
Unavailable counts or wider domains retain ordinary value ordering or bounded
probing within the containing slice. [Search](09-search.md) owns probe restoration,
coverage and accounting. Optimization, other model classes and explicit pools keep
their selected recipes.

The satisfaction backtrack palette includes conservative LP after default and
aggressive LP; applicability, model class and LP ceilings order and filter it. Root
variable shaving and hull pruning remain explicit plan options, and curated
satisfaction workers harvest root cuts only with an explicit `lp-root-cuts=true`.

Curated backtrack-only clausal and pseudo-Boolean satisfaction pools without source
annotations enable bounded [root maintenance](11-search-policies.md#restarts-phases-and-inprocessing)
on every complete worker. Root maintenance grants failed-literal probing and cheap
simplification within each containing slice. Clausal and pseudo-Boolean pools gate
probing on root and learned hints and separate work allowances. `root-probe-implications=true` enables
consistent-probe binary capture. `inprocessing-probe-interval=0` follows the
shared root trigger. `root-maintenance=false` keeps stock root defaults.
Explicit root and probe settings and named pools retain their selected policy.

Clausal satisfaction prioritizes its complete proof recipes because refutations
emit no incumbent progress. Pseudo-Boolean sources retain the cutting-plane palette.

### Boolean objective core search

Mixed finite optimization rosters seat a retained core-guided complete worker for
the `objective-cores` role; other finite integer constraints remain admissible, and
Boolean cutoff consumers also accept its cost view. The worker assumes all positive
residual objective terms false and asks for a satisfying assignment. A refutation
returns a core: a set of terms at least one of which must be violated. Each core's
minimum residual weight raises an exact lower bound, and reified cardinalities relax
the paid portion. Only the first unspent threshold of each
count is materialized. Exact integer weights and the bound are retained.

Core preparation, residual weight updates and query-pin assembly are resumable.
A retained augmented query reuses established source domains, deductions and
projections while enforcing its added constraints and assumptions. Preparation,
query traversal and private retirement consume one cumulative allowance.

The Boolean worker can carry a bounded set of short native learned clauses from a
completed query into the next query's root propagation. The OLL owner keeps the
prepared source and earlier Boolean definitions as it appends constraints and
allocates coordinates. Learned clauses preserve the complements of necessary
assumption premises after soft pins are released. Only clauses over those
Boolean coordinates from completed in-scope traversals participate. The receiving
query owns its watches, reasons and retirement. Closing the owner releases retained
clauses and private query state.

Published incumbents project away auxiliary selectors, and optimality requires exact
equality between the original objective and the accumulated bound. Auxiliary clauses
never enter shared channels. On a single lane with another complete worker, the core
worker joins after the first incumbent once ordinary complete workers stall, with the
allowance described in [resources](06-sessions.md#resource-allowances); parallel pools
admit it immediately, and `core-guided` selects it directly.

An automatically deferred core worker can earn additional active time after a
completed core whose bound approaches the incumbent. Grants preserve private query
state and require fresh complete-sibling coverage. Grants affect scheduling while preserving query conditions and proof authority. Explicit workers and work diagnostics use
their selected limits. `continuationGrants` reports funding decisions.

Curated single-lane mixed execution may select an early reason-refined trial for
bounded nonuniform Boolean objectives with exact scalar range and supported clausal,
cardinality and pseudo-Boolean factors. Other cases use delayed admission. Explicit
controls and source annotations preserve the selected policy.

`core-early=true` admits the eligible bounded trial after initial complete-worker
coverage and before heuristic first probes, in a mixed optimization pool on one lane
with automatic backtrack workers and a Boolean objective. It keeps its opportunity
across preparation and query slices until it finishes or its cumulative allowance
stops it, on either side of the first incumbent. Worker positions, seeds,
complete-worker coverage and auxiliary limits stay fixed, including the containing
work allowance in diagnostic schedules, and the control does not expand core
eligibility.

`core-refinement=auto|none|reasons|deletion` selects refinement for curated and
explicit core workers. Reason refinement projects completed conflicts through
[historical reasons](10-learning.md#explanation-lifetime). Deletion trials test
smaller cores under the augmented hard model and original caller conditions.
`auto` permits bounded deletion for small root-refuted cores. The early trial uses
`reasons`. All refinement consumes the worker's containing allowance. Interruption
preserves the certified core and its exact payment.

Selecting `core-guided` directly also accepts exact integer costs over columns whose
source bounds are closed on both sides when the model has exact feasibility semantics.
Portfolio selection reports an ineligible pinned `core-guided` arm as a configuration
error. Curated pools admit it only for Boolean objectives. Finite integer costs
become weighted threshold literals over successive root-domain values. Materialization
retains only the next unspent threshold of each column.
Wide domains can require substantial search. Scalar proofs count the full integer
cost magnitude.

The directly selected worker can expand a retained finite sum-output definition
through the bounded [separable cost view](07-presolve.md#guarantees-and-source-mappings).
Only its private soft costs use that expression. The original output coordinate,
defining factors and objective retain witness and publication authority; floors
stay in the same units and exact attainment still checks the original objective.
Curated eligibility reads the original objective, so an integer output alias does
not enable an additional default worker. Expansion and refused attempts spend the
worker's containing preparation allowance.

### Exact theory strategy execution

Linear, polynomial, nonlinear-integer and quadratic routes supply factories to the
same invocation. Replicas keep private arithmetic state, traversal and quotas across
slices. Typed terminals are admitted only after source, condition, objective,
attainment and strictness checks.

Linear sources can pair complete traversal with
[exact-coordinate neighborhoods](13-neighborhoods.md#exact-coordinate-neighborhoods),
including real-only models and wide integers. Those handles retain centers, radii
and adaptive weights; window refutations never become source proofs.

---

Previous: [14. Portfolios](14-portfolio.md) · [Contents](README.md) · Next: [16. Original-source derivations](16-evidence.md)
