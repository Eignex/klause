# 6. Sessions and resources

A session groups operations under caller assumptions. A stream keeps one operation
alive while it is consumed; a resumable handle keeps it alive across slices. The
session excludes overlapping mutations until that owner closes. Published results
outlive the operation.

Sessions own scope and cleanup; the [resource allowance](#resource-allowances) owns
effort across nested work. [Search](09-search.md) and [local search](12-local-search.md)
describe the state retained by each engine.

## Assumptions and conditioned queries

`Solver.session()` opens a single-threaded scope owner. Every operation captures the
assumption stack when called, including lazy sequences. Later pushes override earlier
pins and per-call parameters; popping restores the previous scope. The source model
is unchanged. Parameters that cannot enforce assumptions reject non-empty pins
explicitly, as do custom sessions for scoped operations they cannot implement.

`Assumptions` captures exact pins and derived restrictions for engine invocations.

`satisfyUnderAssumptions` is available on both `Solver` and `Session`. Explicit
assumptions override pushed scopes and parameter pins and appear in any returned
assumption core; deletion-based core minimization runs its trials inside one session
so retained search state survives across probes. Bound and hole restrictions also
qualify infeasibility; an empty exact-pin set does not make that refutation global.
Finite traversal seeds each domain restriction at a retractable decision level.
Reseeding a scope containing restrictions rebuilds its seed from the original root.

Reusing a source attachment creates a fresh execution scope. Optional heuristic
views are requested after admission and presolve under the containing token;
interrupted construction publishes no partial view.

## Streams and exclusive ownership

`openSamples`, `openEnumerate`, `openExactCount` and `openImprovements` return
`SearchStream` cursors. A cursor has one consumer and releases its state on
completion, failure or explicit close; use `use` when stopping early. Legacy
`Sequence` APIs capture the same scope but require sequential consumption.

An open stream or resumable handle owns its session: other operations, push/pop and
session reset throw while it is active. Closing the session closes its active
owner, clears scopes and retained session state, and rejects later operations.
Terminal resumable verdicts stay readable after close; a closed pending handle
rejects further slices.

Results retain captured source semantics even without an assignment. Resumable
handles keep lifetime cancellation across slices, while each slice supplies its own
invocation token; neither wrapping nor resuming renews an allowance.
Session-ownership and objective-coordinate handles preserve live pending-incumbent
trial signals. These signals affect scheduling without renewing work or lifetime.

## Retained state and repair

Resumable slices keep their trail or assignment, RNG and restart progress.
`BacktrackSolver.session()` returns a `BacktrackSession` that retains one rebindable
traversal across `push`, `pop`, `solve` and `satisfyUnderAssumptions` for finite CP/LP
models without custom `componentFactory` extensions. Rebinding retracts only the
divergent assumption suffix above the unconditioned root, preserving root-valid learned
clauses, branching activities, saved phases and persistent LP basis state while leaving
`Problem` immutable. Queries with integer hole or survivor-set restrictions scope their
newly learned derivations to that binding and retire them on rebind so retracted
assumptions never prune valid models. Changing structural search parameters rebuilds
the retained traversal; `BacktrackSession.reset()` and `close()` release it and its LP
owners. Local-search sessions keep learned weights between fresh calls, capturing them
at each published sample or incumbent. Open local-search streams also exclude searches
through other sessions of the same solver, because strategy and restart state belong to
the solver.

Repair handles are a separate internal contract. Their cutoff must be monotone
non-increasing because retained objective-bound clauses survive fragment reseeding,
whereas `BacktrackSession` retains only objective-free, root-valid feasibility state
across `push`/`pop`. `RepairSearch.beginExact` accepts a
strict rational cutoff in minimized working-objective units. Cutoff monotonicity,
incumbent admission and discrete objective dominance compare exact values, including
values with identical floating displays. A looser condition requires a fresh handle.
Floating LP pruning receives an enclosing upper bound, and continuous completion
requires exact certification instead of a tolerance optimum. Source callers retain
responsibility for objective scaling and direction.

A retained repair starts an explicit fragment and advances it in slices. Its
best improving sample and stop reason are independent: a missing reason means a
pause, `SearchExhausted` completes the conditioned optimization, and cancellation,
budget exhaustion or unavailable completion prove no closure. A slice cancellation
can resume; the fragment's lifetime cancellation remains terminal until another
fragment starts. Starting a sibling retires the old trail and slice while retaining
compatible learned clauses and LP state. Closing releases both, and terminal
observations remain readable.

A completed fragment closes its requested strict cutoff only when no improving
working point was found; a better point and completed optimization remain distinct.

Pure Boolean satisfaction repair retains a root traversal and cumulative
learning across sibling pins. Rebinding changes only the query scope. It
requires a native Boolean clause model, no additional components or numeric
restrictions, and any exchange must promise conditioned export. Portfolio
task lanes can transfer a matching retained engine into a task lease or
retain a complementary Boolean frame as its conditioned root. Restarts,
learned backjumps and subsequent queries keep proofs scoped to their condition.
The session owner and containing allowance survive reseeding.

ALNS records retained repair observations as a best found point or an unknown
result with that scoped stop reason. The observation carries no unpinned
infeasibility or optimality claim; an unconsumed improving ray remains unavailable.

## Counting and sampling

Counting builds an isolated conditioned model: integer domains carry the scope's
pins, holes and bounds, and Boolean pins become unit clauses so hash extensions and
rebuilds preserve them. Exact, approximate and hybrid counting and accurate sampling
all use complete finite-model machinery on that model, independently of the
session's sampling backend.

Count bounds keep the captured source interpretation, separately from the
algorithm's confidence: an exact count of a bounded interpretation does not count an
unrestricted source, and combining bounds requires matching policies.

Approximate counting and accurate sampling project only Boolean and finite integer
values. Real columns stay existential: neither a real interval nor multiple real
completions multiply the count. Cell exhaustion requires complete feasibility
checks, so an indeterminate real leaf cannot give an exact count. Polynomial
algebraic assignments belong to the [polynomial pipeline](19-nonlinear-arithmetic.md#polynomial-real-arithmetic),
outside these entry points.

Repeated coordinates in an explicit counting or accurate-sampling projection
contribute once, preserving their first occurrence's order.

## Exact count bounds

Anytime exact counting can partition pure Boolean clause models into independent
components after conditioning. Each component contributes projected mass or
existential feasibility if no projected column belongs to it. Integer, real,
unsupported-factor, custom-projection and symmetry-breaking models retain
monolithic counting, without representative pruning.

Each component traversal reports proven projected assignments as its lower bound and
adds all unchecked or undecided subtree mass to its upper bound. Independent
component intervals multiply, and every component shares one
`maxChecks` allowance. A proved zero component settles the product even when
other components remain unresolved. Arithmetic is exact internally.
`Count.upper == Long.MAX_VALUE` is an unbounded sentinel when the exact upper
mass exceeds the range. Equal saturated bounds cannot prove exactness.

## Theory invocation scopes

Arithmetic invocations share immutable source snapshots and own their traversal,
query results and work ledger. Published exact values outlive the workspace.

A mutable `SearchComponentSet` permits one session construction attempt. Prepared
openings instead create fresh components and a resource registry per opening.
Completion, close and partial failure release registrations once in reverse order;
cleanup failures are suppressed onto a construction failure. Abandoned streams with
resource-owning extensions must be closed.

Conditioned linear queries keep one private prepared search and ledger. Each query
asserts Boolean pins, exact bounds and a strict objective cutoff, then retracts them
with its deadline and meter. Restarts and backjumps preserve the opening decision
level, so exhaustion refutes only the condition. Unpinned Boolean splits consult
caller hints before valid live-point preferences, retaining both alternatives.
Polynomial and nonlinear integer invocations follow the same scope rule; their
native units are described in [Part IV](17-theories.md).

A library caller can prepare one source repeatedly with different allowances.
Execution assumptions belong to each invocation. In an
[SMT-LIB command session](05-arithmetic-formats.md#command-sessions), the query
assumptions enter that check's source snapshot before preparation.

## Resource allowances

One containing deadline and ledger bound preparation, workers, slices and nested
arithmetic. Rebuilding, reseeding or resuming never renews them. Atomic work can
overspend an allowance; its charge remains and the next polling boundary stops
optional work. Resource exhaustion does not establish search-space exhaustion.

### Configuration and lifetime

`ExecutionOptions` distinguishes `auto`, `unlimited` and a nonnegative remaining
amount; omission selects `auto`. For `node-limit`, automatic and unlimited both mean
no solve work cap and `0` is an exhausted `NodeBudget`. For the CLI's `presolve-work-limit`,
automatic derives work from the preparation time policy, unlimited removes the cap
and `0` stops optional preparation; the preparation clock and solve deadline still
apply. The legacy nonpositive `klause.presolve.budget.ms` disables the derived cap
and its clock.

The common `SourceExecutionRequest` binding resolves the ledger once, reusing a
caller-supplied ledger, and rejects conflicting declarations. `open-work-limit`
bounds open arithmetic work without changing the shared decision/move allowance.
Native arithmetic controls keep their own units and defaults. One resolved seed,
default zero, reaches every selected strategy.

An application-supplied finite request keeps its event hooks and live stop
conditions. It shares the containing node ledger by identity. Its own deadline
and presolve cancellation still apply alongside the invocation stop.

`withCancellation` replaces the invocation token while retaining a separately bound
lifetime scope; `withLifetimeCancellation` adds a persistent token that bounds
construction and every later invocation or slice. Each retained slice supplies its
own invocation token, and scopes keep their earliest deadline without retaining an
old slice deadline.

The opt-in [portfolio diagnostic schedule](15-portfolio-scheduling.md#reproducible-diagnostics)
and single-core reproducible mode (`--reproducible` / `reproducible=true`) mark internal
cancellation adapters as work scheduled and hide the wall deadline from worker policy while keeping
it as an emergency stop. Composition, invocation and lifetime wrappers preserve that policy.
Finite root LP preparation, primal search, exact LP refinement/continuation, core-guided search,
companions and candidate verification retain work limits and emergency cancellation while omitting
their optional clock backstops, and automatic presolve work uses its default calibration rather
than scaling from `-t`. This marker grants no result authority.

Source setup charges objective inspection, bound closure, integral real-column
recognition and linear preparation to the containing invocation. An arithmetic
preparation cap applies only once the selected completion requires that arithmetic.
An interrupted capture exports no partial projection, and heuristic fallback reuses
the captured plan and ledger. CLI routing holds a scoped view of the shared presolve
meter and releases it before native execution; see
[presolve](07-presolve.md#phase-allowance-and-telemetry).

### Units and boundaries

| Allowance | Unit and owner | Stop surface |
|---|---|---|
| CLI `-t` | Milliseconds, one deadline anchored before loading | Cooperative cancellation; mandatory work can overrun |
| `NodeBudget` | CP decisions plus floor(5 × LS instructions / 4), per solve or worker quota | Exhaustion; completed evidence remains valid |
| `BacktrackParams.maxDecisions` / `maxInstructions` | Decision attempts and native traversal operations | Incomplete result, never exhaustion |
| `SliceBudget` | Search nodes plus policy-priced LP, propagation and inprocessing | Pause |
| Inprocessing ceilings | Propagation-work units per scheduled slice and class, inside the worker allowance | Retained cursors, batches and unpaid atomic debt |
| Learned-memory preparation | Charged observation/preparation work and modeled scratch bytes per attempt | Safe defer, protected floor or completed reclamation |
| Portfolio base, maximum, growth | Shared schedule in node equivalents | Work or time pause |
| LS `maxFlips` / `maxInstructions` | Native instructions per operation or handle | Exhaustion without proof |
| ALNS instruction allowance | Outer repair allowance per handle | Anytime result |
| `PresolveBudget` | Phase work across routing, schedules, probes and rebuilds | Completed reductions retained |
| LP work and iteration limits | LP work proxy and pivots per solve | Certified bounds may survive; no optimum proof |
| Open-theory limits | Policy work, leaves and decisions per theory scope | Unknown; completed proofs only |
| Native arithmetic controls | Per-invocation polynomial, integer or function work | Unknown or a completed checked result |

Missing or `Long.MAX_VALUE` caps mean unlimited; zero prevents entry or optional work.

### Decisions, moves and slices

The solve-wide decision/move currency excludes propagation and LP work. LS
instructions, CP repair decisions, open traversal and retained linear queries charge
the same containing `NodeBudget`, and rebuilding a traversal does not renew it. A
root witness or refutation that needs no decision survives an exhausted allowance.
Private clausal primal search charges the ledger too, but is not counted in the
arm's `nodes` and `lsMoves`, so those counters alone cannot reconstruct the charge.
ALNS charges each outer iteration's declared flip allowance once. CLI statistics
expose `nodeBudgetLimit`, `nodeBudgetSpent` and `nodeBudgetRemaining`, including
overspend.

Continuous candidate completion and joint linear repair convert LP work, plus
exact point recovery, into LS instructions using the slice prices below. Retained
numerical traversal uses the same LP price for its scheduler work; cumulative
source LP funding keeps raw numerical units.
Advisory incumbent completion spends the same companion funding on preparation,
recovery and original-source checking. A changed source context or seed renews
no work.

Slice pricing is solver policy: LP work costs one node per 600 units and propagation
one per 4000 visits. Resumable Boolean clause walks with definition repairs price
factor and objective inspections at that visit rate, and integer implication and
support-queue visits at one per 128000, in addition to native instructions.
Inspection work joins the portfolio's accounting without changing native moves
or their ranking. Atomic overspend becomes debt for later slices, including
work done during private LP rounding, pumps and inprocessing. A private search
leaves repayment with its containing budget. Currencies retain their own units.
Repayment spends the new slice against earlier work.

Pending continuous CP completion retains its numerical phase and cumulative
limits. Work at each pause is charged to its containing slice. Certification and
source publication are still required before consuming a discrete leaf.

Core-guided encoding and baking use the propagation currency and spend no
decisions. The worker's continuation is governed by
[core search](15-portfolio-scheduling.md#boolean-objective-core-search).

### Preparation progress

Local-search initialization and general CP optimization construction retain private
cursors across slice expiry. Buffers, seeding, indexes, root propagation and LP
installation advance in bounded batches, spending time without decision/move charges.
Closing discards the cursor; individual allocations and factor calls stay atomic.
[Local-search preparation](12-local-search.md#projections-and-preparation) and
[CP preparation](15-portfolio-scheduling.md#private-cp-preparation) own those mechanisms.

Encoder construction charges row, term, factor and installer visits. Required
post-presolve installation uses the containing token; optional source passes use
presolve limits. Exhausting an optional allowance cannot skip required installation.
Interrupted construction discards relations and retains charges. Completed immutable
relations can be reused for one consultation unit; live assertions and query state
remain private.

### Component execution controls

`SearchContext.executionControls` supplies the invocation token with its deadline
and meter, native check/decision accounting and policy-owned operation allowances,
bound by `SearchExecutionControlAdapter` before component initialization. The
open-theory pipeline supplies its `OpenTheoryWorkSink`; shared search does not price
native work. The containing sink survives branches, retractions, restarts and
retained queries.

`SearchStopCause` separates timeout, cancellation, native work, checks, decisions,
operation allowance and representation decline. A local operation stop clears when
the next operation begins, without renewing containing allowances. Timeout takes
precedence over allowances, which take precedence over external cancellation and
local decline. Finite and open routing map representation decline to `RepresentationDeclined` and
operation, check, decision and work stops to `BudgetExhausted`. Slice pauses are
lifecycle events, never refutations.
Finite result reconstruction, presolve statistics attachment and portfolio
reduction retain the recorded reason through CLI rendering.

The optional `SearchEvent.BacktrackIncomplete` observation distinguishes finite
optimization returning with an unresolved objective leaf from an undecided
component. It includes the native stop visible at return, when present. The
CLI's verbose stream tags the worker; the event changes no result or allowance.

A Boolean notification that only extends the linear component's trail opens no
operation while the default half-deadline allowance applies: it runs under the
containing control and its shared countdown. A custom allowance, a containing stop
and the assignment that completes the Booleans keep the operation and its poll.

Tight loops poll cancellation at bounded checkpoints independently of accounting;
nested worker operations share one countdown. Entry, bulk allocation, result
delivery and nonpublication exits force a poll. Batching grants no work, and a
stopped query publishes no partial fact, point or conflict. Custom contexts default
to cancellation only.

Native SAT work includes optional storage consolidation. Promotion, copying
and restoration are priced at their actual propagation work, respect allocation
and work ceilings, and preserve the containing allowance.

### Parallel cap

Built-in finite portfolios with more than one lane split the remaining allowance
equally over every materialized worker, remainder in worker order; sequential
portfolios share one allowance. Shared arithmetic invocations split the
decision/move allowance over their parallel slots the same way. Linear portfolios
give a complete worker three quarters when heuristic siblings are present.

Quotas persist across reopens and reseeds and are not redistributed when a worker
finishes or fails, so a quota can stop a worker while other quota remains unused.
Atomic overspend stays visible in the aggregate counter and can exhaust the whole
cap. Worker capacity queries also respect every containing allowance, including
the aggregate instruction price across sibling quotas. Parallel scheduling and
stopping order are not reproducible.

### Native arithmetic allowances

Arithmetic work uses native units inside the containing solve. A conditioned check
receives only the invocation's remaining allowance; branches and retries never
renew it. Native work is forwarded once to the caller meter, separately from decision
charges. Parallel slots retain their quota across reopening. Representation decline
stops one worker; containing stops cancel all. A retained exact neighborhood query
that declines while preparing or initializing its source never reopens it, and its
worker reports `RepresentationDeclined`.

Retained numerical source queries reserve one LP operation per changed authority.
Consultations of the same suspended query retain its reservation and cumulative
numerical allowance, charging active work and elapsed time without charging the
pause between slices. Caller cancellation retires the operation; a cooperative
quantum pause leaves it available for the next slice.
Single-shot numerical execution resumes these pauses until it obtains a result or
the containing cancellation stops it.

Open linear optimization, numerical MIP traversal and joint repair use caller-funded
source LP work. Each slice grants work from the same cumulative ledger. All
admission, preparation, float work, exact continuation, refinement and
certification debit that ledger, including declined attempts. Atomic certificate
checks can overrun a slice.
Exhausting caller work prevents admission to the next phase.
At the end of a slice the pending alternative and its owner remain available.
Standalone optimization advances subsequent slices automatically. The caller may
set cumulative `source-lp-work-limit` and `source-lp-allocation-limit` ceilings.
Both default to unlimited and resuming preserves all charges. Cumulative exhaustion
ends the worker with any checked incumbent and bound it already holds. Sparse
preparation and retained branch coverage apply separate
[allocation safeguards](18-linear-arithmetic.md#state-and-resources).
Optional checked refutation reuse spends the same work and allocation budgets.
Its local limits retire the cache without preventing ordinary queries.
`source-cuts` controls checked source-row
separation in numerical frontier traversal. `source-lp-operations` supplies an independent
operation ceiling. A suspended sparse query retains its operation reservation.
Other source LP clients retain their operation-based admission policy.
Optional decision feedback and point-based source separation share that same
cumulative funding. Exhausted feedback leaves source-order branching complete.

Each retained sparse query keeps a lifetime derived from remaining caller work.
Slice grants do not renew it. Preparation and certification share that ledger.

Optional guidance from completed checks has a bounded construction allowance.
Its failure leaves the checked result intact.

Theory-specific currencies and caps belong to [integer difference reasoning](18-linear-arithmetic.md#integer-difference-rows),
[linear arithmetic](18-linear-arithmetic.md#state-and-resources),
[nonlinear integer](19-nonlinear-arithmetic.md#state-and-resources),
[polynomial real](19-nonlinear-arithmetic.md#state-and-resources-1) and
[transcendental arithmetic](19-nonlinear-arithmetic.md#state-and-resources-2).
[LP certification](21-lp-engine.md#resources-and-cancellation) defines its
own interruption boundary.

### Mechanism and compatibility

`solver.resources.NodeAllowance` owns the decision/move ledger, native
instruction conversion and quota partitioning. `backtrack.NodeBudget` is the
published facade; each facade forwards to one allowance without copying counters.
LP component admission can capture the remaining worker quota as an amortization
horizon. This hint grants no work and never changes the node ledger; see
[LP ownership](20-linear-programming.md#immutable-component-ownership).
Shared counters preserve exact saturating charges across workers. Concurrent
snapshots may span charges. Completed charges remain exact after workers join.
`Cancellation` describes stopping and deadline metadata; `WorkMeter` records work.
`ExecutionControl` binds these separately from arithmetic admission. Stop composition
retains the receiver's accounting; `withAccounting` explicitly selects another owner.
Charging work never evaluates cancellation. `withBoundedPolling()` gives each executing
worker its own countdown, shared by nested work; direct stop observations and quota
enforcement remain immediate. Solver policy owns currency conversions and result semantics.

Arithmetic work reserves bounded credit from persistent worker and containing
pools. Reserved capacity differs from spent work. Temporary contention may defer
admission without establishing exhaustion. Cursors settle used units and return
unused capacity before every handoff, pause or exit, including failure.

---

Previous: [5. LP, MPS and SMT-LIB](05-arithmetic-formats.md) · [Contents](README.md) · Next: [7. Presolve preparation](07-presolve.md)
