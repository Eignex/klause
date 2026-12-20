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

`Assumptions` owns the defensive snapshot of exact pins and derived restrictions
used by ordinary and quadratic engine invocations. Each snapshot copies every
primitive array, including set-restriction offsets and values.

`satisfyUnderAssumptions` includes parameter pins in the operation's scope and in any
returned assumption core. Bound and hole restrictions also qualify infeasibility;
an empty exact-pin set does not make that refutation global.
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
local-search reset throw while it is active. Closing the session closes its active
owner, clears scopes and retained local-search weights, and rejects later operations.
Terminal resumable verdicts stay readable after close; a closed pending handle
rejects further slices.

Results retain captured source semantics even without an assignment. Resumable
handles keep lifetime cancellation across slices, while each slice supplies its own
invocation token; neither wrapping nor resuming renews an allowance.
Session-ownership and objective-coordinate handles preserve live pending-incumbent
trial signals. These signals affect scheduling without renewing work or lifetime.

## Retained state and repair

Fresh calls build fresh traversals. Resumable slices keep their trail or assignment,
RNG and restart progress. Local-search sessions keep learned weights between fresh
calls, capturing them at each published sample or incumbent. Open local-search
streams also exclude searches through other sessions of the same solver, because
strategy and restart state belong to the solver.

Repair handles are a separate internal contract. Their cutoff must be monotone
non-increasing because retained objective-bound clauses survive fragment reseeding;
session push/pop always starts a fresh search. `RepairSearch.beginExact` accepts a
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
The traversal reset clears the preceding fragment's stopped-budget marker without
renewing the containing allowance.
A completed fragment closes its requested strict cutoff only when no improving
working point was found; a better point and completed optimization remain distinct.

A pure Boolean satisfaction repair retains the satisfaction traversal and its prepared
clause state across sibling pins. Its first unpinned query uses the constructed root
directly; a changed or subsequent condition rebinds assumptions above that root. Each query has no objective or finite cutoff; a
checked witness and an exhausted sample-free query remain distinct. Rebinding pops to
the shared assumption prefix, asserts the changed pins and resets query traversal while
keeping the root, cumulative work, learned state and the containing decision allowance. Numeric restrictions, registered integer
rows, symmetry reductions and extra components reject this path. Exchanges require
an internal conditioned-export promise; unmarked exchanges reject it. Portfolio task
lanes can first advance a whole-source query and transfer its retained engine into
a matching task lease. The original source, caller pins, policy and containing quota
must match; transfer retains cumulative work and learned state. A live complementary
Boolean frame can become the query root: the peer owns its opposite alternative,
while descendant frames remain pending. Restarts and learned backjumps preserve
that root, which qualifies the complete query condition. Unsupported paused state
reseeds the matching task instead. Starting a sibling restores the original root and
reseeds its own pins. Retained satisfaction checks its decision allowance before
entering another assertion and charges each committed decision through the shared
execution controls; reseeding renews neither. Lanes acquire the original session
owner through the same guarded wrapper as ordinary satisfaction, and release it on
terminal completion, failure or explicit retirement.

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

During hashed sampling, a stream can retain proof that its zero-hash cell exceeds
the target band. This scalar fact skips later zero-hash rejects for the same
conditioned projection. Interrupted enumeration supplies no such fact, and this
rejection retains no cell witnesses.

## Exact count bounds

Anytime exact counting partitions pure Boolean clause models into independent
components after conditioning. Fixed projected values contribute one, free projected
columns contribute two, and components without projected columns contribute only
existential feasibility. Every enforcing clause participates; a clause satisfied by
a fixed literal contributes no incidence. At least two constrained components and a
nonempty projection are required. Empty projections use one whole-model feasibility
check. Integer, real, unsupported-factor, custom-projection and symmetry-breaking
models retain monolithic counting, with no representative pruning.

Each component traversal reports proven projected assignments as its lower bound and
adds all unchecked or undecided subtree mass to its upper bound. Component intervals
multiply using exact nonnegative integers and share one `maxChecks` allowance,
including root checks. Unvisited existential components retain `[0, 1]`; a proved
zero component makes the product exactly zero even when another is unresolved.
Exhausting `maxChecks` partway through an expansion keeps the unchecked siblings in
the upper bound, and an `Unknown` check keeps its whole subtree there. Subtree arithmetic is
exact, and integer values are visited lazily, so a bounded budget never materializes
a whole domain. `Count.upper == Long.MAX_VALUE` is an unbounded sentinel when the
exact upper mass exceeds the range. Equal saturated bounds cannot prove exactness;
the internal interval must collapse to a representable count.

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
Advisory incumbent completion uses that same companion funding for preparation,
residual recovery and original-source/objective checking. A changed seed or source
context consumes another retained attempt without replenishing the allowance;
unchanged terminal failures do not restart recovery.

Slice pricing is solver policy: LP work costs one node per 600 units and propagation
one per 4000 visits. Resumable Boolean clause walks with definition repairs price
factor and objective inspections at that visit rate, and integer implication and
support-queue visits at one per 128000, in addition to native instructions.
The portfolio passes both grants and its instruction price to retained counted
handles, including session-ownership and objective-coordinate wrappers. Auxiliary
inspection work joins the portfolio's containing work ledger even when an atomic
choice overruns its grant.
An atomic choice completes before its work pause; later slices repay overspend.
Native instruction slices and the containing decision/move quota retain their own
units. Inspection work changes neither candidate ranking nor the native move count.
Inprocessing scans, probes, attachment and retirement enter
that propagation ledger; probe and visit diagnostics add no separate price.
Fractional marks survive slices and the preparation-to-search transition.
Each finite slice retains its monotonic deadline for metadata and binds its time
predicate once when armed. JVM polls compare raw monotonic nanoseconds; rearming
replaces the predicate, including transitions to or from an unlimited deadline.
Overspend debt is settled once and repaid by later slices; a nested private search
leaves debt with its containing budget. Private LP rounding and pumps charge the
same currency, including rejected proposals. Optimization
handles expose the current slice's repayment to optional continuation
reporting through preparation and session ownership. Repayment spends the offered
allowance against earlier work; it is not additional native work or a renewed grant.
Finite optimization behind an external cutoff converts remaining slice work into an
LP operation cap. Saturating arithmetic prevents large allowances from wrapping.

Pending continuous CP completion charges visited numerical work at each pause,
including component solves, without counting a pause as another solve. Its
cursor retains the current numerical phase and cumulative limits; certification
and source publication remain required before the discrete leaf is consumed.
Leaf encoding, row assembly, factorization and certification stay atomic under
the containing token, so a checkpoint can overspend and leave debt for later slices.

Core-guided encoding and baking use the propagation currency and spend no
decisions. An automatically deferred single-lane core worker starts with one base slice per
turn and two seconds of cumulative active time. Completed near-attainment cores can
fund bounded continuation from the remaining caller deadline; see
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

Optional finite real-difference preparation has a cumulative 65,536-visit limit and
10,000-column envelope. Decline discards its whole prefix without refund.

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

Tight loops poll cancellation at bounded checkpoints independently of accounting;
nested worker operations share one countdown. Entry, bulk allocation, result
delivery and nonpublication exits force a poll. Batching grants no work, and a
stopped query publishes no partial fact, point or conflict. Custom contexts default
to cancellation only.

Pure native SAT search can consolidate a mutable Boolean column when its last
backing page is allocated. A sole backing array can transfer directly. Combining
multiple pages charges initialization and copy work to the containing propagation
operation. An active propagation work ceiling can skip the copy, and ordinary
slice accounting includes the completed copy.
Each eligible column bounds the replacement allocation to 4,096 modeled bytes
and accounts for the retained array as protected session storage. One-shot
root propagation and mixed queries keep their sparse columns.

Pure native SAT search can consolidate source and overflow postings during a watch
move after the source replacement pages are paid and the overflow is populated.
Admission prices the directory and retained capacity above the displaced tail
payload. A separate per-session cap bounds physical arrays and overlap during a
copy. The retained array can shrink after a sweep releases its borrow and the
containing work ceiling funds the copy. Optional copies stay outside root
inprocessing. Growth beyond the allowances restores one list's bounded split
storage and charges the restoration. A restored list stays split until it empties.
Empty lists release their arrays and a directory page releases with its last list.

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
source LP work. Each slice grants work from the same cumulative ledger. Admission
costs 1024 work units, including declined and resumed attempts;
source metadata visits, sparse preparation, floating work, exact continuation,
refinement and certification debit their measured work. An admitted small exact
query can finish its bounded certificate checks across a slice boundary.
Exhausting caller work prevents admission to the next phase.
At the end of a slice the pending alternative and its owner remain available.
Standalone optimization advances subsequent slices automatically. The caller may
set cumulative `source-lp-work-limit` and `source-lp-allocation-limit` ceilings.
Both default to unlimited and resuming preserves all charges. Cumulative exhaustion
ends the worker with any checked incumbent and bound it already holds. Sparse
preparation and retained branch coverage apply separate
[allocation safeguards](18-linear-arithmetic.md#state-and-resources).
Opt-in checked refutation reuse charges
support indexing, source reconstruction, proof replay, storage and eviction to
these same ceilings. Reuse admits at most 64 MiB of cumulative modeled allocation
and one eighth of the allocation remaining at its opening. Reaching that local
allowance retires the cache and leaves ordinary numerical queries available.
`source-cuts` controls checked source-row
separation in numerical frontier traversal. `source-lp-operations` supplies an independent
operation ceiling. A suspended sparse query retains its operation reservation.
Other source LP clients retain their operation-based admission policy.
Optional numerical decision feedback debits journal construction, latest-query
replacement, retention and support scoring to the same cumulative source funding. Exhausted feedback retains
source-order branching and every complementary alternative.
Point-based source separation debits its scoring and projection storage to that
same ledger; its extra relaxation receives no renewed work or allocation ceiling.

Each retained sparse query takes its numerical lifetime from the caller's
remaining cumulative work, with a proportional pivot allowance. Slice grants limit
individual advances and do not renew that lifetime. Unfunded clients keep the fixed
query policy. Preparation, certification and atomic overspend debit the same caller.

Optional guidance reuses completed checks. Its index construction spends the check's
token under a 65,536-entry boundary; a private stop discards only the hint. Native
setup prepays source capture, and new controls cannot revive stopped preparation.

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
Shared counters use exact saturating integer cells with the atomic backend used by
Kumulant's relaxed concurrency mode; single-threaded arithmetic scopes use plain
variables. Each `WorkCounter` retains its fixed `concurrency` mode and defaults to
`Concurrency.None`, following Kumulant's stat contract. Counter reads and charges
acquire no mutex. Concurrent snapshots can span several charges; completed charges
remain exact after workers join. Quota
registration alone uses a mutex, and capacity is read before registration.
`Cancellation` describes stopping and deadline metadata; `WorkMeter` records work.
`ExecutionControl` binds these separately from arithmetic admission. Stop composition
retains the receiver's accounting; `withAccounting` explicitly selects another owner.
Charging work never evaluates cancellation. `withBoundedPolling()` gives each executing
worker its own countdown, shared by nested work; direct stop observations and quota
enforcement remain immediate. Solver policy owns currency conversions and result semantics.

Arithmetic allowance cursors reserve bounded credit from persistent worker and
containing `WorkCreditPool`s. Reserved capacity is distinct from spent work; a
sibling holding credit can delay admission without establishing exhaustion. A cursor
returns unused capacity and settles used units exactly once before handoff, pause
or exit, including exceptional exits. Each containing meter receives the same
admitted native units once. Unlimited pools still retain exact saturating charges.
Serial pools use plain integer variables; shared pools reserve available credit
through relaxed atomic compare-and-set and record settled work in a separate
saturating integer counter, without a mutex.

Polynomial native checkpoints read the shared allowance, worker quota and representation
stops without locking, then inspect containing predicates. Representation declines
use published reference cells; worker registration uses a separate mutex. Encoder
preparation latches an observed stop for that capture while
forwarding live deadlines and work meters to its parent.

---

Previous: [5. LP, MPS and SMT-LIB](05-arithmetic-formats.md) · [Contents](README.md) · Next: [7. Presolve preparation](07-presolve.md)
