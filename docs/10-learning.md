# 10. Learning

Search learns from scoped deduction reasons. This chapter follows explanation
lifetimes, conflict analysis and learned-clause retention. Traversal and propagation
are described in [search](09-search.md).

## Explanation lifetime

Propagators supply sound source reasons for deductions and conflicts. An assignment's
undo lifetime can be deeper than the effective level of its reason: Boolean pins use
the deeper of that level and the current decision depth, so an asserting backjump
retains its consequence.

Reasons are built lazily where that is safe. Single-sided linear indicator deductions
record a lazy payload during trailed search, which analysis resolves against the
bounds at the pin by reconstructing them from the undo log; untrailed and two-sided
deductions stay eager. Reasons are built only when a bound actually tightens the live
domain. A reified equality whose target value is a hole keeps that removal as a
premise, because bounds alone cannot justify the conflict. The CP state retains a
bounded workspace for cited bounds and literal assembly in linear explanations.
Nested reconstruction and wide explanations use temporary storage. Each completed
reason owns its literal array.

Mandatory unit-integer `Distinct` matching deletions at the root skip Hall reason
construction. Below the root, deletions reuse the reason for the value's component.
A lazy payload retains the Hall source positions so explanation can reconstruct
bounds and holes at the deduction's trail boundary. Immutable offsets let the
premises name only original integer coordinates. Matching failures
retain the deficient Hall set. Within the value-walk allowance, bounds can lift
across values already occupied by that set, and holes inside its union need no premise.

Assumption cores keep the applied seed prefix when propagation refutes it, or the full
assumption set when the tree is exhausted. Cores are jointly refuted with the hard
model and need not be minimal; an interrupted seeding cannot certify the full seed.

Objective queries can project a completed conflict through historical Boolean
antecedents. During seeding the proof can start from the forcing clause of a
contradicted pin or a learned clause from failed propagation. After tree search a
learned conflict clause must be falsified by the named pins and their root
consequences. The projection resolves eager antecedents until every remaining
literal is negated by a named pin. Root units used without reasons must belong to
the captured baked model. Unavailable or lazy reasons, integer atoms, scoped
assertions, cancellation and the fixed literal, step and visit limits preserve
the certified prefix or full tree core. The query charges projection as propagation
work and polls the containing allowance.

### Table explanations

Table filtering keeps STR2 explanations, built from build-local caches of historical
domains that never cross propagation or undo. The reversible live prefix is committed
once per completed sweep, and sibling branches restore filtering from trailed state.
Ground table deductions record their bound or excluded value at the actual pin's
trail position. Historical cell checks consider only tuples whose target cells fall
in that removal and choose one blocking cell per tuple. Interval deductions and table
conflicts reconstruct the general historical support relation.

Ground relations share an immutable value-to-row index across projection siblings and
sessions, built within a fixed primitive-buffer budget; larger relations keep the scan
path. A reason visits only the postings of its target value or bound range, then
checks the deduction's historical domains. Mutable live prefixes and explanation caches
remain state-local. Index construction and historical reconstruction poll the state's
invocation token: interrupted construction publishes no shared index or reason memo,
and a stopped lazy reason is unavailable rather than an empty premise list, so
conflict analysis discards its unfinished learned result. A completed index stays
available across retraction and later invocations.

An opt-in conflict analysis can retry one unextended ground-table reason,
within fixed row, cell, column and premise limits, against the frozen literals of the
ordinary minimized clause that its original reason did not introduce. It keeps
target-domain scope premises and chooses only blockers present at the deduction's
trail position. The retry replaces an asserting ordinary clause only for a
lexicographically smaller backjump level, LBD or clause size; a local decline keeps
ordinary learning. Frontier-dependent reasons belong only to that analysis and never
enter the marker-only lazy memo.

Several unsupported interior values commit as one domain mutation. Their individual
lazy reasons refer to the pre-batch trail boundary, and each removal keeps its own
carve witness for existing and late equality atoms. Undo restores the prior domain and
removes the batch's witnesses together. Root propagation folds small unary Table
restrictions, so local search samples from the same restrictions.

MDD explanations reconstruct full symbol membership at the deduction's trail
position. A cut path cites the bound or interior removal that excludes its symbol;
later carves cannot become premises of an earlier deduction. Weighted path reasons
use the same historical membership. Each value removal records its symbol, and the
symbol postings (the same bounded immutable representation as Table values) select
that symbol's edges for the cut; storage declines keep the indexed graph scan.

### LP explanations

LP explanations cite source bound witnesses and recursively expanded row, fixing and
cutoff premises, including rows used to substitute continuous terms; an unexpressible
scope withholds the consequence. With LP learning enabled, a bounded deduplicating
pool admits each row tightening as an implication in the persistent CP session, so it
survives undo and propagates in sibling branches. These clauses assume no incumbent
cutoff, so an explanation that rests on the objective cutoff never enters the pool. See
[LP consumer contracts](20-linear-programming.md#consumers-explanations-and-cuts).

A reduced-cost fixing records its reason as a lazy premise payload: the bound
endpoints and literals its certificate read, captured when the fixing is made.
Reading the reason checks that each endpoint still holds and allocates its bound
atom then, so a fixing no conflict reaches allocates no atom; a bound implied at the
root drops out. A held objective cutoff row is a root fact and is never cited.

An external fixing enters CP at the active decision depth without a CP factor owner.
Its explicit premises, when supplied, remain its reason. An immediate contradiction
has no factor conflict clause to analyze; conflicts reached by the ensuing fixpoint
use the factor that actually failed. An unrelated preceding factor's context cannot
provide a fixing's level or conflict reason.

## Propagation and explanation attribution

Opt-in finite attribution keeps fixed family aggregates for factor fires, charged
work, elapsed nanoseconds, deductions and conflicts. Lazy explanation attempts,
completed supports, memo hits and interrupted work stay distinct; an interrupted
build supplies neither a support nor a memo entry. First-UIP resolution credits the
seed and each resolved antecedent, and that family set travels with the learned
object's admission and later use events. Several families can be credited for one
learned object, so these counters cannot be summed as disjoint costs; they describe
participation and consumption, not causal benefit.

Reason identities and learned provenance are kept in bounded tables; eviction or
exhaustion affects only diagnostics, and a missing identity falls back to the
unattributed family. Retirement releases a clause's provenance and the diagnostic
entries aliasing its literals; compaction preserves provenance by object identity.
The native SAT lane credits its clause family without constructing general propagator
projections, and its fire counter counts propagation calls rather than factor
invocations. Disabled attribution keeps no diagnostic maps. Attribution preserves
propagation order, cancellation, historical trail boundaries and reason authority;
eager support cost is part of factor propagation, and lazy reconstruction overlaps
the containing solve's work and time.

## Conflict analysis

`ConflictAnalyzer` walks the implication graph backwards from a conflict, resolving
each step against the antecedents of the resolved variable in reverse assignment order,
until exactly one literal at the current decision level remains: the first unique
implication point. The graph spans Boolean variables and integer order literals
uniformly. Factors emit per-factor conflict reasons and record antecedents on every
force, so the analysis resolves through non-clause deductions instead of treating
them as leaves. A variable with no antecedent is a decision, assumption or root fact.

Folding an antecedent into the nogood is delegated to a `ConflictResolvent`:
`ClauseResolvent` is the default and sound fallback, and the pseudo-Boolean resolvent
below is the alternative. A learned constraint carries its backjump level, its LBD
(the number of distinct decision levels it touches) and whether it asserts after
backjumping; a root conflict learns nothing. The variables seen during analysis form
the bump set for VSIDS and CHB.

`ClauseMinimizer` shortens every first-UIP clause before it is emitted: first by
self-subsuming resolution, then by binary-resolution minimization. Dropping a
redundant literal yields a stronger implied clause, so the result stays an asserting
nogood. The redundancy memo is cleared before each conflict, since levels and
antecedents belong to that analysis.

An opt-in redundancy preflight checks remaining sibling leaves, cycles, coupled
integer atoms and cached failures before the first child expansion of a DFS frame,
when that child has an uncached recorded lazy reason. Eager, cached and off-trail
derived reasons follow ordinary traversal. Boolean pins and stamped atoms expose a
leaf only through a null recorded reason; lazy markers, empty premise lists and
off-trail derived atoms do not establish a leaf. The preflight shares the containing
propagation work and token, changes no premise's deduction-time trail boundary, and
an interrupted preflight withholds the unfinished analysis result.

Two analyzers share this construction. The native CP analyzer learns over CP reasons
and stores into the native clause database. The shared first-UIP analyzer in
`SearchSession` learns over component reasons and stores into `SearchLearning`; a
shared conflict with usable reasons asserts and backjumps, while a sound resolvent
that cannot assert keeps chronological fallback. Unexplained component
publications cannot supply missing antecedents.

A traversal that blocks a consumed model at root keeps resolving conflicts the same
way: optimization, satisfaction and enumeration apply an asserting learned
consequence at its level and step back one level on any other failure. The blocker
is a clause in the search scope, never an arithmetic source, so learned clauses,
PB rows and integer rows derived after it follow from the source constraints, the
objective cutoff and the blockers.

Native analyses are counted by seed: `learningAnalysisArithmeticSeeds` and
`learningAnalysisFactorSeeds` for factor conflicts with and without an integer
arithmetic source, `learningAnalysisClauseSeeds` for external conflict clauses and
`learningAnalysisDecisionSeeds` for a decision against a prior pin. These and the PB
counters below omit a zero count from the report.

## Learned-object authority and lifetime

Native clauses, shared clauses, pseudo-Boolean rows, integer rows and source
refutations keep specialized stores under the same lifecycle contract:

| Boundary | Contract |
|---|---|
| Construction | A candidate supplies no authority until its owner admits its derivation. Native conflict analysis uses historical reasons; shared analysis requires expressible component premises. |
| Admission | The store owns the retained payload and its scope. Clauses and arithmetic rows must follow from the session model with every conditional premise represented. Source refutations require checked source revision, objective and conditions. |
| Assertion | A retained object is evaluated against the current assignment before it can supply consequences. Imports are examined even when their watched root facts were assigned before attachment. |
| Consumption | A deduction or conflict reaches the owning search state. Checking or retaining a candidate alone is insufficient. A source unit is consumed only when traversal installs its split and implication; a reused refutation closes its covered node. |
| Retirement | Watchers, queues and identities move together. Native compaction retains objects referenced by live pins or saved integer reasons, then remaps both live and historical IDs. Shared pins own copied clause reasons. Checked source evidence remains immutable after cache eviction. |

An assumption is a decision premise, never an unconditional source fact. Learned
clauses preserve those premises through resolution. Permanent objective bounds and
model blockers belong to the containing search scope. Clause exchange requires
compatible problem and objective contexts; repair pools filter permanent assertions.
Clauses attributed to another origin keep it and are not re-exported. PB and integer
rows are not clause-portable. Shared component clauses remain session-local; source
refutations import only into conditions that imply their recorded support.
The objective cutoff row of a minimization belongs to that scope too. The session
registers it permanent ahead of every learned object and outside the lifecycle
stages; compaction keeps it and every object before it, so its lazy reasons keep
naming it. A clause a minimization worker learns from its cutoff or its blockers
excludes only points no better than an incumbent that worker has already offered
to the portfolio or a verified incumbent the pool already holds; the row bound comes
from that incumbent's assignment, never from a rounded or gap-adjusted cutoff. A
worker that exhausts after importing such a clause, or under a row that followed a
shared incumbent, reports its search exhausted under a shared bound, and the
portfolio reads optimality from its own incumbent pool once every lane has checked
its pending incumbents.
A neighborhood search instead holds its row at its caller's cutoff, which only
tightens across rebinds, so its row-derived learning holds in every later binding;
its session withholds clause exports, because no peer shares that cutoff.

Retraction removes assignments, not admitted deductions. Learned units and objects
whose implications retract are examined again after undo. Pending attachments survive
earlier conflicts and cancellation. Suspension keeps stores and pending attachment;
cancellation withholds unfinished analysis or checking and grants no refutation.
Retiring a source cache releases its indexes under the containing
allowance. An optional recheck after a consumed implication retracts can retire with
its object; it does not keep a reason of its own. First assertions and live or
historical native reasons remain protected. Native fixpoint cancellation stays sticky
until its component owner retracts the interrupted decision; replacing the token alone
does not resume that partial state.

The common counters are `learning{Kind}{Stage}`, with kinds `Clause`, `Pb`,
`Integer` and `SourceRefutation`, and stages `Constructed`, `Admitted`, `Asserted`,
`Consumed` and `Retired`. Construction counts candidates presented to admission,
including duplicates and declines; the other stages count each stored object once in
its retained lifetime. Native and shared reports remain separate. Source assertion
means a checked application in a compatible condition, and a returned unit can still
be declined by traversal before consumption. These counters describe ownership and
use, not proof coverage or independent validation.
`learningFailuresWithoutReason` counts the traversal's node prunes and the conflicts
that no component resolves into a learned consequence; it is omitted while zero.

### Learned memory

Opt-in sharing observations report clause payload, allocated index capacity and
copied trail-reason payload, through the charged, cancellable, bounded observation
described under [sharing accounting](14-portfolio.md#memory-observation). Observation
never invokes retirement or materializes a reason. An owner-aware aggregate counts
each primitive payload or allocated index once, including aliased reasons, and prices
modeled references at eight bytes per slot; completeness covers the enumerated owners,
not the worker's whole heap. Diagnostic payload categories can alias and cannot be
summed to reconstruct the ownership totals. Partial data and historical peaks cannot
authorize a byte-limit decision.

The opt-in `learned-memory-bytes` soft limit reads that deduplicated ownership:
native and general clauses, arithmetic rows, private index capacity, copied reasons,
pending attachments and retained inprocessing buffers. Its protected floor covers permanent
assertions, live and saved reasons, pending first assertions and interrupted root
publication, together with the metadata, reference containers and postings those
rows need. The floor is conservative, not a minimum compacted representation.
Pressure can release optional pass buffers; interrupted propagation or publication
keeps them. Close detaches the native generation, and reseeding keeps compatible
learning while invalidating obsolete pass snapshots.

Reclamation runs at safe propagation and branch boundaries, independently of
restarts. `learned-memory-work` and `learned-memory-scratch-bytes` bound each attempt.
Unchanged ownership reuses its last maintenance result across short resumed slices,
and store, trail, atom, pass or scope changes invalidate it, so search does not spend
whole slices repeating a decision. An interrupted optional observation waits for an
ownership change, while direct reclamation stays retryable; retired-storage cleanup
precedes observation and resumes while its cursor advances. Changed work, scratch or
byte-limit settings renew the opportunity, and cancellation withholds further
maintenance until ownership changes. A reclamation attempt retains any cancellation
it observes while preparing a sweep, ownership sample or compaction, so a later
bounded poll cannot report it as a budget deferral.

Consecutive clause-cap cleanup attempts share the active search worker's stop-polling
cadence, including sessions created under a preparation token. Mutation checkpoints
and continuation checkpoints consume the same countdown; full token reads decide
whether an interruption pauses the slice or ends the search.

Outside propagation, learned-store maintenance (reduction windows, retired-slot
and watch cleanup, page and index release, and compaction) runs in bounded steps
funded from the containing work and scratch grant. Each step is charged before
it publishes. A step the grant cannot fund defers with its cursor and the store
intact, and search continues, above the soft limit if protected state or unfunded
preparation requires. Cleanup and page or directory release never remap live
handles; handles change only through compaction, which invalidates or rebuilds
the reduction windows, heaps, queues and candidate cursors indexed by them.
Full native or general compaction runs a cancellable preflight of all arrays,
watches, reasons, queues and event indexes with a conservative envelope for its
indivisible publication, defers without mutation on cancellation or an oversized
envelope, and otherwise remaps the whole generation and trims retained capacity.
Native storage envelopes are funded before allocating the retention mask or scanning
clause ownership, so an unfunded fixed envelope defers without a pass over the clauses.
An unfunded native cap protection check defers classification of the current row.
An unfunded retired metadata release leaves the row at the head of its cleanup queue.
Both return directly to the containing maintenance attempt.
Work debt and bounded steps promise no hard pause latency. Thresholds and default
retention are separate policy decisions.

## Native SAT lane

A pure-Boolean model whose factors are all clauses runs on a dedicated lane. The
`nativeSat` setting auto-dispatches by default: the lane is selected exactly when the
propagation projection is eligible, and a custom clause projection makes it
ineligible. Native SAT reads the problem's immutable clause literals in source order
and uses the model's factor indices as clause handles. Compatible workers borrow one
immutable index of source-order handles and units from their propagation projection.
The shared index stores handles in three bytes when the factor indices fit.
An untouched posting reads its blocker from the source clause's first watch pair.
Workers keep their list sizes, retired flags, changed postings and overflow private.
Size and replacement pages allocate on demand. If both pages of a two-page size
column are allocated, an append consolidates them into one retained array and
charges the copy to propagation. Overflow reference pages release
when their last list empties. Base watch positions use byte pages for short rows
that move a watch and a compact wide-position table for longer rows. A position
column of up to 2,048 bytes consolidates multiple pages once all its pages are
allocated and charges the copy to propagation. Satisfaction traversals count
constructed sessions by their actual propagation backend; a constructed session
alone establishes neither search work nor source completion.

Propagation is two-watched-literal unit propagation over a trail pointer, without
per-factor dispatch or integer order literals. A satisfied blocker settles a posting
before the clause is scanned. The lane shares the general trail, pins, antecedents
and conflict analyzer. It wakes directly from the pin trail. Boolean truth values
and decision pins use byte pages. Decision levels, reason handles, antecedents and
pin positions also allocate private pages as their variables are touched.
Learned clauses
own copied literal arrays in bounded reference pages, with a replacement-scan cursor
per clause. Reductions compact handle and reference columns without copying surviving
literal arrays, and empty pages release their arrays without changing live handles.

Reduction uses a bounded window over non-permanent learned clauses that keeps the
lowest LBD and stable-handle keys after permanent and tier-protected ownership. Its
heap steps, cursors and pending retirement survive later restarts and appended
clauses; compaction resets them before handles change. An authorized retirement
invalidates any pending classification or admission of its row before the metadata
can be released. A later use protects a pending
eviction, and units, pending rechecks and current root reasons survive. A retired row
stops propagation and export and releases its literal array. Retirement marks the
posting lists of its two watched literals; propagation entering a marked list first
drops its retired postings in one ordered pass, charged to propagation, so the sweep
that follows visits live postings only. Funded cleanup otherwise removes retired
postings while preserving live posting order, and a cleanup scan suspended on a list
that propagation changed starts over. Window calls, charged work and permanent,
active and retained counts stay in the released session's lifecycle totals.

General CP ranks learned clauses, pseudo-Boolean constraints and integer rows in the
same candidate index, and permanent arithmetic constraints contribute to its floor.
Pure-Boolean clauses keep a current-reason count updated by pinning and retraction,
which full compaction remaps with their factor IDs. Other constraints are checked
against current Boolean and integer reasons, saved integer bounds and pending first
assertions, through a funded snapshot or, when that does not fit the slice, directly
per owner; an interrupted check keeps the candidate. Retired factors become inert
stable-ID slots that propagation queues and active readers skip. Integer rows own
their position in a reference cache, so retirement unlinks a row without scanning the
others; full compaction rebuilds cache positions and remaps integer-event
subscriptions.

Learned clauses over integer bound atoms post into the atom watch lists with blocking
literals, as Boolean postings do, and refresh them when a fire finds the other watch
true (see [finite propagation](09-search.md#finite-propagation)). A clause that a true
blocker satisfies is not dispatched when its watched bound literal becomes false.
Learned pseudo-Boolean rows, integer-row guards and the objective cutoff row post
without a blocker and wake on every falsification.

Root simplification retires a pure-Boolean clause it has replaced through an opaque
admission handle captured before the replacement is admitted. Captured handles hold
no clause payload, survive factor-ID remapping, and are rejected as stale after a
later compaction generation. The caller authorizes retirement only after replacement
propagation and required root and peer publication finish; authorized requests stay
kernel-owned when optional pass buffers are released, and a round-robin continuation
rechecks current reasons and pending attachments so a protected request does not
block later ones. Reseeding or closing the scope invalidates outstanding handles.
Selected retirement reports logical disabling, payload unlinking and physical
release separately.

## Pseudo-Boolean learning

`pbLearning` auto-enables cutting-plane analysis for pure-Boolean models. Explicit
enablement admits Boolean conflicts in mixed models. The seed, each loaded source
constraint and each reconstructed reason must contain only Boolean coordinates;
integer order, equality and hole atoms keep clause fallback before Boolean indexing.
Models without source Boolean variables skip PB analysis because they cannot supply
a Boolean premise; explicit enablement retains its containing cancellation checks.
An asserting native PB result takes precedence over shared clause analysis and stays
in the CP store. Other mixed conflicts keep shared clause analysis.

The resolvent is a linear `≥` nogood seeded from the violated bound. Each step
rounds the reason up after division by its pivot coefficient, then adds it to cancel
the pivot. Weakening and saturation keep coefficients bounded and canonical. These
nonnegative combinations with Chvátal-Gomory rounding preserve implication. Exact
coefficients and degrees survive scaling, weakening, division and retention; degree
reduction uses the positive-literal degree captured before changing signed terms.
Mandatory arbitrary-precision and reified PB projections can supply arithmetic sources.
A reified side adds its inactive indicator with the body's complete positive degree,
so it remains conditional after undo. Indicator deductions use the opposite
implication's contrapositive. Negated equalities keep clause fallback. Retained
rows whose complete activity fits signed-word propagation use covering watches;
wider rows propagate exact slack with a static watch on each literal. Both expose
arithmetic reasons to later conflicts and use ordinary clause retention.

PB analysis and integer-row analysis each receive a work and cumulative modeled
allocation allowance from `arithmetic-learning-work` and
`arithmetic-learning-allocation-bytes`, inside the containing propagation scope.
Operand sizes price exact arithmetic. A local decline keeps clause resolution;
containing cancellation withholds the unfinished result. `learningPbAttempted`
counts PB analyses and `learningPbDerived` their PB results. `learningPbDeclinedResource`
counts allowance declines, `learningPbDeclinedOverflow` combinations that lose their
positive degree and `learningPbDeclinedFailed` every other decline. PB assertion
sorts literals by retained level and scans exact available weight and suffix maxima. A permanent
retention mark prevents forgetting; it does not establish logical scope. Source-valid atom
channeling clauses and incumbent restrictions can both have that mark. Observers
of enforcing incidence read complete PB terms and established values, because the
weighted covering watch set is only a propagation wakeup index. Unknown constraint
kinds or unnameable atoms withhold a complete-incidence claim.

## Integer row learning

`integerRowLearning` is independent of pseudo-Boolean learning. The curated single-core
backtrack-only (`cp`) optimization portfolio enables it on `satOptimized`, `selector-switch` and
`lp-default` for finite integer models whose sources have only mandatory linear
rows and integer columns. An explicit `integerRowLearning` setting, recipe pool, arm
count or source search annotation uses the configured learning mode. The admission
and reuse controls apply to the selected workers without changing that scope.

On the automatic `selector-switch` route, the first admitted nonroot row acts
through its native publication subtree. After a pop below its publication level,
it stops contributing propagation, arithmetic reasons and duplicate suppression.
The learned store keeps its historical premises until ordinary reclamation can
remove it. A first row admitted at root retains ordinary lifetime, as do the
worker's subsequent rows.

Mandatory finite `Linear` inequalities and the explaining half of equalities provide integer
rows. Mandatory `ExactLinear` rows provide the same source when every coordinate is
integer and the complete compact or arbitrary-precision projection preserves their
constants, term order and relation. Real or activated exact rows keep clause fallback.
Reified integer rows preserve the signed indicator selecting the inequality or
equality side, including the strict integer complement of an inequality. Each
resolved endpoint must name a historical arithmetic source with its exact guard
false-literal and historical guard truth. Compact lazy markers retain their deduction
boundary; eager arithmetic endpoints reconstruct that boundary from the bound journal.
Original and retained arithmetic rows can supply both conflict seeds and endpoint reasons.
The objective cutoff row of an all-integer objective supplies both through its compact
or arbitrary-precision linear projection. A cutoff row with Boolean terms explains its
deductions to clause analysis but declines as a seed and endpoint.
Resolution checks violation on the merged integer terms before normalizing the
conflicting row. The activity is a multiple of the coefficient divisor, so flooring
the normalized bound preserves the comparison.

Integer value probes in an integer-only session keep their completed clausal
refutation and omit an arithmetic proof the caller cannot attach. The probe
retains its native conflict levels and factors. This path requires alternate table
reasons to be disabled and reports `learningIntegerProbeSkips`.

`integerRowAdmission=false` keeps the enabled learner's integer decision naming,
funded row derivations, mapped-target checks and native conflict selection. Attachment
stores its completed first-UIP clause without attaching the derived row, and the
`selector-switch` first-row subtree scope stays inactive. It does not
disable mandatory arithmetic or previously retained rows. `learningIntegerDerived`
counts completed native derivations and
`learningIntegerAdmissionDeclined` counts this admission control's declines; neither
counter establishes retained admission or consumption. Admission defaults to enabled
and does not itself enable integer learning.

`learningIntegerDecline{Cause}` counts derivations that produced no row, one counter
per cause: `Root`, `FallbackNonasserting`, `FallbackEmpty`, `FallbackTarget`,
`AssertionUnavailable`, `SeedSource`, `SeedBooleanTerms`, `SeedNormalization`,
`SeedNotConflicting`, `NoQualifiedEndpoint`, `CombinationLostConflict`, the allowance
causes `Work` and `Allocation`, and `Overflow`. `learningIntegerUnusable` counts derived
rows whose mapped assertion or shared premises are unavailable, once per row.

`learningIntegerEndpointDecline{Cause}` splits `NoQualifiedEndpoint` by the last endpoint
discovery: each decline counts once, under the latest stage any endpoint of the row reached,
so the causes sum to the decline total. In stage order, a bound reason that is no arithmetic
source is `Other`, `Decision`, `ExternalReason` (an eager reason no factor owns),
`RelaxationPremise`, `OtherFactor`, `UnsupportedLinear` (a linear factor without an integer
source projection), `ElementSupport`, `RetainedIneligible`, `CutoffBooleanTerms`,
`PseudoBoolean`, `LearnedClause` or `Clause`. An arithmetic reason then declines for missing
deduction `History`, an endpoint `Used` earlier in the derivation, a `Source` guard or
projection, a `SourceShape`, an unsupported `RawEndpoint`, a `CombinationShape`, or a
combination that stays `Nonconflicting` after reason rounding.
`learningIntegerEndpointPresent{Cause}` counts the declines in which any endpoint reached each
stage. `learningIntegerEndpointAfterPivot`, `learningIntegerEndpointAfterUnasserted` and
`learningIntegerEndpointAfterDuplicate` count declines whose derivation had already eliminated
an endpoint, produced a nonasserting row or produced a duplicate row.
`learningIntegerUnusable{Cause}` splits `learningIntegerUnusable` by the first failed check:
`SharedContext`, `TargetTrail`, `MappedAssertion`, `GuardShape`, `GuardPremise`, a bound
premise that exceeds its node allowance (`BoundPremiseLimit`, a deferred replay included) or is
`BoundPremiseUnavailable`, `BoundPremiseUncited`, a deferred bound replay whose owner or prefix
order fails (`BoundPremiseReplayOwner`, `BoundPremiseReplayOrder`), whose publishing state has
since been undone (`BoundPremiseReplayHistory`) or whose rebuild fails otherwise
(`BoundPremiseReplayBuild`), `Cancelled` and `Overflow`. Zero counts are omitted.

`integerRowReuse=false` keeps retained rows' propagation, historical clausal
explanations and lifetime, and excludes those rows as arithmetic seeds and endpoint
reasons in later analysis. Integer analysis, row attachment and row firing report
their charged native work, including interrupted work. Attaching an integer row
installs both bound watches for each term with one sparse-index search. Each event
keeps its own posting order. Firings after each row's first firing have their own
counts. A useful firing changes a propagation count
or detects a contradiction. Retirement counts cover the learned store's policy.
Session teardown and mixed-store retirement work have no separate integer-row totals.

The raw requested bound, reconstructed at the deduction's trail position, must
support the eliminated live endpoint; a hole-snapped stronger endpoint keeps clause
fallback. Interior holes in the remaining terms stay in the actual domains and do
not prevent a source-implied combination. Historical exclusions clipped by a pivot
move remain conservative: a bounded tail walk uses historical membership to exclude
later carves. Disequalities and unsupported projections keep clause fallback.

A selected variable-array `Element` can seed a conflict from either side of its
selected equality. Its positive index-equality atom keeps the source index, offset
and selected cell identity, including when the atom is created after selection. Only
a bound conflict of that equality is arithmetic; Element support explanations remain
clause reasons and cannot supply a numerical endpoint reason. Repeated cells keep
their selected index guard, and a result alias supplies no arithmetic row.

Opposite-sign nonnegative combinations use arbitrary-precision integer coefficients,
exact activity and gcd normalization with downward rounding of the upper bound.
Normalized rows retain sorted coordinates; cancellation merges their terms in linear
time and removes zero coefficients before normalization.
Unit cancellation scales retain immutable coefficient values without identity products.
Ordered source coordinates use array normalization directly; unordered, repeated or
zero terms pass through aggregation before normalization.
Once the coefficient gcd reaches one, normalization copies the canonical terms and
keeps the bound without further gcd or identity divisions. Activity accumulates checked
signed words and promotes the partial sum at the first product or sum overflow.
Wide coefficients enter exact accumulation directly; failed word attempts remain
charged to the containing allowance.
Historical assertion checks use checked words for contributions and residuals when
they fit, and retry exact arithmetic on overflow without changing raw-target or hole checks.
Saturation expresses the row as a positive cover over integer distances from declared
box endpoints and caps each weight at its degree. Box degree accumulation uses checked
words and promotes the partial sum on overflow; wide coefficients remain exact.
If ordinary cancellation loses the conflict, scaled mixed-integer rounding can reduce
the reason before another combination. A checked conflict remains valid on the same
live bounds while its row is unchanged. A transformed row has its own activity
check. Reductions cite only declared domains.

Endpoint discovery uses a heap ordered by historical deduction position, with
coordinate order breaking ties. Unsupported projection kinds are excluded before
marker reconstruction; eligible endpoints share one lazily allocated array of packed
trail and coordinate priorities. Eager reasons supply their priority from the bound
journal; source expansion and marker reconstruction wait until an endpoint is selected.
An analysis caches validated source identities and
normalized inequality sides; every consultation still checks historical guard truth,
raw requested bounds and membership. Incompatible guards decline before historical
bound reconstruction. Discovery, arithmetic, candidate ordering and duplicate scans
share a per-analysis work allowance and cumulative modeled allocation allowance,
inside the containing propagation work and cancellation scope. Scalar work accounts
for operand word sizes. Exhaustion discards the optional derivation and keeps the
completed clause fallback; containing interruption withholds unfinished analysis.
Row width, decision depth, derivation length and retained-row count have no separate
fixed limits. Retained rows use ordinary learned-store retention.

Unsupported seed projection kinds keep their completed clausal analysis without
constructing integer discovery state. A box reduction whose degree already covers
every coefficient and needs no rounding retains its normalized row without rebuilding
term storage.

Each combination must remain conflicting. Its live minimum is the sum of the
scaled premise minima plus a correction for each shared coordinate whose terms
have opposite signs. The correction is the smaller scaled magnitude times the
width of the live interval. The fixed box allows an analysis to reuse premise
minima. All remaining corrections are nonnegative, so a positive partial residual
already certifies a conflict. The learner materializes conflicting combinations
and declines an empty result. A retained row must propagate against the
session's historical domains at its first-UIP clause's native backjump and at the
mapped shared target, preserving clausal backjump selection. The raw assertion target
must have been a member of its historical domain: a later carve cannot remove that
earlier membership, and a historical hole cannot supply a raw bound assertion.
For a sole finite component with named integer decisions, shared bound publications
can retain the establishment position and the shared decision prefix until a reader
needs the proof. Only the live owning component can resolve the native checkpoint,
scoped root and assertion revision. Native graph visits and shared premise visits
spend one proof allowance. Native reason construction follows the propagation work
and cancellation limits. Inherited publications must precede the proof that cites
them, and named facts must have been active at publication. The shared walk caches
the reconstructed terms after validating the complete proof. A missing historical
reason or retracted prefix leaves the shared premise unavailable. Other component
configurations freeze the proof at publication.

Foreign unavailable bound premises keep clause analysis. A retained row suppresses a
new consequence only with identical normalized coefficients, a stronger bound and an
unconditional or identical guard; a duplicate intermediate can continue its derivation.

Rows keep at most one distinct signed guard; a source needing a different guard
cannot join the combination. A guarded row asserts only where its guard already holds at both
the native and mapped shared target. An inactive guard withholds arithmetic
propagation, its activation wakes the row through a literal watch, and guard
negations remain premises of every retained-row deduction and conflict.

A compact retained row can certify once that its term widths and activity sums fit
signed words throughout the owning session's root box. Its propagation then uses
unchecked word activity with the same bound updates and reasons. Other rows keep
checked word or arbitrary-precision propagation.

Rows belong to the prepared session's coordinates and source factors. Assignment
reconstruction does not authorize replaying a row in another preparation, assumption
container or objective context, and only the owning store attaches the typed object.
Opt-in integer learning gives finite satisfaction, enumeration and optimization
traversals a session-local shared atom registry that reserves the prepared Boolean
coordinates before naming integer decisions and their complements. The registry is
bounded; an exhausted registry stops the traversal as indeterminate. Without names,
a non-root integer decision cannot supply a shared premise and mapped admission
must decline. Every native conflict cascade repeats the mapped-target assertion
and complete premise checks before admitting a typed result; an unavailable
mapping keeps its clausal fallback, including cascades reached through an LP
consequence. Mapped-row admission validates named, active premises through the same
bounded traversal as clause construction without materializing a discarded clause.
Within one fixpoint publication, complete conjunctions of active
named assertions can share bounded proof subgraphs, and conjunctions retain every
child; an unavailable, unnameable or inactive leaf withholds reuse, and the memo
ends with the publication callback. Fixpoint facts already implied by shared
integer endpoints keep the shared premise without reconstructing a native proof.
The CP state reuses cleared traversal buffers between reconstructions. A pending
frontier wider than the traversal budget is released after the reconstruction.

Rows share the learned store and integer bounds propagation. A successful row
assertion also keeps its first-UIP clause in the native store; the two constraints
can prune different branches, publish their deductions together from the undo
position before either assertion, and follow their own retention policies. Retained
row deductions freeze eager historical clause premises, including the signed guard,
without compactable factor IDs. Arithmetic reuse reconstructs their deduction boundary
from the bound journal and validates the retained row's raw historical consequence.
Integer bound event subscriptions wake rows after undo and are remapped or removed on
forgetting. A live bound reason or a reason saved in undo protects its row from
retirement; after those references retract, retirement removes its guard and endpoint
subscriptions, and later conflicts use the retained rows' clause explanations. Only
clauses are shared across arms. Row satisfaction tests the complete maximum activity;
a satisfied endpoint literal cannot discharge the row or certify a root contradiction.

## Arithmetic diagnostics

A rolling capture can focus on the first admitted integer or PB row, retaining its
derivation and later consumers inside the fixed event and word allowances.
Focused PB literal and weight payloads share a term allowance derived from the word
capacity; oversized payloads are omitted without suppressing later consumers.
PB weight serialization requires an attached, accepting trace.

Single-core finite source execution can attach a native-session observer through
the ordinary portfolio factories. The hook wraps each selected recipe's selector
notification, preserving its fresh selector, choices and other notifications. It
identifies the worker and exposes its actual session before branching, including
replacement sessions. Observation does not select a recipe or grant source authority;
its work spends the containing invocation allowance.
Native diagnostic snapshots preserve factor indices, including generated difference
systems, and record each graph edge with its weight and guard.
The first integer attachment observation records the visible domain intervals and
Boolean pins at publication, then records net integer bounds and their final reasons
after each native fixpoint. The capture labels interrupted and conflicting stages
before retraction. Coordinate and journal caps and interior holes can omit payloads.
The visible frontier is an observation of selected native state.

An optional native-session `ArithmeticLearningTrace` records bounded arithmetic
analysis events before conflict retraction: seed and fallback literals, integer
endpoints and historical row domains, signed guards, native and shared targets,
decline categories and stored arithmetic consumers. Historical domain holes exclude
later carves, and storage identities survive factor compaction and retire with their
constraint; only changed bounds or Boolean pins count as consumer events. The trace
is absent by default, stops with explicit truncation at its fixed limits or an
arithmetic value outside its signed-word event format, reads
existing state without reconstructing reasons or running propagation, and supplies no
proof or source-mapping authority; an incomplete trace cannot establish exhaustive
applicability.

Successful integer cancellation records the selected variable, source factor,
historical deduction position and whether the reason needed mixed-integer rounding.
These choices bind a long derivation without guessing its pivots from the final row.

## Learned-clause retention

Native forgetting starts at restart boundaries with a configured cap. Permanent and
glue clauses (default LBD at most 2) survive; remaining space favors lower LBD. Cap
eligibility and survivor quotas count active constraints, so stable retired slots do
not consume the quota. A resumable root continues a pending window before branching
while it advances, taking further attempts within the same slice; an unfunded
attempt lets search proceed and stays retryable at later restarts. A completed pass
waits for the next restart before aging tiers again, and reaching the active quota
completes the pending pass without starting another tier epoch. Below the cap,
retired-slot cleanup uses the containing grant without aging tier policy.

The general store also reduces between restarts, so the cap holds whether or not the
search restarts. Its cap counts only rows that may retire: permanent rows (model
blockers, channeling clauses, the objective cutoff row) never enter the ranking and
take no share of the cap. At each node boundary, after propagation reaches its
fixpoint, a window a restart started runs to completion; otherwise a pass starts once
those rows exceed the cap and a tenth of the cap has been admitted since the previous
completed pass, spreading one pass's work over a proportional number of conflicts.
The pass takes funded steps until it completes, stops advancing or observes
cancellation. A stalled pass waits for another tenth of the cap, and a cancelled one
keeps its window pending for the next boundary. Steps run at any decision level: the
general policy protects every row that a current Boolean reason, integer bound
reason, saved undo reason or pending first attachment names. With a peer exchange, a
step between restarts retires only rows admitted before the last glue export, so
every own row is still offered to export. A completed pass runs the
handle-preserving retired-row cleanup; compaction stays at restarts and roots. The
native lane counts every active clause against its cap and reduces only at restart
boundaries.

The SAT preset enables capped tiered retention:

| Tier | Initial classification | Lifetime |
|---|---|---|
| Core | At/below glue threshold | Never deleted |
| Mid | Through LBD 6 | Survives reduction; idle clauses demote to local |
| Local | Above LBD 6 | Aggressively deleted; conflict use promotes to mid |

Tiers persist independently of later LBD. [LearnedClauseDb](../klause/src/commonMain/kotlin/com/eignex/klause/propagation/LearnedClauseDb.kt)
and [SearchLearning](../klause/src/commonMain/kotlin/com/eignex/klause/solver/search/SearchLearning.kt)
own the native and shared stores.

General and custom cap selection uses the same handle-preserving window: a max-heap
over the best eligible LBD keys that each funded step can resume without a
whole-store buffer. Protected reasons and policy survivors reduce the heap quota, as
native permanent clauses do, and a pending eviction that gains protection also
consumes it. Current or historical reasons can keep additional rows above the soft cap. The
default native policy keeps its LBD and handle heap across reductions; native LBD keys
are immutable between admission and handle remapping, and only new admissions,
first uses and mid-tier aging carry classification work. Epoch markers keep a demoted
mid row for its demotion window and prevent duplicate effects when use and aging
overlap; a use after classification enters the next epoch and stays protected by the
fresh eviction check. Core, permanent, glue, unit and reason protection keep their
ordinary authority. External tier changes request a rescan, a custom policy first
aborts the incremental index without retiring a live row, and post-undo replay
protects its queued clause handles and learned units. Incomplete trail propagation,
conflicts and root publication defer the window.

General retirement replaces a row's payload with an inert stable-ID slot and releases
its watch positions, integer-row cache entry and deferred or diagnostic aliases.
General and native metadata live in pages reached through a fixed-path page table;
admission funds page and index growth, and releasing a page's last row releases it
without renumbering live handles. Retired postings stay owned until propagation or
funded cleanup removes them. The integer event index is dropped whole only when it
holds no integer row and no held objective cutoff row. Selection and the following
retired-slot compaction share one grant, compaction receiving only the remainder. Root simplification
transfers its fresh residual literal array into the learned store; other admissions
copy borrowed arrays. A protected row keeps its complete metadata page.

Shared learning uses stable handles and bounded owned indexes for clauses, LBD
ranking, watches, signatures and live reasons, and is uncapped by default. Capped
reduction keeps glue clauses, units and recent clauses, then retires eligible clauses
in descending LBD order, older clauses winning ties. A window fixes its admission
boundary, so appended clauses enter a later window, and epochs keep recent-use
protection without a whole-store reset. The modeled-byte soft limit runs
independently at propagation boundaries; units, glue clauses, live reason owners and
pending first attachments form its floor, while copied trail reasons and queued
component publications stay privately protected. Logical retirement disables
propagation before watch, signature and index removal releases payload and metadata,
and a partial release keeps its owner and cursor across calls. Root reseeding releases
obsolete copied reasons; terminal release drops shared learning without rewriting
lifetime counters. A cancelled automatic scan permits one propagation opportunity
before another attempt, including when a suspended decision retracts and retries.

---

Previous: [9. Search and propagation](09-search.md) · [Contents](README.md) · Next: [11. Search policies and completion](11-search-policies.md)
