# 10. Learning

Search learns from scoped deduction reasons. This chapter follows explanation
lifetimes, conflict analysis and learned-clause retention. Traversal and propagation
are described in [search](09-search.md).

## Explanation lifetime

Propagators supply sound source reasons for deductions and conflicts. An assignment's
undo lifetime can be deeper than the effective level of its reason: Boolean pins use
the deeper of that level and the current decision depth, so an asserting backjump
retains its consequence.

[BooleanReasons](../klause/src/commonMain/kotlin/com/eignex/klause/propagation/BooleanReasons.kt)
owns each pin's level, forcing factor, antecedents and trail position. A compact
root records only forcing factors and derives levels from assignments unless
seeded. Retained sessions use dense arrays or native pages sharing the assignment
promotion budget. Public metadata arrays remain live after materialization.
Reclamation protects live factors and remaps their handles in the same storage.
Undo notifies retraction listeners before releasing the reason, then clears the
assignment and metadata before notifying the variable picker.

Reasons can be constructed lazily from historical domains and antecedents.
Each completed reason owns its premises, including the holes and guards needed
to justify the deduction. Crossed atoms can share an immutable one-literal
reason for the same frontier. Each state caches only the last such reason,
and replacing it leaves earlier trail entries intact.
Propagator projections share immutable source
structure while retaining mutable explanation state in each session.
Bound-atom composition and linear explanations use separate scratch storage
within that session. Each retains buffers for up to 4,096 input terms.
Wider explanations use temporary storage and preserve all their premises.
Hole and bound explanations borrow a separate list and set while collecting
distinct literals in order. The state retains these buffers for up to 4,096
literals. A nested explanation gets its own storage.

Assumption cores keep the applied seed prefix when propagation refutes it, or the full
assumption set when the tree is exhausted. Cores are jointly refuted with the hard
model and need not be minimal; an interrupted seeding cannot certify the full seed.

Objective queries can project a completed conflict through historical
antecedents to a core of the named pins. Missing reasons or cancelled and
unfunded projection leave the certified prefix or full tree core available.

### Table explanations

Table and MDD filtering reconstruct historical support relations to explain
exclusions. Immutable posting indexes can be shared across projection
siblings. Live prefixes, reachability and explanation scratch remain
state-owned. Reasons use domains at the original deduction boundary and
exclude premises established later. Interrupted construction or reconstruction
publishes no reusable partial index or reason. Table snapshots cache one historical
hole per column inline and allocate a map only for additional holes. A regular
constraint reconstructs just the prefix and suffix around a deduction. Its cut
buffers are reusable within one state for up to 65,536 layer-state cells and
65,536 literals. Each completed reason owns its literal array.

A batched interior exclusion retains each removal's own history for equality
atoms. Undo restores the prior domain and removes the batch's witnesses
together. Root Table restrictions also constrain local-search sampling.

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

Clause minimization strengthens the implied first-UIP clause by eliminating
redundant literals using their resolution reasons.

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
Discrete single-variable optimization excludes a consumed model at root through the
tightened objective bound alone and posts no point blocker.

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
registers it permanent ahead of every learned object and outside the lifecycle stages,
so compaction keeps it and its lazy reasons keep naming it. The native lane holds the
cutoff in its engine, outside the clause store, so compaction and retirement never
reach it; its lazy reasons name it through a reserved reason slot, not a handle, and
its pins and conflicts feed clause analysis like a clause's. A clause a worker learns
from its cutoff or blockers excludes only points no better than an incumbent it has
offered or a verified incumbent the pool holds. A worker that exhausts after importing
such a clause, or under a row that followed a shared incumbent, reports exhaustion
under a shared bound; the portfolio reads optimality from its own pool once every lane
has checked its pending incumbents.

A rebindable neighborhood search scopes its learning to the binding in force. Its
binding top is the search run's stable root level as the rebind sets it; every fact at
or below it, a pin, a consequence of one, or a bound atom, holds for the whole binding.
Conflict analysis therefore drops such a literal instead of citing it or resolving
through it: clause resolution and minimization skip it, pseudo-Boolean resolution
substitutes its value, integer row learning does not pivot through a bound fixed there,
and shared analysis filters it from every resolvent. A conflict that rests on no literal
above the top refutes the binding, and the search reports it exhausted as it does a root
conflict. Explanations may skip premises at or below the top for the same reason; the
linear and cutoff-term explanations do. Clauses built outside conflict analysis while
the binding holds, LP nogoods and reduced-cost fixings, take the same treatment; an LP
nogood still pending when the binding ends is dropped. Every deduction made while the
binding holds is stamped no lower than the top, so no fact conditioned on the binding
reads as a root fact. Every own object admitted under the binding, clause, unit,
pseudo-Boolean or integer row, native or shared, holds only under it. Ending the
binding first retracts to a shared level whose native level lies below the top, so no
reason names such an object, then retires them all in one pass from the newest object
down to the first index admitted under the binding. Each store records that index when
the binding begins; compaction, the only renumbering, moves it with the rows. A
retraction below the top while the binding holds would leave analysis dropping literals
that are not binding facts, so the session rejects any propagation, assertion or
learning between such a retraction and the end of the binding. Peer imports, structural
channeling, permanent rows and the cutoff row with its bound stay, as does everything
admitted before the first binding. A binding that adds no native level conditions
nothing. While a binding holds, the search exports no clause and publishes no LP
nogood; it keeps importing.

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
Repeated maintenance is governed by ownership and grant changes. An interrupted
observation supplies no complete sample. Funded storage cleanup can resume.

Outside propagation, learned-store maintenance runs in bounded steps funded
from the containing work and scratch grant. A step that cannot be funded
defers with its cursor and store intact. Cleanup preserves live handles.
Compaction remaps the generation, including live/historical reasons, watchers,
queues and candidate indexes. Preparation must be funded and complete before
indivisible publication. Search can continue above a soft limit when protected
ownership or unavailable preparation prevents reclamation.

## Native SAT lane

A pure-Boolean model whose factors are all clauses runs on a dedicated lane. The
`nativeSat` setting auto-dispatches by default: the lane is selected exactly when the
propagation projection is eligible, and a custom clause projection makes it
ineligible. Native SAT reads the problem's immutable clause literals in source order
and uses the model's factor indices as clause handles. Compatible workers borrow one
immutable index of source-order handles and units from their propagation projection.
Workers keep private watch changes, metadata and learned payloads.
Propagation is two-watched-literal unit propagation driven directly by the
trail, sharing the general pins, antecedents and conflict analyzer. A minimization's
objective cutoff runs at each unit-propagation fixpoint (see
[traversal](09-search.md#traversal-and-branching)).
A satisfied blocker settles a posting before the clause is scanned.

Reduction ranks native learned clauses in a bounded window by LBD and stable
handle after permanent and tier protection. It retains live and pending
reasons, separates logical retirement from posting and storage release and
remaps indexes only at compaction. General CP applies the same lifecycle to
clauses and learned arithmetic rows, including saved integer reasons.
Interruptions preserve pending cleanup and its charges. A general restart
defers unfired learned attachments before resetting the worklist. Compaction
remaps pending factor IDs in both the worklist and the atom wake queue.
Native clause propagation advances its own trail cursor.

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
A conflict runs PB analysis only while the session holds a constraint the resolvent
loads with coefficients: a PB, cardinality or reified PB source, or a retained PB
row. Over clauses alone, cutting-plane resolution keeps degree one, so saturation
returns the first-UIP clause the clause resolvent derives more cheaply. The native
SAT engine and the objective cutoff supply only clauses. A row admitted later, by
retention or mid-life presolve, enables PB analysis from the next conflict for the
rest of the session. A unit-coefficient, degree-one PB result is a clause and goes
through the same minimization as a clause resolvent result.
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
positive degree and `learningPbDeclinedFailed` every other decline.
A permanent retention mark protects a constraint against forgetting while its
logical scope remains governed by its premises. Consumers of enforcing incidence
must inspect complete PB terms. Covering watches provide only propagation
wakeups.

## Integer row learning

`integerRowLearning` is independent of pseudo-Boolean learning. The curated single-core
backtrack-only (`cp`) optimization portfolio enables it on `satOptimized`, `selector-switch` and
`lp-default` for finite integer models whose sources have only mandatory linear
rows and integer columns. An explicit `integerRowLearning` setting, recipe pool, arm
count or source search annotation uses the configured learning mode. The admission
and reuse controls apply to the selected workers without changing that scope.
Neighborhood repair searches keep a stable root and assert fragment pins as named
assumptions above it, so shared atom names survive rebinds; rows learned under a
binding retire with it.

The automatic `selector-switch` route can scope its first admitted nonroot row
to the publication subtree. Retraction below it retires its propagation and
arithmetic reuse while preserving historical reason ownership.

Mandatory finite `Linear` inequalities and the explaining half of equalities provide integer
rows when every coordinate is integer and the complete compact or arbitrary-precision
projection preserves their constants, term order and relation. Real or implied rows keep
clause fallback.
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

Integer conflict learning can decline optional derivation when the surrounding
traversal cannot attach the result, retaining its certified clausal outcome.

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
causes `Work` and `Allocation`, `Overflow` and `Wide`. `learningIntegerUnusable` counts derived
rows whose mapped assertion or shared premises are unavailable, once per row.
`learningIntegerDividedReasons` counts resolution steps that used the divided reason, and
`learningIntegerPropagationWorkWide` the part of `learningIntegerPropagationWork` spent in
retained rows outside the word kernel.

`learningIntegerEndpointDecline{Cause}` splits `NoQualifiedEndpoint` by the latest discovery
stage any endpoint of the row reached, one count per decline, so the causes sum to the
decline total; `IntegerEndpointDecline` lists the stages in order, from bound reasons
that are no arithmetic source to arithmetic reasons that decline on history, guards,
shape or rounding. `learningIntegerEndpointPresent{Cause}` counts declines in which any
endpoint reached each stage, and `learningIntegerEndpointAfter{Pivot,Unasserted,Duplicate}`
count declines whose derivation had already eliminated an endpoint or produced a
nonasserting or duplicate row. `learningIntegerUnusable{Cause}` splits
`learningIntegerUnusable` by the first failed check, one cause per `IntegerRowUnusable`
entry. Zero counts are omitted.

`integerRowReuse=false` keeps retained rows' propagation, historical clausal
explanations and lifetime, and excludes those rows as arithmetic seeds and endpoint
reasons in later analysis. Derivation, attachment, firing and the upkeep of row
activities charge native work, including incomplete work.
Event and retirement counters describe store ownership and use.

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

Each resolution step keeps the exact opposite-sign combination, which scales both rows
to cancel the pivot, while its activity over the root domains stays within the
signed-word kernel of retained rows. Past that, scaling would multiply the conflict
side's coefficients again at every step, so the step divides the reason by its pivot
coefficient instead, with the division rule pseudo-Boolean learning uses, over
distances from the declared box endpoint that maximizes the activity. A term the
divisor does not divide is weakened by its remainder or rounded up, whichever keeps
more violation on the live box, so the pivot coefficient becomes one and the conflict
side enters the sum unscaled. When the divided sum no longer conflicts, the step keeps
the exact combination. Combinations use exact coefficients, activity and gcd
normalization with downward rounding. Saturation and scaled mixed-integer rounding
derive valid rows from declared box endpoints, preserving conflict under the live
bounds before admission. Combination and division run in checked word arithmetic
while every intermediate value fits and in arbitrary precision otherwise; both tiers
give the same row and charge the same operand-priced work, so allowances bind at the
same step. Other checked-word kernels also use arbitrary precision when necessary.
An asserting row whose activity leaves the word kernel is declined, and the conflict
keeps its clause.

Endpoint discovery considers historical arithmetic sources and their guard
truth, raw bounds and domain membership. The analysis spends per-analysis work
and allocation allowances within the containing propagation scope. Exhaustion
retains a completed clause fallback. Every transformed row must remain
conflicting on the live box. A resolvent that a retained row of the same direction
subsumes is not stored, and resolution continues past it. The retained-row cache
indexes rows by direction hash under linear hashing, so that test visits only rows of
the resolvent's direction, and admitting or retiring a row splits or merges a bounded
number of buckets.

A retained row must propagate against the session's historical domains at its
first-UIP clause's native backjump and at the
mapped shared target, preserving clausal backjump selection. The raw assertion target
must have been a member of its historical domain: a later carve cannot remove that
earlier membership, and a historical hole cannot supply a raw bound assertion.
A finite component publishes each integer bound above its root as a handle: the
native establishment position and level, and the shared decision prefix. A reader
expands the handle into the proof the first time it needs it. The handle stays valid
while the native level and the shared prefix stay on their trails, since a later
mark of a live level only extends the journal past the position. The replay checks
that the bound held at the position and was established at the published level. Each
replay walks native history under the allowance an eager proof had, and the reader's
proof allowance counts the terms it yields. Native reason construction follows the
propagation work and cancellation limits. Inherited publications must precede the
proof that cites them, and named facts must have been active at publication. The
shared walk caches the reconstructed terms after validating the complete proof. A
missing historical reason or retracted prefix leaves the shared premise unavailable.

Foreign unavailable bound premises keep clause analysis. Retained rows
deduplicate only compatible guards and normalized terms with a stronger bound.
A row keeps at most one signed guard, which must hold at both assertion targets
and remains a premise of later deductions.

Rows belong to the prepared session's coordinates and source factors. Assignment
reconstruction does not authorize replaying a row in another preparation, assumption
container or objective context, and only the owning store attaches the typed object.
Opt-in integer learning and integer neighborhood repairs give traversals a
session-local shared atom registry that reserves the prepared Boolean coordinates
before naming integer decisions and their complements. The registry is bounded;
integer bound decisions beyond its capacity keep unnamed premises so explanations
and mapped row admission decline without stopping the traversal. Explicit theory
atom registrations still decline when exhausted. Without names,
a non-root integer decision cannot supply a shared premise and mapped admission
must decline. Each native conflict cascade repeats mapped-target and premise
checks.
Shared premise reconstruction respects the establishment position, decision
scope and historical native reasons. A declined mapping keeps clausal fallback.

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

The optional native-session `ArithmeticLearningTrace` records bounded diagnostic
events before conflict retraction, including arithmetic derivations, historical
domains, mapped targets, guards and later consumers. It spends the containing
invocation allowance, marks truncation explicitly and reads existing source and
native identities without constructing proofs or running propagation. A native
observer attaches through regular recipe selection, preserving the selected
worker's behavior and identifying its actual session across replacements.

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

The general store reduces between restarts on a conflict schedule. At a node boundary
after the fixpoint, a pass starts once an interval of recorded conflicts has passed since
the previous scheduled pass; the interval grows by a fixed increment after each one. Such
a pass keeps core rows, mid rows, rows used since the previous pass and protected rows,
ranks every remaining idle row and retires a fixed share of them, worst LBD first, so the
store grows with the conflicts instead of filling to the cap. The cap stays a hard
ceiling and counts only rows that may retire; permanent rows (model blockers, channeling
clauses, the objective cutoff row) take no share of it. Once those rows exceed the cap
and a tenth of the cap has been admitted since the last completed pass, a pass retires
down to it. Passes take funded steps at any decision level:
the general policy protects every row a current reason, saved undo reason or pending
first attachment names. With a peer exchange, such a step retires only rows admitted
before the last glue export. Compaction stays at restarts and roots. The native lane
counts every active clause against its cap and reduces only at restarts.

The SAT preset enables capped tiered retention:

| Tier | Initial classification | Lifetime |
|---|---|---|
| Core | At/below glue threshold | Never deleted |
| Mid | Through LBD 6 | Survives reduction; idle clauses demote to local |
| Local | Above LBD 6 | Aggressively deleted; conflict use promotes to mid |

Tiers persist independently of later LBD. [LearnedClauseDb](../klause/src/commonMain/kotlin/com/eignex/klause/propagation/LearnedClauseDb.kt)
and [SearchLearning](../klause/src/commonMain/kotlin/com/eignex/klause/solver/search/SearchLearning.kt)
own the native and shared stores.

General and custom cap selection use resumable windows that preserve
handles, quota and row protection. Reclamation checks live and historical
reasons and pending assertions before retirement. Retired postings remain
owned until their cleanup completes, and compaction uses the remaining grant.

Shared learning also uses stable handles and is uncapped by default. Capped
reduction retains glue, units and recently used clauses, then retires eligible
clauses by LBD with age breaking ties. The modeled-byte soft limit protects
live reason owners and pending attachments. Logical retirement disables
propagation before payload and index release. Suspension and terminal cleanup
preserve the appropriate lifecycle counters.

---

Previous: [9. Search and propagation](09-search.md) · [Contents](README.md) · Next: [11. Search policies and completion](11-search-policies.md)
