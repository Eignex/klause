# 20. Linear programming

Finite relaxations, mixed-integer models and [linear theories](18-linear-arithmetic.md)
share one floating revised simplex. Open theories always certify its results exactly;
finite search and presolve accept them within tolerances for sources that declare a
positive feasibility tolerance ([numerical and exact deductions](21-lp-engine.md#numerical-and-exact-deductions)). Model-facing
adapters assemble source-aware rows; the engine solves and certifies them; consumers
interpret the result in source coordinates. Shared search owns integer and Boolean alternatives.
LP feasibility alone establishes no integrality.

## Boundaries

```text
CP / COP, mixed-integer models, open theories, shared search
                         |
           model adapters, LpPropagator, effort policy
                         |
         exact model, bound trail, float solve, certification
                         |
       simplex.basis, simplex.exact, lp.lattice, util
```

[RevisedSimplex](../klause/src/commonMain/kotlin/com/eignex/klause/lp/engine/RevisedSimplex.kt)
is the floating implementation and
[ProductionLpEngineFactory](../klause/src/commonMain/kotlin/com/eignex/klause/lp/engine/LpEngineFactory.kt)
the default factory. Production and unscaled rollback factories share construction
with immutable scaling options; each constructed solver owns its numerical state.
`ComponentLpSolver` composes independent blocks for solving and certification.
`lp.engine` depends only on `util`, `simplex.exact`, `lp.lattice` and
`simplex.basis`; model assembly, factors, propagation, presolve and search stay
outside it, and consumers use interfaces and factories. See
[system boundaries](01-introduction.md#system-architecture).

Component discovery uses Util's dense disjoint set over structural columns sharing
a row. Blocks retain first-seen column order; columns in no row stay outside child
layouts and use their bounds directly.

`lp.lattice` is a leaf over `util`, owning exact integer matrix reductions and
triangular-block bounds. Its sparse fraction-free elimination polls cancellation
between row combinations and after bounded chunks of support entries, charging
only visited work. An interrupted reduction returns no rows, pivots, dependency
indices or inconsistency claim. Sparse integer rows carry optional exact interval
sides. A unimodular column transformation keeps each row's activity interval.
Open integer refutation assembles these rows after mutable substitutions and
reads the sorted coefficients and bound sides during divisibility and interval
checks.

## Exact source row projections

Native exact linear rows keep their rational source meaning independently of
finite filtering and numerical emission. Compact coefficients use the integer LP
builder; wider coefficients use an exact positive row normalization whose rational
entries remain certificate authority beside the floating projection. A
normalization that cannot project to finite nonzero floating values declines.
Exact rational projections, lattice rows and cut projections share coefficient-map
ordering. The conversion can map source coordinates to private matrix columns
before sorting, and each caller chooses whether to retain zero entries. Coefficients
are copied at their original arithmetic width.

The compact builder combines duplicate terms in source order with checked
arithmetic. It counts the resulting nonzeros before writing the compressed
columns, so canceled terms require no matrix storage.

Exact-linear preparation keeps templates for every source row and original column.
Unconditional rows are installed up front; guarded, Boolean-dependent and
disjunctive rows materialize when asserted, and a row enabled by an integer
indicator records both bound premises and retires when the pin retracts. Bounds
retract with the search scope while definitions stay available to siblings. These
definitions supply no witness authority: publication checks the original rows.

Compatible discrete preparation views retain immutable source-row templates and exact
integer endpoint metadata through their selected projections. Compact rows retain
canonical integer memberships and reusable coefficient buffers, reading primitive
source constants at their declared width. Each build maps source coordinates into
its own columns; the numerical builder copies coefficients into its private rows.
Guarded rows read the current pin on every emission. Bounds, premises and numerical
owners belong to the current build.
Templates retain neither a basis nor a checked claim.
Admission counts one row for an unconditional `Linear` factor; its coefficients
are domain independent for fixed-layout planning.
Within a feasibility-pump invocation, admitted preparation can retain its completed
root assembly for later distance objectives. Reuse requires a compact discrete
layout without auxiliary columns or row premises, cheaper objective mapping than
completed construction, and a combined 262,144-unit storage ceiling. The invocation
keeps its source and propagated root fixed. Shared finite domain tables require
contiguous input domains and retain a bounded endpoint snapshot; changed bounds
or holes retire the assembly before another objective consumes it. Stable source
declarations need no repeated domain scan. Each objective gets private costs and
a fresh numerical solver; preparation, declined mapping and interrupted work spend
the same LP allowance. Pinning still realizes each proposal through propagation.
Exact bound columns materialize only when an import needs them. Each endpoint
definition retains one completed normalized column; changing an open upper side
replaces the cached column without linking prior versions. Preparation reserves
pending construction work and retained storage inside its existing ceilings;
actual construction charges the consuming import. An already exact import retains
its matching column directly, without constructing a duplicate definition.
Completed and interrupted template preparation and import work also debit the owning
LP allowance. Import reports its actual charges before publishing authority and
rechecks cancellation after that debit.
Retained-source assembly and fixed-layout installation adopt the same immutable exact bound objects after a
complete match against the current normalized column, including its origin, tag,
integrality and both bound sides.

Factor identity preserves a row definition; row rewrites replace it. Factor
memberships retain their source integer and Boolean arrays without rebuilding a
tagged list. Component construction folds repeated factor roles, and integer and
Boolean coordinates remain distinct even when their numeric IDs coincide. Component
snapshots retain their row definitions, exact endpoints, stated bound sides and
objective coefficients. Unchanged row incidence retains the component partition.
Bound or objective changes replace affected snapshots;
joining rows replace merged components and retain unrelated ones. Explicit namespace
remaps, changed dimensions or semantics and source-to-finite transitions reject the
prior binding. A foreign source cannot use a prepared template index. Continuous,
custom and unsupported projections retain their ordinary emission paths.

Ordinary unchanged preparation validates ordered factor identities, integer endpoints,
stated bound sides, the objective constant and every component cost before sharing
the completed collections. Source-factor order indexes rows directly, and the
integer-bound map indexes exact endpoints without component lookup maps.
Component references retain the cost-coordinate
order. A failed match uses selective reconstruction; a source revision alone cannot
authorize reuse. The new source binding owns no predecessor snapshot, so repeated
compatible preparations retain no generation chain.

Earned selective reuse is the default source-preparation policy. Admitted
preparation validates row identity and exact bound sides before retaining selective
metadata and enabling pump assembly reuse. Node engines own their numerical
component partitions. Ordinary node, primal and shaving consumers
carry disabled, object, complete-index and admitted controls through
objective-specific engines and standalone sparse admission. `LpPlan.sourcePreparation`
selects this policy, and an explicit `LpConfig.sourcePreparation` overrides it
without enabling numerical techniques. The finite pipeline carries the same choice
through pre-bake LP checks and harvest before constructing the engine. Admitted construction
first completes its LP without speculative metadata and marks the existing
namespace token. A later completed consumer can allocate a 16-unit source-scoped
record and accumulate construction work. The marker carries no work credit or
numerical state. A preparation attempt spends
no more inspection work than those completed builds supplied. Deferred exact columns
debit the consuming LP when materialized; their potential storage remains within the
262,144-unit ceiling. A failed attempt requires further completed construction
before retrying; its inspection and replacement record still spend the current
allowance. Admission work supplies no additional solver grant. Numerical recipe and
repair eligibility ignore the preparation choice in an otherwise unchanged default
plan. It neither creates an LP owner nor disables an LP-free proof path.
Component-owned and admitted sparse-trial engines keep their explicit preparation
route. LP harvest also eagerly prepares definitions for its later engine bake.
Admitted ordinary consumers compile unary integer bound conditions into source rows.
The stated source root bounds and the constructed column bounds must both imply a
condition before the row is omitted. An open required side or a widened constructed
bound keeps its row. Row and bound changes use the current source binding. Each
check spends the current allowance. Regional, gated
and component-owned root layouts retain their row definitions. A later consumer
that can omit bound rows compiles missing conditions within its allowance, retaining
unrelated row and endpoint definitions. Interrupted compilation preserves the last
complete snapshot; repeated consumers reuse the completed conditions. Numerical owners and
source row maps are assembled independently for the emitted rows.
A selected view whose handoff checked
ordered factor identities carries the same immutable layout token, so subsequent
template preparations need no duplicate row scan. Other rewrites and explicit
namespace remaps carry fresh tokens and validate their actual factor identities.
Bound changes replace their exact objects and retain unrelated row and bound definitions.
This mode retains no duplicate component partition or component-bound maps; numerical
consumers assemble those definitions in their own layout. Template component observations
therefore describe only the ordinary mode. Switching back to that mode constructs its
partition before complete-index reuse. The selective mode's source definitions carry no objective authority:
every assembly reads costs and the objective constant from its current objective,
so changing that objective requires no source-template cost scan or replacement.
Every templated mode can adopt compact integer bound columns during construction after
checking the normalized origin, width, stated sides, integrality and source tag.
Fixed-layout imports and retained source-fragment imports create no temporary exact
column for a matching template. IEEE and retained exact-state imports keep the
full exact-column compatibility check.
An identical stable source-domain table authorizes endpoint metadata reuse without
a repeated scan. Shared domain arrays require endpoint checks, including raw views
carrying a finite session's table; model identity or type alone supplies no such proof.
The ordinary mode retains its complete-match check. Both modes publish only completed immutable
snapshots within the same containing allowance and storage cap. Admission records
share those source/finite publication slots and keep no predecessor. Their capture
and replacement debit the containing allowance before publication; cancellation
withholds the record and the next consumer. Construction funding has its own phase
observation and supplies neither a checked result nor source-acceptance authority.

Template construction polls and charges the containing token, including failed
attempts, and caps visits and retained storage at 262,144 modeled units each.
An incomplete attempt publishes no snapshot. Compatible views share one atomic
publication slot per source/finite scope, including temporary presolve bakes.
`lp.relaxation.LpPreparationCache` owns retention, admission, construction funding
and the inheritance mechanism; a selected factor projection carries its cache and
decides which derivations inherit it.
Engine views and unremapped projections inherit the namespace and slots, and only
a view with checked ordered factor identities keeps the row-layout token. Appended,
replaced or remapped selections start a fresh cache, so their factors never meet a
predecessor's templates. Preparation and
actual row/bound emission have separate observations in the existing LP phase ledger;
they do not establish numerical result reuse or certified deduction consumption.
Template observations accumulate fixed scalar totals per owning sink; immutable
phase maps materialize at snapshot, retaining declined preparation work and observed
zero emissions without a map allocation per consumer.
Sparse-trial assembly uses the same source templates and keeps its own admission,
factorization and certification allowances.

Element hulls share an index-value selector across properties of the same integer
index. Constant properties use one joint distribution, preserving their choice
correlations; variable entries keep their bounded big-M links. Admission enumerates
at most 1024 root choices within each array's index range, excluding root holes,
and charges shared columns once against the aggregate LP size guard. Open source
index bounds decline the hull. Selector presence follows live index membership;
source definitions identify the index and value independently of the emitting
factor or its array offset. Retained factor emissions reuse those definitions and
may retain duplicate channel rows. Their row estimate remains conservative.
Automatic admission treats all properties sharing an index as one candidate,
declines incomplete groups and admits the smallest complete groups within the
existing aggregate size budget. The ordinary small-hull threshold applies per
group. Each engine applies its selected indexes to retained rebuilds; changing the
objective resolves the caller's admission intent again. Root pruning removes a
complete index group together.

The objective-cone relaxation follows integer, Boolean and real objective support
through supported linear and Boolean factors. Ordinary, exact and continuous rows
extend the same closure; pinned real atoms and integer indicators retain their
activation premises when emitted. Integer big-M reifications and optional hull
families stay outside this projection. Disconnected rows are omitted, while a
connected dominant component remains subject to the ordinary size and work guards.

## Numerical authority

Derived rows are plain rows. Linear consequences of nonlinear factors, McCormick and
other product envelopes, Boolean RLT rows, rounded wide rows, gated real atoms and
retained cuts carry their exact coefficients, strictness and validity premises, and no
tolerance of their own. Both sides of a fixed-product equality share the sorted column
sequence. Conditional rows keep their Boolean or integer-bound validity
premises through rebinding, row scopes, layout changes and exact capture. Under numerical
deductions the float LP checks every row, source or derived, under its own feasibility
tolerance on its scaled working rows; exact deductions read the exact rows at zero
tolerance ([numerical and exact deductions](21-lp-engine.md#numerical-and-exact-deductions)).
Only acceptance of a relaxation's point reads the source's row exponents
([tolerance publication](05-arithmetic-formats.md#tolerance-publication)).

The exact matrix, costs, objective sense/scale/constant, bounds, strictness,
integrality, origins, source premises, ordered basis and nonbasic statuses determine
the problem. Floating factors, values and reduced costs are revision-keyed working
state; pricing weights and progress traces are heuristic history and supply no
admission, allowance or certificate authority.

The model uses `[A | I] x = b` with bounded structural and logical columns.
`ExactLpModel` supports arbitrary bounds and origins; re-centering changes bounds,
RHS and objective constant together. Compact Long inputs keep authority beyond
`2^53`, wider data uses rationals, and a Double input denotes its exact IEEE value.
Projection to Double must not infer fixedness from equal rounded endpoints. The
engine supports missing bound sides and FREE statuses. MPS decimal authority is
separate; see [MPS semantics](05-arithmetic-formats.md).

`LpModel` is the normalized form the floating simplex consumes: lower bounds shifted
to zero, `>=` rows negated and logical columns appended over a Long core, with an
optional binary64 view for real data and an optional exact working state.
`authoritativeModel` imports it into `ExactLpModel`, keeping IEEE input bits.
`ExactLpModel.toIntegerModel` goes the other way only for consistent, integral,
non-strict data with zero lower sides, unit objective scale, no external objective
constant and Long values carrying no IEEE provenance; LP capture uses that integer
form.

## Consumers, explanations and cuts

Polynomial adapters use the envelope rows of `LinearEnvelopes.kt` and
`CertifiedEnvelopeLp` to assemble exact square and bilinear relaxations outside the
engine. An owner retains its
matrix for coordinate objectives and tangent additions inside one immutable query
scope. A forward and reverse pass of exact row certificates tightens its bounds
before numerical solving. Row
addition retains exact state until a query needs a numerical owner. A coordinate
direction without an endpoint that relaxes every inequality supplies no finite
coordinate bound and needs no numerical objective query. A temporary
trial pins proposed coordinates in sequence. Prepared row terms and incidence
remain within that owner; changed pins schedule incident rows and their derived
bounds, with at most two visits per row between choices. A simple proposal that
already satisfies the rows skips the trial trail. Only the exact primal/dual
checker against the retained scope can certify it; trial pins never narrow that
scope. Spatial child boxes create separate owners. Certified LP infeasibility
refutes the relaxed scope; objective certificates bound source coordinates, while
LP points require the caller's original nonlinear witness check. Shared search
owns integer rounding, antecedents and retraction.

The transcendental adapter uses the same scoped owner for private function
arguments and results. It spends the invocation's cumulative allowance on row
generation, projections, numerical solves and exact certification. Only checked
refutations and source-validated witnesses can decide a scope.

Consumers decide when to request certified bounds, fixings, conflicts or witnesses
and how to apply and retract them. Their policy stays outside the engine. Floating
values used as guidance in this chapter (rounding targets, value preferences, source
coordinates, scores, orderings, estimates and observations) supply no bound,
witness, refutation or certificate authority, train no history unless stated, and
leave ordinary search every alternative they reorder. The only floating authority
is the numerical deduction mode and the source-tolerance acceptance of a leaf
optimum ([numerical and exact deductions](21-lp-engine.md#numerical-and-exact-deductions)).

The trivial objective bound caches Boolean contributions only with no retained
decisions. Its baseline contains permanent root facts; later pins and backtracks
update a reversible penalty. Before installation is safe, each read scans the
current assignment. A propagator's effective reason level does not establish that
the search is at its root.

An integral objective bound can lift to the residue of a defining equality.
The lift reduces the equality endpoint and the objective bound modulo the divisor
before applying signs or differences. If the lifted bound exceeds the signed
domain representation, propagation keeps the available objective bound.

Finite tuple-packing substitution exposes placement selectors as ordinary Boolean
columns. Per-Table choice rows and shared occupied-value capacities use the core
cardinality projection, independently of scalar Table hull admission. Native source
reconstruction recovers the selected tuples; an LP point alone supplies no witness.

### Bounding and explanations

[LpPropagator](../klause/src/commonMain/kotlin/com/eignex/klause/lp/bounding/LpPropagator.kt)
maps source decisions to bound assertions, retracts through the trail and supplies
bounds, fixings and Farkas conflicts under an effort governor. Farkas
explanations cite the selected bound witnesses and all contributing row premises;
every learned literal is false at the conflict and implied by the cited antecedents.
An advance through empty LP scopes retains a rollback mark and allowance charge
for each level. The ordinary owner adopts numerical state once at the destination.
After the first incumbent, an unchanged retained owner whose initial root
exhausted shared credit without a reusable basis charges one unit for each
additional empty rollback mark.
Popping a scope removes witness premises for the discarded assertion suffix.
A structural remap reconciles the premises against the remaining assertions.
One integer or disjunction leaf cannot refute its sibling branches.
A numerical node refutation can check the failed component on the same source state
and lift its checked row weights into the parent relaxation for learning. The
clause reads parent row premises and the component's structural bound witnesses.

Under a multi-term objective whose cutoff a held row asserts, a node whose relaxation
bound reaches the cutoff is explained by duality: the minimizing bounds of columns
with nonzero reduced cost and the premises of rows with nonzero duals. The row is a
root fact, so the explanation omits it. Ceiling rounding holds because a held row
implies an integer-valued objective. An explanation is formed only when the
certificate's own ceiling reaches the row's refuted value, which is the incumbent's
objective. A prune that needs the optimality gap or an external bound keeps no
reason, so no learned clause carries the gap. Without a held row, as with a
continuous objective term, a bound prune keeps no reason. A reduced-cost fixing cites
the same support except the fixed column's own minimizing bound, and the row serves
only a fixing whose cutoff it implies. A fixing that empties its domain is explained by
that reason and the opposite bound. A fixing or objective bound that fails the CP
fixpoint passes on the session's analysis of that conflict.

Every node prune analyses its explanation once. An asserting consequence backjumps;
a non-asserting one leaves the prune to step back one level; a clause false at the
root is the empty consequence and exhausts the run. A cancelled analysis gives no
consequence.

The bounding callback passes the final node relaxation's primal and dual point to
finite search hints after cut re-solves. Only an optimal result supplies an
objective sample; an unfinished cut solve keeps the preceding point, and cancellation
withholds publication. [Finite guidance](09-search.md#finite-lp-directional-guidance)
owns selection and history lifetime.
Publishing a point charges its model pass, and variable selection charges its bounded
scan to the same LP effort ledger. These costs join numerical and maintenance work
in the worker's cumulative allowance and per-node effort observations.

Optional node queries earn work credit at the configured per-node effort cap, with
initial and stored credit bounded by the existing warmup count. The first optional
node observation opens a cumulative work checkpoint, excluding earlier setup.
Every later LP charge, including intervening guidance, restart refresh and leaf
completion, reduces future optional credit exactly once. Query completion and
failure settle the checkpoint, and each node settles it before replenishing credit
or checking depth and cadence. An atomic overshoot becomes debt repaid by later
observed nodes; pruning and restart cannot erase it. Root and required completion
paths keep their own budgets and bypass optional credit gating. Unfunded nodes
advance the ordinary cadence counter while
the ladder's re-probe clock waits for funded eligibility. A zero per-node cap disables
credit gating.

An exact state appending one bound copies only the changed side; tightening can
introduce a conflict only at that column, so the state combines it with the
predecessor's first conflict without a scan. A node query that pivots but stops on
work before returning a point grows the adaptive request within its ceiling and
remaining allowance; numerical stops, zero-pivot stops and infeasibility candidates
give no growth feedback.

For mixed models, exact node bounding uses the
[mixed deduction operations](21-lp-engine.md#mixed-deduction-operations); numerical bounding skips them.
It keeps the strongest objective bound and applies only integral consequences
with complete explanations. For a bound `L`, reduced cost `d(j)` and cutoff `U`, a
fixing allows movement at most `(U - L) / abs(d(j))` from the minimizing endpoint.
On Boolean-free models and objectives, exact incumbent dominance uses the checked
integer box sum when it fits, falling back to rational accumulation on overflow.
Objective changes retract dependent bounds, cuts and clauses, or restore an
objective-independent region.

The explicit `+sparse-trial` LP option selects a bounded root trial for compact
closed unconditional linear sources; emphasis levels leave it disabled. Admission
bounds source assembly, then inspects emitted nonzeros, component dimensions, exact
scalar width and row-intersection fill risk on the same source-root boxes as the
retained layout. The scan reads compact integer storage directly and includes
numerator and denominator widths for rational storage. Custom emitters decline
because they reserve no source size. The trial uses the ordinary bound, fixing and
conflict consumers under the solve's certification policy. Cuts and expanded hulls
stay outside its allowance, and admitted roots enable the
ordinary root primal consumers. The initial root bound and later root propagation
share one scoped numerical owner, and handoff requires matching source identities
and root scopes. The owner advances its floating cursor in adaptive work quanta; a
numerical pause alone supplies no authority, and authority edits discard the cursor.
Paused dual proposals and completed results enter the policy's bound check within a
16 MiB checking reservation; exhaustion, cancellation or refusal supplies no new bound.
The retained owner's preparation and solve lifetime use the remaining cumulative
root and LP grants. A worker's current slice offer limits only the numerical query
quantum; resuming a cursor keeps its original lifetime grant and charges each slice's
actual work to the same ledger.

Primal consultations check the preceding paused dual before advancing and completed
results before rounding. An automatic worker can check a fresh paused dual at
the end of its quantum when work and time remain. A checked pause need not be
checked again before resumption. Numerical work, checking and source projection
spend the same cumulative allowance. A global bound requires the identical
source-root model and exact state. Search publishes accepted bounds to its
objective floor and retains them in its terminal bound.
With a checked bound and a positive decision allowance, a sliced monolithic finite
worker can enter discrete search before its root numerical query completes.
The handoff retires the unfinished cursor and skips further root consultations for
that search binding; the accepted global bound remains available.
Completed-point rounding, component-owned plans and workers without a decision
allowance keep their existing root consultation paths.

Sparse-trial preparation is capped at eight million modeled work units; root and
node LP work stop at 150 million units or the containing invocation's smaller
allowance, and tighter caller deadlines and work shares remain in force. Bounded
atomic numerical operations can finish past a work boundary; the ledger keeps their
actual cost. An exhausted root grant cannot restart an unchanged root query through
the node consumer.
The two-GiB modeled storage envelope covers source authority, sparse owners,
scratch and factor construction. Each sparse factor attempt reserves entries
before writing and stops at two million entries or eight million work units;
declines publish no factors or rank claim. Sparse admission never changes the dense
exact-continuation caps.

Opt-in automatic admission (`+automatic-sparse`) applies only to pure-integer
optimization over closed declarations whose dense tableau exceeds the ordinary cell
cap, without component ownership, the best-bound tree or the objective cone. It
evaluates source and work guards inside the LP owner
under the existing root and solve allowances. Resolved cut plans keep the ordinary
LP path. A scan can decline once its nonzero and fill counts exceed the funded
pass forecast. The diagnostic observer records completed admission decisions and their evaluated
guards, including preparation and query allowances at the producer and helper.
The compact forecast covers the initial factor attempt and full source pass.
Later attempts draw on the live continuation allowance.
Automatic workers on the same baked source can reuse one admitted compact layout
and its forecasts from the preparation cache. The identical source and objective
and grants covering its preparation and source pass allow a paid lookup. Each
worker still needs a query grant covering the compact forecast to consume the
layout. An unfunded compact forecast returns the query decline. Each admitted
worker installs its own root state and pays for its numerical preparation and queries.
Root point events identify the original owner, model and point through queries,
retention and search consultations. A consultation supplies ordering guidance.
The automatic root path can hand a complete point from the same source
directly to ordinary search. The first root choice can use its value preference
without preparing the component order or running another root simplex query.
Auxiliary and partial points remain eligible for the existing rounding paths.

Completed root points can guide rounding under the same objective identity, within a
one-MiB guidance cap. Rounding pins through propagation with nearest targets, and
retained-root plans also try upward and downward targets; an interrupted pin restores
the last complete fixpoint. A completed point can instead transfer to ordinary integer
value ordering when its source coordinates and objective still match; source real
variables, an unfinished or masked auxiliary proposal and disabled LP branching
withhold it. A masked guide carries an availability mask over its known columns;
unknown columns keep their ordinary domain choices.
Before the first incumbent, an integer-only traversal can visit the declared factor
components of undetermined columns contiguously, known fractional coordinates first.
A ready component guide defers simplex node queries until the first incumbent while
inherited checked bounds, combinatorial bounds and CP checks stay active. Completed
component assignments survive restarts and guide replacement as private value
preferences; guide replacement, restart and reseed discard the component ordering,
and target reset, reseed and engine close release the preferences.

### Immutable component ownership

Cut-source maps capture incoming collections once. Derived maps share immutable
column expressions, global premises and source definitions while owning their active
premises and row-parent mappings. A CP bound refresh captures all integer endpoints
and Boolean pins in private primitive arrays, including variables absent from LP
columns. Exact endpoint values materialize only for requested premise checks.
A CP refresh owns its auxiliary exclusions and can share exact LP bound facts.
Fixed-value checks can combine LP bound directions with the captured CP endpoints.
Row-parent and premise derivations preserve the capture. A CP refresh replaces it;
an LP-only bound refresh clears it. Source identities and epochs keep their scope. Source-map and retained-layout binding
report structural traversal and exact premise work separately, including cached bound
refreshes and failed attempts. The host charges them with the existing construction
and exact-work weights to the pending node and cumulative allowance. Refreshes
report on completion; a slice excess remains work debt.
Each retained source owner keeps at most one immutable CP source layout, containing
only ordered column expressions, global facts and auxiliary definitions. Ordered
column identities, producer presence and auxiliary catalog generation guard reuse.
Append and compaction release the entry; row refreshes can reuse it while capturing
fresh active bounds and exclusions. Key checks and binding traversals remain charged,
and metadata construction is charged on misses.
LP bound facts can pass between source and cut bindings only under the same immutable
exact-state identity. Bindings share the captured geometry and its facts without
holding the state's matrix. Each binding replaces CP snapshots and exclusions.
For a different exact state it captures new geometry and charges its translation
before publication.
The fixed CP adapter reuses each projected exact bound when the live endpoint
and column origin agree. The current native bounds still drive each assertion
batch, including its scope and weakening check.

The default `lp-component-reuse` setting requires its bounded owner setup to fit
within a quarter of the worker's LP work horizon. A remaining node quota supplies
a deterministic horizon through the per-node LP effort policy; this hint grants no
work. A cumulative LP allowance narrows it. Deadline-bound workers with neither
decline component retention. Without a supplied LP horizon or a deadline, retention
can use its bounded atomic grant. The funding decision is fixed for that worker;
a decline keeps its ordinary preparation and query policies.
Funded workers reject small or oversized owners before
partition allocation. Small independent blocks merge only when their extra tableau-cell
proxy is less than the fixed workspace work saved by removing one owner. A block whose
smallest possible merge cannot save that work stays separate; logical-only rows keep
their own child. Grouping preserves the LP model and leaves guidance and rounding
partitions separate. Admission uses the grouped partition's size,
tableau-size reduction and modeled child-model storage. A finite shared basis-entry
limit is divided among the admitted children. Construction and declined inspection
spend the containing LP grant separately from each adaptive numerical query. Owner
preparation has a bounded atomic grant; search accounts any slice excess as work debt.
A declined partition uses the ordinary monolithic preparation limit and charges
the inspection to the containing allowance. A bounded working scope also caps
monolithic preparation at its offered work. Admitted sparse trials keep their
own query cadence and work accounting. Scalar trail edits preserve a structural
admission decline. Admitted
children retain their numerical state through ordinary node edits. Composed component
points publish variable ranking and directional hints only when the direct finite-worker `LpPlan`
enables component ownership, which also selects root component guidance, ordering
and private rounding. Automatic retention
uses component results for bounds, fixing and separation. Before the first accepted
incumbent, a finite worker counts optimal composed points and checked component
refutations. The first guidance opportunity after that incumbent enables composed
value ordering when it has seen an optimal point and the refutation lead is within
twice the square root of the total observations. Reseeding a repair
fragment clears the point and evidence. A composed point supplies
value ordering for the selected variable through the read-only structural column maps.
Variable ranking uses the configured selector while a composed value point is active.
Monolithic points and explicit component guidance publish the ordinary ranking and
directional history.

The ordinary integer feasibility pump can retain numerical components across
objective changes. Admission starts from the original root assembly. The owner
keeps that source layout and its root domain identities together. Later pump
objectives reuse the layout only while those identities hold and every priced
coordinate is present. A changed source or an exhausted component allowance
returns to ordinary assembly and solving. Component preparation and each
optional numerical query leave work for the ordinary fallback. A funded
inspection of a failed native pinning round counts the fixed integer domains at
its last completed fixpoint, including propagated pins. With the same retained
source, another failed round must increase the best count to earn another LP
query. Every proposed point still passes native pinning and the pump's acceptance
check.

Backoff applies to optional queries for an automatically admitted owner in the
same CP session with a persistent fixed base or domain-independent retained
emissions. Both paths require stable row activity, no reclaimable layout storage
and no retained or pooled cuts.
An empty pruning window backs off those queries, and a pruning probe restores
their normal cadence. A tighter incumbent cutoff or replacement owner opens
a fresh window. Node work accounting and query allowances also apply to the probes.

The first paid node consultation can leave its retained owner eligible for
continuation when it starts at the root and supplies neither a reusable basis
nor a refutation. Before the first incumbent, the same automatic numerical owner
can use component offers below the root. When the initial unfinished root
exhausts ordinary credit, the retained owner can draw on a separate startup
bucket. An initially funded root that later exhausts ordinary credit can use a
nonrenewing allowance bounded by the component preparation envelope. Those
consultations continue to charge ordinary credit. The retained solve receives
only the late work remaining after preparation. A single consultation costing
the full ordinary warmup allowance closes the late allowance. Available ordinary
credit can pay after either form of startup funding expires.
Preparation confirms the retained route. A different owner, a repair fragment
or a monolithic fallback follows ordinary credit. An overdrawn root with a
reusable basis can use the startup bucket for one retained child query before
ordinary credit recovers. The root, intervening work and ordinary routes charge
the shared ledger. Work charged to the startup bucket for an initially
overdrawn root without a basis also counts against the ordinary ledger.
All queries charge the containing LP allowance. A private repair grant also
bounds structural replacement, retained preparation and the next numerical
query so LP leaves work for repair traversal.
An automatic fixed-layout owner can defer another root solve after completing an
optimal query that did not prune. Both cutoffs, the exact root layout and
assertions and the incumbent phase must agree. Before the first incumbent, a
cheap root requires two completed consultations with identical inputs before it
can defer. An owner that completes a root consultation costing its ordinary
warmup allowance has immediate eligibility across cheaper completed roots.
The first accepted incumbent opens a new consultation for LP guidance. A paused
solve can continue. Releasing the owner clears eligibility and the retained root
key.

Automatic retained-component base consultations below the root share a
per-worker offer budget. The initial allowance covers the ordinary numerical
warmup. A further offer is earned after 256 finite node LP checks and unused
offers accumulate up to the initial allowance. This limits repeated
consultations even when cheap child solves and frequent refutations keep
numerical funding available. When a full warmup-length window without offers
more than doubles native propagation work per check and exceeds 8,000 native
work units per check, the worker returns to
ordinary numerical funding for subsequent consultations. Work deltas and
deferred windows stay within one native session and repair fragment. A stable
numerical layout can defer before assembly. Other layouts check after
preparation identifies the numerical owner
and charge that preparation. The budget governs base consultations. Associated
cut re-solves use the consultation's ordinary work accounting. Strict-source
checks, shared queries and monolithic queries follow their ordinary policy. A
deferred offer supplies no pruning or solve outcome.

Finite node bounding retains one numerical owner per admitted row-coupled block.
Each child keeps its basis
and exact result authority; empty structural rows form one logical-only child that
retains feasibility, strict sides and logical costs. Bound, cost, row activation and
premise changes invalidate only affected children, and unchanged children reuse
optimal floating results and checked bounds under the same certification policy.
Query work and pivot allowances cover the whole collection, including failed
children; reuse adds no charge. Prepared root cuts belong to the initial layout. An
ordinary component root uses the same scoped owner for its initial bound and later
node queries; when no owner exists, preparation partitions source and cuts together,
and a declined live append falls back to the ordinary owner. Finite basis entry
limits are divided among the blocks.

Child bounds stay exact rationals until their sum, isolated-column contributions and
the objective constant, scale and sense are combined; rounding applies to that
aggregate, and bound support lifts every contributing row and side to the current
parent state. Floating child optima alone supply no global optimum or conflict
authority. Completed integer components can retain node deductions at the parent's
common dual-rounding scale, within eight MiB of the shared 16 MiB checking envelope;
mixed columns, non-unit objective scaling and unsupported certificates use the
whole-model route, and the independent safe objective check stays in the decision.

After a work or pivot stop, completed blocks contribute checked dual bounds and
unfinished blocks freshly checked zero-dual box bounds; a missing minimizing side
declines the aggregate. That bound supplies no point, cut tableau or attainment
claim. Root consumers verify a lifted dual candidate with zero multipliers on blocks
without a result before projection. Node consumers may prune against the existing
cutoff, but publish no branching coordinates or directional history from a partial
aggregate. Returned child coordinates can feed a masked rounding guide.

The component plan dispatches root tableau separation to the owning block. Lifted cuts
keep every row multiplier, bound substitution, integrality premise and source
address for the ordinary source mapper and cut pool. The replacement checks
columns by identity or exact prefix and checks row identities before retaining an
owner. The planner reads exact support from the appended column suffixes. An
automatically admitted collection rechecks the full resulting layout. Rows confined
to existing blocks replace their affected structural children. Replacements validate
their own bases using private retained bases as warm hints. Unchanged children keep
their checked evidence. Rows joining existing blocks form a
fresh child for each union after admission checks the complete resulting shape.
Their private basis headings supply a block-triangular warm hint; appended-row
logicals complete it, and the fresh child validates and refactors it. Other children
retain their owners and evidence. New columns and unsupported structural edits
retire every child. The replacement may form a fresh collection
under the same admission policy and remaining work grant; a declined collection
uses the ordinary owner. A component collection retired during partial scalar
adoption leaves the accepted exact trail in place for the next preparation.
Callers that need one retained basis keep the monolithic constructor.

A child whose matrix and coordinate origins stay fixed can stage a scalar view
under the edit's work allowance. The collection installs the view on that child's
existing factors when every structural replacement is ready. The scalar child
discards its result and continuation evidence before supplying a fresh result.
Unsuitable views use ordinary replacement. An explicitly supported factor-copy
factory can instead prepare private factors within the same staging allowance.

Component staging observations count construction attempts separately for unchanged
ordered row/column selections with scalar authority changes, added local rows and
joined blocks. Failed and cancelled attempts remain counted; these observations
establish neither committed owners nor consumed numerical reuse.
The scalar-adoption count records published edits that retain the child's numerical
owner. The scalar-copy count records installed copies after basis preparation.
Each staged child reserves construction from its own remaining allowance before
creating an owner. Its active reservations and numerical work narrow live child
grants. A complete scalar-refresh report or positive engine preparation report
replaces the construction reservation once;
an absent or default report retains its reservation as a conservative charge.
Private workspace initialization uses the same structural work estimate as a
directional probe. An unstarted attempt releases that reservation; once construction
starts, initialization stays charged separately from reported scaling work.
Node and measured-work ledgers use the same completed preparation total: raw work
minus refundable construction reservations plus reported construction work.
Initial collections replace their reservation only after every constructed child
reports preparation; incomplete reports keep the full reservation conservatively.

### Cuts

The internal `composeBooleanBranches` traversal option, disabled by default,
augments partial-row feasibility queries with common real consequences of the two
alternatives of one unresolved source Boolean, combining at most two rows per
alternative with exact positive weights. Equal coefficient vectors keep the weaker
right side, and strictness survives only when both alternatives establish it. Each
consequence imports a `BooleanSplit` proof, so mutually exclusive guards are
discharged by exhaustive coverage rather than activated together. The partial LP
consumes only source-checked consequences, and its final refutation rechecks
dormant premises with their original guards and pins. No consequence becomes an
original premise or witness authority.

Cuts aggregate exact source rows and apply their rounding rule's bound and
integrality checks. Local cuts keep their substitutions and premises and are
revalidated after pop or remap. The pool indexes proportional coefficient vectors
and intersects their allowed activity intervals within a common source scope.
Portable keys include the source namespace, required guards, assumptions and
auxiliary definitions. A layout-only row can be upgraded to an equivalent
portable row. The cut used by the relaxation keeps its authored scaling and proof.
Cuts and tableau input rows share sparse integer term storage for strictly ascending
LP columns with nonzero coefficients. Other cuts retain the authored term sequence,
including repeated columns and zeros, for binary64 accumulation and installation
keys. Tableau input rows keep their rational right side and premise snapshots.
Scoped rows adopt freshly sorted retained-cut columns and snapshot borrowed arrays.
A cut pool can retain a mapping's arithmetic
validation and a projected column layout for an immutable source definition within
its 262,144-unit ceiling, but every mapping still checks the current namespace,
assumptions, guards, column geometry and any derived proof, and a projection retains
no source map, witness or numerical result. Selection considers efficacy,
parallelism, orthogonality, age and row caps; separators check actual column
integrality, so continuous columns decline. Root harvesting caps retained cuts at
the original row count, and root and node separation keep their round, depth, pool
and work allowances. The [portfolio](15-portfolio-scheduling.md#roles-and-the-mixed-roster)
decides when the aggressive LP emphasis is seated.

The structural half-cut separator orients integer rows and shifts columns by
their declared lower bounds before rounding. Its shared sparse rows store
nonzero LP column coefficients and the shifted upper bound. Aggregation retains
the original column insertion order, including zero sums, for the checked
unshift and floating activity calculation. Checked signed arithmetic discards
an orientation when its coefficients or shifted bound exceed the row width.

Implied-bound separation probes Boolean literals under the active root or node
separation token. A stopped graph is discarded so a later invocation can retry.
Only a completed implication graph is retained for reuse within the LP owner.

The clique separator builds a signed conflict graph from binary clauses, at-most-one
cardinalities and unit-weight pseudo-Boolean rows with an at-most-one side. Source
row incidence supplies the justification for each conflict without expanding wide
rows into pair lists. At the LP point, a shared literal, a binary edge or an
at-most-one group can seed a clique. The separator considers higher-valued
literals first and checks every new pair against its source rows. Growth respects
the cut mapper's proof allowance. A violated clique that crosses rows produces a
global cut with those premises. Complemented literals contribute `1 − x`;
when both polarities occur, their combined contribution is one.

The knapsack cover separator lifts a minimal cover using disjoint cliques of
positive literals. Source row incidence supplies conflicts from negative binary
clauses and positive at-most-one rows. Terms enter the earliest compatible
clique in row order. A common source row certifies all conflicts within a
clique, and cliques that span source rows require a conflict for every pair.
Wide at-most-one rows contribute one index entry per distinct member.
The lifting calculation allows at most one term from each clique and ignores
conflicts between cliques, so its maximum bounds the activity from above.

The scheduling separator orders tasks by their LP midpoints and scans prefixes
for each common release. For a subset with total energy `E`, release `r` and
capacity ceiling `C`, the energy-weighted sum of midpoints is at least
`r E + E² / (2 C)`. Packing energy at full capacity from the release minimizes
this moment. The unary case gives Queyranne's completion-time inequalities.
Variable durations use a minimum-length segment so the row stays linear. The
row keeps the resource factor and the bounds used for release, duration, demand
and capacity. The scheduling separator runs on finite source integer domains.
Root harvest uses declared facts and mandatory tasks. Shallow
search can use tighter bounds and pinned presence literals, keeping those rows
local to the active premises. The node pool ranks these cuts with its ordinary
efficacy check. Root harvest limits retained rows to the pool and tableau
allowances and keeps the checked objective bound from before the first
scheduling cut, preserving that bound when later certification weakens or stops.
Separation uses task counts and distinct releases, independent of the time horizon.
[Queyranne, *Structure of a simple scheduling polyhedron*](https://doi.org/10.1007/BF01581271).

Source maps capture caller collections; derivatives share unchanged private definitions,
capture changed facts and parent rows, and expose independent collection copies.
LP bindings capture immutable column bounds and shifts. The first active-bound
or literal check that needs LP facts materializes them from that capture.
The fixed CP adapter reuses a projected exact bound when the live endpoint and
the column origin agree. Fresh native bounds drive every assertion batch.
Immutable column bindings retain their exact source expressions. CP bound refreshes
capture integer endpoints and Boolean pins in private primitive arrays, including
variables absent from LP columns. Exact endpoint values materialize for requested
premise checks. LP bounds and auxiliary exclusions remain active facts; fixed-value
checks combine their directions with the captured CP endpoints. Row-parent and
premise derivations preserve the capture. A CP refresh replaces it, and an LP-only
bound refresh clears it.

Cut family identity follows portable proofs and retained rows without contributing
to proof authority or deduplication. Observations separate construction, mapping
refusal, admission, selection, tightness, retirement and retraction; a tight or
selected row establishes no deduction, and certificate support is counted only when
a checked deduction is consumed. Per-family solve, certificate and tableau extraction
costs are inclusive: families sharing a solve or an extraction overlap each other and
the ordinary LP totals.
Terminal results take their final statistics snapshot after releasing numerical
owners; rebindable handles stay live until their caller retires them.

Typed route accumulators own engine costs, including failed attempts and disjoint
resume deltas. Compatibility totals are snapshots of those owners; node visits and
node bounding solves retain separate denominators. A pause records cost without
another engine pass. Component costs retain their consumer attribution so only
standalone-owned components join the standalone allowance. Certifier route outcomes
own their attempt totals; worker snapshots add independent observations.

Numerical frontier traversal separates source cuts through its adapter, outside
`lp.engine`; `source-cuts=false` disables it. Single-row Chvatal–Gomory rounding
normalizes an integer-only activity by its exact coefficient gcd and keeps a cut
only when rounding tightens the right side. Mixed rounding normalizes the integer
activity and cites an unconditional source bound for every continuous term,
preferring the side that keeps a negative residual; missing sides and integral
shifted right sides decline. Cut definitions and source-row ownership stay in the
retained template. Every query rechecks active cuts against the exact numeric source
context under one shared proof allowance; inactive Boolean guards or integer pins
disable their rows and dependent cuts, and a cut with several source owners needs
every owner active. Unverified cuts remain inactive, and a query with inactive rows
keeps the identity row layout unless it retains masked cuts. Certificates cite the
nested rounding derivation, and final source checking repeats Boolean substitution
independently.

An exact fallback retains its query's checked cut recipe and selected mask. A checked
guidance bound survives a weaker exact fallback with its supporting cut families;
only a stronger checked replacement changes that attribution.

The MPS absolute-tolerance envelope prepares declarations and each stated row side
widened by the captured absolute feasibility slack, on each row's equilibrated scale,
before lowering and separation.
It preserves missing sides, exact integrality, indicator activation and the original
objective. Relative feasibility tolerance is unsupported. A requested envelope's working
model requires exact deductions and exact leaf completion, so no second band enlarges the
accepted set; the envelope binary64 integer MPS takes without a request uses numerical
deductions.
Ordinary backtracking uses the numerical source's declared objective gap over those exact working bounds.
Source publication checks the captured source numbers. Bound metadata identifies
the accepted-set envelope separately from nominal-source bounds; neither establishes
independent proof validation. Exact source requests retain their original model.

For finite mixed MPS sources with positive absolute feasibility tolerance, the
ordinary LP worker can check source cuts in a private relaxation over the widened
source rows and declarations under a configuration that permits cuts.
The worker funds this query when the ordinary
LP point is no more than two percent below the live cutoff, relative to the
cutoff magnitude floored at one. A node query adds its retained integer
intervals and minimizes the original affine objective. It compares the cut-free
bound with a sibling that installs the selected aggregates. A cut-supported bound
prunes when its checked float multipliers cite an installed row, it strengthens
the available comparisons and it closes the live incumbent cutoff. The worker
releases the sibling at the end of the query.

The root query uses the same source relaxation without committed restrictions
when the configuration permits LP bounding. It can publish an accepted-set
bound. Private graph coordinates keep their source relaxation columns and
receive no bounds from the retained witness mapping. When the aggregate selector finds no row,
it can check an objective lower bound on each face of a fractional source
binary. The two face bounds define one interpolated objective cut. The
augmented root query rechecks the original objective in source units before
publishing any stronger bound.

Point selection admits at most one additional checked cut per usable point and
waits for its completed query before scanning again. Only a strictly stronger
checked bound, a checked incumbent or terminal evidence enables the next scan
immediately; an unchanged or unavailable bound, an unfinished round or a scan
without an addition starts a seven-query discovery cooldown. Unselected candidates
retire after four completed scans without an addition, and installed rows expire
after four consecutive slack scoring scans; a tight scan resets the count.
Retirement only weakens the relaxation. A query's cut mask names the cut rows it
activates; managed current masks and fully checked selected families keep
unselected and retired rows as inactive numerical rows with free logical columns
and zero multipliers, so a compatible owner survives additions and retirement.
Completed base bounds survive a paused or declined separation round. A stronger checked
selected bound retains its cut-family attribution even when primal completion is unavailable
or interrupted; the base point and split remain guidance for an unfinished node. A new template
first runs the ordinary checked recipe; a completed point can add one selection
round, and a successful round retains its checked mask. Scores combine normalized
violation, inverse square-root support and objective parallelism and guide
selection only. `source-point-cuts=true` opts the retained frontier into
this point-based separation; the ordinary default activates all accepted source cuts.
The containing source request owns these separation, selection and advisory
branching settings, binds them to its admitted numerical companions and removes them
from finite worker recipe options.

Explicit aggregation combines two to four source rows with positive exact weights
and normalizes the integer activity by its gcd; complete continuous cancellation
permits integer rounding, otherwise mixed rounding cites an active bound for each
remaining continuous coordinate. Cut mapping and aggregation share exact
denominator clearing and coefficient divisors, with size and work admission at
the caller. Cut mapping retains its denominator-cleared scale when it fits the
target coefficients and bound. `source-aggregate-cuts=true`, disabled by default,
adds a template policy that pairs rows of opposite sign on a shared continuous
coordinate, with at least one integer-activity row, and retains at most 64
proposals. A nonseparating mixed-row seed can continue greedily along one
opposite-sign continuous incidence path through at most four original rows.
Pure-integer points also try half rounding, two-row combinations and half scaling
whose odd coefficients cite established endpoint premises. A funded sparse parity
pass eliminates odd coefficients from nearly tight integral source sides and
active integer bounds. An odd right side after cancellation proposes a multirow
zero-half cut. Reconstruction uses positive exact weights on the oriented sides,
checks coefficient parity again and rounds the integral activity. Source
verification resolves each cited row and bound before the existing point selector
can use the candidate. An established
invocation bound can stand in for a missing stated endpoint only as a typed
assumption that every cut verification resolves in the current scope; retracting it
withholds the cut. Slack and scope ordering choose premises only. Every candidate
keeps its owners and nested derivation and needs source verification before
admission.

### Root preparation

Finite satisfaction and optimization share root hull pruning and cut harvesting;
objective shaving and incumbent-relative fixings are optimization work. Root
preparation runs once under its containing time and work allowance; a cancelled
phase contributes only completed deductions. Root rounding and pumping propose
discrete assignments pinned through the arm's own propagation; a relaxation point
supplies a target, never witness authority. Interrupted rounding keeps its layout,
basis and completed coordinates for later slices without another solve. An
original-objective probe can reuse a prepared root owner while its exact model and
root scope stay current, spending the smallest remaining primal, root and worker
grant.

The standalone root bound solves a row-heavy relaxation over a working set of its
rows. Inequality rows of a single source factor whose logical has no cost are
omissible; cut, cross-factor, equality and costed rows stay installed. A basic
solution leaves at most `n` omissible rows tight with a nonbasic logical, so the
relaxation is row-heavy when `2(E − n) ≥ m` for `E` omissible rows among `m`.
The loop also needs the root solve's work limit to fund it: its setup (row norms,
the first scan and the first restricted build, `(2 + 4)·extent`) may take at most
half the limit, and a relaxation that fails this keeps full assembly, whose
truncated dual-feasible solve still bounds the root. Every scan installs at most
one batch of omitted rows, most violated per unit row norm first. The working set
starts from the installed rows and one batch violated at the objective's
minimizing box vertex; each completed working solve scans the omitted rows at its
point. The batch starts at `max(16, n)` rows and doubles each round, since every
round rebuilds and rescans at full-model extent. The working basis, extended with
the new rows' logicals basic, warm-starts the next solve over the restricted
model. The loop ends when no omitted row is violated, and rows are never removed.
Working multipliers and Farkas rays, extended by zeros on omitted rows, certify
the full relaxation, and the extended basis stays dual-feasible. Only a point
satisfying every omitted row makes the result optimal and eligible as a root
point. A recession direction moves only columns lacking a finite bound, so an
unbounded working solve installs every omitted row over such a column before its
verdict stands. Scans, restrictions and working solves together spend the single
root solve's work limit, and the working solves share one pivot limit: the configured
one, or else the limit a solve of the full relaxation derives from its size. A
working-set build that would leave no work for the next solve ends the loop with
its last result; the scan before it still runs, since only a scan can show the
result complete. All of it charges root work and polls cancellation. As with
full assembly, a refutation or unbounded relaxation supplies no root bound.

An integer guide with known fractional coordinates can prepare a private probe over
independent integer components, trying nearest, upward and downward targets per
component. A failed direction retracts only that component's pins. When all three
decline, a bounded private repair revisits earlier pins in the component with an
owned frame stack; conflict levels that map to its frames can guide retreat, and
foreign levels keep chronological retreat. Exhausting choices or allowance supplies
no infeasibility authority, and no partial assignment is a witness. A restart keeps
one generation of the engine's owned coordinate buffers for replay as soft
preferences, without a numerical query.
Compatible masked-guide refresh preserves a paused component trial's pins during
rounding and repair while its source, objective and root relaxation still match.

Retained discrete root layouts prepare in private chunks before the first numerical
consultation. A paused builder keeps only its source-root assembly buffers; no partial
layout, point or certificate is visible. Completion prepares the layout, private
exact state and numerical owner before the consultation's numerical clock starts,
and the consultation adopts that owner only while its source-root model, exact state
and root scope remain current. Containing cancellation or spent cumulative funding
retires the builder. Incumbent validation can retire pending construction, and engine
closure releases its private buffers.

The internal root-only policy gives source projection and owner construction the
remaining cumulative LP allowance while each floating query keeps its adaptive
allowance. The internal checkpointed policy keeps one numerical operation across
consultations of unchanged exact authority, retaining scaling, phase, artificial
bounds and basis; changed bounds, objective, rows or trail scope discard the cursor.
Sparse source preparation transposes emitted support into exact CSC once per
admission, which neither authorizes ordinary admission nor bounds basis fill;
`SparseSourceLpPolicy` carries the preparation, floating, consultation and
certificate allowances. Retained source callers fund consultations through
`SourceLpFunding`. Sparse preparation intersects its allocation safeguard with the
remaining caller allowance before reserving storage. Caller cancellation closes the
owner and cumulative exhaustion is an incomplete result.

Source primal statistics report each returned guidance consultation's native phase,
floating termination, native and projected point availability and pause status.
Repeated consultations of a retained result count separately. These observations
do not count distinct queries, witnesses or certificates; a completed consultation
can have no primal point. An unavailable termination is not an infeasibility verdict.

Identity row layouts are the default. An explicit unconditional-equality policy
(equality packing) combines adjacent closed, exactly opposing inequalities into one
row with a fixed logical column; a cut mask that suspends rows through packing needs
matching activity on both packed sides. The emitted multiplier's sign selects the
original inequality when lifting row weights. Conditional templates retain their
identity layout even when their guards currently hold: a later sibling can retract
either side. Source lifting and ordinary evidence checking still decide whether the
bound is usable.

An admitted sparse root query can copy nonzero row multipliers from its suspended
owner as a dual proposal without a basis solve; only the exact check against the
unchanged root model establishes a bound. Dual-only certification runs under its own
input, arithmetic and allocation limits. A refused candidate enters bounded rational
reconstruction: a retained basis proposes duals by peeling singleton equations and
variables and solving residual components with rational factors, and a
dimension-limited component proposes a subset of dual coordinates for the open basic
directions whose residuals need absent sides. Continued fractions are the last
proposal. Every proposal must pass the complete exact reduced-cost and bound-side
check; basis-derived bounds need both rational and exact-basis policy acceptance.
Accepted bounds keep their row multipliers for source lifting. A completed
infeasibility candidate enters bounded Farkas reconstruction the same way; the exact
ray check yields row multipliers and bound-side support, and source lifting restores
extracted sides before checking.
Only that checked derivation closes a traversal leaf or repair query.

`source-refutation-reuse=true` enables a traversal-owned index of checked source
refutations. Cited coordinate sides select candidates; full scope implication and a
fresh source import check authorize closing a matching leaf before its numerical
query. Only refutations enter the index, and the original source, objective,
invocation window and Boolean substitution stay bound to each entry.
`source-refutation-propagation=true` adds integral unit-prefix deductions: the only
eligible case is a single missing inclusive bound on a source integer with an
integral endpoint, and the augmented scope's import check proves the excluded
sibling. The index bounds entries, proof storage and support traversal, evicts
its oldest entry and charges cumulative source funding; reaching its separate
allocation limit clears it and leaves ordinary traversal running. Unknown or
cancelled checks close nothing.

On a Boolean-free source with exact feasibility, funded numerical frontier
learning can retain an affine refutation with two non-root bound sides.
Proofs with integer premise pins or aggregate row assumptions use the
producer's ordinary proof check. The
reduced theorem checks against the captured numeric declarations and can close
the producing leaf. A single pending proof enters the receiver index after a
distinct producer offers the same two bounds. Each receiver matches the source
revision and objective and implies the retained sides and root restrictions.
An exhaustive miss lets a child recheck older entries on its tightened bound and
new entries since the parent lookup. A unique candidate proceeds to implication
checking. Multiple candidates use the full lookup order. Retention uses the
smaller of a proof's two bound indexes to check for duplicates.
Incumbent cutoff claims use their own scope and active incumbent requirement.

### Leaf completion

A leaf relaxation and solve run under the caller's cancellation. Satisfaction
completion retains its pinned relaxation and numerical cursor across slices,
including float-only proposals before nonlinear completion. Each slice funds only
the remaining LP work allowance; an internal model-sized ceiling cannot terminate
the leaf. Retraction, cancellation and close release pending numerical work.
Atomic preparation and certification keep their charges and any slice overspend.
For a positive-tolerance source, a request permitting tolerance acceptance can reject
the leaf through `floatFarkasRay`, using the same numerical check as node pruning.
The result carries numerical refutation separately from exact conflicts and certificates;
an empty numerical ray rejects only the current leaf and supplies no learned clause.
For an absolute-tolerance MPS source whose real rows can admit additional points,
the leaf rechecks a nominal LP contradiction on the original rows with the same
discrete assignment. One residual column ranges from zero to one and scales
each side's absolute slack in source units. Minimizing the residual
seeks a point inside overlapping bands. The original source checks the returned
point, and a contradiction from this LP closes only the pinned leaf. A recovered
point for a real objective is an incumbent with an unresolved objective at the leaf.
Such a request can also end the leaf as unbounded on the engine's float ray: the ray must move no
discrete column, and the factors must recede along it from the float point within the source
tolerance, a non-strict row whose slope is within the rounding of its binary64 sum counting as
level. The leaf keeps float reals, which the source check accepts as it does a tolerance
optimum's; a ray that fails leaves the point as a private proposal.
Fresh, retained and resumable leaf solves share this policy. Exact-only acceptance
and exact repair requests require exact evidence.

Finite optimization keeps a pinned real-leaf request across portfolio slices.
The discrete assignment, assembled row authority, source encoding and required
certification remain owned by that request. Numerical pauses preserve the live
solve; a completed floating solve can wait for certification in a later slice.
Source encoding and relaxation assembly are atomic preparation of the request.
Neither pause consumes the discrete model or records an indeterminate region.
Reseeding and shared objective-floor imports are deferred while completion is
pending, and explicit rebind or close discards its numerical owners before changing
the traversal. An exact repair query disables tolerance-optimum acceptance and
compares the certified completion's exact objective with its rational strict
cutoff. Missing exact coordinates or an unrepresentable result leave coverage
incomplete; neither a rounded tie nor a declined candidate closes the cutoff.

Mixed witness recovery can submit a connected real residual to `SourceLp` after
fixing integer guesses, within its `SourceLpBudget`. Residuals use `SparseSourceLp` preparation and the scoped certified solver. Components share the same operation allowance, and preparation, solving,
certification and retirement costs remain charged on a decline. Only exact primal coordinates
are consumed. Point preparation replaces strict rows with closed common-margin
companions and maximizes that bounded private coordinate; acceptance requires a
positive exact margin and rechecks the original rows. A failed guess supplies no conflict or bound. Real array selection
emits index-range rows on every build, and a fixed index adds its equality with both
index premises. In every case the original source rows decide publication.

## Bound trail and warm state

[LpBoundTrail](../klause/src/commonMain/kotlin/com/eignex/klause/lp/engine/LpBoundTrail.kt)
intersects assertions exactly and keeps a source premise for each accepted side.
Batches publish witnesses only for a committed prefix; crossed bounds cite both
sides, and pop restores bounds and deactivates scoped rows.
Trail edits borrow owned immutable assertion lists for reading. An empty scope
push shares its predecessor's captured list; changed assertions receive a fresh
capture, and caller snapshots remain independent copies.
Witness cleanup reads that capture with primitive IDs after a pop; a rollback
that leaves the LP scope unchanged keeps its witness map directly.
Assertions with increasing witnesses above the retained ceiling need no lookup
against the captured prefix. Reused or out-of-order witnesses are checked for
duplicates against the live assertions and earlier entries in the batch.
Row appends share unchanged immutable matrix columns and validate the added entries.
Adjacent states with the same base region and active rows expose their changed
bound columns through an identity token. This token retains no predecessor state;
unrelated states require a full check instead of borrowing the delta.
Bound-only component refreshes retain unchanged row, right-hand-side and objective
descriptions after checking their base authority. Fresh columns preserve current
bound strictness and premises, while scope activity changes rebuild the descriptions.
Exact trail edits do not require a floating projection. An incompatible projection
retires the floating owner, while crossed sides are certified directly against the
exact state and acceptance policy. A later projectable state can prepare a fresh owner.

A nonbasic bound change updates the basic values by `-B^-1 A(j) delta(x(j))`; pop
reseats nonbasics and recomputes `x(B) = B^-1 (b - N x(N))`. Compatible edits and
pops retain factors; missing sides require status and dual-feasibility repair, and
objective edits invalidate dependent proofs.
[LpScopedSolver](../klause/src/commonMain/kotlin/com/eignex/klause/lp/engine/LpScopedSolver.kt)
and [CpLpAdapter](../klause/src/commonMain/kotlin/com/eignex/klause/lp/bounding/CpLpAdapter.kt)
hold bound trails, active-row identity and verification caches.
Retained source rebinds plan weakened and tightened sides against the same exact
snapshot. Weakened assertions determine the rollback scope. Tightenings acquire
witness IDs only when applied to the source state they were planned against.

Rows have stable identities. The deepest retractable row scope lets a bound-only pop
reuse the row layout directly. Deactivation removes slack bounds, strictness and
integrality, and is rejected while surviving assertions need the row; global
source-valid cuts can survive pop. Appends and compaction prepare a fresh
fixed-dimension owner with warm headings and publish it before retiring the donor;
live factors are never resized. A projection that cannot import exact authority
declines without a partial layout: node bounding withholds deductions and leaf
completion returns indeterminate.

Checked packages retain accepted bounds and witnesses under the same exact state
and production acceptance policy. Immutable exact-state identity admits reuse
without serializing the matrix; mutable working models need a complete bounded value
key, and a distinct exact state invalidates the package even when it shares source
definitions. A weaker checked bound cannot satisfy an attainment request. Exact
continuation keeps cumulative import and feasibility work; an unfinished import
requires the same authority, ordered headings and statuses. A fixed-width overflow
promotes the last complete tableau to arbitrary precision, keeping imported columns,
basis order, statuses and strict-side infinitesimals. A ready feasibility tableau can
rebind compatible bounds, with publication checked against the current source.
Refinement admits one unseeded and one exact-point-seeded attempt per state, limits
and claim; repeated failures supply no infeasibility authority.

An optional per-context query observer runs after a session or scoped query adopts
its exact model and before numerical work, borrowing the working model and copying
what it keeps within the containing allowance. Capture encoding bounds values and
bytes and withholds the whole payload on exhaustion. Observation grants no witness,
bound or proof authority, and ordinary contexts allocate no query records.

### Linear authority sessions

Numerical source traversal retains a `LinearAuthoritySession` per invocation.
Its fixed matrix has free structural columns; extracted source sides are asserted
as one checked batch in a replaceable scope, retaining witness IDs and assertion
depth, and child and sibling queries retract that scope while keeping compatible
factors. A declined batch retires the owner without publishing guidance.
Conditional rows stay in the matrix with their logical sides suspended while their
pins are unestablished. Objective edits invalidate dependent certificates and changed
structural authority replaces the owner. A completed owner can append up to 64
checked cut rows when every existing column, row and objective value and its metadata
are unchanged; equality-packing changes fall back to replacement. Each query lifts
multipliers through its own source-side mapping and checks the derivation in its
source scope. Neighborhood invocations can borrow a retained authority, leaving its
cleanup and cumulative funding with the owner. Floating source coordinates are
guidance and supply no witness or proof authority.

`LinearAuthority.advance` runs the shared sparse preparation, floating and
bound-certificate policy through that scoped owner. One admitted operation survives
unchanged consultations; changed scope, sides or active rows revoke its admission
and cursor. A funding stop at an iteration boundary keeps the cursor and reports its
limiting resource, and a promoted allowance can resume it. Completed coordinates
propose exhaustive integer splits, including fractional source-bound endpoints, and
opposed coordinate sides refute a branch through checked source combinations.
Integral-looking points need an original-source witness check. A rejected integral
proposal keeps its exact integer assignment and completes connected continuous
residuals with the source LP owner, strict rows strict and inactive premises
excluded; every recovered point needs a fresh witness check. After that check, the
authority can refine the continuous objective with the discrete coordinates fixed,
accepting only an exact strict improvement that passes a fresh check; a fixed-pin
solve supplies no global bound or refutation. Residuals too large for exact input
admission use a sparse feasibility query whose completed coordinates go through
rational reconstruction and primal-only exact basis verification, publishing no dual
bound or conflict; recovery declines supply neither a conflict nor exhaustion
authority.

`solver.pipeline.SourceNumericalFeedback` delivers completed queries to decision
consumers. Latest-query consumers own one bounded slot; prefix consumers and
inspection observers share a bounded archive of the first queries. A record exposes
exact-valued relaxation coordinates, generating cut masks, active source rows and
scoped checked bounds or refutations. Such coordinates can contain numerical
residuals and require full source checking before publication. A consumer names the
projection it reads,
so a withheld field is explicit rather than unavailable. Compatibility requires the
same source premises, semantics, objective and query restrictions; a cutoff
attribution requires its actual strict objective premise. Cancellation, pauses,
missing or oversized queries and funding exhaustion stay explicit outcomes. The
opt-in `source-cut-branching=true` consumer orders frontier integer splits by
near-tight installed cut supports; both alternatives remain in coverage and feedback
never prunes.

## Selected factor relaxation providers

`RelaxationProjectionProvider` selects emitters from immutable factor data; a
descriptor declares whether it supplies a sound relaxation, and `NONE` emits no
rows. A custom emitter must preserve every source solution and is rebuilt against
live domains, which disables retained layouts. A sound relaxation supplies bounds
and refutations, not feasibility: real leaf completion keeps the original built-in
source rows, and omitting a row never removes its constraint from the witness check.
Circuit arcs, Boolean RLT rows and scheduling families use only factors that keep
their built-in descriptors.

Regular and MDD projections share layered-flow row buffers and emission; each provider
owns arc enumeration, auxiliary identities and preparation admission. GCC and NValue
share per-variable one-hot selectors and value channels while retaining their own
count relations, exceptions and column roles. Repeated GCC cover entries share a
selector sum, with a row for each original count variable. GCC sum cuts aggregate
the intersected occurrence intervals over distinct cover values.

---

Previous: [19. Nonlinear arithmetic](19-nonlinear-arithmetic.md) · [Contents](README.md) · Next: [21. Simplex and LP certification](21-lp-engine.md)
