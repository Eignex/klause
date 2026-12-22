# 20. Linear programming

Finite relaxations, mixed-integer models and [linear theories](18-linear-arithmetic.md)
share one floating revised simplex. Exact routes certify its results. Numerical
routes use the engine's scaled tolerances
([numerical and exact deductions](21-lp-engine.md#numerical-and-exact-deductions)).
Model-facing adapters assemble source-aware rows for the engine to solve and certify. Consumers interpret the result in source coordinates. Shared search owns
integer and Boolean alternatives.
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

`lp.lattice` is a leaf over `util`, owning exact integer matrix reductions and
triangular-block bounds. Open integer refutation assembles exact interval rows
after substitutions. A unimodular column transformation preserves each row's
activity interval. Interrupted reductions publish no evidence.

## Exact source row projections

Native exact linear rows keep their rational source meaning independently of
finite filtering and numerical emission. Compact coefficients use the integer LP
builder; wider coefficients use an exact positive row normalization whose rational
entries remain certificate authority beside the floating projection. A
normalization that cannot project to finite nonzero floating values declines.
Exact rational projections, lattice rows and cut projections share coefficient-map
ordering and retain the original arithmetic width.

Exact-linear preparation keeps templates for every source row and original column.
Unconditional rows are installed up front; guarded, Boolean-dependent and
disjunctive rows materialize when asserted, and an implied row records its Boolean
activator premise and retires when the pin retracts. Bounds
retract with the search scope while definitions stay available to siblings. These
definitions supply no witness authority: publication checks the original rows.

Compatible discrete preparation views retain immutable source-row templates and
exact integer endpoint metadata through their selected projections. Each build maps
source coordinates to private matrix columns and reads live guards. Bound,
objective and row changes replace affected metadata. Compatible unchanged
definitions may be reused. Continuous and custom projections keep their own
emission paths. Within a feasibility pump, a compatible compact root assembly
can be retained across distance objectives while costs and numerical state remain
private to the current query.

`lp.relaxation.LpPreparationCache` owns retention, admission, construction funding
and inheritance. A selected factor projection carries the cache and determines
which derivations inherit it. Engine views and unremapped projections inherit
the namespace and publication slots. Only an identity-checked engine view keeps
the row-layout token. Appended, replaced or remapped selections start a fresh
cache. Source and finite scopes have distinct publication slots.

Earned selective reuse is the default source-preparation policy.
`LpPlan.sourcePreparation` selects it and an explicit `LpConfig.sourcePreparation`
overrides the selection. Completed ordinary construction funds bounded future
inspection. Reuse requires matching source identities and current endpoint
authority. Unary bound rows may be omitted only when both the stated source
bounds and installed column bounds imply the condition. Selective templates have
no objective authority. Every consumer reads the current costs and owns its
numerical component partition. Preparation and row emission charge the containing
LP allowance separately. Only complete immutable snapshots publish, and a
declined attempt retains its cost without acquiring numerical authority.

Element hulls share an index-value selector across properties of the same integer
index. Constant properties use one joint distribution, preserving their choice
correlations. Variable entries keep their bounded big-M links. Admission selects
complete index groups within the optional hull size budget. Open index bounds
decline the hull.

The objective-cone relaxation follows integer, Boolean and real objective support
through supported linear and Boolean factors. Ordinary, exact and continuous rows
extend the same closure; pinned real atoms and implied rows retain their
activation premises when emitted. Integer big-M reifications and optional hull
families stay outside this projection. Disconnected rows are omitted, while a
connected dominant component remains subject to the ordinary size and work guards.

## Numerical authority

Derived rows are plain rows. Linear consequences of nonlinear factors, McCormick and
other product envelopes, Boolean RLT rows, rounded wide rows, gated real atoms and
retained cuts carry their exact coefficients, strictness and validity premises, and no
tolerance of their own. Conditional rows keep their Boolean or integer-bound validity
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

`LpModel` is the normalized form the floating simplex consumes: each structural column
carries its native lower and upper bounds directly (with absent sides open at `±∞` and
free columns unsplit), `>=` rows are negated and logical columns are appended over a Long
core, with an optional binary64 view for real data and an optional exact working state.
`authoritativeModel` imports it into `ExactLpModel`, keeping IEEE input bits.
`ExactLpModel.toIntegerModel` goes the other way only for consistent, integral,
non-strict data with zero-lower logicals, unit objective scale, no external objective
constant and Long values carrying no IEEE provenance; LP capture uses that integer
form.

## Consumers, explanations and cuts

Polynomial and transcendental theories assemble exact square, bilinear and elementary
function relaxations through `SpatialExpressionGraph`, `NonlinearFunctionTable` and
exact `SpatialBnbAdapter` on `BnbEngine`. Each node owns scoped local rows and
certified deductions over `LpScopedSolver`, retracting cleanly across sibling boxes.
Certified LP infeasibility refutes the relaxed scope, coordinate bound probes certify
variable bounds, and LP points require the caller's original nonlinear witness check.
Transcendental search interleaves exact `BnbEngine` spatial slices with exact CAD
completion, spending the invocation's cumulative work allowance.

Consumers decide when to request certified bounds, fixings, conflicts or witnesses
and how to apply and retract them. Their policy stays outside the engine. Floating
values used as guidance in this chapter (rounding targets, value preferences, source
coordinates, scores, orderings, estimates and observations) supply no bound,
witness, refutation or certificate authority, train no history unless stated, and
leave ordinary search every alternative they reorder. The only floating authority
is the numerical deduction mode and the source-tolerance acceptance of a leaf
optimum ([numerical and exact deductions](21-lp-engine.md#numerical-and-exact-deductions)).

### Bounding and explanations

[LpPropagator](../klause/src/commonMain/kotlin/com/eignex/klause/lp/bounding/LpPropagator.kt)
maps source decisions to bound assertions, retracts through the trail and supplies
bounds, fixings and Farkas conflicts under an effort governor. Farkas
explanations cite the selected bound witnesses and all contributing row premises;
every learned literal is false at the conflict and implied by the cited antecedents.
Each entered LP scope retains its rollback mark. Popping or remapping invalidates
witness premises for discarded assertions. A numerical child refutation may lift
its checked row weights into the current parent relaxation for learning.

Satisfaction node LPs assemble asserted rows only: pinned reified integer rows
emit conditioned rows directly without big-M relaxations, unassigned reified and
implied rows are omitted, and decoupled pure-Boolean factors are skipped when
arithmetic rows do not share their Boolean literals. Infeasible satisfaction
nodes learn asserting 1UIP Farkas clauses, backjump in the shared CP traversal,
and install drained nogoods on restart.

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

Optional node queries earn deterministic work credit at the configured per-node
effort cap. Cumulative work, including preparation, guidance, maintenance and
failed attempts, debits the same allowance and carries debt across restarts.
Root and required completion paths have their own budgets.

For mixed models, exact node bounding uses the
[mixed deduction operations](21-lp-engine.md#mixed-deduction-operations); numerical bounding skips them.
It keeps the strongest objective bound and applies only integral consequences
with complete explanations. For a bound `L`, reduced cost `d(j)` and cutoff `U`, a
fixing allows movement at most `(U - L) / abs(d(j))` from the minimizing endpoint.
On Boolean-free models and objectives, exact incumbent dominance uses the checked
integer box sum when it fits, falling back to rational accumulation on overflow.
Objective changes retract dependent bounds, cuts and clauses, or restore an
objective-independent region.

`LpAutoConfig` admits LP bounding by default on every model containing linear rows
or LP-emittable structure whenever `LpTechnique.BOUNDING` is permitted, scaling
relaxation assembly in nonzeros, rows and columns without a dense-tableau size
ceiling. `KlauseConfig.lpMaxTableauCells` budgets only optional expanded
global-constraint hulls (`Element`, `Table`, `NValue`, `Regular`, `Mdd`,
`GlobalCardinality` counts, `Circuit`, and time-indexed scheduling); when the base
relaxation already exceeds that hull budget, root-box materialization and optional
hull estimation are skipped while base LP bounding stays enabled.

Completed root points can guide rounding and integer value ordering under the
same source coordinates and objective identity. A masked guide supplies values
only for available columns. Component guidance can change traversal order and
retain private value preferences, without suppressing any required alternatives
or native feasibility checks.

### Immutable component ownership

Cut-source maps capture immutable column expressions and active source premises.
CP-bound refreshes capture current integer bounds and Boolean pins, including
coordinates absent from the LP. LP bound facts can be shared only under matching
exact-state identity. Derived maps preserve compatible immutable geometry while
fresh captures replace active restrictions and exclusions.

The default `lp-component-reuse` policy admits retained numerical components
within the worker's available LP work horizon. Admission checks storage, modeled
construction cost and partition shape. Compatible small blocks may share a
numerical owner without changing their independent source structure. A decline
keeps ordinary monolithic solving available. Optional consultations share the
ordinary work ledger. Bounded startup funding, cadence, and pruning observations
control repeated queries. When two cold optional node assemblies in succession
each spend at least one node's credit without reaching a solve, retries skip
64 funded opportunities. Continued misses double the delay up to 4,096.
A completed preparation clears the delay. Root offers, retained bases,
resumable preparation and required residual checks bypass it. Component results support bounds, fixings and cuts.
Guidance requires compatible source coordinates and the worker's guidance policy.

The integer feasibility pump can retain root numerical components across distance
objectives while the source layout and domain authority remain compatible.
A changed source or exhausted optional allowance returns to ordinary assembly.
Every proposal passes native pinning and acceptance.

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

The component plan dispatches tableau separation to the owning block. Lifted cuts
retain parent row, bound and integrality premises. Retained collections can adopt
compatible scalar edits or replace children when local rows are added or blocks
join. Unchanged children keep their evidence. Changed children must validate any
warm basis before use. Unsupported structural edits retire the collection and
fall back to ordinary preparation. Callers requiring one retained basis use the
monolithic constructor. Staging owns its workspace and charges reservations and
reported construction under the containing allowance, including failed attempts.

### Cuts

All cut separation runs through `lp/cut`.
[ModelCutSeparator](../klause/src/commonMain/kotlin/com/eignex/klause/lp/cut/ModelCutSeparator.kt)
generates tableau Gomory and MIR cuts, single-row complemented MIR cuts, and
pairwise `{0, 1/2}`-Chvátal-Gomory cuts directly over an `ExactLpModel` and its
simplex tableau, shared by both finite branch-and-bound and open linear routes.
Structural separators in `lp/cut` complement it with binary knapsack covers
(over both `Knapsack` and binary `Linear` rows), aggregation MIR, cliques, flow
covers, implied bounds, and global-constraint cuts. Bounded root cut rounds are
enabled by default in `LpEmphasis.DEFAULT`.

Cuts aggregate exact source rows and apply their rounding rule's bound and
integrality checks. Local cuts keep their substitutions and premises and are
revalidated after pop or remap. The pool indexes proportional coefficient vectors
and intersects their allowed activity intervals within a common source scope.
Portable keys include the source namespace, required guards, assumptions and
auxiliary definitions. A layout-only row can be upgraded to an equivalent
portable row. The cut used by the relaxation keeps its authored scaling and proof.
Cut mapping retains canonical sparse terms, validates active source premises and
projects cuts into the current layout. A portable proof is reusable only while its
namespace, assumptions, guards and auxiliary definitions match. Selection considers
efficacy, orthogonality, parallelism and age. Separation checks column integrality
and spends its round and work allowances. The [portfolio](15-portfolio-scheduling.md#roles-and-the-mixed-roster)
decides when aggressive LP emphasis is seated.

Half-cut, implied-bound, clique and lifted-cover separators retain source row
incidence and exact rounding premises. Shared row incidence represents wide conflict groups without expanding pair lists.

Scheduling completion cuts use energy-weighted task midpoints, retaining release,
duration, demand and capacity premises from finite source domains. Root harvest
uses declared facts and mandatory tasks. Shallow separation can use local bounds
and pinned presence literals. The root keeps checked bounds established before
separation. The resource moment inequality extends the unary completion-time
inequality of [Queyranne](https://doi.org/10.1007/BF01581271).

Cut family identity follows portable proofs and retained rows. Selection or
tightness supplies no deduction. The observations distinguish checked evidence from
its consumption. Costs of a solve or extraction shared by several families are
inclusive, overlapping the ordinary LP totals.

Numerical frontier traversal separates source cuts through its model-facing adapter.
`source-cuts=false` disables the path. Cutting uses exact source derivations of
integer and mixed rounding, then emits only rows whose guards, integer conditions
and source premises are active. A numerical query consumes the resulting float
relaxation. Source witness checking remains independent of the selected cut mask.
A checked guidance bound survives a weaker later solve, retaining its support.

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

For finite mixed MPS sources with positive absolute feasibility tolerance,
private widened-source relaxations can compare cut-free and cut-supported
numerical objective bounds at the root and at restricted nodes. A checked stronger
accepted-set bound may prune against the live cutoff. The root can also derive
an objective cut from the two faces of a fractional binary. Cut masks, source
activation and retained owners belong to the current request. Retired rows weaken
the relaxation and completed bounds keep their original support. A declined or
interrupted separation leaves the completed base bound available.

### Root preparation

Finite satisfaction and optimization share root hull pruning and cut harvesting;
objective shaving and incumbent-relative fixings are optimization work. Root
preparation runs once under its containing time and work allowance; a cancelled
phase contributes only completed deductions. Root rounding and pumping propose
discrete assignments pinned through the arm's own propagation; a relaxation point
supplies a target, never witness authority. Interrupted rounding keeps its layout,
basis, resumable solver cursor and completed coordinates for later slices without
restarting cold. On the ordinary path, root bounding and original-objective
rounding share that cursor across discrete, mixed-integer and cut-augmented
relaxations: each sliced query caps its quantum to the smaller of the remaining
slice and root allowances without inflating the per-node adaptive work budget,
checks paused and completed dual proposals under the active certification policy
to publish stronger global root bounds, and retains the warm basis on work or
cancellation stops when the solver cannot suspend. On sliced discrete models
without component ownership, a paused ordinary cursor that improves its checked
bound above the captured root floor defers handoff while basic violations
strictly decrease and retires to discrete search once progress stalls. An
original-objective probe can also reuse a prepared root owner while
its exact model and root scope stay current, spending the smallest remaining
primal, root and worker grant.

The standalone root bound can solve a row-heavy relaxation over a growing working
set. Only eligible inequality rows can be omitted. Each working solve supplies a
bound on the full relaxation. Lifting its multipliers or ray inserts zeros for
omitted rows. A point becomes optimal only after every omitted row is checked,
and a recession direction must respect the full model. Scans, restricted builds
and solves share the full root work and pivot allowances.

A component-wise integer guide proposes private assignments and can repair failed
pins within its component. Neither exhaustion of guide choices nor a partial
assignment establishes a verdict. Compatible refresh and restart preserve owned
coordinates as soft preferences while their source and root scope remain current.

Retained fixed root layouts prepare in private chunks before the first numerical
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

Source primal observations count consultations, including paused and reused
results, independently of any checked witness or certificate.

Identity row layouts are the default. An explicit unconditional-equality policy
(equality packing) combines adjacent closed, exactly opposing inequalities into one
row with a fixed logical column; a cut mask that suspends rows through packing needs
matching activity on both packed sides. The emitted multiplier's sign selects the
original inequality when lifting row weights. Conditional templates retain their
identity layout even when their guards currently hold: a later sibling can retract
either side. Source lifting and ordinary evidence checking still decide whether the
bound is usable.

A sparse root query can certify a retained dual proposal or reconstruct a bound
from a retained basis. The current exact model, reduced costs, bound sides and
source lifting decide acceptance. A checked Farkas derivation retains its active
row and bound support before closing a leaf or repair query.

Funded exact frontier learning can retain scoped affine refutations for later
queries whose restrictions imply the premises. Receiver admission requires the
same source and objective. An incumbent cutoff has its own scope.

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
For absolute-tolerance MPS, a nominal contradiction can trigger an original-band
check under the same discrete assignment. It closes only that leaf. A recovered
point may leave the real objective unresolved. Numerical unboundedness additionally
requires a source-accepted point and an improving recession direction preserving
the discrete assignment. Fresh, retained and resumable leaf solves share this
policy. Exact-only acceptance and exact repair requests require exact evidence.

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

In exact mixed witness recovery, connected continuous residuals use the
`SourceLp` owner after fixing private integer guesses. Source reconstruction,
strictness and exact primal checking determine acceptance. Components share the
operation allowance. A failed guess supplies no conflict or bound.

## Bound trail and warm state

[LpBoundTrail](../klause/src/commonMain/kotlin/com/eignex/klause/lp/engine/LpBoundTrail.kt)
intersects assertions exactly and keeps a source premise for each accepted side.
Batches publish witnesses only for a committed prefix; crossed bounds cite both
sides, and pop restores bounds and deactivates scoped rows.
Trail snapshots retain immutable assertions. Adjacent compatible exact states
can expose changed bound columns. Unrelated states require a full check. Exact
trail edits do not require a floating projection. A declined projection retires
the numerical owner, and a later projectable state can prepare a fresh one.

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

Checked packages retain accepted bounds and witnesses only under identical exact
authority and acceptance policy. A weaker checked bound cannot answer an
attainment request. Exact continuation and refinement keep their cumulative costs
and compatible checkpoints. Changed authority needs current-source verification.
An optional query observer borrows the working model under a bounded capture
allowance and grants no proof authority.

### Linear authority sessions

Numerical source traversal retains a `LinearAuthoritySession` per invocation.
Its fixed matrix has free structural columns; extracted source sides are asserted
as one checked batch in a replaceable scope, retaining witness IDs and assertion
depth, and child and sibling queries retract that scope while keeping compatible
factors. A declined batch retires the owner without publishing guidance.
Conditional rows stay in the matrix with their logical sides suspended while their
pins are unestablished. Objective edits invalidate dependent certificates and changed
structural authority replaces the owner. A completed owner can append a bounded batch of
checked cut rows when every existing column, row and objective value and its metadata
are unchanged; equality-packing changes fall back to replacement. Each query lifts
multipliers through its own source-side mapping and checks the derivation in its
source scope. Neighborhood invocations can borrow a retained authority, leaving its
cleanup and cumulative funding with the owner. Floating source coordinates are
guidance and supply no witness or proof authority.

`LinearAuthority.advance` runs preparation, solving and certification through the
scoped owner. Compatible consultations retain their operation. Changed authority
revokes it. A completed point can suggest exhaustive integer splits. An integral
proposal still needs an original-source witness check. In exact mode, recovery can
fix private integer guesses and use certified continuous residual completion,
including strict inequalities. Fixed-pin recovery and objective improvement
produce candidates without global bound or refutation authority.

`solver.pipeline.SourceNumericalFeedback` delivers completed queries to decision
consumers. Latest-query consumers own one bounded slot; prefix consumers and
inspection observers share a bounded archive of the first queries. A record exposes
exact-valued relaxation coordinates, generating cut masks, active source rows and
scoped checked bounds or refutations. Such coordinates can contain numerical
residuals and require full source checking before publication. A consumer names its
projection, with withheld fields reported explicitly. Compatibility requires the
same source premises, semantics, objective and query restrictions; a cutoff
attribution requires its actual strict objective premise. Cancellation, pauses,
missing or oversized queries and funding exhaustion stay explicit outcomes.

## Selected factor relaxation providers

`RelaxationProjectionProvider` selects emitters from immutable factor data; a
descriptor declares whether it supplies a sound relaxation, and `NONE` emits no
rows. A custom emitter must preserve every source solution and is rebuilt against
live domains, which disables retained layouts. A sound relaxation supplies bounds
and refutations, not feasibility: real leaf completion keeps the original built-in
source rows, and omitting a row never removes its constraint from the witness check.
The built-in sound descriptor also admits structured rows emitted across
factors. Circuit, Cumulative, Diffn, non-affine AllDifferent and
SymmetricAllDifferent retain this descriptor even when the per-factor emitter
has no rows. Omitting their relaxation disables the corresponding structured
rows. Boolean RLT rows also require built-in selection. The LP preparation cache
follows source and row-layout identity independently of descriptor reuse.

Regular and MDD projections share layered-flow row buffers and emission; each provider
owns arc enumeration, auxiliary identities and preparation admission. GCC and NValue
share per-variable one-hot selectors and value channels while retaining their own
count relations, exceptions and column roles.

---

Previous: [19. Nonlinear arithmetic](19-nonlinear-arithmetic.md) · [Contents](README.md) · Next: [21. Simplex and LP certification](21-lp-engine.md)
