# 7. Presolve preparation

Presolve fixes variables, rewrites relations and tightens bounds before search.
Each reduction declares the preservation guarantee required by satisfaction,
optimization, enumeration or counting, and retains source reconstruction. Preparation
charges work to the [containing allowance](06-sessions.md#resource-allowances).
[Source validation](08-presolve-reductions.md#source-witness-validation) checks coordinates that no engine
enforced before publication.

## Pipeline

Presolve runs bounded-fixpoint rounds over one [session matrix](#session-matrix)
before building the propagation engine, catching cheap refutations such as a
gcd-indivisible equality before propagation would narrow a wide domain one step per
round. On load, each closed integer column intersects its stated value set with its
model bounds, preserving holes and refuting an empty intersection. After presolve
materializes the surviving factors, the root bake builds `BakedProblem` and
`PropagationState` once to establish the root propagation fixpoint; optional
failed-literal and singleton arc consistency tiers extend it from the presolve lane,
so the engine never depends on presolve.

Structural reduction and dual fixing read the session matrix's column bounds and
sparse value sets, including holes. Structural hooks require every integer column
they read to be closed. Dual fixing needs a finite endpoint in the direction it pins.

Exact route preparation can derive affine links from complete Boolean tables
of real equalities. For closed integer columns, a dependency queue also propagates
known integer expressions through real equalities and products. A private finite
view keeps the defining equations, substitutes proved images in comparisons and
may append product coordinates. Reconstruction drops those extra coordinates.
Each changed view selects fresh factor projections. Interrupted recognition
leaves the source available with its original relations.

For numerical satisfaction and optimization, finite route preparation lowers
real extrema into rows and private Boolean selectors. A product with unguarded
finite choices can also receive private selectors when the LP can enforce the
selected member. The source mapping composes with finite presolve, so any
reconstruction that reads a selector runs before the witness drops those
columns. Acceptance checks the original relations under the source tolerance.
Enumeration avoids private selectors because ties or overlapping tolerance
bands could yield several choices for one source assignment.

Presolve rounds share one bounded-fixpoint scheduler. Costlier passes rerun
according to intervening model changes and their observed cost and yield.
Completed misses can park a pass until relevant matrix revisions change.
These signals govern spending within the phase allowance.

Presolve and an LP-relaxation harvest iterate to a joint fixpoint for at most four
rounds, the harvest rerunning only when it tightened something. Automatic harvest
skips clausal satisfaction unless rewrites expose cardinalities with stronger LP rows,
and propagator-only symmetry does not change that eligibility; explicit
`+lp-harvest`, nonclausal sources and optimization keep it.
When the harvest and construction-time integer probing are both scheduled under a
presolve budget, a bounded proof query tests compact independent blocks of closed
integer linear relaxations with exact source feasibility before probing. The source
must be all-linear over integer columns: any Boolean or real variable, open bound,
nonlinear, disequality, strict or conditional row declines it, and so does a
positive source feasibility tolerance, the numerical default for MPS and FlatZinc. It screens
factor incidence and available work before assembly, then verifies component
membership on the emitted rows. Assembly, splitting, solving and lifting the
child ray spend the same presolve allowance. Only a contradiction checked on
the whole relaxation under the source policy is published, as the
`presolve-component-proof` pass rather than as a harvest result. The ordinary probing
and harvest continue after an inconclusive or exhausted query.
[Wide-integer pre-bake bounds](08-presolve-reductions.md#pre-bake-lp-bounds) use a separate safety gate.

The finite invocation carries its source-template policy through pre-bake LP checks,
harvest and the consuming workers; disabling templates keeps those LP calls and their
allowances but skips template capture and use. Harvest eagerly prepares compatible
immutable source-row and exact-bound templates, and the selected projections carry
them across finite rebuilds: unchanged definitions keep their buffers, changed
bounds, rows, objectives and component joins replace the affected component
snapshots, and namespace remaps and semantic-scope changes require fresh bindings.
Later LP consumers instantiate their own mutable owners from these definitions; see
[LP preparation](20-linear-programming.md#exact-source-row-projections). A no-op
preparation keeps the canonical model handle, and the later engine bake rebinds the
shared finite-template seed to its own source and checks its current bounds before
reuse. Template construction spends the same allowance, unfinished preparation
publishes no reusable state, and reuse changes assembly work only, not pass
admission, probe selection, reconstruction guarantees or source authority.

The round scheduler also stops when the reduction in structural and domain
complexity falls below its configured abort fraction.

| Family | Passes |
|---|---|
| Linear | Coefficient strengthening, Diophantine tightening, affine elimination, sub-sum aggregation, row sparsification, dependent equalities, singleton projection |
| Structural | Redundancy and canonical parallel-row merging, structural reduction, comparison-clause folding, duplicate-column merging, dual fixing |
| Boolean | Original-clause subsumption, implication graph, bounded variable elimination, blocked clause elimination, at-most-one clique merging, XOR unit derivation |
| Symmetry | Symmetry breaking and objective symmetry |
| Probing | Failed literals, integer bounds and holes, open ranges |
| Around the rounds | Binary column substitution, LP harvest, difference-system posting |

`PresolveEmphasis` selects elective cost tiers: `off` disables them, `conservative`
applies the cheap tier once, `default` iterates cheap and moderate tiers to a
fixpoint and `aggressive` adds the exhaustive tier (probing, implication graph,
bounded variable and blocked-clause elimination, LP harvest), all within 16 rounds. Passes can
be enabled or disabled by name, but a pass that would break the query's required
guarantee stays disabled. Explicitly enabling a problem pass under `off` gives both
schedules the default round cap; an explicit zero round cap still suppresses them.

### Independent factor blocks

Preparation groups surviving factors by shared Boolean, integer and real
coordinates. The scan includes guards and coordinates required by selected
encoders. Its work and block count belong to the prepared view. Interruption
withholds the partition. Connected models keep a single search.

For separable finite satisfaction and linear optimization, root-fixed groups
and root-optimal clausal groups are verified in batched checks before projecting
the remaining active blocks. Unused discrete declarations take their optimal
root values directly, while any unused real declarations stay with an active
block. Active blocks run feasibility-only blocks first as satisfaction, then
objective-bearing blocks smallest-first. Each active block receives compact
declarations, root pins and domains, remapped factors and the selected engine,
minimizing its own terms with a private cutoff. The parent adds the objective
constant once, sums available bounds and tests any optimality gap in parent
units. A missing bound leaves the sum unknown. Enumeration, scoped strategy
controls and opaque objectives retain whole-model execution because their
contracts span the parent namespace.

The searches share the containing stop and node allowance, charging each
decision or move once. Active blocks keep resumable handles across turns
(fixed backtrack, branch-and-bound and multi-arm portfolios): blocks without a
point receive the first growing slices and pause upon landing a point, and
unfinished optimization blocks then resume with their own cutoffs to improve
and prove optima. A single block refutation suffices. Every block must supply
a point before a parent point or ray can be published; once complete, each
improving joined point is validated, retained and streamed immediately, and a
validated incumbent survives later interruption. Partial search statistics and
block outcomes survive an interruption.

### Rewrite representation controls

Affine elimination orders pivots by estimated fill (Markowitz) by default.
`AffinePivotOrder.REWRITE_COST` also considers incident-factor rewrite cost
when selecting unit pivots within an equality. It allows certain native
reified linear relations and comparison clauses to survive substitution.
All policies preserve domain, objective and reconstruction obligations. The
cost estimate does not predict downstream search.

## Session matrix

Presolve operates on one session-owned mutable matrix rather than rebuilding an
immutable model after each pass. Ingestion translates `Factor.linearForm`
(`LinearRow`) and non-linear factors once when opening the session, materialization
emits surviving factors once at session exit, and the propagation engine
(`PropagationState` and `BakedProblem`) is built once after presolve rather than
rebuilt or re-baked after productive passes.

### Storage

The matrix holds column state for all three `Term` variable namespaces: Boolean
truth pins (with in-place Boolean column growth and transaction rollback for
binary-column substitution), integer bounds with open-side tracking and optional sparse finite value
sets with holes, and real lower and upper interval endpoints (`-Infinity` and
`+Infinity` when open). A stable-slot table stores linear rows alongside non-linear
factors (clauses and structured globals); dropped slots are tombstoned in place and
never renumbered during presolve. The session owns the active linear objective and
the typed `SourceRebuilds` reconstruction stack alongside the slot table.

Each linear row uses one canonical representation over sorted tagged `Term`
references (`Bool` literals, `Int` columns and `Real` columns): exact integral or
floating coefficients, a two-sided interval `[lower, upper]` with per-side
strictness (or an excluded point `!=`), and an optional reifying Boolean activator
(`ALWAYS` when unconditional). Unconditional single-variable linear rows fold
directly into their Boolean, integer or real column bounds during row sweeps and
before materialization whenever coefficient strengthening or redundancy elimination
is enabled, tombstoning the row so no unconditional single-variable linear row
survives standard presolve. Under a positive source feasibility tolerance, real and
tolerance-relaxed row folding stays in float arithmetic under the source tolerance
(retaining single-variable real rows to preserve source row tolerance envelopes) and
never falls back to exact arithmetic.

### Occurrence index and change notification

The session maintains a single variable-to-slot occurrence index across Boolean,
integer and real columns covering both linear rows and non-linear factors, with
incrementally maintained live degree counts. Passes read this shared index and build
no private variable-to-row indexes.

Row additions, term edits, tombstones and column bound or domain narrowings append
to monotonic session change logs read through per-pass cursors (`changedRows` and
`changedCols` across Boolean, integer and real coordinates). A pass scans live
entries on its first visit and drains only entries modified since its cursor on
later visits. One changed-row sweep applies per-row rules in a single visit per
changed row (gated by the active pass toggles): fixed-column removal, single-variable
bound folding and indicator specialization, interval activity bound tightening across
Boolean, integer and real columns, GCD and bounded-integer coefficient strengthening,
and Diophantine modular tightening. Canonical parallel-row hashing runs ahead of affine
elimination so matching opposite bounds that fuse into equalities become affine pivots
in the same round.

### Pass execution and charging

Each problem-stage `PresolvePass` executes through a single matrix hook against
the session matrix — covering linear, structural, Boolean/clausal, probing and
symmetry reductions — with no per-pass source/finite overrides. Binary-column
substitution runs ahead of round one directly on the same session matrix when
scheduled by `PresolvePipeline`. Passes dispatch on mathematical row and column
properties — unconditional versus activated, discrete versus continuous, exact
versus tolerance-relaxed, closed versus open sides and finite holes — rather than
concrete `Factor` subclasses.

Passes read and mutate rows, column bounds and holes, the active objective and
`SourceRebuilds` through the matrix API. Completed sound reductions commit in place,
while interrupted scans discard unfinished transactions. Every pass charges counted
matrix operations (row and term reads, occurrence traversals, row mutations and
column tightenings) directly to `PresolveBudget` as they happen, with construction
charged where it happens and no whole-model entry rescan or wall-clock rate band.

## Guarantees and source mappings

`PresolvePass.guarantees` separates equisatisfiability, objective preservation,
witness reconstruction, bijection and complete coverage by reconstructed source
assignments. Objective preservation requires protecting objective columns or
carrying an exact replacement objective with the factor delta. A satisfiability
reduction can keep an optimum while losing source multiplicity, so successful
reconstruction does not establish a bijection.

An objective replacement binds its presolve context to the replacement's
coordinate system.

`SourceMapping` binds reconstruction to the actual source and reduced objects;
composition requires one stage's target to be the next stage's source. Matching
counts do not establish identity. Affine values replay with exact arithmetic in
reverse elimination order. Boolean elimination, blocked-clause repair, implication
merging and singleton projection retain typed reconstruction too.

Boolean reconstruction reverses binary substitution and subsequent Boolean
reductions in order, preserving the original namespace. Definition and search
hints follow retained-coordinate mappings only when their semantics survive
the reconstruction, including supported affine aliases.

Objective adjustments map reduced values into source units as `scale * value +
offset`, with positive exact rational scale, and compose by multiplying scales.
Finite preparation can substitute exact integral aliases and translations `x = y + c`
in a linear objective, combining coefficients and retaining the constant in that
objective. Source and finite rounds, LP harvest and search use the replacement;
later passes protect its remaining nonzero columns. The adjustment stays identity,
so bounds and incumbents retain their original units and normalized direction.
Unrepresentable substitutions, wider affine expressions, approximate semantics,
open-theory preparation and protection-only objectives retain objective-column
protection. `SeparableObjectiveView` can expose integer costs through retained
mandatory exact definitions without rewriting the model or its objective.
An interrupted or declined expansion leaves the original objective available.

Default single-core mixed placement optimization can prepare a second finite view
with objective columns protected when affine substitution removed an objective
coordinate. This elective preparation spends the remaining preparation allowance;
its effort joins the invocation totals. The rewritten model retains complete-search
ownership. The [portfolio](14-portfolio.md) uses the protected view only for checked
local-search proposals over a compatible discrete namespace.
Finite holes and projected hints follow the same reconstruction as factor substitution.
Independent source evaluation checks the composed adjustment against reconstructed
witnesses. A mapping never issues a proof certificate. Optional
`SourceMapping.captureSolve`, `captureMinimize` and `justification` retain reduced
evidence and typed obligations for
[original-source derivations](16-evidence.md); a transformed terminal cannot gain
original admission from a reduced label, and original-source witness checking
remains required.

Enumeration, counting and sampling require a bijection even when a pass is
explicitly enabled, so multiplicity-changing reductions stay off for them. Projected
enumeration deduplicates the requested coordinates; hash cells stop after `cap + 1`
distinct projections. An exhausted cell supports an exact count or uniform draw; an
interrupted cell supplies only a lower bound.

`SourceSetup.execute` runs preparation-only requests. Finite requests return a
`PreparedOnly` envelope; open linear requests return
`SourceExecutionResult.Prepared` with the original model and native preparation.
These results carry diagnostics only, with no search publication or terminal.

## Finite reconstruction

Finite presolve reconstructs original integer, Boolean and real coordinates before
source checking. A reconstruction belongs to its original source and prepared model;
a foreign coordinate frame cannot reuse it.

[PresolveShared.rebuildProblem](../klause/src/commonMain/kotlin/com/eignex/klause/presolve/PresolveShared.kt)
and [RootBaker.reseed](../klause/src/commonMain/kotlin/com/eignex/klause/presolve/RootBaker.kt)
carry the originating cancellation token and immutable `ProblemSettings` into every
fresh `BakedProblem`, so deadlines, meters and the pre-bake span gate keep their
scope across rebuilds and reseeds. A fired token skips root-probe phases and stops
propagation at its polling boundaries; partial propagation is sound but can forgo
deductions. Cancellation is cooperative, and probe caps do not bound wall time.
The [session matrix](#session-matrix)'s occurrence index includes every factor
reader, even arithmetic factors with no finite propagator. When optional
finite probing or implication harvesting encounters modified matrix slots alongside
non-linear globals or domain holes, the pass builds a local probe-only
`BakedProblem` only when root construction fits the active phase allowance, without
rebuilding the outer session. Final materialization emits surviving factors once
after the round loop finishes, followed by a single post-presolve root bake; an
established conflict skips propagation and returns an unsatisfiable baked root.
Completed root-probing refutations remain terminal across empty finite schedules,
no-op incremental returns and later optional stops. Finite preparation retains that
verdict before selecting an engine projection; interrupted hypothetical branches
contribute no refutation.
Interrupted incremental domain installation can reseed from the complete
domain delta, preserving every restriction used by rewrites. Completed
deductions remain authoritative.

## Phase allowance and telemetry

[PresolveBudget](../klause/src/commonMain/kotlin/com/eignex/klause/presolve/PresolveBudget.kt)
owns one deterministic phase allowance across routing, passes, probes and rebuilds.
Passes receive bounded slices, leaving funding for later passes and required root
construction. Native scanning and cancellation remain cooperative.
The CLI also bounds optional work by an elapsed ceiling; `presolve-work-limit=unlimited`
removes only the work cap. Host speed can therefore affect which reductions finish.
In reproducible mode (`--reproducible` / `reproducible=true`), the elapsed ceiling is omitted and
automatic `presolve-work-limit` uses the default work calibration independently of `-t`.
[Resource configuration](06-sessions.md#configuration-and-lifetime) owns these controls.

Root construction and propagation both spend phase work. Construction must
fit the active allowance before admitting a private root, probe or rebuild.
If presolve defers a required root bake, the engine uses the containing solve
allowance and reports its native work separately. An auxiliary objective view
can decline independently. Optional probes keep completed deductions and
retract unfinished branches. Atomic work can overrun a slice.

### Observations

The effort snapshot retains work, allowance, rounds, pass calls and root work even
when preparation changes nothing or stops. Source preparation excludes theory search;
polynomial encoder rebuilding is preparation, and routes without factor preparation
retain their counters with zero phase time.

Paused open-theory workers retain the completed preparation snapshot through close
or cancellation between slices. Decisions and setup cancellation carry the native
result's snapshot. Reading these observations neither adds preparation time again
nor charges theory time to preparation.

`PresolveInvocationStats` records each pass's lane, exclusive elapsed time,
phase work and outcome. Outcomes distinguish an eligibility skip, completed
empty analysis, retained reductions, refutation and observed interruption.
Maintained matrix counts and column changes describe yield.

`PresolvePreparationStats` separately attributes pre-bake LPs, root and engine
bakes, finite-session construction/materialization, source encoder rebuilding,
finite exact-real difference assembly and source descriptor selection, row
installation and ownership, including with elective passes disabled.
Nested observations own their time and work exclusively. Pass work, preparation
phase work and any unattributed remainder account for the phase total.

Operations under containing controls preserve their cancellation token and forward
native charges unchanged, recording `nativeWork` separately from phase units.
Observation neither reprices that work against the elective allowance nor renews
it; the temporary recorder restores the containing meter on exit. `PresolveStats.componentSignatures()` produces deterministic SHA-256 digests (excluding wall
durations) for the presolved model (`presolvedModel`, covering bounds, root deductions, factor
structural keys and objective), aggregate pass and stage outcomes (`presolveOutcomes`), aggregate
charges (`presolveCharges`), and each observed pass (`presolve.pass.<id>`) and preparation stage
(`presolve.stage.<stage>`). The
[CLI statistics](24-cli.md#statistics) expose these digests alongside bounded lane/pass/outcome and
preparation-stage summaries of this ledger, including preparation-only requests.

The source pipeline binds the elective phase allowance. Required encoder
selection keeps the containing token.

---

Previous: [6. Sessions and resources](06-sessions.md) · [Contents](README.md) · Next: [8. Presolve reductions and validation](08-presolve-reductions.md)
