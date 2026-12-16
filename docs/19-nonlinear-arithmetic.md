# 19. Nonlinear arithmetic

Nonlinear services meet at certified linear envelopes and exact polynomial real
completion. Nonlinear integer search fixes integer candidates before completing
reals; the polynomial theory interleaves envelope refinement with cylindrical
algebraic decomposition (CAD); the transcendental theory weakens
functions into polynomial constraints and checks proposals against the originals.

## Nonlinear integer arithmetic

Nonlinear integer satisfaction is undecidable in general. This sound incomplete
service owns integer proposals and integrality, delegating exact real completion to
the [polynomial theory](#polynomial-real-arithmetic).

### Scope and boundaries

`theory.qfnia` searches `ir.NonlinearIntegerProblem`, a neutral polynomial source
snapshot with separate original integer, real and Boolean identities. The snapshot
keeps the source expression DAG; products and fixed powers are not expanded, and
integer arithmetic stays arbitrary precision. SMT admission keeps the snapshot
through `SmtLibProblem.source`.

Library setup can also project a factor model with open integer declarations.
Every factor requires an exact owner. When a finite factor needs native checking,
the compact CP peer owns finite integer domains, holes and finite factors.
Arithmetic owns open integers, reals and their encoded relations, and embeds the
finite integers those relations read. It preserves declared open endpoints at
arbitrary precision without materializing a finite domain. An encoding decline
retains the failing canonical factor and unmet conditions. A nonlinear factor
that reads an open integer requires arithmetic ownership even when it also has
finite propagation.

### Solving and composition

Satisfaction with a native finite peer uses backtracking, including in mixed
execution. At a partial state, the certified envelope LP consumes active Boolean
facts and the bounds of the shared finite integers. Certified integer deductions return to CP
with those facts as trailed premises. A fixed finite leaf checks its native
factors and pins the shared values for nonlinear integer search and exact real
completion. Only open integer coordinates enter arithmetic candidate traversal.
A source witness combines the checked finite leaf with the checked arithmetic
completion in original declaration order.

Every strategy starts from the same two facts about the source.

- **The real relaxation.** Search first checks the whole formula with integers
  relaxed to reals. A completed real refutation also refutes the integer source. An
  integral relaxation point is a candidate; other points only seed rounded
  proposals.
- **Proved unary bounds.** Mandatory conjunctive unary bounds are intersected at
  arbitrary precision, including strict integer floor/ceiling semantics. An empty
  intersection refutes its scope. Guarded bounds do not narrow the source.

Certified envelope objectives also tighten integer windows before candidate
generation. Exact lower bounds are ceiled and upper bounds floored, without
rounding a proposed real witness into a proof. Every bound keeps the cursor's
Boolean and numeric restrictions.

Optional root admission adds the complete integer roots of mandatory unary
equalities. It expands each conjunctive source equality whose syntax names one
original integer coordinate into an exact univariate polynomial, isolates its real
roots with the shared Sturm kernel, and bisects each isolating interval on the
integer grid by exact signs of the square-free polynomial, so wide roots cost
logarithmically many evaluations. Repeated roots count once, and equalities on one coordinate
intersect their sets. An empty set, or one disjoint from the caller's integer
window, refutes that scope. A nonempty set narrows the window to its extreme roots,
replaces the coordinate's traversal values, snaps repairs to the nearest root
(upper on ties) and skips tuples outside it before completion; witnesses still need
full completion and source checking. Constant differences, representation limits
and the admission allowance decline an equation without a proof. Guarded, negated,
multivariate and real equalities are not admitted.

Optional residue refutation admits equalities reached only through source
conjunctions, with shared original integer coordinates across every atom. It
evaluates the typed expression DAG over rings modulo 2, 3, 4, 5 and 8 without
expanding products or powers. Positive exact denominators at each circuit node
clear rational coefficients through integer edge scales; no ring division or
field inference is used. Before shared-tuple enumeration, each node receives a
bounded overapproximating residue image in every selected ring. Sums and products
combine independent operand images, conservatively losing alias correlations;
powers map each base residue by modular squaring. A completed disjoint scaled
equality image refutes the source. Overlapping images supply no fact and retain
shared-tuple enumeration for cross-atom correlations. Exhausting a ring without a
shared support also refutes the source. Surviving support supplies no integer
witness or proof.
An equality with real or auxiliary support declines the check. Unary-only systems
remain with root admission.

NIA-owned Boolean reduction also checks each equality atom independently over all
original integer coordinates, ignoring Boolean guards and numeric windows. A
completed impossible atom becomes false under conjunction, disjunction and
negation. Supported atoms remain unchanged; modular support never proves equality,
and disequalities and order predicates are not modularized. Only complete Boolean
coverage by impossible alternatives establishes source refutation. The reduced
formula is private to integer completion and never enters the pure-real route or
real-valid source-cell producer. Conditions still apply to every completion, and
every witness passes the original source evaluator.

Each candidate fixes every original integer coordinate and asks the
[conditioned polynomial service](#conditioned-theory-service)
to complete real coordinates and correlated Booleans. Failure refutes only that
candidate. Wide exponents use compact squaring DAGs, so values such as zero and
signed units stay checkable without expanding the polynomial degree.

An optional cell consumer filters unvisited, in-window tuples before their fixed
completion. It admits only checked mandatory predicates of the cursor's identical
unconditioned source formula, on original integer coordinates. Query and regional
cells decline. Exact algebraic ceiling and floor convert each admitted cell to its
integer hull, preserving open and closed endpoints at arbitrary precision. A hull
representation decline removes that cell's authority. These exclusions skip
completion calls; exhausting them still supplies no whole-source refutation.

An independently enabled proposal policy alternates ordinary attempts with the
nearest tuple outside those hulls. For each original integer coordinate it crosses
covering hulls monotonically in both directions, intersects the caller's exact
integer window and chooses the closer surviving endpoint, preferring the upper
endpoint on ties. Empty complements, unchanged tuples and visited proposals retain
ordinary traversal. Selection never rejects a released real repair window.

#### Strategies

Candidate traversal enumerates integer tuples around zero and source constants,
then widens; these are search choices, never source bounds. Heuristic strategies
release one coordinate for local repair or two for a block repair, use rounded
completion proposals, and escape repeated candidates. The public pipeline also uses
the [shared exact neighborhood hook](12-local-search.md) for LS and adaptive ALNS,
with up to sixteen integer candidate attempts per callback. Heuristic failure and
finite candidate exhaustion produce UNKNOWN.

MIXED supplies retained whole-source traversal, LS and ALNS factories to the
[common invocation](14-portfolio.md). Defaults are 1,024 whole-source candidates,
256 heuristic moves and 50 ALNS iterations.

### Results and proof authority

Witness publication requires integral original integer coordinates and exact
completion of the entire formula. A separate evaluator checks the original
expression DAG with exact rational and algebraic arithmetic; a stop or
representation decline withholds the witness. Rounding selects proposals; it never
replaces an exact coordinate.

Only a completed real-relaxation refutation, an infeasible certified envelope, an
empty intersection of proved bounds, an empty admitted integer root set, a completed
empty residue system or an integer-owned Boolean reduction to false refutes the
whole source. Each applies within the caller's Boolean and numeric assumptions. No
finite-box exhaustion, including exhaustion of nonempty root sets, claims UNSAT.

With a finite peer, shared traversal can refute the source when every finite
branch has a proof under its own conditions. An undecided nonlinear completion
leaves that branch unresolved.

Positive-tolerance FlatZinc sources use numerical nonlinear integer satisfaction.
Backtracking owns the finite peer, when present, and supplies its Boolean values
and pinned integers. Arithmetic reads mandatory integer bounds and checks integer
tuples against the source formula. Tuples expand from source constants and
integer bounds, under the invocation's work and node allowances. Any residual
continuous completion and finite-peer LP run in floating point. A checked
integral tuple and its completed coordinates supply the witness. Exhausting an
open candidate window leaves the result undecided. Real constraints whose
source slack exceeds the nominal arithmetic model withhold arithmetic refutations.

#### Quadratic objectives

For sources with full arithmetic ownership, `OpenTheoryPipeline.minimize`
accepts an exact source `QuadraticObjectiveSpec`. Every incumbent checks
integrality, the original formula and the exact objective before publication.

Complete traversal uses `SearchSession` with a theory component. Exact real
optimization supplies node lower bounds, and fractional integer coordinates split
into `i <= k` and `i >= k + 1`. An integral attained real minimum closes its node.
Bounds prune only against checked incumbents, and pruning supplies no learned
clause. Exhaustion publishes an optimum, unattained limit or refutation; a stopped
branch withholds these claims.

An open-integer worker retains an unfinished exact objective image before
committing the decision that requested it. A scheduling pause preserves that
assertion and its work, and a local undecided check leaves its sibling eligible.

Resumable traversal forwards its containing deadline and work meter to the shared
session. Clause maintenance and arithmetic completion debit that same cumulative
allowance across slices.

A real relaxation's unboundedness does not establish integer unboundedness. A
fixed-integer unbounded completion is sufficient, as is, with affine constraints, a
checked quadratic recession ray scaled to integer direction coordinates from an
integral base. A neighborhood proof never becomes a whole-source proof.

### State and resources

Residue checks run once per cursor entry under the containing arithmetic allowance.
They use a private 65,536-step ceiling, at most 16,384 modeled storage cells, and
4,096-bit coefficients and cleared denominators; configured polynomial coefficient
and matrix ceilings further limit storage. Formula admission, DAG preparation,
denominator work, image storage and set operations, and shared tuple evaluation
all charge the containing meter. Atom checks, repeated-node caching, proof storage
and Boolean reconstruction share that same private allowance. An unfinished
reduction discards its replacements; completed replacements remain cursor-local.
Private ceilings decline without proof; containing cancellation or exhaustion stops
the cursor. Completed checks remain inside that cursor and use no numeric window
or Boolean pin as a residue premise, so no conditional refutation can escape to a
wider invocation. Initialization is atomic with respect to candidate slices.

`NonlinearIntegerCursor` keeps source bounds, tuple enumeration, visited candidates,
proposal randomness, widening radius and the polynomial invocation across slices. A
conditioned arithmetic call and its source check are atomic with respect to
segments, while cancellation still polls inside arithmetic. One cancellation and
work scope spans candidate generation, all completion queries and the final source
check. Conditioned calls keep original Boolean pins and numeric windows; candidate
fixings never widen them.

With a finite peer, its LP checks and conditioned integer completions share the
invocation's native work and cancellation. The integer candidate allowance spans
finite leaves. A leaf can still check its relaxation after that allowance is spent
if the caller has funded the check. Finite decisions and attempted open tuples use
the same caller node allowance when supplied.

The optional producer and integer consumer are independently controlled and disabled
by default. Each cursor retains at most eight source cells. Admission, integer hull
conversion and membership use its containing arithmetic allowance; cached hulls and
support-hit counts survive slices and retire on close. Integer hulls never refute
partial real repair windows. Invocation observations sum private cursor admissions,
declines, newly excluded tuples, repeated support hits and completion calls; they
do not authorize cross-cursor proof reuse.

Cell-complement steering is disabled by default and requires the producer and
consumer. Selection scans and transient proposal coordinates debit the containing
work allowance. Each selected or fallback tuple consumes one ordinary candidate
attempt, including duplicate, out-of-window and excluded attempts; caps and slice
boundaries are unchanged. Counters distinguish selection calls, changed unvisited
proposals, distinct tuples reaching completion and duplicate attempts.

Root admission is disabled by default and independent of the cell controls. An
invocation admits its source once, spending at most 65,536 work units per equation
and 262,144 overall from the containing allowance; later cursors reuse the completed
sets for one step per rooted coordinate. A containing stop leaves admission
incomplete for the next cursor, while an exhausted admission allowance declines
only the remaining equations. Counters report admitted and declined equations,
reuses, refuted cursor scopes and skipped tuples.

### Implementation

`theory.qfnia` owns integer proposals, exact bounds and source checking.
`solver.pipeline.NonlinearIntegerTheoryRequest` adapts them to the shared strategy
and verdict surface. `QuadraticIntegerComponent` owns trailed integer predicates and
delegates bound classification to the quadratic pipeline policy.

## Polynomial real arithmetic

The polynomial theory decides rational-coefficient real formulas by CAD and completes
reals beside finite search. Nonlinear integer and transcendental services reuse its
conditioned checks. The [polynomial kernel](22-exact-arithmetic.md#exact-polynomial-and-algebraic-arithmetic)
owns arithmetic; this service owns formula decisions and projection policy.

### Scope and boundaries

The complete fragment is polynomial real satisfaction with rational coefficients
and Boolean structure (QF_NRA). Shared composition supports finite integer domains
and exact quadratic objectives over Boolean, integer and real coordinates. Open
integer domains belong to [nonlinear integer arithmetic](#nonlinear-integer-arithmetic).
[SMT-LIB semantics](05-arithmetic-formats.md#polynomial-source-lowering) owns source admission
and the [exact polynomial kernel](22-exact-arithmetic.md#exact-polynomial-and-algebraic-arithmetic)
owns mathematical operations. Resource limits can interrupt even this complete
procedure.

### Solving and composition

#### Shared model composition

`SharedPolynomialModel` installs selected polynomial encoders, source bounds and
private definitions under the [prepared ownership plan](02-model.md#engine-projections-and-factor-capabilities).
Both factor projections use a per-factor `PolynomialEncodingContext` for coordinate
validation, conditional definitions and attribution. Each caller supplies its
integer and real namespace placement and captured fixed-value policy.
Only finite integers used by encoded equations receive numeric slots; their domains
and globals remain finite-owned. Clauses keep Boolean disjunctions without numeric
selectors. Surviving open integers select the
[nonlinear integer adapter](#nonlinear-integer-arithmetic).

Each strategy uses the plan in its own way:

- **Backtracking** publishes certified integer bounds at partial states and uses
  exact completions at fixed finite branches.
- **Local search** pins finite candidates in a theory query before publication.
  Pure-real sources use exact coordinate neighborhoods around rational centers.
- **ALNS** uses the same completion in bootstrap, finite repair and its inner local
  search.
- **The mixed pool** shares one finite projection across these workers; only the
  complete worker receives proof admission.

Rejected heuristic candidates never establish a global refutation.

#### Tolerance sources

SMT-LIB sources and zero-tolerance factor sources use exact completion with
presolve. A polynomial factor source with positive feasibility tolerance uses
numerical spatial branch-and-bound. Finite search pins the Boolean and integer
coordinates first. Each remaining Boolean region
uses the shared lifted monomials with binary64 square and McCormick envelopes.
The float simplex decides regional infeasibility and supplies bounds for affine
objectives. A proposed incumbent passes the original source tolerance check.
The engine resolves a comparison of pinned integers before enumerating Boolean
regions. This keeps inactive indicator branches out of the float relaxation.

An LP, MPS or AMPL NL attachment with a quadratic lifting expands source row and column
tolerance bands in original units before adding hard affine and product
definitions. A polynomial function compares its result with a coordinate that
retains the combined polynomial value. The witness checks products and functions
from the original coordinates and evaluates the objective in source units. Wide
polynomial values use outward bounds for the source residual check.
An exponential function adds a private image coordinate over its argument.
Outward image intervals, tangents and secants constrain that coordinate in each
float relaxation. A bound on the image can close an open argument side when
an outward exponential evaluation confirms the proposed inverse bound. The
original-source check recomputes the image enclosure before testing the result
tolerance.
The logarithm uses the same graph with the argument and image exchanged.
The image must be positive, and each finite positive image endpoint can
tighten the corresponding argument bound through outward evaluation.
Equal image coordinates link their exponential arguments by injectivity.
Outward boxes retain constant operands without rescaling their defining rows.
For a written logarithm base near one, projecting the difference from one
retains the scale even when the box for the base includes one.
AMPL square-root links keep the radicand's domain under its evaluation guard.
The source point check rebuilds the principal algebraic values from the reported
declarations. The float frontier bounds an algebraic objective using an outward
endpoint and publishes the checked value in source units.
An AMPL exponential or logarithm rebuilds its symbolic value at the reported argument.
Source row checks retain upper bounds on symbolic residuals, and an objective
uses the source value's outward endpoint when testing the float optimality gap.
The numerical source checker increases enclosure precision when cancellation
obscures a domain or comparison. Outward dyadics bound denominator growth in
nested arguments and during exponential range reduction. Refinement spends the
same witness-check allowance and uses at most 128 series terms. A domain or
comparison that cannot be certified within those limits withholds the witness.
Circular image bounds use outward quarter-turn reduction and alternating series.
Sine and cosine include any extrema in the box. Derivative bounds give an affine
strip over a finite argument interval. Tangent leaves an open image when a pole
cannot be excluded. Inverse sine and cosine intersect the active argument with
the closed unit interval. The source checks recompute the circular values from
the reported coordinates.
The two-argument arctangent bounds each intersected quadrant using the monotone
angle at its corners. The acute angle uses a smaller-over-larger ratio, and the
axis values include the possible signed sides of the cut. A hard strict sign
excludes its axis while retaining the limiting angle on the permitted side.
Corner slices can propose a witness, and the frontier can split either argument.
Source witness enclosures use the cubic correction to bound arctangent when
its reduced argument is too small to need further series terms.

The frontier tightens open sides by optimizing individual columns over the envelope.
For a square, an upper bound on the lifted result also gives a radius for its operand.
For a product, bounds on the result and an operand bounded away from zero
can bound the other operand.
A finite corner gives a product envelope plane even when the box has an open side.
Each split covers its parent with two closed intervals and rebuilds the envelopes over
the child boxes. An incumbent closes a box when its LP bound reaches the source
optimality gap. A box that needs an open side the LP cannot close, or a stop that
leaves boxes in the frontier, withholds a completed verdict unless a checked
improving ray establishes unboundedness.

For a MIP source with affine rows and direct logistic constraints, an unbounded
objective LP can propose a point and direction. The spatial adapter maps both
back through the split columns. Source qualification fixes discrete values
and logistic results, checks original bound sides and affine row slopes, and
requires strict improvement in the original objective. A checked finite
anchor starts beyond any zero crossings that could shrink relative row slack.
Outward bounds on the logistic's displacement from its limiting value cover
the monotone tail from the anchor. An unavailable or rejected ray leaves the
ordinary frontier in charge.

#### Conditioned theory service

`PolynomialTheoryService` captures one immutable neutral formula. Each
`PolynomialTheoryInvocation` owns a cumulative native work allowance across
conditioned checks; a check conjoins Boolean pins and rational bounds with the
formula. `PolynomialSearchComponent` consumes shared Boolean facts and integer
bounds. A query over an unfixed integer interval is a real relaxation: its
refutation can reject the finite branch, but its witness cannot accept it. Conflicts
without a clause explanation stay chronological.

Before completion, the component minimizes and maximizes its shared integer
coordinates over the certified envelopes. Bound publication cites every active
Boolean pin and both sides of every numeric query restriction through
`SearchAtomPremise`; root source relations need no trail literal. Retraction
invalidates the conditioned bound selection.

Initial deductions use a checkpointed allowance capped at 65,536 work units and
one quarter of a finite remaining invocation or containing grant. Integer cursor
initialization supplies the same fraction of its remaining arithmetic allowance.
Completed atomic LP work is charged before the next stop check. A local decline
discards partial endpoints and retains exact completion; a containing stop remains terminal.

#### Certified envelope pruning

The model-facing adapter lifts shared monomials into auxiliary product columns.
Squares have nonnegative lower bounds, exact endpoint tangents and a secant when
both endpoints are proved. Bounded bilinear products use McCormick planes; a fixed
operand gives an exact affine relation. Auxiliary columns remain continuous.
Strict source comparisons remain strict LP rows, and unsupported comparisons
weaken the relaxation rather than supply a deduction.

A proposal passes the original conditioned polynomial formula before publication.
For a source-feasible proposal, fixing every nonlinear product column leaves an
affine fibre. Midpoints of certified feasible LP points center its free source
coordinates; the centered point passes the complete source formula again.
An invalid square proposal adds a tangent. Residual product violations can bisect
a proved finite source interval; both closed children cover their parent, and only
certified refutations of every child refute that parent. Child envelopes belong
only to that numeric scope. Refinement and CAD alternate by cumulative work, so
algebraic witness construction and complete polynomial decisions retain progress.
An LP advance receives only the work earned by completed reduction and search
steps. Exhausting that local allowance retires the optional frontier and resumes
exact completion; a caller stop remains terminal.
Numerical or representational declines leave exact completion responsible for the
remaining scope. A bounded exact witness probe precedes LP construction; unresolved
regions enter envelope pruning before cylindrical projection. The caller's matrix
ceiling admits envelope rows, refinement and retained spatial windows. Envelope
consultations debit the enclosing arithmetic ledger across queries, including
when called through a transcendental relaxation. An optional envelope decline
leaves exact completion available under the remaining caller allowance.

#### Quadratic strategy execution

The quadratic overload of `OpenTheoryPipeline.minimize` uses the same source
request, finite projection and polynomial formula. Complete CP traversal visits
every finite assignment and completes its continuous objective exactly; branch
optima and unattained limits combine in objective order. An unknown branch
withholds global claims, while one checked unbounded branch proves unboundedness.
Complete finite traversal retains an unfinished objective image at the same
assignment between scheduling slices. The native work ledger charges each stage
and the slice accounts for completed arithmetic work.
LS and ALNS repair neighborhoods by finite enumeration with exact continuous
completion. Finite and open-integer quadratic workers compose
`QuadraticWorkerRuntime` for retained handles, transient publication callbacks,
interruption handling and cleanup. Complete-worker work counters remain specific to
their traversal; neighborhood preparation converts native work to instructions
before combining it with the retained cursor's work.

A positive declared optimality gap also permits complete workers to stop with an
accepted incumbent and a global box or root-relaxation bound. The comparison uses
exact algebraic values in source objective units and direction. Gap completion sets
`QuadraticOptimizationResult.Optimal.gapClosed` and retains a bound certificate,
without claiming exact attainment. Portfolio admission checks the same gap and source
scope. Finite-objective polynomial traversal applies the gap through the finite
search's objective policy. Exact feasibility preserves exact completion on both routes.
Progress events and incumbent statistics round the exact objective with the same
bounded binary64 narrowing used for published coordinates, independently of the search budget.
`solvePolynomialObjectiveImage` optimizes over a conditioned source with the same IR, and `tryConvexPolynomialOptimum` admits affine rows with a quadratic
objective through the
[quadratic certificate kernel](22-exact-arithmetic.md#exact-quadratic-certificates).

### Results and proof authority

`OpenTheoryPipeline.execute` returns the common SAT/UNSAT/UNKNOWN result with
`PolynomialTheoryStats`. SAT requires a complete exact assignment that passes the
original normalized formula. UNSAT requires every Boolean region to be covered and
refuted; a representation-limited region withholds it. Timeout, cancellation and
resource exhaustion keep distinct termination reasons.

#### Objective certificates

Objective-image checks visit projected objective cells in ascending order, and every
earlier cell must be refuted before a global claim. The first feasible section
supplies an attained optimum with an exact witness; the first feasible sector with a
finite lower endpoint supplies an unattained infimum; a feasible negative-unbounded
sector establishes unboundedness; exhausting every cell establishes infeasibility.
The evidence is in-memory, not an exported CAD proof.

#### Witness ownership

[ExactNraAssignment](../klause/src/commonMain/kotlin/com/eignex/klause/theory/qfnra/ExactNraAssignment.kt)
captures Boolean buffers and exact real scalars, each represented by its rational
defining polynomial and root index and never rounded for publication. The
[API contract](23-api.md#exact-assignment-values) defines their public access.
The theory publishes these scalars as captured. Consumers narrow exact witnesses to
binary64 as [Binary64 values of algebraic scalars](22-exact-arithmetic.md#binary64-values-of-algebraic-scalars)
describes.

### State and resources

`QfNraParams.maximumWork` is nullable for unlimited work; zero prevents entry. One
counted scope spans normalization, probing, projection, lifting, Boolean search and
the final poll. A stop returns `Unknown` with its reason, never a partial verdict.
Kernel allocation ceilings and unrepresentable dimensions can return
`Unknown(ResourceLimit)` when they block a required operation. Exact Sylvester
storage grows with funded elimination updates. See
[kernel resources](22-exact-arithmetic.md#invocation-resources). A complete
portfolio worker keeps its root preparation between slices; see
[portfolio preparation](15-portfolio-scheduling.md#polynomial-root-preparation).

The rational definition and support witness heuristics share bounded rational powers
and scalar admission. Every check and multiplication retains the requesting
polynomial arithmetic token; each heuristic owns its evaluation and early declines.

#### Invocation ownership

A pipeline request keeps an immutable source snapshot and can be reused; each
execution constructs its own arithmetic context, Boolean search and CAD traversal.
A conditioned invocation keeps its allowance across queries. A completed witness
can be reused for a later Boolean-only condition after a charged scan confirms
every pin; no refutation is reused across conditions. Published algebraic scalars
outlive the invocation.

A reduced candidate stays with its search snapshot through reconstruction and
the exact recheck. The caller's remaining work and stop token govern that check.
Publication waits for completion. An LP point that already passes the source check
survives a local centering refusal. For quadratic results, final publication can
reuse the original-source check for the same reduced incumbent. Acceptance of the
point and authority for an objective bound are checked separately.

Original-source publication retains reconstructed coordinates, completed rounding
splits and the current neighboring-point traversal between advances. Checks of
binary64 and decimal coordinates use the same work allowance as reconstruction.
The optional neighboring-point search has a local stop so recovery can seek a
different exact point. Its attempts still debit the containing allowance.

Projected source checking retains the completion of any private coordinates
under the same allowance as the surrounding check. Objective-image traversal
retains the projection, current fibre and point awaiting exact acceptance. A
closed check releases the nested query and its scoped relaxation.

### Implementation

[SharedPolynomialModel](../klause/src/commonMain/kotlin/com/eignex/klause/solver/pipeline/SharedPolynomialModel.kt)
assembles the source decomposition.
[PolynomialTheoryService](../klause/src/commonMain/kotlin/com/eignex/klause/theory/qfnra/PolynomialTheoryService.kt)
owns conditioned checks, and
[QfNraSolver](../klause/src/commonMain/kotlin/com/eignex/klause/theory/qfnra/QfNraSolver.kt)
coordinates the decision procedure.
[WitnessProbe](../klause/src/commonMain/kotlin/com/eignex/klause/theory/qfnra/WitnessProbe.kt)
constructs optional proposals, with dyadic bases owned by
[DyadicWitnessBase](../klause/src/commonMain/kotlin/com/eignex/klause/theory/qfnra/DyadicWitnessBase.kt).
[PolynomialCellSearch](../klause/src/commonMain/kotlin/com/eignex/klause/theory/qfnra/PolynomialCellSearch.kt)
lifts CAD cells and checks their samples. The pipeline uses
`SourceProblemRoute.PolynomialTheory`.

#### Decision procedure

`solveQfNra` normalizes exact polynomials and Boolean structure. Scalar-equivalent
predicates share truth and complements use opposite truth, with exact negative-scale
order reversal and distinct strict/weak zero boundaries. Rewrites preserve singular
fibres, source Boolean identities and numeric predicate order, fold duplicate or
complementary children and constants, and compact unreachable nodes.

Root reduction substitutes Booleans defined by mandatory numeric equivalences, then
mandatory total graph equalities into every atom. Opposite weak bounds can establish
an equality; optional guards and variable-dependent leading coefficients cannot
justify global elimination. Remaining definitions and condition pins stay enforced.
Each completed rewrite commits an immutable formula snapshot with its own persistent
reverse-fibre chain. Representation decline can retain a completed prefix; interrupted
rewrites publish no snapshot.

Reduction and search retain separate cursors under one allowance, advancing the one
with less charged work. Search starts at the first committed rewrite or finished
unchanged formula and survives intermediate commits. A finished different formula,
or a representation decline with a newer snapshot, can replace its cursor. Only the
latest snapshot and one search cursor survive; discarded work remains charged and
regional refutations never transfer across snapshots. A containing stop ends both;
optional probing keeps one cumulative allowance across retries.

The decision procedure has four stages:

1. **Bounded probe.** Necessary sign conditions can refute conjunctive
   atoms; rational and algebraic repairs propose points. A proposal reconstructs
   eliminated coordinates and checks the original normalized formula. This optional
   small-formula prefix has a 65,536-unit slice.
2. **Boolean regions.** `PolynomialBooleanRegions` enumerates source implicants
   over Boolean leaves and signed numeric predicates. Numeric assignment/retraction
   runs exact sign propagation before further decisions. Completed feasible fixpoints
   extend with appended predicates and rebuild after changed premises; unchanged
   conjunctions reuse them. A contradiction learns a private exclusion over all
   assigned numeric premises, valid under any Boolean prefix in that enumerator.
   Feasible overapproximations and unfinished checks learn nothing. Exclusions stay
   within the query, condition and snapshot. Incremental gate support follows affected
   nodes and parents; region capture keeps the first decisive child in source order
   or all identity children. Separate visited-region exclusions prevent repetition.
   Neither exclusion kind enters shared learning.
3. **Reduction and projection.** Ordered remainders simplify predicates modulo
   retained zero-equality premises. Linear equalities are substituted and linear-only
   inequality coordinates eliminated. Affine endpoint comparisons can add
   fewer-variable consequences while retaining original bounds and strictness;
   variable coefficients are never divided out. Exact convex quadratic certificates
   can refute conjunctions against affine premises; their anchors supply no witness.
   `PolynomialProjection` then builds Collins families preserving delineability,
   repeated roots and vanished leading coefficients. A required equality with a proved
   nonzero leading coefficient restricts its level to its roots.
4. **Lifting.** Specialized roots form sections and rational points form intervening
   sectors. Exact partial substitution can prune impossible sign requirements when
   remaining monomials have even powers and one coefficient sign; unresolved cases
   stay open. Complete samples use certified coordinate enclosures before scalar
   images, reconstruct eliminated coordinates and check the original formula.

Projection and lifting alternate over increasing families in source order. Every
sample checks all regional predicates, including unprojected ones. A rejection
independent of varying projected coordinates advances the family without enumerating
its remaining Cartesian product. Partial-family rejection cannot refute a region:
exhaustion requires complete CAD or an exact equality contradiction. Representation
decline advances to the complete family under the same remaining allowance. Region,
projection and lifting counters record actual attempts across snapshot replacements.
Only region coverage, projection and lifting are required for completeness.

An internal optional univariate refinement precedes root reduction and partial-family
lifting. Mandatory predicates seed a bounded coordinate candidate; a violated unary
predicate isolates all of its roots before certifying the containing section or
sector as forbidden. The next candidate lies outside retained cells and within the
query window. A seed checks the entire normalized formula; regional repairs alter
only unfixed coordinates absent from the selected projection family. Reconstruction
and full source checking retain witness authority, while complete CAD remains the
fallback. Optional failure supplies no refutation.

Checked cells retain exact algebraic endpoints, openness and their numeric predicate.
Source support requires a mandatory predicate of the unconditioned immutable source.
Source and query intervals retain their captured coordinate meaning. An eliminated
CAD slot holds a placeholder until reconstruction; reuse needs a checked coordinate
map or an explicit surviving-predicate match before reading that slot.
Other cells retain the query condition and snapshot; regional cells additionally keep
signed source premises and an opaque affine-reduction owner. Such cells cannot cross
owners without checked source reconstruction. Integer point coverage does not imply
coverage of a real repair window. The internal option is disabled by default.
Its query-wide allowance is 16,384 charged units across preparation, candidate checks,
retries and snapshot replacements, with eight retained cells, degree sixteen,
64 terms per predicate and 4,096-bit input coefficients. Regional support and seeds
admit at most 64 premises or coordinates. A private decline preserves CAD; an enclosing
stop remains terminal. Invocation observers receive completed checked cells only.

An internal regional feedback option consumes checked cells before repeating a
unary predicate evaluation. A hit requires the active predicate and source identity;
query facts also require their condition and snapshot, and regional facts require
their signed premises and opaque reduction owner. The pool keeps at most eight
references, drops facts after premise retraction and clears on snapshot replacement.
Eligible immutable producer facts can rebuild it under the current scope. Admission,
lookup and eviction poll and charge the caller; endpoint comparisons use its exact
arithmetic. A hit already eligible for the producer's candidate selector establishes
repeated membership without a second comparison. These numeric filters supply no
Boolean clause and preserve the producer's candidate traversal, full witness checks
and complete CAD fallback. Numeric atom checking can also consult retained cells
after candidate production declines. This read-only path has a separate cumulative
8,192-unit allowance charged to the same query, retaining the producer's scope or a
fresh regional owner that admits only eligible Source/query facts. It preserves atom
order and independent-family bookkeeping; private resource or allowance declines run
the original atom check, while an enclosing stop remains terminal. Both paths share
the bounded view. Reuse diagnostics retain at most two scalar snapshots of degree
sixteen with 4,096-bit coefficients and bounds, without optional image provenance.
Larger points are marked incomplete. The option is disabled by default.

An internal optional coupled-section refutation runs before a completed Boolean region
is issued. For each assigned multivariate predicate, the enumerator selects by
dependency support the first assigned univariate equation of each of its coordinates.
When every coordinate is covered, the equations' real roots are isolated exactly and the
signed predicate is evaluated at every root combination, bisecting the isolating
intervals before any exact algebraic evaluation. Failing at all of them, or a
covering equation without real roots, refutes that support: the enumerator learns an
exclusion over exactly those signed premises, valid under every Boolean prefix within
its query, condition and snapshot. Retraction keeps the remaining Boolean alternatives,
and the exclusion never enters shared learning. After individual checks, connected
covered predicates are checked as a conjunction over one streamed product of root
sets. Each common combination must fail at least one predicate before a joint
exclusion is learned; individual witnesses need not agree.

If direct predicates expose no refutation, a private support view eliminates total
equational graphs with nonzero rational pivots. Matching rational multiples of weak
inequalities can supply an equality only when their signed intersection is exactly
zero; the support retains every participating inequality. Each rewritten predicate retains
its original signed premise and all definitions used by its substitutions. Selection,
rewriting, root isolation and checking share the same containing allowance. The
view neither mutates the query snapshot nor reconstructs source coordinates; its
exclusion refers to the active encoded premises, including assigned definitions.
Activation and frontend attribution remain with the prepared pipeline. Variable
coefficients cannot supply total substitutions, including on nullified fibres.
Incomplete coverage, an already attempted support, a representation decline or the
exhausted query-wide allowance of 16,384 units learns nothing and keeps the complete
path; an enclosing stop remains terminal. Predicates admit the checked-cell term, degree
and coefficient limits and at most 64 premises. The option is disabled by default.

Optional query failure capture retains bounded exact observations of rejected probe
points and CAD prefixes, their signed premises, numeric reconstruction fibres and
condition/snapshot identity. Projection observations retain the active operands.
Root, search and partial-sign cursors restore their own bounded operation/context
records when resumed. Partial-sign observations retain full signed premises within
the capture limits, including the first completed sign conflict.
Capture polls and charges the containing allowance; incomplete copies and bounded
repetition comparisons remain explicitly incomplete. These diagnostic records
carry no exclusion or source-refutation authority.

#### Objective-image traversal

The image service adds an objective coordinate `t = f(source)` below all source
coordinates in the CAD order, so the objective line decomposes into sections and
sectors with invariant source feasibility. Those cells justify the
[objective certificates](#objective-certificates) above.

## Transcendental real arithmetic

The transcendental service gives sound incomplete satisfaction and optimization
for exponential, logarithmic, logistic and circular function constraints. Certified relaxations
can refute a scope. Symbolic repairs and original function checks can establish witnesses.

### Scope and boundaries

`TranscendentalExpression` and `TranscendentalFormula` are neutral immutable source
nodes. Exp is the real exponential; log is its real inverse on strictly positive
arguments. Circular functions use radians and exact pi. Principal inverse sine and
cosine require arguments in the closed unit interval. Integer declarations keep
exact integrality, and continuous coordinates never become finite CP domains.

Every arithmetic atom must have defined terms: invalid log arguments stay invalid
under negation and disjunction, so Boolean truth cannot turn an undefined term into
a witness. No delta or tolerance mode alters these semantics.
[SMT-LIB semantics](05-arithmetic-formats.md#smt-lib-source-semantics) defines the syntax.

### Solving and composition

#### Relaxation and refinement

Function applications receive private real argument and result columns. The model
retains source comparisons, guarded function domains and global function ranges.
Relaxation lowering visits consecutive function arguments on an explicit stack
and emits the applications from innermost to outermost.
All uses of pi in a relaxation share one enclosed coordinate, including any
occurrences in a strict objective cutoff.
A comparison between applications of the same monotone function reduces to a
comparison of the arguments. Decreasing functions reverse their order. The Boolean regions
of this model supply the active premises for each LP owner. Polynomial arguments
use the shared square and product envelopes. Fixed arguments supply certified
function ranges before the feasibility query.
Two circular applications can share a coordinate when a required univariate
equation and its required unary predicates leave only the other application's
closed algebraic argument. Root isolation and predicate signs certify the
identity over the required source conjunction. The optional proof shares an
8,192-unit allowance across the relaxation and charges the containing owner.
Logistic retains its strict range and defining product relation with the shared
exponential of its negated argument.

Rejected LP points can trigger affine cuts from
[certified enclosures](22-exact-arithmetic.md#certified-transcendental-enclosures).
Each cut uses the argument bounds proved in its LP scope. Bounded lines can use
coefficients rounded outward over that interval. Refinement tries the original
coefficients if the rounded row cannot separate the point. Exp and log also
have supporting lines on their full defined domains. A rejected point can
request certified coordinate bounds for an argument with missing endpoints.
A new spatial child gets its own LP model. Complementary spatial splits cover
the parent interval, and integer splits cover all integral values between
certified finite bounds. A scope is refuted when a checked contradiction covers
it or every region of an exhaustive split has been refuted.

#### Proposals and repair

The exact polynomial kernel also checks mandatory source conjuncts and signed
polynomial predicates from the active Boolean region. It supplies algebraic
witnesses and can refute a scope. The source-wide and regional polynomial cursors
advance alongside the LP search under the same containing allowance. A regional
cursor retains its premises across LP refinements. If refinement ends without a
refutation, it advances alongside the later Boolean regions. An LP window that
reaches a representation limit leaves its regional polynomial cursor available.
LP points and rational
proposals undergo symbolic repairs. For a
conjunctive equality with a variable, or a function of a variable, on one side, the
repair assigns that variable the exact value of the other side, through the inverse
function where needed. These proposals carry no refutation authority; each point
still requires the complete original-source check of function atoms, integrality and
invocation conditions.
[Exact real coordinates](22-exact-arithmetic.md#exact-analytic-real-coordinates)
keep symbolic function expressions.

#### Strategies

The same model and completion service serve complete-style traversal, LS, ALNS and
MIXED. Traversal uses shared search frames and exhaustive complementary numeric
predicates. LS and ALNS use the shared exact-neighborhood move owner; their windows
are candidate restrictions, and their failures have neighborhood authority only.
`TranscendentalTheoryRequest` implements `ExactTheorySatisfactionRequest`, so
frontends consume the dispatcher without selecting a concrete theory.

#### Native finite composition

`TranscendentalProblem.withFactors` attaches a factor model in the same original
Boolean, integer and real declaration order. `SharedTranscendentalModel` retains
finite factors and their selected projections, and installs complete polynomial
encodings for the remaining real-valued relations in the function formula.
`ExactRealEquality` contributes its authoritative symbolic value directly. Private
selection coordinates belong to completion and are excluded from the witness.
Preparation checks the full encoding scope before installing its relations.

Bounded integers enter the compact finite projection with their declared value sets.
An integer with an open side stays with arithmetic, which enforces its declared
sides and exact integrality. Native global propagators need no arithmetic
encoding when all their coordinates belong to the finite projection. Any factor
that reads an open coordinate needs a complete arithmetic encoding.

Backtracking combines the finite propagators with `TranscendentalSearchComponent`,
whose query conditions follow propagated bounds and retraction. A feasible leaf
requires fixed finite integers and Booleans. Local search checks the native point
and pins these coordinates before function completion. ALNS uses the same scope
for finite repair and improvement. Source assumptions apply in the owning
coordinate space, and publication restores the original declaration order.
Each portfolio worker owns its service, with the containing native allowance shared
across workers. An undecided required completion withholds exhaustion. Candidate
refutations cannot establish a global refutation.

Unsupported factors carry their canonical factor index in the decline. A factor
that requires a finite domain for an open integer and resource interruption have
separate preparation causes.

#### Objective descent

Traversal can minimize or maximize a captured rational polynomial expression in
the original numeric coordinates. A bound affine or quadratic API objective can
also weight Boolean coordinates by their zero or one value. An incumbent carries
the exact objective value on the original checked assignment, including
algebraic or symbolic values. A source may bind a function expression to an
objective coordinate through a required equality.
Optimization uses one traversal worker. MIXED selects that arm automatically.

Each accepted value sets a strict cutoff in the original objective direction.
An exact symbolic cutoff retains its closed expression. The relaxation can
expose required objective definitions, including closed exact values, and share
applications whose arguments are fixed by required equalities. Polynomial
completion can bind an algebraic cutoff argument by its defining polynomial and
isolating interval. A required source condition can select a branch of a cutoff
argument. Identical functions require different arguments for strict improvement.
Exponential, logarithmic and logistic comparisons preserve the order of the
arguments. A rational logistic cutoff strictly between zero and one uses the
logarithm of its odds as the comparison argument.
Source lowering can retain an equivalent ordering expression for the whole
objective. Its value on the checked incumbent supplies the strict cutoff.
Witness checks and publication use the original objective.
Declared endpoints can propose additional incumbents. For a source with an
equivalent ordering expression, endpoint repair can reconstruct private quotient
and principal-root coordinates from required equality links. The repaired proposal
undergoes the complete original-source check.
The next query enforces that cutoff in the LP relaxation and checks it again on
the repaired source point. Interpolation from an incumbent toward an LP proposal
can supply additional candidates for the original-function check. Finite
composition keeps the same native factors and completes each candidate under the
finite trail. The traversal and proof scope belong to one cutoff, while the
worker, native meter and containing decision allowance span the descent. A paused
traversal retains its current cutoff and incumbent.
Optimization declines caller-supplied finite exchange hooks because exported
deductions would outlive the cutoff under which they were proved.

### Results and proof authority

Exact SAT requires a complete original-source witness. Exact UNSAT requires a
whole-source relaxation proof, or exhaustion of exhaustive branches with every leaf
refuted. Finite depth, heuristic window exhaustion and unavailable equality
certification keep UNKNOWN. Exact special identities are supported; arbitrary
function-root equalities can stay uncertified. Floating residuals and algebraic
approximations never establish a transcendental equality.

A checked incumbent and source-wide refutation of its strict improvement query
establish an attained optimum. The same refutation without a cutoff establishes
infeasibility. An undecided improvement query leaves the latest accepted value
as best-found. This descent publishes attained optima through cutoff refutation.
Unattained limits and unboundedness require separate source evidence.

Native factor sources with a symbolic `ExactRealEquality` use this descent for
bound affine and quadratic objectives. An exact symbolic coordinate stays in the
assignment even when its objective coefficient is zero. The quadratic result
surface publishes rational and algebraic scores in the source direction and
reports `Unknown(Unsupported)` for a proved symbolic optimum. For affine
objectives, `SourceStrategy.optimizeOpen` carries checked symbolic scores through
the open result surface.

For positive rational `x` and a nonnegative integer `n`, the exact identity
`exp(n*log(x)) = x^n` retains a rational coordinate. Repeated squaring charges the
current arithmetic owner and applies its coefficient size limit before each
allocation. This supports the SMT integer exponent reduction without introducing
another theory or bounding the exponent's source domain.

### State and resources

Each pipeline call creates fresh mutable theory and strategy state; no native
workspace crosses workers. One cumulative native meter, reported as the
`transcendental` work scope, covers enclosure, algebraic, relaxation and
source-check work. The complete family reserves three quarters of a finite
allowance and LS/ALNS split the remainder. Complete slices pause at traversal
checkpoints; native queries are atomic and can overrun a segment. Interruption
cannot produce partial certificates.

The route returns UNKNOWN/Unsupported for caller-supplied deduction scopes, extra CP components,
finite tolerance acceptance and active finite event or incumbent-exchange hooks.
Those extension restrictions do not exclude the prepared native finite peer.

### Implementation

`TranscendentalTheoryService` owns conditioned weakening, proposal checks and
publication eligibility. `TranscendentalRelaxationModel` lowers the guarded model,
and `TranscendentalLpSearch` owns the scoped LP refinement. The service uses
`repairTranscendentalCandidate` for symbolic repairs and `TranscendentalSourceCheck`
for original-source checks. `TranscendentalSearchComponent` consumes shared frames.
Function semantics and enclosure generation stay outside the LP engine.

---

Previous: [18. Linear arithmetic](18-linear-arithmetic.md) · [Contents](README.md) · Next: [20. Linear programming](20-linear-programming.md)
