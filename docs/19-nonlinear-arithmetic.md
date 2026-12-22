# 19. Nonlinear arithmetic

Nonlinear services meet at spatial branch-and-bound over a shared expression-graph
function table, certified linear envelopes and exact polynomial real completion.
Nonlinear integer search fixes integer candidates before completing reals; spatial
branch-and-bound narrows real boxes alongside Boolean and integer decisions in the
shared [modular branch-and-bound engine](09-search.md#modular-branch-and-bound); the
polynomial theory interleaves envelope refinement with cylindrical algebraic
decomposition (CAD); the transcendental theory weakens functions into polynomial and
linear constraints and checks proposals against the originals.

## Spatial branch-and-bound

Nonlinear real constraints run as a spatial module of `BnbEngine`. Real coordinates
involved in nonlinear relations carry live box bounds `[l, u]` in the shared tree;
purely linear real columns remain LP-only and are never branched on.

Finite real memberships use guarded rows with the declaration slack of the
selected value. A product with finite operand choices multiplies by the selected
member itself, even when the operand may vary within its tolerance band. Real
array selections use one selector per admitted index: constant entries through their
selected sum, variable entries through guarded equalities. Private selection columns
stay outside the published witness.

### Expression graph and function table

Every nonlinear expression from LP, MPS, AMPL NL, FlatZinc or SMT-LIB lowers to a DAG
of elementary operations over real columns (sums, products, squares, fixed integer and
rational powers, variable powers, signed powers, reciprocals and quotients, principal
roots, `exp`, `log`, `log2`, `log10`, `loga`, `logistic`, circular functions `sin`,
`cos`, `tan`, inverse circular `asin`, `acos`, `atan`, `atan2`, hyperbolic `sinh`,
`cosh`, `tanh`, inverse hyperbolic `asinh`, `acosh`, `atanh`, and norms).

One operator table supplies three uniform operations per function, parameterized by
arithmetic mode (outward binary64 intervals in numerical mode; certified
`RationalEnclosure` intervals in exact mode):

1. **Forward interval evaluation.** Given operand boxes, returns a sound outward
   enclosure of the function image, or an empty conflict when the operand boxes lie
   outside the function's defined domain (for example, nonpositive arguments to `log`,
   zero divisor in a reciprocal or quotient, negative radicands in even roots, or
   arguments outside `[-1, 1]` for `asin` and `acos`).
2. **Backward bound propagation.** Given operand boxes and the live result box,
   intersects each operand box with an outward enclosure of its preimage restricted to
   the function's domain. An empty intersection refutes the node.
3. **Linear estimator.** Given operand boxes, the result box and an optional LP point,
   emits valid affine under- and over-estimators of the operator over the active box
   (McCormick envelopes for bilinear products, endpoint tangents and secants for convex
   or concave operators, piecewise or mean-value affine strips for nonconvex operators,
   and separating tangents at an infeasible LP point). Every row is valid over the
   current box and attached as a scoped `BnbLocalRow` that retracts on node exit.

Adding a function adds one table entry and its enclosure tests, not a new search path.
Exact and numerical modes read the same table.

### Shared tree search and node propagation

Boolean, integer and nonlinear real coordinates share one `BnbEngine` tree. At each
node, before solving the warm-started node LP:

1. Finite-domain propagation narrows Boolean and integer coordinates from the node's
   discrete bound changes.
2. Forward and backward bound tightening (FBBT) iterates over the expression graph to a
   bounded fixpoint, propagating tighter bounds between discrete coordinates, real
   operands and auxiliary expression nodes.
3. The operator table refreshes each active operator's scoped linear estimators for the
   node's tightened box and installs them as `BnbLocalRow` entries in the node LP.
4. The node LP solves warm-started from its parent basis. When an active nonlinear
   operator has an unbounded operand that blocks splitting, optimization-based bound
   tightening (OBBT) minimizes and maximizes that column over the current relaxation.
   A direction whose float LP is unbounded gives no tightening and leaves the split to
   cover that side.

Branching selects between fractional discrete columns and violated nonlinear real
columns in the same tree, using reliability pseudocosts and operator violation scores.
No spatial split waits for Boolean or integer coordinates to be pinned; a real-bound
split can prune an infeasible or dominated integer subtree immediately. Each real split
partitions an operand box `[l, u]` at a split point `m` into closed children `[l, m]`
and `[m, u]` that cover the parent, keeping any strict inequality semantics on the
separating predicate.

### Real-bound explanations and conflict learning

A real-bound decision (`x <= m` or `x >= m`) or FBBT tightening is represented as a
`SourceBoundAtom` when it participates in shared conflict analysis. Each FBBT
deduction or conflict records the premises it read: active Boolean guards, discrete
bounds and the exact real-column endpoints that produced the empty box or narrowed
interval. LP bound prunes and Farkas infeasibility cite the active real and discrete
box endpoints with nonzero dual multipliers.

Conflict analysis distinguishes clausal learning from cutting-planes integer row
learning:

- **Clausal learning.** A conflict that rests on real-bound premises may learn a clause
  over explainable `SearchAtom`s (Boolean literals, integer bound atoms and registered
  real-bound atoms). When every real-bound premise in a refutation is root-valid or
  resolved away through FBBT reasons, the learned clause names only discrete atoms and
  prunes sibling discrete subtrees directly. If any required premise cannot be named as
  an atom (for example, an unnameable tolerance slack or an unexplained heuristic
  prune), the conflict steps back chronologically and learns nothing.
- **Integer row learning.** Cutting-planes row learning divides and rounds row
  coefficients and right-hand sides using integrality, which is sound only when every
  column in the combined row is integer or Boolean. Any conflict whose premise chain
  includes a real-column bound or a real-valued nonlinear or LP reason must not enter
  integer-row rounding or seed an integer cutting-planes derivation; it declines
  arithmetic row derivation and falls back to clausal learning or chronological
  backtracking.
- **Numerical-mode scope.** Under positive feasibility tolerance, float FBBT and float
  LP refutations use outward-rounded enclosures of the tolerance-widened model and
  never call exact certification. Any clause derived from those refutations stays local
  to the numerical session and is never exported as an exact source proof.

### Bisection termination under feasibility tolerance

In numerical mode (positive `SourceTolerance`), a spatial node closes without further
bisection when any of the following holds:

1. **Infeasibility.** Outward FBBT empties a box or violates a hard domain condition,
   or the float node LP is infeasible.
2. **Bound or optimality-gap closure.** The node LP dual bound reaches or closes the
   declared `OptimalityTolerance` (absolute or relative) against the best source-checked
   incumbent.
3. **Source-verified witness.** The node LP point, or a primal repair evaluated through
   the expression graph, passes the original-source check under the declared
   `SourceTolerance`, updating the incumbent (and closing a satisfaction query or a leaf
   whose gap is now closed).
4. **Minimum box width or uncloseable open side.** Every real operand of every violated
   nonlinear operator has shrunk to a box whose width falls at or below the tolerance
   floor `max(eps_width, ulp_floor)` (where `eps_width` scales with the feasibility
   tolerance and `max(1, |m|)` and `ulp_floor` prevents splitting when the midpoint
   equals an endpoint in binary64), or an unbounded side cannot be closed by FBBT/OBBT
   and admits no verified improving recession ray.

Stopping under rule 4 never silently prunes an unrefuted box: the engine marks the
node indeterminate, withholds UNSAT and global optimality proofs, and returns `UNKNOWN`
(or the best source-checked incumbent found so far).

### Exact mode

Under zero feasibility tolerance (`--exact`, zero source tolerance,
`--source-tolerance-envelope true` or SMT-LIB), spatial branch-and-bound reads the same
operator table through certified `RationalEnclosure` arithmetic (`TranscendentalArithmetic`
and `BigFraction`). Every forward box, backward preimage and dyadic-rounded linear
estimator is mathematically certified outward without floating-point arithmetic, and
every node LP is solved and certified by the exact LP engine.

Exact mode never stops bisection on a positive width floor: a box is refuted only by an
exact empty interval intersection or a certified exact LP Farkas/dual bound proof, and
a witness is accepted only after exact original-source verification (rational,
`AlgebraicReal` or symbolic `ExactRealValue` through symbolic repair or CAD completion).
If exact spatial refinement exhausts its work, coefficient-bit or node allowance on a
polynomial subproblem, it delegates the remaining region to exact CAD completion; any
still-unresolved node withholds UNSAT and global optimality claims.

### Unified nonlinear worker adapter

Quadratic, polynomial and transcendental real models share one nonlinear worker
adapter (`NonlinearRealWorkerAdapter`) for standalone execution, portfolio worker
scheduling, slice/cancellation plumbing and local-search / ALNS neighborhood repair.

Both numerical nonlinear real execution (`NumericalPolynomialExecution`, numerical
nonlinear integer satisfaction) and exact nonlinear LP pruning/relaxation
(`PolynomialLpPruning`, `PolynomialTheoryService`, `TranscendentalLpSearch`) run
through the shared `SpatialExpressionGraph`, `SpatialBnbAdapter`, and `BnbEngine`,
consuming `NonlinearFunctionTable` directly for products, powers, roots, exponentials,
logarithms, circulars, `atan2`, hyperbolic/inverse-hyperbolic/logistic functions,
norms and extrema. Exact polynomial and transcendental services interleave single-node
`BnbEngine` spatial slices with exact CAD completion and symbolic cutoff ordering.

## Nonlinear integer arithmetic

Nonlinear integer satisfaction is undecidable in general. This sound incomplete
service owns integer proposals and integrality, delegating exact real completion to
the [polynomial theory](#polynomial-real-arithmetic).

### Scope and boundaries

`theory.qfnia` searches `ir.NonlinearIntegerProblem`, a neutral polynomial source
snapshot with separate original integer, real and Boolean identities. The snapshot
keeps the source expression DAG; products and fixed powers are not expanded, and
integer arithmetic stays arbitrary precision.

`SmtLibProblem.source` can carry this snapshot or a factor model. When bound
closure leaves an integer product or power open, setup projects its exact
relation from the factor model into nonlinear integer execution.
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

Each candidate fixes every original integer coordinate and asks the
[conditioned polynomial service](#conditioned-theory-service)
to complete real coordinates and correlated Booleans. Failure refutes only that
candidate.

#### Strategies

Complete nonlinear integer satisfaction runs on the shared branch-and-bound engine
([BnbEngine](09-search.md#modular-branch-and-bound)) through `NonlinearIntegerBnbSearch`.
Each node checks its conditioned real relaxation through the
[polynomial theory](#polynomial-real-arithmetic). An integral relaxation point passes the
exact original-source check and finishes immediately; a fractional integer coordinate
splits into exhaustive floor (`x <= floor`) and ceiling (`x >= ceil`) children at
arbitrary precision. Cheap rounded point checks can supply a witness without adding
refutation authority.

Heuristic strategies (`NonlinearIntegerCursor` and the
[shared exact neighborhood hook](12-local-search.md) for LS and adaptive ALNS) enumerate
or repair fixed integer candidates under the callback allowance. Heuristic failure and
candidate exhaustion produce UNKNOWN.

MIXED supplies the retained branch-and-bound traversal, LS and ALNS factories to the
[common invocation](14-portfolio.md).

### Results and proof authority

Witness publication requires integral original integer coordinates and exact
completion of the entire formula. A separate evaluator checks the original
expression DAG with exact rational and algebraic arithmetic; a stop or
representation decline withholds the witness. Rounding selects proposals; it never
replaces an exact coordinate.

Whole-source UNSAT requires a certified refutation at the root (empty proved bounds,
infeasible certified envelope, or refuted real relaxation) or certified refutations of
both children across every integer floor/ceiling split in the branch-and-bound tree.
Each applies within the caller's Boolean and numeric assumptions. Any unresolved branch,
node-budget exhaustion, work stop or representation decline leaves the result UNKNOWN.
No finite-box or heuristic exhaustion claims UNSAT.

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

`NonlinearIntegerCursor` keeps source bounds, tuple enumeration, visited candidates,
proposal randomness, widening radius and the polynomial invocation across slices.
Bound discovery and conditioned polynomial queries poll the active slice cancellation
alongside the containing work scope, pausing without terminating the cursor and retaining
pending query state across segments. One cancellation and
work scope spans candidate generation, all completion queries and the final source
check. Conditioned calls keep original Boolean pins and numeric windows; candidate
fixings never widen them.

With a finite peer, its LP checks and conditioned integer completions share the
invocation's native work and cancellation. The integer candidate allowance spans
finite leaves. A leaf can still check its relaxation after that allowance is spent
if the caller has funded the check. Finite decisions and attempted open tuples use
the same caller node allowance when supplied.

### Implementation

`theory.qfnia` owns integer proposals, exact bounds and source checking.
`solver.pipeline.NonlinearIntegerTheoryRequest` and
`solver.pipeline.NonlinearIntegerBnbSearch` adapt them to the shared branch-and-bound
engine, strategy and verdict surface. `QuadraticIntegerComponent` owns trailed integer
predicates and delegates bound classification to the quadratic pipeline policy.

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
Only finite integers used by encoded equations receive numeric slots; their domains
and globals remain finite-owned. Clauses keep Boolean disjunctions without numeric
selectors. Surviving open integers select the
[nonlinear integer adapter](#nonlinear-integer-arithmetic).

Each strategy uses the plan in its own way:

- **Backtracking** publishes certified integer bounds at partial states and uses
  exact completions at fixed finite branches.
- **Local search** pins finite candidates in a theory query before publication.
- **ALNS** uses the same completion in bootstrap, finite repair and its inner local
  search.
- **The mixed pool** shares one finite projection across these workers; only the
  complete worker receives proof admission, and sources with no free discrete
  variables run only the complete worker.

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
Function envelopes retain private argument and image coordinates. Their outward
bounds and affine strips respect each function's domain and evaluation guard,
with Payne-Hanek multi-precision quarter-turn reduction for large circular
arguments. The original-source check rebuilds principal algebraic and symbolic
values from the reported declarations and certifies residuals with outward
enclosures under its witness-check allowance. Objectives use their source values
and outward endpoints to check the numerical gap.

`SpatialBnbAdapter` runs FBBT across linear rows, active guarded rows and all
`NonlinearFunctionTable` operators at every node, adds scoped linear estimators
and tangent cuts to the warm-started `BnbNodeLpDriver`, and tightens open
nonlinear arguments through OBBT before splitting.
Each split covers its parent with two closed intervals and rebuilds scoped
estimators over the child boxes. An incumbent closes a node when its float LP
dual bound (`FloatDeductionCertificate`) reaches the source optimality gap.
A node that hits the minimum box width floor, needs an open side the LP cannot
close, or stops early marks an unresolved leaf and withholds a completed verdict
unless a checked improving ray establishes unboundedness.

A numerical ray for a source with direct logistic constraints needs original-source
qualification, including fixed discrete coordinates, source affine slopes and the
function's bounded displacement along the ray. A declined ray leaves the
frontier responsible for coverage.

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

Optional initial endpoint deductions use a bounded share of the containing grant.
A local decline leaves exact completion available. A containing stop is terminal.

#### Certified envelope pruning

The model-facing adapter lifts shared monomials into auxiliary product columns.
Squares have nonnegative lower bounds, exact endpoint tangents and a secant when
both endpoints are proved. Bounded bilinear products use McCormick planes; a fixed
operand gives an exact affine relation. Auxiliary columns remain continuous.
Strict source comparisons remain strict LP rows, and unsupported comparisons
weaken the relaxation rather than supply a deduction.

Relaxation points supply candidates for the original conditioned formula.
Refinement adds valid cuts or splits proved boxes into covering children. Envelope
pruning and CAD share cumulative work, and a local representation or allowance
decline leaves the exact decision procedure responsible for the remaining scope.
The caller's matrix and work allowances cover envelope construction, refinement
and spatial windows, including calls from the transcendental theory. Envelope LPs and
their exact certification observe a containing stop at bounded checkpoints, while
polynomial arithmetic enforces the work allowance as it charges it.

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
The objective-image route also uses the
[quadratic certificate kernel](22-exact-arithmetic.md#exact-quadratic-certificates)
when an affine constraint system admits that check.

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

Original-source checking and objective-image traversal retain unfinished work
within the invocation until a complete reconstructed point can be accepted.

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

`solveQfNra` normalizes exact polynomials and Boolean structure, sharing signed
predicates without merging strict and weak boundaries. Root reductions substitute
mandatory definitions, retaining reverse reconstruction and source conditions.
Reduction and search advance under one allowance. Only complete immutable rewrites
can replace a search snapshot, and regional refutations stay within that snapshot.

The decision procedure has four stages:

1. **Bounded probe.** Exact sign deductions and optional rational or algebraic
   proposals may decide a scope before projection. A witness reconstructs
   eliminated coordinates and passes the original formula.
2. **Boolean regions.** Signed numeric predicates and Boolean implicants select
   conjunctions. Exact arithmetic contradictions exclude the corresponding
   predicates within the query. Visited-region exclusions prevent repetition
   without establishing refutation.
3. **Reduction and projection.** Premised polynomial remainders, affine
   elimination and quadratic certificates reduce the conjunction. Collins
   projection preserves delineability, repeated roots and vanishing leading
   coefficients. A proved equality can restrict a level to its roots.
4. **Lifting.** Specialized roots form sections and intervening rational samples
   form sectors. Exact sign checks prune impossible cells. A level checks only the
   predicates that mention its coordinate: descent requires every predicate to accept
   the cell, so the others keep the verdict of the shorter prefix. Every complete
   sample reconstructs the omitted coordinates and checks the formula.

Projection and lifting may begin with smaller families. Every sample checks all
regional predicates and partial-family rejection does not establish exhaustion.
Only complete region coverage, projection and lifting are required for
completeness.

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
All uses of pi share an enclosed coordinate. Monotonicity reduces comparisons
of matching functions to argument comparisons, and polynomial arguments use the
shared product envelopes. Exact source argument identities and certified ranges
can strengthen the relaxation.

Rejected LP points can trigger affine cuts from the unified
[nonlinear function table](#unified-nonlinear-function-table) backed by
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
Source lowering may retain equivalent ordering expressions, including monotone
function arguments, for forming the exact cutoff. The original objective remains
authoritative for checking and publication.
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

### State and resources

Each pipeline call creates fresh mutable theory and strategy state; no native
workspace crosses workers. One cumulative native meter, reported as the
`transcendental` work scope, covers enclosure, algebraic, relaxation and
source-check work. The complete family and heuristic workers share that finite allowance. Complete slices pause at traversal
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
