# 21. Simplex and LP certification

The LP engine solves an assembled relaxation and certifies its numerical results.
Its basis state, exact checks and resource limits remain separate from model-facing relaxation policy.

## Sparse matrix assembly

The builder owns its input arrays and canonicalizes every row at construction:
terms are sorted by LP column, repeated columns are merged and zero coefficients
are dropped. Integer rows and installed cuts share `SparseLongRow` storage.
Real rows merge repeated columns in source order with checked binary64
accumulation, marking rounding even when a sum cancels. The builder shifts
right-hand sides and emits both sparse matrix layouts from those canonical rows.
The row layout remains available to component and neighborhood scans.
A representable ranged comparison shares one logical slack bounded by the
interval width. Numerical assembly uses separate endpoint rows when the boxed
form would change a shifted endpoint. Bound rebinding and neighborhood
extraction carry rounded widths for exact authority.

Scoped rows hold an immutable sparse term sequence with primitive LP columns
and exact LP numbers, including IEEE input bits. Producers build terms in their
required order. Scope admission checks that columns are in range and strictly
ascending. Matrix append and replay encoding read the same sequence by index.

## Floating simplex and basis factors

[SimplexWorkspace](../klause/src/commonMain/kotlin/com/eignex/klause/lp/engine/SimplexWorkspace.kt)
owns fixed-dimension scratch for one engine, with distinct indexed carriers for
entering spikes, pivotal rows, RHS and dual solves so a basis backend can reuse the
form it produced. [SimplexBasisLifecycle](../klause/src/commonMain/kotlin/com/eignex/klause/lp/engine/SimplexBasisLifecycle.kt)
owns headings, statuses and the lazy basis backend, and invalidates them on
retirement even when close fails. `SimplexPricingState` owns Devex weights and
`SimplexObservations` per-solve counters. `PrimalSimplexPhases` owns feasibility
repair and objective iteration through a narrow basis-operations contract, sharing
the workspace and seated basis. `DualSimplexPhase` owns dual iteration, leaving
selection, Devex correction and bound-flipping entering selection. Basis operations
return the retained indexed spike used by incremental values and pivot updates;
dense ratio scans gather that same carrier in row order.
The four triangular solves of a factorization share one private set of reach
buffers. Each reach clears its touched marks before the next solve can use them.
`SimplexArtificialBounds` owns boxed-dual seats
and widening state. `SimplexBasicValues` retains the coupled basic values, model,
scaling view and nonbasic statuses, invalidating them together. Its restoration
adjusts changed nonbasic seats through the retained factors.
Ordinary and staged scalar model adoption refresh the retained exact finite-side
flags before publishing the replacement model.
Boxed passes own a separate snapshot so releasing artificial sides cannot edit the retained flags.
The engine classifies the scaled objective while its cost vector is shared.
A single nonbasic objective column gives an empty basic transpose RHS and still
passes through the backend and the usual quality checks.
`SimplexSolveControl` owns allowance checks and work charging; every phase and
recovery restart shares one cumulative `SolveProgress`. `RevisedSimplex` coordinates
starts, recovery, cursor lifetime and result publication.

A retained numerical owner can expose a private solve cursor that suspends between
iterations, keeping phase, factors, artificial seats, pricing state and cumulative
limits. A pause returns no result or certificate; the owner rejects another solve or
authority adoption while the cursor is live, and closing it unwinds the operation.
An opt-in bounded progress trace samples scaled objective and bound infeasibility
per phase. A retained optimal basis can also report advisory objective costs per unit
of at most two basic structural columns, funded before allocation; the read leaves
the optimum untouched.

Gomory and mixed-integer rounding cuts share one tableau extraction: each fractional
basic structural row is read once and rounded under both rules, each family keeping
its own cap. Rows come from the retained factors while no solve is suspended, the
factors are current and their headings match the optimal basis in slot order; a
scaled row `ρ_s` of basic column `b` maps back as `ρ(r) = 2^(q(b) + p(r)) ρ_s(r)`.
Otherwise, or from the first row the retained factors fail on, one fresh factorization
of the optimal basis serves the remaining rows. Exact aggregation alone decides validity,
so the row source only changes which candidates are proposed. The caller funds the
heading check, a fresh factorization and every transpose solve, and its token is polled
before each row.

Explicit directional probes compare the floating objective increase at the two
adjacent integer bounds of at most two structural columns. Each child is an immutable
bound-state fork of the parent; one private owner adopts the siblings in turn,
starting from the parent basis and sharing its immutable CSC and row views, and
declines unsafe refreshes instead of rebuilding the shared matrix. The parent state,
optimum and factors stay untouched. Every direction needs a complete optimal solve
and a finite nonnegative gain, or the whole comparison is withheld. These estimates
train no history and supply no pruning or certificate authority. Projection,
construction, scaling and the floating solves share one positive caller allowance;
an exhausted grant is never passed on as the floating API's unbounded zero.
Child-value consultations instead accept a completed current iterate and report
child objectives in minimized source units without a parent-optimum claim.
An exact directional bound query prices the path of dual multipliers along one
retained basis transpose row. Finite bound flips consume part of the displacement
to the split endpoint. A zero-price logical column that absorbs the split
violation in either direction can decline a positive-gain query before structural
pricing. A priced step proposes multipliers and retains the selected breakpoint.
The bound-only reconstruction creates the corresponding child basis and reads
the child's exact state. It checks each proposal with the remaining shared work
and certificate allocation. The child checks share coefficient admission and a common
denominator for the exact scaled residuals. Both bounds return checked dual
multipliers for original-source verification.

A numerical directional query prices only the requested sides from the retained
floating optimum. The binary64 checker applies each proposed split bound to the
parent model's view and shares any row-implied parent intervals. A funded
objective-only check can omit deduction rows and side citations.
Pricing, sorting and bound checks share one positive work allowance. An
allowance stop can preserve a completed side while the retained point still
matches the parent scope.

A prepared all-logical native basis can seat a dual-infeasible free singleton
in place of its fixed logical column. The columns are scalar multiples, so the
opening preserves nonsingularity and the exact region. Repricing seats the other
nonbasics on their available minimizing sides; unresolved dual infeasibility
continues through primal repair.

A root query can propose a triangular basis from a prepared logical basis with
one structural objective column. A feasible start or a violation set that fits
the packed dual leaving index keeps the logical basis. Zero-cost structural
columns can repair violated logical rows in scaled coordinates. Each accepted
move reduces the projected violation count and seats the displaced logical at
its bound. Later columns have zero coefficients in the selected pivot rows,
forming a triangular structural block. The ordinary triangular proposal remains
available if forward repair declines under the same allowance. Rows outside the
selected block keep their logical columns. The usual refactor and dual feasibility checks admit the
proposal within the solve allowance. Source claims still require exact certification.

Primal feasibility repair minimizes the convex sum of basic-bound violations
along an entering edge. It passes bound crossings while the directional slope
remains negative, then pivots at the minimizing crossing or flips the entering
column at its opposite side. Tied crossings prefer a larger pivot. The entering
spike updates basic values between fresh RHS solves, with a refresh after eight
updates or a factor rebuild. Feasibility and terminal pricing are rechecked on
fresh values; a positive residual infeasibility never supplies a primal point.

Unboxed dual solves on exact models can carry basic values between pivots using
the entering spike. They refresh after eight pivots or a factor rebuild, and before
committing bound flips or accepting a terminal pricing decision from carried values.
A nonfinite update falls back to a fresh RHS solve. Budget stops keep the numerical
iterate available as a bound proposal for downstream checking.

The floating LP builder coalesces repeated terms in source order and counts and
fills primitive CSC arrays in row order. Cancelled entries occupy no slot, but
rounding during coalescing still marks the coefficients inexact for certification.
Compact row orientation uses checked signed negation of the bound and coefficients.
When a model already has a floating view, that view retains rows whose sign
reversal exceeds the compact width.

Pricing, scatter, accumulation and basis residuals pass cached Koblas column views to
the default engine. Dual leaving
selection uses verified Devex, reselecting when a maintained weight falls below
`0.25 * norm(rho)^2`. A scan on refreshed basic values can seed a packed index
of violated rows. Carried pivots maintain membership and scores on the entering
spike's support, including the changed heading at the pivot row. Devex
verification reprices the selected row. The index admits bases of at least 64
rows with at most one eighth of the rows violated and falls back to the scan
when the spike or violations are dense. Ties prefer the lowest row index in
both paths. An empty index on carried values requests a fresh scan of every
row before accepting feasibility. Entering selection uses a scaled Harris window, a ministep
floor and a breakpoint walk. On an unboxed, unmasked optimization pass,
`DualReducedCostPricing` applies the dual step over the pivotal row's support.
It updates cached reduced costs and carries the multipliers for columns priced
for the first time. A new pass, a factor rebuild, a bounded update interval or
suspect arithmetic requires a fresh objective transpose solve. Bound-flip and
no-entering decisions use fresh pricing. Before returning an optimum reached
with carried pricing, the engine solves for current multipliers and checks
the reduced-cost signs. Failed signs hand the current basis to primal pricing.
Zero-objective solves choose between `MIN_BOUND_SUPPORT`
(default) and `LARGEST_PIVOT`. Refactorization responds to backend requests, sampled
residuals, factor fill or per-solve work growth, and a hard update cap. Unavoidable
repeated solve work does not justify rebuilding unchanged factors.

Power-of-two scaling guards lost nonzeros, overflow and underflow, and results map
back to unscaled authority. Its equilibration kernel lives in `util` and rounds each
binary logarithm from the magnitude's binary exponent and significand, so every platform
chooses the same exponents. Tolerance acceptance runs that kernel, with the engine's
passes and no-scaling window, on a source's own rows; the engine scales its working
model, whose presolved rows, cuts and auxiliary columns can take other exponents
([tolerance publication](05-arithmetic-formats.md#tolerance-publication)). Relaxation
rows, source and derived, carry no tolerance of their own: the engine's feasibility
tolerance on its own scaled rows is their row tolerance.
Safeguards include small-pivot checks, refactor and
recompute, logical repair, unscaled fallback and bounded Bland recovery on primal
stalls. A compact cold start checks whether its seated columns satisfy the reduced-cost
signs. If the basis is dual-infeasible, dual simplex with a zero objective repairs
feasibility on the original bounds before primal simplex prices the source objective.
Both phases share the solve allowance. A feasibility iterate supplies no objective
bound. A skipped small pivot cannot establish a refutation in that feasibility pass,
and a compact primal recession direction must satisfy the scaled rows to rounding.
An exact-state cold start can try bounded dual phase I with an artificial box, whose
bounds and rays supply no source authority.

[simplex.basis](../klause/src/commonMain/kotlin/com/eignex/klause/simplex/basis)
owns sparse and small dense elimination, DFS reach, Forrest-Tomlin updates, logical
repair, indexed forward/transpose solves and rational factors. Each owner has fixed
dimension, both permutations and three-valued update results. Mutable coefficient
inputs are captured defensively before use. A fresh permuted diagonal basis can
publish its full-size factors directly, sharing each diagonal factor with its
transpose. Budgeted elimination and proposed orders follow the ordinary pivot path.
Sparse builds with unlimited entry and work allowances reuse the owner's row and
column incidence maps. Each attempt clears and trims those maps to their initial
capacity. A budgeted build or owner retirement releases the maps.
Dense partial-pivot LU is selected only
for dimensions 2–6 with at least 50% density in the selected basis and a pivot policy
without entry or work limits; it produces the
same CSC factors as sparse LU, and a numerical decline retries sparse. Rational
factors reuse orderings but never approximate numeric factors, and only complete
exact rank determination establishes singularity. Koblas supplies the containers
and kernels; see [integration contracts](22-exact-arithmetic.md#numerical-dependencies).

The default backend can export symbolic pivot-order proposals, including after
Forrest-Tomlin updates; replay validates every numerical pivot and keeps the cost
of a failed proposal and its fallback. It can also hand a private owner a copy of
its current numerical basis that shares immutable LU matrices, permutations and
published Forrest-Tomlin slices while adjacency, transforms, scratch and meters stay
private. Updates stage changed slices in private scratch and publish them into the
owner's index arrays only after validating the pivot. Shared slices are immutable,
so updating, refactoring or retiring one owner preserves its siblings. Generation
checks reject stale, singular, repairing, closed or cancelled producers. Neither
offer carries exact-order or certificate authority.

Scalar component edits can stage a refreshed scaling view on the same immutable
matrix and coordinate origins. Successful collection publication installs it on the
existing private owner and clears result and continuation evidence. A factory that
offers private factor copies binds the copy to the current exact-state identity and
ordered headings. Compatibility, scaling, private workspace and factor work are
funded before their phase starts. Separate factory capabilities preserve custom
construction and ownership.

## LP certification

Compact integer authority import determines logical-column integrality by
scanning the nonzero entries of continuous columns. Integer coefficients,
right-hand sides and origins preserve the logical lattice under translation.
IEEE imports use exact shifted row origins to classify logical columns.
The imported model takes ownership of freshly assembled column and scalar
lists. Compact imports reuse exact numbers for small coefficients, right-hand
sides and costs within one authority.

Certification checks numerical proposals against the exact active model. Different
claims need different evidence packages; where certification is required, a floating
optimum or failed check cannot prune or prove a result.
[LpSolve](../klause/src/commonMain/kotlin/com/eignex/klause/lp/engine/LpSolve.kt)
owns these checks.

Exact-state rebuilds share unchanged immutable model descriptions and declared-bound
witnesses. A declared witness matches its column, side and fixed declaration identity;
an asserted witness cannot become a declaration. Strict logical sides and inactive-row
metadata are derived into fresh descriptions, and each state keeps its own revision identity.
Bound-only rebindings also retain unchanged right-hand sides, row metadata and objective
descriptions after checking their base authority; their fresh column list remains owned.
Element scans use the worker's shared bounded polling and observe cancellation immediately
before returning a rebound or unchanged view.

### Numerical and exact deductions

`LpSolveContext.numericalDeductions` selects how finite search and presolve consume
LP results. The mode follows the format: the finite pipeline sets it only when the source
declares a positive feasibility tolerance, which MPS and FlatZinc do by default. SMT-LIB, the
other formats, sources without a declared tolerance and `--exact`, which zeroes the
tolerance, keep exact certification. Numerical mode never reverts to exact: no LP solve,
route, companion or arm under a positive tolerance falls back to, retries in or re-checks
with exact arithmetic, whatever the model's shape. A model the numerical paths cannot
decide is answered `UNKNOWN`; the user reruns such a model with `--exact`. Exact
arithmetic runs under a positive tolerance only when the user requests it, through the
absolute-tolerance envelope option. Every finite worker that solves an LP uses the
invocation's mode, including local search, core-guided queries and ALNS repair searches.
A numerical real leaf publishes a point only when the caller accepts it in source
coordinates, including leaves with only declared real bounds. Numerical open linear and
spatial polynomial searches use float LP declarations under the same policy. Exact theory
routes and model counting keep exact certification when their source policy admits that authority.
A requested absolute MPS tolerance envelope uses exact deductions and completion
throughout, because its working rows already state the accepted set. The envelope that
binary64 MPS with only integer columns takes without a request uses numerical deductions.
Under numerical deductions a float optimum is the optimum when the engine declares its
scaled model optimal; no dual check, exact basis duals or cleanup solve follows, and the
caller's source acceptance alone decides its point. A missing or refusing acceptance check
leaves the point undecided. Under exact deductions a float optimum also needs float or exact
basis duals that bound its objective.

Numerical deductions compute no certificate. `FloatDeductionCertificate` sums the
Lagrangian `L(y)` from the float duals in binary64 and lowers it by that summation's
rounding plus an absolute and relative slack, so float noise never rounds an integral
bound up. It also derives objective integrality in binary64—directly from integral
objective terms or by eliminating a single continuous objective column through a global
equality row—so node pruning, reduced-cost fixing, cut trials and root bounds round up
without exact re-checks. A reduced cost beyond its rounding prices and cites its minimizing side; one
within it prices both sides and cites the finite ones. An open side is priced at the tightest
bound a single row implies, preferring rows whose validity a reason can cite, and the
reasons cite that row and each side the implied bound reads; a reduced cost within rounding
on a side no row bounds counts as zero. It supplies node pruning, objective propagation,
reduced-cost fixing with their reasons, root bounds shared with peers, and shaving; fixing
also tries the objective box (zero multipliers) and half the duals. Every row, source or
derived, enters this sum as a plain row; none carries a tolerance of its own.

Under numerical deductions an LP the engine declares infeasible under its own scaled
tolerances is infeasible, as its declared optimum is the optimum. The engine's ray only
decides whether the refutation can be cited. `floatFarkasRay` normalises the ray and
accepts it when its binary64 Farkas margin exceeds the tolerance times the terms' size,
pricing open sides at their row-implied bounds. Each implying row is folded into the ray so
its open column cancels, in binary64 and then exactly on the rounded integer ray, slacks
first. That ray must pass again against the box, each column at the side the exact sign of
its combination meets, which is the side its clause cites. A ray that fails either check
refutes the node without a learned clause. The refutation backs infeasibility pruning, leaf
refutation, learned conflicts and presolve root infeasibility. Mixed row
projections, strict-row solves and component bounds have no numerical form and are skipped.

An LP the engine stops on as unbounded under its own tolerances is unbounded too. The primal
ratio test that finds no blocking row keeps the improving ray it read: the entering column's
step and each basic column's rate, where a rate the test read as no movement toward a finite
bound is zero. `floatRecedes` checks that ray against the box alone: it moves no column toward
a finite bound and improves the objective beyond the rounding of its binary64 sum; the rows
are the engine's. The iterate the ray leaves must pass the caller's source acceptance, as a
float optimum does. A component solve completes every other block before it reports the
stitched iterate and ray. It uses floating costs and endpoints for isolated columns
in numerical mode. At zero cost it seats the column at the feasible value nearest zero.
Any other stop short of a verdict, such as a work, pivot or numerical
stop, leaves the LP undecided: neither the projected solve nor a certification session imports
authority or runs the exact ladder for it.
Optimality, infeasibility, unboundedness and bound claims resting on these deductions are
numerical. Under exact certification every deduction uses the packages below.

### Proof packages

| Package | Establishes |
|---|---|
| Certified objective bound | A bound in the current model's objective units |
| Feasible witness | All active rows and bounds, with source reconstruction and required integrality |
| Attained optimum | A feasible witness and equal exact objective bound |
| Infeasibility | An exact conflict with supported source premises |
| Unboundedness | An exact feasible point and an improving recession direction |
| Indeterminate | No complete required package within the available policy/resources |

A bound does not imply feasibility or attainment, and a point does not imply
unboundedness. Ceiling an objective bound requires a proved integral objective
lattice. Combine packages only when authority, scope and objective units match;
exact rejection of one candidate is not a refutation of the model.

Certificates expose exact multiplier snapshots, so model-facing adapters can lift
them into [source derivations](16-evidence.md) without adding model
dependencies to the engine. `LpCertificationPolicy` is the immutable acceptance
seam: certifiers always compute and report their observations, and the policy
decides which results may be used. A source check grants no permission to accept a
floating optimum. Finite deductions consult no certifier unless exact certification is
selected ([numerical and exact deductions](#numerical-and-exact-deductions)).
The [numerical open linear traversal](18-linear-arithmetic.md#numerical-open-linear-search)
and the [numerical spatial frontier](19-nonlinear-arithmetic.md#tolerance-sources)
consume float LP declarations under positive tolerance.

Model-facing solves state an explicit claim: bound, contradiction, feasible completion or
attained optimum. Bound requests use dual-only reconstruction without primal recovery;
feasible completion stops when a checked point is available, without reconstructing
unused dual candidates or alternative basis seats, retaining the trivial
exact bound of a constant objective. Contradiction requests
may stop on a checked counter-witness and never optimize it. Attainment requires the
same exact witness–bound equality as the result contract. Tolerance acceptance retains
its separate source-defined verdict and supplies no exact attainment claim.

Retained certification owners keep checked results in a single-package store. A
checked bound can answer a bound request but not a completion or attainment request.
Reuse requires the production acceptance policy and the same authority: bounds,
scope, active rows, matrix, objective, origins, strictness and integrality. Packages
keep no floating vectors or ordered basis, and edits and owner retirement invalidate
them.

Exact dual checks validate the complete input before skipping products with exactly
zero multipliers, right-hand sides or selected endpoints; reduced-cost signs,
required bound sides and source support stay part of the complete check in both
fixed-width and arbitrary precision. With an open structural side, every required
side is checked before the objective terms accumulate. Claim-phase costs are
inclusive and overlap the certifier ledger. A successful check alone is not
consumption: separate observations count accepted leaf packages and actual bound or
conflict pruning. Heuristic LP seeding consumes floating coordinates directly and
requests no certificate.
Exact point reconstruction checks every bound. It skips matrix products for zero
primal coordinates and objective products for zero objective coefficients. Row
activities use checked signed words for an integral term when the operands and
both intermediate results fit. Other terms use the fixed-width rational
operations with the same bound checks. Point reconstruction reuses converted coordinates
where the source origin is zero. The complete input is admitted before these
shortcuts.
Reconstruction shares a complete immutable coefficient capture across models with
the same owned matrix. Each invocation repeats input, scalar, work and allocation
admission; bounds, premises, right-hand sides and objective values are read from
the current model. A changed matrix has a separate capture.

### Safe objective bounds

The cheapest certificate is a bound from the floating duals alone. Slack-form rows
are equalities, so the Lagrangian

```text
L(y) = y^T b + sum(j) min over [l(j), u(j)] of d(j) z(j),   d = c - M^T y
```

bounds the minimized objective for every multiplier vector `y`; rounding the duals
only weakens it (Neumaier and Shcherbina, 2004). `safeObjectiveLowerBound`
evaluates it exactly and projects the result downward to a finite Double. A
negative reduced cost needs a finite upper side, and a missing lower side requires
a nonpositive reduced cost.

The integer variant rounds the duals to integer multipliers at a capped
power-of-two scale and accumulates in Int128; nonfinite duals or overflow decline.
An integral objective lattice lets the bound be ceiled. Under exact certification, node
bounding takes the tighter of the accepted safe and integer bounds. Variable bounds use the same
argument with a single-column objective.

[RestartedPdhg](../klause/src/commonMain/kotlin/com/eignex/klause/lp/engine/RestartedPdhg.kt)
proposes multipliers from diagonally preconditioned primal-dual hybrid gradient
iterations over an immutable LP. Each step projects structural variables onto
their box and uses the eliminated logical interval to update the row multiplier.
Restart points draw from the current iterate and the epoch average. The producer
rebuilds row activities at every step and rebuilds the chosen average's
activities before installing it. Cancellation and funding stops preserve the
last committed iterate. Its multiplier snapshots use the unscaled model's row
coordinates and have authority only after the source bound checker accepts
them. A residual cost still requires its minimizing side or a verifier repair.

### Certification mechanisms

When a safe bound is not enough, the dispatcher selects applicable mechanisms under
consumer budgets. They are not a mandatory order, and denominator, tolerance and
stall heuristics only schedule work; they never authorize proofs.

| Mechanism | Acceptance checks |
|---|---|
| Integer Lagrangian | Round dual multipliers at a power-of-two scale and aggregate in Int128. Can certify bounds, fixings or Farkas without a basis. |
| Rational reconstruction | Continued fractions and common denominators; check equations, bounds, signs and complementarity exactly. |
| Residual refinement | Solve scaled rational corrections through the same floating engine and basis; accumulate exactly and reconstruct. |
| Rational basis verification | Exact FTRAN gives basics; BTRAN gives duals or Farkas candidates. Singularity requests repair. |
| Exact continuation | Import the numerical basis pivot by pivot, repairing unseatable basics with logicals, then run Bland feasibility. |

Primal-only reconstruction checks the complete current region and retains its exact
state identity. Fixed-width point-only checks establish nonbasic seat matches
from the exact bound comparisons. They charge admitted logical coordinates
without materializing signed-word logical integers for export. Reconstruction with
dual or ray input also admits the premises needed to cite the supporting rows
and bounds.

Rational work escalates from `Frac128` to `BigFraction`. Fixed-width arithmetic
reuses zero and unit operands, combines denominator-one numerators directly, and
combines equal denominators without cross multiplication. Every result retains
normalization and the overflow latch. Production exact
continuation promotes a retained complete tableau on fixed-width overflow; other
bounded operations restart from authority. Every attempt is charged. An internal
consumer context or continuation request can opt into arbitrary precision before
the first tableau. This selects arithmetic without changing cumulative limits,
import identity or current-source verification. A retained tableau keeps its
arithmetic across requests. Owner-local exact factors require the same matrix and
ordered basis. An off-status feasible point cannot furnish a claimed warm basis.

A fully imported exact feasibility tableau can retain its own basis across bound
assertions and retraction when the source matrix, right-hand side and objective
identity remain compatible. Nonbasic columns are reseated against current bounds
and strictness; basic values are recomputed from the retained exact tableau.
Rebinding publishes only complete seats and retains cumulative work, allocation
and pivot spending. Changed layouts and incomplete imports use fresh continuation.
Every returned point or conflict is verified against the current source authority
and premises; retained feasibility supplies no prior proof package.
For exact scoped feasibility, the existing complete tableau can try a compatible
bound update before a floating re-solve, after the caller has checked its retained
point. The attempt uses a portion of the remaining continuation grant. A current
checked point or refutation can finish the query; an undecided attempt leaves the
ordinary floating validation path available under the remaining allowance.

The exact tableau stores `[A | I | b]`. Pivoted logical columns already contain
`B^-1 I` and supply the Farkas multipliers, sharing storage with the constraint
columns. Admission counts `m * (n + m + 1)` stored cells under the 65,536-cell
ceiling and 4,096 total columns. Callers may impose a row limit; the default
uses the cell envelope. Work, allocation, scalar size and pivot limits also
apply to the complete operation, including import and current-source verification.
Target export, identity admission and source capture spend the same remaining caller
allowance as the tableau and verification. Admission has no separate work or allocation
ceiling. Declined attempts and discarded incompatible checkpoints retain their work,
allocation and time charges until the owner is retired. Dimension checks precede basis
export and source capture, and each copy must fit the remaining allocation allowance.
Verification inherits the continuation's coordinate, entry and scalar allowances
and spends its remaining work and allocation. Increasing a retained allowance
preserves earlier costs and complete pivots; it grants no authority to an unchecked
point or ray. Standalone solves and continuous leaf completion accept the same
continuation limits as scoped owners. Retained invocations can extend them without
replacing a compatible exact checkpoint. The solve context also supplies the
direct reconstruction, basis and refinement allowances.

Reconstruction and refinement expose their rational-basis dimension and fill
allowances. The default small basis envelope leaves restricted dual repair
available; callers can fund larger factors without changing the proof checks.
Nested refinement proofs spend the remaining refinement allowance.

Unit basic columns give the basis a block triangular form. For sparse cores the
engine assembles only the retained structural nonzeros. FTRAN recovers logical
basics from the discarded row equations, and BTRAN seats the logical entries
before forming the structural right-hand side. Complete dense basis checks can
retain the logical pivots and their effect on rational elimination. Exact
witnesses, bounds and Farkas candidates are checked against the original active
rows and bound sides.

The basis layer clears denominators and divides out the common integer factor
of each row before applying sparse fraction-free elimination. An entry records
the elimination step that last changed it. The pivot history supplies its exact
scale when it is next used, so an update touches
only the row and column supports of its pivot. A singleton pivot leaves the
active Schur complement unchanged. The basis folds row scaling into the
published triangular and diagonal factors, which support both solves in source
arithmetic. The dense rational kernel
handles small or initially dense cores and can retry after an integer bit-limit
stop under the remaining budget. Dense storage requires indexed-array sizes and
an allocation reservation.

The same work, allocation, fill and scalar limits cover denominator clearing,
elimination, ordering retries and triangular solves. An interrupted attempt keeps
its charges and discards partial factors. Only complete factors can be retained
under the owner and ordered-basis checks. A retained factor supplies a candidate
to the current verification call.

### Farkas and recession checks

For `M = [A | I]`, a Farkas contradiction requires

```text
rho^T b > sup { rho^T M x : l <= x <= u }
```

or the reversed equivalent. Free columns require zero aggregate coefficient and
one-sided columns a finite supported endpoint; equality is contradictory when a
selected contribution is strict. Bounds and scoped rows contribute their premises.
Direct state-ray certification checks the required sides while accumulating the
exact box minimum. Publication resolves the checked sides against that state's
premises and retains the same dense-candidate and verification charges.
Integer rays over exact columns accumulate the active integral products in
`Int128`. A fractional coefficient or overflow uses the full rational sum before
the certificate selects a bound side.

Unboundedness requires a feasible point and direction `r` with `M r = 0` and
`c^T r < 0` for minimization, with recession signs following each column's bounded
sides. Mixed-integer publication also requires an integer-feasible point and an
integrality-preserving ray, and finite optimization rechecks the pair in source
coordinates. Retained counter-proofs (witnesses against infeasibility candidates,
bounds against ray claims) are keyed to source, state and policy and invalidated on
relevant edits.

### Refinement and strict inequalities

For exact candidates `x,y`, refinement constructs

```text
M dx = s(p) * (b - M x)
s(p) * (l - x) <= dx <= s(p) * (u - x)
c(work) = s(d) * (c - M^T y)
x += dx / s(p)
y += dy / s(d)
```

then reconstructs exact values from the accumulated corrections. Temporary models
have separate authority, source state restores on every exit, and child owners
close. Funded working scopes use a single numerical owner for the correction
basis and charge preparation and solves to the refinement allowance. Feasibility
auxiliaries shift the box to contain zero and maximize
`0 <= tau <= 1` with column `-b * tau`: a witness at one proves feasibility, and an
exact bound below one refutes it. Once the auxiliary certifies its bound at one,
a correction that pivots to new basis headings can check that basis for a unit
point. The mapped point still passes full source verification.

Exhausting the correction rounds can retain a checked point or bound. Ordinary
feasibility continuation looks for a missing point. A feasible real cell instead
uses up to 64 initial correction rounds, then seeks a point and a matching exact
dual bound in one feasibility query. For `M x = b`, it enforces
`M^T y + p - q = c` and `c^T x = b^T y + l^T p - u^T q`. The nonnegative
multipliers `p` and `q` exist only for finite lower and upper sides. A strict
cell keeps its open sides in this query. A checked refutation followed by a
closure optimum establishes an unattained infimum. If the closure excludes a
matching bound, a separate exact query checks a recession direction with
`M r = 0`, the required side signs and `c^T r <= -1`.

The selected cell's floating attempt and exact queries spend the same containing
allowance. Each exact query retains its tableau across pivot batches, and
auxiliary admission checks indexed shape and modeled allocation before building.
Work and allocation spent on a declined query remain charged to the leaf. By
default the leaf admits 256 MiB of modeled exact allocation. A resource stop
preserves the feasible point without creating a leaf bound or refutation.

Floating solves the closure of strict rows, so a boundary point proves neither
strict feasibility nor refutation. The strict-margin auxiliary adds
`a(i) x + t <= b(i)` to strict rows and maximizes `0 <= t <= 1`: an exact witness
at positive `t` proves strict feasibility, an exact `t <= 0` refutes it, and other
outcomes decline. Zero-objective continuation instead keeps an infinitesimal beside
each strict seat, then picks a positive rational epsilon below every slack crossing
and verifies the point against the exact source. A strict infimum need not be
attained.

### Mixed deduction operations

Models with continuous columns cannot use the integer certificate's lattice
reasoning directly. `LpDeductionCertificate` generalizes it with exact
source-objective bounds, reduced costs, multiplier snapshots and movement limits
for integral coordinates; integer models keep `IntegerCertificate`.

`nodeDualCertificate` checks a dual vector against an `LpExactState`. Every nonzero
continuous reduced cost needs its finite minimizing endpoint; when one is missing,
bounded repair or alternative vectors are tried, each checked completely, and real
coordinates are never movement targets. `mixedRowBounds` projects active mixed rows
onto integral coordinates, citing the supporting side of every other term and
cancelling single continuous columns through paired rows or singleton equalities.

Consecutive empty scope entries share one exact state update and numerical
adoption. A restricted preparation allowance keeps per-level adoption and charging.
Each entered scope records its own assertion prefix for rollback.
Certificate identity binds deductions to their exact state, so pop, bound changes
and objective edits prevent reuse. Exact node bounding prunes with the strongest
completed certificate; when none completes, an accepted safe objective bound still
supports pruning. These operations share one allowance: 128-bit scalar admission,
250,000 work units and 16 MiB of metered allocation.

### Model-facing linear optimization

Open linear models need the same guarantees in original-source terms. The
`lp.optimization` adapter accepts exact affine source premises, objective identity
and invocation restrictions, reconstructs nonnegative source row combinations for
bounds, and checks source witnesses and recession directions. A strict infimum is
reported as a limit: a checked strict bound, a closure endpoint and a feasible base
approached along `endpoint + t * (base - endpoint)`. These adapters never confer
source semantics on a rounded or tolerance model.

Retained exact row multipliers can supply the source bound combination directly;
the source verifier checks that derivation, and missing or rejected multipliers fall
back to a separate combination solve under the same allowance. Non-strict
coordinate inequalities become exact column sides that keep their original row and
scale, and residual objective and conflict coefficients lift through those sides
into the full source row sequence. Strict inequalities stay rows. Every published
claim is checked against the complete source context. Floating guidance is projected
onto the closure of its exact column sides before conversion to source coordinates.

The internal active-row consultation uses a zero objective and a separately checked
partial-scope refutation over the admitted numeric subset, with no point or
objective bound. Boolean substitution precedes integer-pin admission, and incomplete
capture declines. Retraction revokes pending numerical work, and a feasible partial
system leaves complete checking to witnesses and optimization.

`OpenTheoryPipeline.optimizeLinear` runs a complete affine context in the shared
search session. A branch optimum becomes global only after every required Boolean
and integer alternative has a checked bound or refutation; an improving source ray
needs no siblings. When numerical authority declines, the exact descent of the
[linear theories](18-linear-arithmetic.md) continues in the same state and allowance.
A checked incumbent can close a numerical node whose scoped bound excludes a better
objective, including a bound retained from a paused query after the incumbent
improves; a global optimum still requires the checked root witness and the complete
composed bound. Fractional branching keeps every eligible exact integer coordinate
in source order. An internal opt-in history of checked immediate-child bound gains
can choose the coordinate instead, and an internal aggregate branch policy, disabled
by default, can split on a primitive integer direction from paired active rows whose
feasible activity lies strictly between adjacent integers. The two aggregate split
restrictions stay in the coverage tree and the original-source checker; neither
policy supplies pruning or proof authority.

Joint repair binds separation, point selection and aggregation to its shared
numerical owner for root preparation and retained neighborhood queries. Before its
first checked incumbent, it can seed a neighborhood with integer pins cited by refuted
root queries, and `source-refutation-center-step=true`, which requires
`source-incumbent-completion=true`, lets a compatible root
refutation move its center one legal integer step away from a cited bound side.
These seeds and centers are advisory: the refutation keeps its complete scope and
every discovered point needs full source checking. Each owner also keeps at most four
completed pre-incumbent regional refutations keyed by every Boolean pin, numeric
bound and cutoff; reusing one opens no query and neither reduces proof scope nor
publishes a global refutation. An optional observer captures selection and proposal
records under its own record, entry, byte and cancellation allowances, retains no
live numerical owner and performs no solve; explicit replay creates a fresh owner
that rechecks source derivations and cannot publish into the original traversal.

### Tolerance recovery

Finite-leaf tolerance acceptance, for any source with a positive feasibility
tolerance, can justify a tolerance gap with exact basis duals. `exactBasisDuals`
refines the duals on one floating factorization, solving
for a correction from the exact residual `c(B) - B^T y` scaled by a power of two,
which stays dyadic when every basic column and cost is dyadic. Continued fractions
then recover the duals and `B^T y = c(B)` is checked exactly; non-dyadic authority
declines. When the exact duals decline or leave a reduced cost wrong-signed, one
cleanup of at most 100 primal pivots from the same basis, at a tighter pricing
tolerance, can reach an optimum that passes the same dual check. Exact duals do not
turn a floating primal into an exact witness.

### Resources and cancellation

Dimensions, fill, bit growth, deterministic work and memory gate exact work.
Dimension guards run before any allocation, and nothing is cached as eligible.
Exact mechanisms have no default internal clock cap but keep work and memory
limits and caller cancellation; root LP keeps a deadline backstop. Fallback,
retries and nested operations share one invocation allowance, and setup, failed
attempts and cleanup are charged. Cheap exact arithmetic charges operand
word-length squared.

Every preparation, construction, copy, check and retention step in this chapter
debits its containing allowance before it publishes. Capped stores (sparse owners,
factor attempts, guidance, checking, probe and basis copies) reserve storage before
allocation; root layout assembly charges its materialized extent on completion.
Declined, failed and interrupted attempts keep their charges; nothing is refunded,
and a funded step grants no further work. An interrupted step publishes nothing of
its own; a bound taken from its completed parts is published only after its own
complete check, and a later slice charges only its new work. Per-family, per-phase
and per-claim observations are inclusive and overlap the ordinary LP totals.

Reconstruction and refinement poll ordinary tokens every 64 calls or 4096 work,
while resource caps are checked on every charge. Cancelled evidence is discarded.
A completed continuous check that stays undecided is skipped without learning a nogood, and
its incomplete flag prevents exhaustion or optimality publication. Numerical
failure, singularity, work stops, precision declines and cancellation keep distinct
diagnostics.

---

Previous: [20. Linear programming](20-linear-programming.md) · [Contents](README.md) · Next: [22. Exact arithmetic](22-exact-arithmetic.md)
