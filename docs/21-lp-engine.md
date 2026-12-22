# 21. Simplex and LP certification

The LP engine solves an assembled relaxation and certifies its numerical results.
Its basis state, exact checks and resource limits remain separate from model-facing relaxation policy.

## Sparse matrix assembly

The builder owns canonical sparse rows and column layouts. Integer rows and
installed cuts share `SparseLongRow` storage. Real rows preserve the binary64
authority of their accumulated terms. Columns carry native endpoints. Ranged
comparisons can share a bounded logical slack only when both endpoint meanings
survive the projection. Scoped row append and replay share immutable exact
terms, retaining source order and IEEE input bits.

## Floating simplex and basis factors

[SimplexWorkspace](../klause/src/commonMain/kotlin/com/eignex/klause/lp/engine/SimplexWorkspace.kt)
owns fixed-dimension scratch for one engine.
[SimplexBasisLifecycle](../klause/src/commonMain/kotlin/com/eignex/klause/lp/engine/SimplexBasisLifecycle.kt)
owns headings, statuses and the retained basis backend. Primal repair, primal
objective iteration and dual iteration share the workspace and seated basis.
`SimplexArtificialBounds` owns artificial dual seats. `SimplexBasicValues` binds
values to their model, scaling and statuses. `SimplexPricingState` owns heuristic
weights. `SimplexSolveControl` owns cumulative work and allowance checks across
phases and recovery. `RevisedSimplex` coordinates starts, recovery, cursor lifetime
and result publication.

A retained numerical owner can expose a private solve cursor that suspends between
iterations, keeping phase, factors, artificial seats, pricing state and cumulative
limits. A pause returns no result or certificate; the owner rejects another solve or
authority adoption while the cursor is live, and closing it unwinds the operation.
An opt-in progress trace records scaled numerical progress. It has no proof
authority. Retained factors can propose tableau rows for more than one cut family,
and directional probes can evaluate adjacent integer branches with private
numerical owners or retained transpose rows. Each estimate spends its own
containing allowance. Only checked child bounds and source derivations establish
pruning authority. Heuristic directional costs can order alternatives.

Cold starts can propose triangular bases before ordinary simplex repair. Primal
feasibility repair minimizes basic-bound violations. Objective iteration optimizes
the active costs. Dual simplex uses exact steepest-edge weights from all-logical
starts and carried bases (persisted across refactorizations, factor copies, and
extended cut bases), falling back to verified Devex when weight solves stay
dense or carried weights are unavailable, paired with bound-flipping ratio
selection. Sparse spikes, bound-flip updates and pivotal rows update values and prices
across pivots until refactorization or drift triggers a refresh, with fresh
solves required before terminal feasibility and pricing claims. Budget stops
may retain an iterate for downstream bound checking.

Power-of-two scaling guards lost nonzeros, overflow and underflow, and results map
back to unscaled authority. Its equilibration kernel lives in `util` and rounds each
binary logarithm from the magnitude's binary exponent and significand, so every platform
chooses the same exponents. Tolerance acceptance runs that kernel, with the engine's
passes and no-scaling window, on a source's own rows; the engine scales its working
model, whose presolved rows, cuts and auxiliary columns can take other exponents
([tolerance publication](05-arithmetic-formats.md#tolerance-publication)). Relaxation
rows, source and derived, carry no tolerance of their own: the engine's feasibility
tolerance on its own scaled rows is their row tolerance.
Safeguards include small-pivot checks, refactorization, logical repair, unscaled
recovery, Bland recovery and deterministic cost perturbation. The dual repairs a slack
start by seating each mispriced column on the side its reduced cost admits, boxing a
side the model leaves open. It repairs a basis retained across bound edits the same way
when that basis is primal infeasible too; a primal feasible one continues on the
primal. Artificial-box and perturbed models can improve a start or break a stall. Their
bounds and rays supply no original-source authority. A feasibility phase and subsequent
objective iteration spend the same solve allowance.

[simplex.basis](../klause/src/commonMain/kotlin/com/eignex/klause/simplex/basis)
owns sparse and small dense elimination, DFS reach, Forrest-Tomlin updates, logical
repair, indexed forward/transpose solves and rational factors. Each owner has fixed
dimension, both permutations and three-valued update results. Mutable coefficient
inputs are captured defensively before use. Sparse and small dense backends
publish the same factor representation. Rational factors can reuse proposed
orderings but require exact numeric elimination. Only
complete exact rank determination establishes singularity. Numerical backends may
provide symbolic ordering proposals or immutable factor copies to private owners.
Each owner validates the proposal, retains its own mutable state and charges
failed attempts. See [integration contracts](22-exact-arithmetic.md#numerical-dependencies).

Scalar component edits can stage a refreshed scaling view on the same immutable
matrix and coordinate origins. Successful collection publication installs it on the
existing private owner and clears result and continuation evidence. A factory that
offers private factor copies binds the copy to the current exact-state identity and
ordered headings. Compatibility, scaling, private workspace and factor work are
funded before their phase starts. Separate factory capabilities preserve custom
construction and ownership.

## LP certification

Certification checks numerical proposals against the exact active model. Different
claims need different evidence packages; where certification is required, a floating
optimum or failed check cannot prune or prove a result.
[LpSolve](../klause/src/commonMain/kotlin/com/eignex/klause/lp/engine/LpSolve.kt)
owns these checks.

Exact-state rebuilds may share immutable row descriptions and declaration
witnesses. Each state owns its revision identity, current bounds, strictness and
active premises.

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

Under numerical deductions, an LP the engine declares infeasible or unbounded
under its scaled tolerances supplies that numerical verdict. A numerical ray
needs its own support check before a refutation can be learned. An unsupported
ray does not erase the node refutation. Exact mixed-row deductions and strict-row
certification require exact mode. An unbounded result also needs its
improving direction and an iterate accepted by the source checker. Other stops,
including work, pivot or numerical limits, leave the LP undecided.
Optimality, infeasibility, unboundedness and bound claims resting on these
deductions are numerical. Exact certification uses the packages below.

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

Exact checks admit the entire current input even when some contributions vanish.
They may share immutable coefficient captures while re-reading bounds, premises,
right-hand sides and costs. Verified packages and actual pruning or acceptance
remain separate observations.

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
state identity. Reconstruction with dual or ray input also admits the premises
needed to cite supporting rows and bounds. Exact checks and continuation run directly
on `BigFraction`, with compact 64-bit fast paths escalating internally to arbitrary
precision. Every attempt is charged against the same containing limits.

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

Exact continuation admits the full tableau under dimension, work, allocation,
scalar and pivot limits before exporting the basis or capturing the input.
Compatible invocations can extend the allowance of a retained checkpoint while
keeping every earlier charge. Reconstruction, basis verification and refinement
keep their own resource limits within the containing operation.

Unit basic columns give the basis a block triangular form. For sparse cores the
engine assembles only the retained structural nonzeros. FTRAN recovers logical
basics from the discarded row equations, and BTRAN seats the logical entries
before forming the structural right-hand side. Complete dense basis checks can
retain the logical pivots and their effect on rational elimination. Exact
witnesses, bounds and Farkas candidates are checked against the original active
rows and bound sides.

Rational basis factorization uses denominator clearing and exact elimination.
Work, allocation, fill and scalar limits cover both construction and solves.
Interrupted construction keeps its charges and publishes no partial factors.
Retained factors must match the current owner and ordered basis, and supply
candidates for the current verification call.

### Farkas and recession checks

For `M = [A | I]`, a Farkas contradiction requires

```text
rho^T b > sup { rho^T M x : l <= x <= u }
```

or the reversed equivalent. Free columns require zero aggregate coefficient and
one-sided columns a finite supported endpoint; equality is contradictory when a
selected contribution is strict. Bounds and scoped rows contribute their premises.
The state-ray check resolves every supported side and row against current
premises before publication.

A floating ray carries solve noise outside its support, and its entries can be
ratios with no common denominator small enough to round to. When rounding the whole
ray fails the check, the state-ray check keeps the entries above the noise and
solves them exactly, up to scale, from the columns whose aggregate coefficient
must vanish. The solved multipliers are another candidate for the same check.

A bound request can name the value it needs. If the float objective reaches that value
and the bound from rounded duals does not, the duals are solved exactly in the same
way, with the objective as one more row whose multiplier stays minus one. The bound is
then evaluated from the exact duals against every column.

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
feasibility continuation looks for a missing point. A feasible real cell can seek a point and a matching exact dual bound in one
feasibility query. For `M x = b`, it enforces
`M^T y + p - q = c` and `c^T x = b^T y + l^T p - u^T q`. The nonnegative
multipliers `p` and `q` exist only for finite lower and upper sides. A strict
cell keeps its open sides in this query. A checked refutation followed by a
closure optimum establishes an unattained infimum. If the closure excludes a
matching bound, a separate exact query checks a recession direction with
`M r = 0`, the required side signs and `c^T r <= -1`.

The cell's floating attempt and exact queries share the containing allowance.
A resource stop can preserve a checked feasible point without establishing a
leaf bound or refutation.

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

Certificate identity binds deductions to their exact state, so pop, bound changes
and objective edits prevent reuse. Exact node bounding prunes with the strongest
completed certificate; when none completes, an accepted safe objective bound still
supports pruning. These operations share one bounded allowance.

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
composed bound. Fractional and aggregate branches must cover every source alternative.
Heuristic ordering and repair seeds supply no proof authority. Retained
neighborhood refutations preserve their full conditions and cannot publish
a global refutation. Optional observers capture proposal records under bounded
allowances. Replay uses an independent owner and rechecks source derivations.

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

Cancellation uses bounded checkpoints while resource caps are checked on each
charge. Cancelled evidence is discarded.
A completed continuous check that stays undecided is skipped without learning a nogood, and
its incomplete flag prevents exhaustion or optimality publication. Numerical
failure, singularity, work stops, precision declines and cancellation keep distinct
diagnostics.

---

Previous: [20. Linear programming](20-linear-programming.md) · [Contents](README.md) · Next: [22. Exact arithmetic](22-exact-arithmetic.md)
