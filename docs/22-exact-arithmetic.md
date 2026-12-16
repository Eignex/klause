# 22. Exact arithmetic

Exact kernels certify arithmetic facts for source-aware callers. They own immutable
values, numerical certificates and private workspace; callers own formula truth,
strategy and publication. Kernels read no factors, finite domains or solver verdicts
and charge work to the explicitly bound execution owner.

The shared word-sized GCD returns the exact unsigned magnitude for signed
operands. Difference edges, tableau cuts and congruence presolve convert that
magnitude to signed storage where their admitted inputs guarantee it fits.
Congruence presolve and LP row-lattice bounds use shared prefix and suffix
divisors to exclude one coefficient at a time. Each caller retains its own
cancellation and arithmetic charges.

Single-sided row activity selects an endpoint from each nonzero coefficient's
sign. Affine elimination, subset domination and integer objective bounds use
this fold with the caller's endpoint authority and arithmetic width. Subset
domination supplies zero for shared columns, so only extra columns contribute
to the checked maximum. Checked word arithmetic can decline a bound, while
exact accumulation retains the full result.

`util.ArithmeticExecution` separates native work admission from cancellation
checkpoints. An owned arithmetic operation uses a local cursor: floating proposal
loops checkpoint after at most 256 admitted units, quadratic certification after at
most 64, and polynomial and enclosure kernels after at most 8,192. Coefficient
operations whose combined operand size exceeds 4096 bits force a checkpoint before
the exact primitive. Cancellation polls retain admitted credit between settlement boundaries.
Entry, allocation admission, callback handoff, prepared-cursor suspension and all
exits settle spent work and check the live containing stop. Callback return rebinds
the accounting owner. Nested methods share the cursor; retained state holds no unused
credit while paused. A stopped operation
publishes no partial arithmetic result. One arbitrary-precision primitive remains
cooperative and runs to completion between checkpoints.

Feasibility continuation checks its cumulative work and allocation caps on every
step. Controls with owned polling observe containing cancellation and explicit
clock caps before exceeding 256 units of local credit, around bulk admissions,
before allocations of at least 4 KiB, and before wide rational primitives.
Every exit makes an immediate observation; a stopped completed point remains
unpublished and its checkpoint and spent costs remain resumable. Opaque controls
observe every step.

A unit is one explicit kernel `step`: scalar multiply-accumulate, coefficient visit,
elimination update or operation admission, according to the kernel. A quadratic
primitive used by polynomial refutation admits one polynomial unit; a pure
checkpoint admits none. Numerical evaluation order and exact operands are unchanged.
Accounting does not determine polling cadence. Only explicit allowance sources
reserve credit; opaque work sinks receive completed unit charges without evaluating cancellation.

## Exact quadratic certificates

`arithmetic.quadratic` checks rational evidence for bounds, attainment, approach
paths and improving rays. Its exact operations use Eignex Util rational arithmetic
and Klause `util` execution controls;
floating candidate generation also uses Koblas. Its model
denotes `constant + linear^T x + x^T Hessian x / 2` with an exactly symmetric
Hessian; callers own conversion from the
[source objective](02-model.md#quadratic-objective-representation), mappings and
direction.

### Candidate generation

`QuadraticCandidates` uses floating penalty-gradient iterations only to propose
active rows. Owned primitive buffers retain the Hessian, rows, point and gradient.
Preparation builds the floating model before separate iteration and row-selection routines use it.
Koblas ASUM computes Hessian row magnitudes and DOT computes squared constraint-row
magnitudes for the numerical step size.
Koblas dot and AXPY calls process complete vectors, admitting one work unit per
entry before each call. Owned controls batch containing checks independently of
these debits. Nonfinite inputs or iterates decline the
proposal. Reduction rounding can change selected rows; it has no certificate
authority. Selected rows and all equality rows form an exact rational KKT system;
rank-revealing elimination rejects inconsistent systems and fixes free coordinates
to zero in singular ones. A proposed anchor still requires the checks below, and
its work is not refunded when certification fails.

### Certificate checks

Exact Schur elimination checks positive semidefiniteness, including singular
matrices. A bound certificate supplies a rational anchor and row multipliers
(nonnegative for inequalities): exact stationarity plus semidefiniteness give a
global lower bound even at an infeasible anchor, and feasibility with equal
objective gives an attained optimum.

An infimum certificate needs a feasible endpoint and a closure-feasible anchor
defining a straight approach path, objective convergence to the bound, and either
positive strict-row dual weight or a positive-definite Hessian; a strict-boundary
anchor alone proves nothing. Unboundedness needs an exactly feasible base and a
row-preserving direction with negative curvature, or zero curvature and negative
slope; this also admits rays in nonconvex models, where stationarity cannot certify
a bound.

### State and resources

Each check polls cancellation and charges its containing control; work and matrix
limits interrupt without evidence. The
[quadratic source pipeline](19-nonlinear-arithmetic.md#quadratic-strategy-execution)
owns traversal, reconstruction and publication.

## Exact polynomial and algebraic arithmetic

`arithmetic.polynomial` performs exact polynomial operations and represents real
roots without rounding them. It uses Eignex Util rational arithmetic and Klause
`util` execution controls.
[Polynomial theory](19-nonlinear-arithmetic.md#polynomial-real-arithmetic) owns formula decisions and projection
policy, and [API value ownership](23-api.md#exact-assignment-values) owns public
witness access.

### Exact polynomials and projection

`Polynomial` captures sparse `BigFraction` coefficients and immutable `Monomial`
keys. Lexicographic comparison inspects the largest variable first, so callers remap
IDs to choose an elimination order. Derivatives, substitution and exact division
never convert to floating values.
Multiplication reads each operand's ordered term snapshot once for its term-pair
traversal and accumulates equal monomials as their products are formed. A constant
monomial retains the other immutable key; nonconstant products
keep the checked exponent addition.

Ordered multivariate remainder division retains irreducible terms while reducing
the remaining terms by the supplied divisors. The input differs from its remainder
by a polynomial combination of those divisors. Prepared cursors retain this work
across suspension and expose only the completed remainder.
One caller-owned divisor index serves multiple dividends. Leading coordinates
exclude impossible monomial divisions; a merge of the retained buckets preserves
the supplied divisor order, including constant divisors. Index construction,
lookups and division charge the containing arithmetic token.

Bareiss elimination computes Sylvester determinants with exact division.
Resultants handle zero, shared-factor and constant cases; principal subresultant
coefficients use the truncated Sylvester matrices, with a direct formula when both
inputs are affine in the eliminated coordinate. Prepared cursors let a caller
suspend a long elimination at its own checkpoints and charge the same work as the
eager path.

Small Sylvester matrices use dense rows. A large matrix reads its initial entries
from the shifted input coefficients and stores changes as elimination writes them.
Row exchanges permute those same entries. The caller pays for traversal and
updates as they run.

### Rational roots and scalar identity

`RationalPolynomial` captures ascending rational coefficients. Euclidean gcd,
square-free decomposition and Sturm sequences isolate all distinct real roots;
nonpoint isolating intervals contain exactly one root, and point intervals certify
a rational root.

High-degree univariate polynomials store only occupied coefficient positions.
Projection builds reducta from those positions, and rational and algebraic
evaluation use powers across gaps. Sparse division allocates terms as they are
reached and charges each reduction. Large rational powers charge for their
numerator and denominator growth before forming them.

Prepared root isolation retains the active elimination, square-free reduction,
Sturm chain and interval stack between advances. Isolation returns only complete
root lists to a lifting frame or objective image.

Dense evaluation at a rational coordinate clears the coefficient denominators by their
positive least common multiple. Homogeneous integer Horner evaluation retains the
coordinate denominator power, then one normalization returns the full exact
rational image. Preparation and evaluation use the requesting caller's work and
cancellation scope; owned polynomials keep their existing read admission.

`AlgebraicReal` is an owned read-only scalar: an ascending rational coefficient
list, a one-based index among the distinct real roots, and exact isolating bounds.
Defining polynomials need not be minimal. Comparison uses exact gcd and
common-root tests and interval separation, and sign evaluation refines intervals
until a nonzero sign is certified. Equal values with different defining
polynomials compare equal; object identity is not numerical equality. Exact JSON
root objects encode a high-degree definition as ascending nonzero `terms`, where
each entry pairs an exponent with its rational coefficient.

### Binary64 values of algebraic scalars

A scalar's nearest binary64 value is settled once its isolating interval lies within
one round-to-nearest-even cell: every point of the interval, the root included, then
rounds to that cell's value. Cells are computed from exact neighbouring doubles, and a
rational is rounded the same way, so neither depends on a platform's floating
conversion. Narrowing splits the interval at the cell bound of its midpoint's rounding,
or at zero first, since the root's sign picks between the two zeros. A split removes a
bound from the interval and lands within one unit in the last place of the midpoint, so
a wide interval halves per split and every root settles after finitely many splits; a
root on a bound becomes a point. A root past the largest finite value settles to an
infinity. A split that makes no progress ends the narrowing.

Narrowing runs only where a binary64 value is published: the FlatZinc writer and
`solveSample`, quadratic objective progress and statistics, and the finished incumbent of every
`SourceStrategy.optimize`. Theories
publish their exact witnesses as captured, with the mean of the converted interval
endpoints as a search guide for the approximate coordinate. Each publication narrows
under a private allowance, apart from any search budget and from a token that has
already stopped. A stopped narrowing keeps the narrowest intervals reached and
publishes their rounded midpoints; `Sample.undeterminedReals` lists such coordinates,
and the exact scalar is unchanged.

### Algebraic arithmetic and lifting

Addition and multiplication eliminate the operands' defining polynomials by
resultants, and reciprocal reverses coefficients after an exact nonzero check;
certified enclosures then select the unique result root. No fixed precision decides
equality or order. Rational sector samples lie strictly between ordered algebraic
boundaries. Evaluation owners cache root counts, coordinate powers and line images
for one caller, charging lookups to the same token; published values keep no cache.

Sign checks first use the scalars' owned isolating bounds and exact polynomial
enclosures. A strictly positive lower bound or strictly negative upper bound
certifies the corresponding sign; only a singleton zero enclosure certifies zero.
An enclosure containing or touching zero leaves exact image construction and
root comparison available. This applies to complete multivariate points and
lifting candidates with algebraic coefficients. Enclosure work belongs to the
requesting caller, and a private representation refusal retains the scalar route.

Polynomial images retain an owned primitive root and their rational polynomial
expression in that root. Expressions are reduced modulo its defining polynomial,
without requiring irreducibility. Operations between images of the same indexed
root combine those expressions before elimination, and comparisons use their
difference at the root. Image data keeps no arithmetic context; refinement retains
it, and the requesting caller pays for every use. A captured base that exceeds the
caller's representation limits leaves ordinary scalar arithmetic available.

Specialization captures coefficients at earlier exact coordinates and trims
vanished leading coefficients by exact sign. With rational coefficients, lifting
isolates the polynomial directly. When the coefficients depend on one irrational
coordinate, or several known images of the same indexed root, specialization
keeps their rational polynomial expressions in that root. Scalar coefficient images
are materialized only for scalar polynomial evaluation, under the requesting
caller's resource context. A linear polynomial has one root, computed by exact
division in the selected root's field and retained as a shared image. A private
representation refusal leaves joint elimination available. A joint resultant
supplies a rational annihilator for lifting. Sturm variations
over the ordered field of the captured root select its specialized roots from that
annihilator's isolating intervals; one-sided endpoint signs exclude boundary roots
and retain distinct repeated roots. Reducible defining polynomials are restricted
to factors containing the selected root before field division. With unrelated
irrational coordinates, lifting eliminates independent coefficient annihilators
and checks each candidate by exact algebraic evaluation. Every route returns all
and only the specialized polynomial's distinct real roots.

### Invocation resources

Every operation checks the caller's `ExecutionControl` at bounded checkpoints and charges deterministic work;
`PolynomialInterrupted` publishes no partial result. `PolynomialLimits` defaults to
65,536 dense coefficients. The exact Sylvester path checks dimensions and honors
any caller-specified matrix ceiling. Optional relaxation and refutation work keeps
its separate automatic matrix admission. An explicit unlimited setting leaves
both paths uncapped. A resource decline leaves any required result
unknown.

## Certified transcendental enclosures

`arithmetic.transcendental` supplies rational enclosures for real exponential,
natural logarithm and circular functions using Eignex Util rational arithmetic and Klause `util` execution
controls. An enclosure can establish separation or supply a relaxation; it never certifies a source equality
from overlapping endpoints.

### Arithmetic and domain

`RationalEnclosure` has inclusive exact rational endpoints, and interval arithmetic
keeps every value of its inputs. Reciprocal rejects intervals containing zero, and
log requires a strictly positive lower endpoint. Division by one reuses the immutable
dividend after the same work and representation admission. The
[exponential](https://dlmf.nist.gov/4.2.E19), [logarithmic](https://dlmf.nist.gov/4.6.E4),
[sine and cosine](https://dlmf.nist.gov/4.19) and
[arctangent](https://dlmf.nist.gov/4.24.E3) series are evaluated in rational
arithmetic; no floating constant or libm call has enclosure authority.

### Reduction and remainders

Exp halves a nonnegative argument to `0 <= r <= 1/2` and bounds the tail
geometrically by the first omitted term over `1-r/(n+2)`; squaring reverses the
halving, and negative arguments use the reciprocal. Log writes `x = 2^k*r` with
`1 <= r < 2` and sums the series in `z=(r-1)/(r+1)`, whose positive tail is at most
`2*z^(2n+1)/((2n+1)*(1-z^2))`. Monotonicity combines endpoint enclosures for
interval arguments.

Pi is enclosed as `4*(atan(1/2)+atan(1/3))`, each alternating sum lying between
consecutive partial sums. Arctangent uses odd symmetry, reciprocal reduction about
`pi/2`, and angle subtraction about `pi/4` to keep its alternating argument at
most `1/2`. Monotonicity transfers the endpoint bounds to interval inputs.
Inverse sine uses twice the arctangent of the half-angle quotient. Dyadic bisection
encloses its principal square root, and the denominator stays positive at both
ends of the unit interval. Inverse cosine subtracts the inverse sine from `pi/2`.
Period reduction subtracts an exact integer multiple of
the enclosed `2*pi` and keeps its uncertainty in the reduced interval. Sine and
cosine Taylor polynomials through degree `2*n` have error at most
`abs(center)^(2*n+1)/(2*n+1)!`; results are intersected with `[-1,1]`, and wide
uncertainty returns that whole range.

### Affine relaxations

Exp convexity gives a secant upper bound and a rational line below the tangent at
any anchor; log concavity gives a chord lower bound and a tangent upper line. Each
relaxation holds on its stated domain. Sine, cosine and arctangent use an enclosed value and
derivative at the anchor. Their second derivative has magnitude at most one, so
the squared maximum distance to the interval endpoints, divided by two, bounds
the Taylor remainder. The derivative interval contributes a separate error for
each direction away from the anchor.

### Refinement and resources

The caller chooses the series term count; refinement can stop without deciding a
relation. Each arithmetic owner keeps cumulative work, polls cancellation and
declines without a partial result at its work or rational bit cap. Consumers
translate incomplete work into unknown.

## Exact analytic real coordinates

`arithmetic.real` keeps authoritative real expressions beyond algebraic scalars by
combining the [polynomial kernel](#exact-polynomial-and-algebraic-arithmetic) with
[transcendental enclosures](#certified-transcendental-enclosures). It owns values
and operations; the source service owns formula truth and publication.

### Values and identity

`ExactRealValue` captures an immutable `ExactRealExpression`: algebraic leaves, pi,
circular, exponential, logarithmic and logistic applications, sums, products and integer powers.
Log requires a certified positive argument. Inverse sine and cosine require a
certified unit-interval argument. Recognized identities include inverse pairs, zero
special values, rational multiples of pi, symbolic cancellation and
`sin(x)^2+cos(x)^2`. Comparison uses exact algebraic checks and identities first.
Matching strictly monotone applications compare their arguments in the function's
order before enclosure refinement. An inverse circular comparison with zero
uses the argument that gives zero. Overlapping enclosures give no verdict.

### Source and publication boundary

`arithmetic.json.ExactRealJson` reads and writes these closed values directly. Rational
leaves are fraction strings; `root` selects a one-based distinct real root using
rational polynomial coefficients in ascending order. Structured `pi`, `exp`, `log`,
`sin`, `cos`, `atan`, `asin`, `acos`, `logistic`, `add`, `multiply` and `power` nodes retain exact expression authority.
Decoding checks root selection and function domains. Display approximations and
isolating intervals are not part of the interchange identity. The same package owns
the integer, rational and exact-real serializers that factor codecs and problem
documents share, and depends on neither. In binary problem documents, exact-real values
are typed operations in operand-first order. Dense and sparse algebraic leaves retain
their coefficients and root index. `solver.Sample.exactRealValue` reads a
sample coordinate, widening binary64 only when no exact value was captured.

`ExactRealEquality` pins a native real column to one of these values. Algebraic
equalities have polynomial encodings with strict isolating bounds. Symbolic pins
select exact function completion over the other factors' complete polynomial
encodings and the original column declarations. Unsupported encodings or objective
operations retain unknown. `SourceStrategy.solveSample` publishes the native typed
witness without parsing symbolic expression text.

`Problem.checkExactRealSample` checks a captured witness against the complete native
encodings and original declarations; unavailable encodings, undecided comparisons
and exhausted allowances withhold a verdict. `ExactRealValue.approximate` supplies
a separate bounded numerical view for display and learning features. Neither that
view nor a consumer's rounded feature vector has witness authority.

Only an original-source check turns these values into a witness: a symbolic value
describes one coordinate, not that a formula holds. `Sample.symbolicReals` captures
the expressions beside rational and algebraic coordinates, and replacing an
approximate coordinate discards their exact metadata. A rational-only objective
evaluator refuses a nonrational symbolic coordinate. `TranscendentalAssignment`
exposes the expressions through `OpenTheoryAssignment`, and published values
outlive the invocation that checked them.

## Numerical dependencies

Klause owns LU, reach, pivot policy, Forrest–Tomlin updates, arithmetic admission,
scratch lifetime, the norm over sparse indexed workspace storage, and the workspace
scatter, gather and pivot-candidate slices in `util.SparseSlices`. Koblas supplies
validated CSC containers, structural transposes, vector/indexed kernels and the norm
of a dense indexed vector; Kumulant supplies online statistics and adaptive bandits.
Eignex Util supplies primitive collections, array algorithms, exact integer and
rational primitives, signed integer division, checked and saturating arithmetic, and
synchronous locks. Checked Long operations provide throwing and nullable results;
solver paths use nullable results when overflow declines a deduction. These
dependencies do not select models, routes or result semantics.

The [root build](../build.gradle.kts) pins immutable timestamps for KMP roots and
platform modules. Modules consuming Kumulant declare strict Koblas constraints at
their dependency roots, overriding transitive pins and preserving publication
constraints. Root timestamps alone are insufficient because Gradle metadata redirects
to platform snapshots. Concrete versions belong to the build.

### Consumer contracts

| Consumer | Integration contract |
|---|---|
| `simplex.basis` | Zero-based sorted unique CSC, owned factor copies, explicit stored zeros, retained permutations and fixed-dimension ownership. Workspace scatter fuses index access with unchecked arithmetic under private unique-touch membership, and solves and updates check finiteness once on their result. Forrest–Tomlin row transforms are Koblas sparse dot products over the workspace. Dense LU uses windowed GER in owner-local buffers and publishes factor transposes through Koblas; arithmetic guards and failed-attempt work stay in Klause. |
| `util.SparseSlices` | Validated slice workflows shared by the LP engine and basis: windows, indices and overlap are checked before mutation. |
| `lp.engine` | Selected-column pricing reads the current owned CSC through a column view's dot product; column updates use indexed kernels. Scaling and refinement keep guarded powers of two and exact accumulation. No dense vendor Level 2/3 call is required. |

Unchecked reductions may reassociate or fuse arithmetic according to the selected
implementation, so Klause does not use vendor `iamax` to choose pivots. Exact proof
checks, work and cancellation budgets remain solver responsibilities. The dense
panel's rank-one `ger` update on a borrowed matrix view always uses portable
kernels, with Klause's finite check after each call.

### Runtime support

JVM launchers and Gradle execution tasks enable `jdk.incubator.vector` and
`--enable-native-access=ALL-UNNAMED`. `-Pkoblas.noSimd=true` omits the module for portable-kernel
verification. Embedded JVM callers supply these runtime options themselves.

Koblas selects one platform composition with portable kernels; eligible dense calls
can use an installed host library (oneMKL or AOCL on Linux x64, ArmPL or OpenBLAS on
Linux arm64, Accelerate on macOS), with LP64 integers and one thread per call.
`koblas.vendor` exposes the resolved library. Klause bundles no vendor payload.

---

Previous: [21. Simplex and LP certification](21-lp-engine.md) · [Contents](README.md) · Next: [23. Library API](23-api.md)
