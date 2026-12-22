# 22. Exact arithmetic

Exact kernels certify arithmetic facts for source-aware callers. They own immutable
values, numerical certificates and private workspace; callers own formula truth,
strategy and publication. Kernels read no factors, finite domains or solver verdicts
and charge work to the explicitly bound execution owner.

Shared exact integer kernels support difference edges, lattice bounds, tableau
cuts, presolve and objective bounds. Their callers supply endpoint authority,
choose the arithmetic width and own cancellation and work charges.

`util.ArithmeticExecution` separates native work admission from cancellation
checkpoints. Nested arithmetic shares a cursor and settles spent work on entry,
allocation, suspension, callback handoff and exit. Arbitrary-precision primitives
remain cooperative between checkpoints. An interrupted operation publishes no
partial arithmetic result. Compatible retained operations keep their complete
checkpoints and cumulative costs. A work unit represents an explicitly charged
kernel operation, independent of polling cadence.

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

`QuadraticCandidates` uses floating penalty-gradient proposals to select active
rows. Those rows and the equality rows form an exact rational KKT system. Its
anchor still requires complete certificate checks.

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

Ordered multivariate remainder division retains irreducible terms and preserves
polynomial equality modulo the supplied divisors. Bareiss elimination computes
Sylvester determinants for resultants and principal subresultants. Prepared
cursors can suspend long operations, charging the same work as eager calls and
exposing only completed results.

### Rational roots and scalar identity

`RationalPolynomial` captures ascending rational coefficients. Euclidean gcd,
square-free decomposition and Sturm sequences isolate all distinct real roots;
nonpoint isolating intervals contain exactly one root, and point intervals certify
a rational root.

High-degree polynomials retain sparse coefficients across arithmetic and root
isolation. Prepared isolation can suspend with its private reduction state and
returns only a complete list of isolated roots.

`AlgebraicReal` is an owned read-only scalar: an ascending rational coefficient
list, a one-based index among the distinct real roots, and exact isolating bounds.
Defining polynomials need not be minimal. Comparison uses exact gcd and
common-root tests and interval separation, and sign evaluation refines intervals
until a nonzero sign is certified. Equal values with different defining
polynomials compare equal; object identity is not numerical equality. Exact JSON
root objects encode a high-degree definition as ascending nonzero `terms`, where
each entry pairs an exponent with its rational coefficient.

### Binary64 values of algebraic scalars

Correct round-to-nearest-even binary64 conversion refines algebraic isolating
intervals until the root belongs to one exact rounding cell. Signed zeros, ties
and overflow follow the binary64 rounding rule independently of the platform
conversion.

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
boundaries.

Exact interval separation supplies a sign where possible, with a bounded number of
refinements when a polynomial mixes independent roots. Overlapping zero
requires exact image construction or root comparison. Published polynomial images
can retain an expression in one owned algebraic root, which permits arithmetic and
comparison in their common field. The caller owns evaluation caches and work.

Specialization for CAD lifting substitutes earlier exact coordinates and trims
vanishing coefficients using exact sign. Rational coefficients use direct root
isolation. Correlated algebraic images and multi-coordinate irrational
specializations construct a shared primitive-element field when admitted by
caller limits, reusing lifted relations via back-substitution. The first subresultant
of a square-free root combination expresses both roots in that field with one modular
inverse, computed on integer coefficients. Refused specializations fall back to
individual coefficient elimination and candidate checking. Every
route returns all and only the distinct specialized real roots.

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
log requires a strictly positive lower endpoint. The
[exponential](https://dlmf.nist.gov/4.2.E19), [logarithmic](https://dlmf.nist.gov/4.6.E4),
[sine and cosine](https://dlmf.nist.gov/4.19) and
[arctangent](https://dlmf.nist.gov/4.24.E3) series are evaluated in rational
arithmetic; no floating constant or libm call has enclosure authority.

### Reduction and remainders

Argument reduction and certified series remainders enclose exp, log and circular
functions. The pi enclosure carries its uncertainty through circular period
reduction. Principal inverse functions enforce their defined domains. Uncertainty
can leave an entire function range.

### Affine relaxations

Convexity, concavity and derivative enclosures yield rational affine bounds on
stated argument intervals (or full domains for applicable supporting lines).
The model-facing function adapters use these bounds as scoped LP rows.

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
Matching strictly monotone applications compare their arguments in the function's order before enclosure refinement. Overlapping enclosures give no verdict.

### Source and publication boundary

`arithmetic.json.ExactRealJson` reads and writes these closed values directly. Rational
leaves are fraction strings; `root` selects a one-based distinct real root using
rational polynomial coefficients in ascending order. Structured `pi`, `exp`, `log`,
`sin`, `cos`, `atan`, `asin`, `acos`, `logistic`, `add`, `multiply` and `power` nodes retain exact expression authority.
Decoding preserves the exact expression structurally without isolating roots,
checking analytic domains or imposing an expression depth limit. Root isolation
and analytic domain certification run under the caller's preparation control in
`SourceSetup.prepare` (and on demand during sample checking or exact comparison),
so resource exhaustion declines cleanly as undecided rather than failing
deserialization. Display approximations and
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

Klause owns its LU, reach,
pivot policy, Forrest–Tomlin updates, arithmetic admission, scratch lifetime, dense
and sparse vector norms, and the workspace scatter, gather and pivot-candidate slices
in `util.SparseSlices`. Kumulant supplies online statistics and adaptive bandits.
Eignex Util supplies primitive collections, array algorithms, validated CSC storage
(`com.eignex.util.linalg.SparseMatrix`), exact integer and
rational primitives, signed integer division, checked and saturating arithmetic, and
synchronous locks. Checked Long operations provide throwing and nullable results;
solver paths use nullable results when overflow declines a deduction. These
dependencies do not select models, routes or result semantics.

The [root build](../build.gradle.kts) pins immutable timestamps for KMP roots and
platform modules. Root timestamps alone are insufficient because Gradle metadata
redirects to platform snapshots. Concrete versions belong to the build.

### Internal basis contracts

| Consumer | Integration contract |
|---|---|
| `simplex.basis` | Zero-based sorted unique CSC, private factor ownership, explicit stored zeros, retained permutations and fixed-dimension ownership. |
| `util.SparseSlices` | Validated slice workflows and unchecked private hot-path scatter/clear helpers shared by the LP engine and basis. |
| `lp.engine` | Pricing, factor updates and scatters share the current owned CSC. Scaling and refinement keep guarded powers of two and exact accumulation. |

---

Previous: [21. Simplex and LP certification](21-lp-engine.md) · [Contents](README.md) · Next: [23. Library API](23-api.md)
