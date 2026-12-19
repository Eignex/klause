# 5. LP, MPS and SMT-LIB

LP and MPS describe linear and mixed-integer programs with decimal coefficients.
SMT-LIB describes formulas over exact, potentially unbounded arithmetic. Each
captures a source interpretation independently of the execution representation.

## Reading LP files

`Lp.parse` captures the affine objective, linear rows, ranged rows, indicators,
column bounds and integer declarations in a `LinearSourceProblem`. Terms and
rows may span lines. An indicator holds when its binary column equals its stated
value. A general integer bounded to the set `{0, 1}` can serve as the binary
guard. General integers and continuous columns default to zero lower bounds
and open upper bounds. The LP format uses explicit infinity tokens for open bounds.

The CLI selects the reader for `.lp` or `--format lp`. LP and MPS use the same
linear source pipeline for lowering, numerical deductions and witness checks. LP
retains written decimals at zero tolerance and reads binary64 literals at positive
tolerance. The LP reader reports unsupported sections and expressions as input
errors. The LP front end declares no MPS magnitude conventions.
Binary columns keep their exact two-value domain under either policy. LP
row-scale metadata uses zero-based source row indices so repeated labels retain
separate exponents.

LP objectives and constraint rows can contain bracketed products and squares.
The `/ 2` following each objective block halves its coefficients. Constraint
blocks use the coefficients as written and may appear in ranged rows. In a
ranged row, keep the first middle term's coefficient and column on one line.
Quadratic columns use shared product coordinates. Exact LP and MPS lowering
substitutes declaration singletons directly into quadratic activities before
allocating products. A fixed operand scales the other. Two fixed operands or a
fixed zero contribute a constant to the objective or shift the row sides.
Numerical source bands apply to original row sides and declarations before
the product links are installed.

LP and MPS capture SOS weights in ascending order, with unweighted MPS sets
using member order. An SOS1 permits one
nonzero member, and an SOS2 permits two adjacent nonzero members. The shared
lowering selects a window and fixes its inactive members through indicators.
Semi-continuous declarations use one selector to admit zero or activate the
stated range. At positive tolerance the open float route uses source bands for
the rows and declarations in each region. The inactive range uses absolute
slack, and the active endpoints use their absolute or relative bound slack.
When a boundary point fails the original-source check, an interior float query
can supply a witness while the original query supplies the objective bound.
Source witnesses use the original coordinates and omit selectors.

General constraints in LP or the MPS `GENCONS` section can state a minimum,
maximum, absolute value, zero norm, one-norm, infinity norm, conjunction or disjunction. Extrema
share the envelope and selector lowering used for real arithmetic. Conjunctions
and disjunctions impose binary declarations and use exact integer relations.
Extrema and the one-norm allow absolute slack or relative slack proportional
to the sum of the magnitudes of the reported result and the expected value.
Relative tolerance selects a linear band around the expected value. The
one-norm sums auxiliary absolute values before applying its source tolerance.
The zero norm counts coordinates whose values differ from zero and applies the
same band to the count. With zero absolute tolerance, an operand whose bounds
are both zero contributes zero to the count.
Numerical zero norms use the source bands for rows and declarations and the
enabled count-value band. The open float query searches the strict sign regions.
All-integer sources can use the finite route. Witness checks use the original
source.

Piecewise-linear general constraints use one branch per segment and preserve
extrapolation beyond the outer points. Repeated interior breakpoints admit each
stated ordinate at the common input. Graphs with implicit extrapolation require
distinct endpoints in the first and last pairs. An LP `Pwl` section states its
outer slopes explicitly and admits steps at its outer breakpoints.
Each finite segment endpoint uses tolerance scaled by its magnitude. The graph
value uses the same absolute or relative band as an extremum.

Numerical polynomial functions, fixed rational powers, Euclidean norms, exponential,
logarithmic and trigonometric functions use the shared spatial completion. The result tolerance
compares the declared result with the evaluated function. Fractional powers
impose a nonnegative base and link the principal value through hard product
relations. Short dyadic fractions share a ladder of square roots, and their
negative powers add a reciprocal link that excludes zero. Power declarations
with bounded bases and wide binary64 exponents use the exponential of the
captured exponent times the natural logarithm of the base. A positive exponent
also admits the zero base with result zero. Finite working input bands give
outward graph bounds. The power witness checker uses the captured exponent to
compare the original base with the endpoints of the admissible result band.
A numerical witness proposal for a logarithmic power evaluates the power or its
inverse in the original coordinates and checks the resulting source point.
A Euclidean norm
links a nonnegative coordinate to the sum of input squares before applying
the result band. Witness checks compare the sum of squares with the squared
endpoints of the admissible intervals. A rejected numerical candidate can
move a real result toward its working function value and qualify the new
point against the original source.
The exponential uses a private image coordinate and outward graph bounds.
Its source checker applies the result band to an enclosure at the reported
argument. A witness proposal can move a real argument using the result's
logarithm and qualify the resulting point against the original source.
A logarithm reverses the exponential link with a strictly positive input. Its
source checker applies the result band in logarithm units.
An exponential with a stated base scales its exponent by the natural logarithm
of that base. A stated-base logarithm divides by the same scale. Base one gives
a constant exponential and is outside the logarithm's base domain.
The logistic graph normalizes two nonpositive exponentials. Its denominator
is at least one, and its tolerance applies in the original result units.
The operand's declaration also bounds its monotone image.
Sine and cosine account for extrema inside the argument interval. A tangent
interval that can cross a pole leaves its image open. Point checks apply the
function's tolerance in the original result units.
Exact general functions, including Euclidean norms, use the
[real-function theory](19-nonlinear-arithmetic.md#transcendental-real-arithmetic).
The shared function source retains the ordinary LP or MPS factor view.
Euclidean norm enforces its squared equality
and a nonnegative result. The CLI reports `UNKNOWN` under positive feasibility
tolerance for functions outside the numerical quadratic lifting. Explicit
requests for a piecewise function approximation are rejected.

An `NL` general constraint binds a result column to an expression tree.
LP writes each node as a parenthesized opcode, datum and parent index. MPS
writes the same fields as node records after the result column. Trees retain
pre-order operand order and validate the shape and arity before lowering.
Division and logarithm apply their implicit source domains before the result
band. Exact execution keeps private quotient and power coordinates in the
factor view. Numerical execution bounds the expression through the float
spatial graph and checks its value at the reported source coordinates.
The LP `Nonlinear Objective` and MPS `NLOBJ` sections add a tree to the
ordinary objective. The LP `Nonlinear Constraints` and MPS `NLCONS` sections
compare each tree with a scalar row side. Numerical tolerance applies to the
evaluated row sides. The expression's domain restrictions remain hard.
A declaration supplies a constant inside a `POW` operand when its effective
bounds admit exactly one value. Numerical capture applies each declaration
side's feasibility slack before intersecting with the column's integer or
binary domain. A semi-range declaration considers both its inactive band and
its active interval. The union must admit exactly one value.
A base of one gives a constant power with the exponent's domain restrictions.
Numerical constant objective expressions contribute to the objective offset.
An affine MIP source with no remaining graph definitions or domain predicates
uses the ordinary linear source pipeline.

## Reading MPS files

`Mps.parse` reads the standard sections: `NAME`, `OBJSENSE`, `ROWS`, `COLUMNS`,
`RHS`, `RANGES`, `BOUNDS`, `INDICATORS`, `SOS`, `GENCONS`, `QUADOBJ`, `QMATRIX`, `QCMATRIX`,
`NLOBJ`, `NLCONS` and `ENDATA`. Fields are whitespace
separated, so fixed-column files whose names contain spaces are not supported.
Row types are `N`, `L`, `G` and `E`; the first `N` row is the objective and later
free rows are ignored. `LAZYCONS` rows are ordinary constraints, `USERCUTS` are
skipped, and anything after `ENDATA` is ignored.

Columns between `'MARKER'` `INTORG` and `INTEND` lines are integers. `BOUNDS` accepts
`UP`, `LO`, `FX`, `FR`, `MI`, `PL`, `BV`, `UI`, `LI`, `SC` and `SI`. The latter two
declare semi-continuous and semi-integer ranges with an active lower bound of
one when omitted. `INDICATORS` lines read
`IF <row> <column> <0|1>`: the row holds when the integer column takes that value and
is free at every other value of a wider column. The trigger must equal zero or one as
an exact rational, and a continuous column is malformed.
`Mps.parse` resolves feasibility tolerance from its optional `SemanticOverrides`.
At zero tolerance it keeps written decimals beside the editable binary64 values.
Duplicate entries and ranges use exact decimal arithmetic, and a nonzero decimal
with a scale beyond 10^5 in magnitude is rejected. With positive tolerance it
keeps only the binary64 values, so a nonzero literal can round to zero. Duplicate
entries sum the rounded inputs before rounding the sum once. An infinite
coefficient sum or indeterminate range raises
`MpsFormatException` in this mode. A literal coefficient must project to a finite
binary64 value. A bound or row side may exceed binary64 and project to an infinity
marker.

The CLI recognizes `.mps` and `.qps` files. `QUADOBJ` describes one triangle
of the objective matrix, while `QMATRIX`
requires both sides of each off-diagonal entry. Both sections apply a factor of
one half to the matrix form. When both objective encodings occur, each matrix is
validated separately. Numerical capture rounds the combined entries once and
checks their symmetry. `QCMATRIX` names a
constraint and requires a symmetric matrix with no half multiplier. Constraint
magnitude thresholds apply to each combined algebraic coefficient. The quadratic
expression is added to the linear row in `COLUMNS`. `MpsModel.toProblem` links
shared product coordinates to their operands for exact execution.
`MpsModel.toQuadraticSourceProblem` captures the
original rows and objective for a numerical source attachment. Its spatial
relaxation widens the original sides before linking products and evaluates each
incumbent in the original coordinates. Generated product and objective links
carry no additional source slack.

## Reading AMPL NL files

`AmplNl.parse` captures ASCII and IEEE binary `b`, `z` and `h` NL models,
including the uppercase variants. The header partitions
declaration-order coordinates by type. Bounds come from the variable and row
bound records, and a row body or objective combines an expression graph with
its sparse linear terms. Jacobian entries can carry explicit positions when
the column counts are absent. Exact nonlinear objectives discard zero gradient
coefficients after validating the gradient records. Initial guesses and advisory
suffixes are read without changing the model. The CLI uses ordinal column names
and selects the reader by `.nl` or `--format nl`.

Affine sources use the linear source pipeline. Polynomial bodies, logical
constraints, common expressions, piecewise-linear terms and complementarity use the
canonical polynomial source. Complementarity at coincident variable bounds
accepts either sign of the algebraic body while keeping its domain active.
Square root uses a nonnegative coordinate whose square equals its
operand. Exponential, logarithmic, trigonometric and hyperbolic functions supported
by the real-function theory capture the same expression graph. An evaluated quotient
links a private coordinate to its numerator and nonzero denominator. A negative
fixed integer power takes the reciprocal of the corresponding positive power.
A fixed fractional exponent uses a principal real root. A variable exponent on
a positive constant base uses the exponential of the exponent times the
logarithm of the base. Conditionals and
short-circuit logical operations guard the domains of their unevaluated operands.
Inverse hyperbolic functions use logarithms and principal square roots with their
source domains. Arctangent uses the principal real branch over all real inputs.
Exact two-argument arctangent uses the signs of both operands and selects the
axis values directly. ASCII and IEEE binary values retain a written zero's sign
for this branch selection, including through common expressions and selected branches.
The reader rejects a branch-sensitive use when it cannot capture the zero sign.
Inverse sine and cosine use their principal branches on the closed unit interval.
Exact logistic retains its strictly increasing function of the operand.
An improvement beyond a checked logistic objective value can be tested in the
operand's order. The original expression still determines the reported objective.
Direct exact inverse hyperbolic sine and tangent objectives also test strict
improvement in the operand's order. Inverse hyperbolic tangent is strictly
increasing on its open domain `(-1, 1)`. The original principal-root or quotient
and logarithm graph determines the checked value. An endpoint proposal can
reconstruct the graph's private coordinates before checking the source domains.
Free algebraic rows impose no domain constraints.
Function objectives use a private real coordinate linked to the source expression.
Exact optimization carries the evaluated value through the strict cutoff and
reports algebraic and symbolic objective values in original units.
Binary floating-point values retain their encoded precision in either byte order.
The `z` and `h` encodings use 16-bit operation codes. The `h` reader checks its
64-bit coordinate indices and dimensions against the model's representable range.
With a positive feasibility tolerance, polynomial expressions, quotients,
principal square roots, exponential and logarithmic expressions, extrema, complementarity and common definitions use
shared quadratic lifting and float LP decisions. An evaluated quotient
introduces a hard reciprocal relation that excludes a zero divisor. Minimum,
maximum, absolute value and
the positive part of a difference use hard extremum links. Piecewise-linear
terms use those links and keep their zero anchor. Source row sides receive
the configured tolerance. Witness checks evaluate the hard definitions from
the reported variables and check the original rows and objective. Complementarity chooses
an active variable bound with the corresponding body sign or a zero body.
It uses the declaration tolerance at an endpoint and checks the body in its
own units. For absolute-tolerance satisfaction, a refused float point at a fixed discrete
leaf can trigger an interior query over the declaration and row bands with the
same complementarity guards and hard graph links. The original source check qualifies the proposal.
Logical rows use reified comparisons and Boolean clauses. Logical truth
uses the original operands without feasibility slack. Counting and numeric
conditionals use hard selection links. A conditional or short-circuited quotient
selects its original divisor only under the operand's evaluation guard and uses a
unit divisor outside it. A guarded square root selects the original radicand only
when evaluated and uses zero elsewhere. The source checker evaluates the same
guards, retains algebraic intermediates, and can report an algebraic objective.
Exponential and logarithmic expressions use a hard image link in opposite
directions. An inactive logarithm uses a unit argument. A base-ten logarithm
divides by the natural logarithm of ten. Source checks can retain symbolic
intermediates and report a symbolic objective.
The exponential and logarithm links also express powers with a positive fixed
base, hyperbolic sine and cosine, hyperbolic tangent, and logistic. Numerical
hyperbolic tangent and logistic evaluate a nonpositive exponent over the
operand's magnitude and use the operand's sign to select the result.
Numerical inverse hyperbolic sine and cosine scale their principal square
roots to keep the radicands finite, and cosine includes the endpoint one.
Inverse hyperbolic tangent requires both logarithm arguments to be positive.
An inactive domain predicate is free.
Circular functions use shared spatial image links. Inverse sine and cosine
retain their closed unit argument domain under the same evaluation guards.
Two-argument arctangent bounds the principal angle in its two-operand box and
retains the input zero signs at the cut. Its source check evaluates the angle
from both reported operands.
Other analytic functions and partial domains require zero feasibility tolerance.
Unsupported operations and suffixes are input errors.

## Declared policy

`MpsModel.semantics` captures source defaults and declares `DECIMAL_LITERALS` for a
zero-tolerance parse or `BINARY64_LITERALS` for a positive-tolerance parse.
Programmatic models read supplied doubles as exact binary64 literals. Float
interpretation and optional-value overrides do not apply to MPS.

Wholly unranged integer columns default to `[0,1]` and wholly unranged real columns
to `[0,+infinity)`; overrides replace either endpoint independently. A column with
any explicit `BOUNDS` record keeps its complete source range. Lowering and source
validation share one captured declaration snapshot, and results under replaced
defaults identify that effective scope rather than claiming the file's own
defaults.

MPS has no infinity token, so `SourceMagnitudes` declares the marker: a parsed bound or
row side of magnitude 10^20 or more is absent. Bounds supplied as doubles on a
programmatic model are kept literally. The same policy carries two constraint
coefficient thresholds: an entry of magnitude at most `smallCoefficient` (10^-16)
leaves its row, and one of magnitude at least `largeCoefficient` (10^100) raises
`MpsLoweringException`. Duplicate entries are summed first, and objective
coefficients are read as written. The CLI reports how many entries were dropped and
names the flag that keeps them. The coefficient thresholds are numerical policy:
a zero feasibility tolerance, including `--exact`, switches them off unless the
caller sets its own. All three apply when the linear source is captured, so every
execution of one source reads the same rows.

MPS defaults to `SourceTolerance(absolute=1/10000000)`: an absolute slack with no
relative component. Each component can be replaced independently. Zero in both requires
exact checks and certificates, including exact finite LP certification. A positive
component selects numerical finite LP deductions and never reverts to exact ones; what
they leave undecided is `UNKNOWN`, which `--exact` decides on a rerun. A requested
tolerance envelope certifies deductions exactly over its widened model. MPS also declares
`OptimalityTolerance(absolute=1/10000000, relative=1/10000)`. Its absolute floor
is a separate constant equal to the default absolute slack, the amount by which an
accepted point is already uncertain; replacing the feasibility slack does not move
it. An exact feasibility tolerance, including `--exact`, makes the gap zero.
The CLI captures one
[linear source snapshot](#source-correspondence) and registers it with the common
invocation, which owns preparation, validation and result qualification. Slack and
rendered objectives stay in source units when working rows are scaled.

## Source correspondence

An edited `MpsModel.copy` transfers row and column provenance from the first matching
reference in the original lists. A retained coefficient keeps its exact value while its
binary64 bits match the captured projection. Replacement entries use their supplied doubles.

`MpsModel.toLinearSourceProblem` uses the parse overrides by default. A caller can
supply a new set of overrides for the same storage mode. Changing between zero
and positive tolerance requires reparsing. Capture builds rational declarations,
row sides, source terms, integer indicators and the
affine objective before engine normalization. `LinearSourceProblem.checkMpsWitness` checks points against it with the
shared validator, and `toleranceQualification` qualifies its tolerance. `toProblem`
delegates to the shared linear lowerer once and builds no engine matrices itself.

The lowered LP may restate continuous coefficients in binary64, and `sourceExact`
records whether that representation corresponds exactly. The shared lowerer proves
integral affine definitions from unconditional equalities over bounded integers and
gives such continuous columns finite integer backings; fractional and guarded
definitions stay continuous. Source execution keeps these columns continuous when
positive MPS tolerance can relax their definitions. The mapping preserves column
names, witness values and objective units. Zero-tolerance parsing retains written integer
coefficients and bounds beyond the consecutive-integer range of binary64.

Under zero feasibility tolerance, `toProblem` keeps parsed decimals in exact
`Linear` rows, clearing denominators without rounding. Real bounds become exact
rows and integer columns keep integrality. Indicator rows lower to implied `Linear`
rows over Boolean literals, lowering binary indicator columns directly to Booleans
and channeling non-binary indicator columns through inequality reifications; numerical rows
enabled by a Boolean pin retain that premise, so retraction removes their authority.
Objectives over integer backings use an exact positive multiplier when it fits, and
an auxiliary equality otherwise; rendering
undoes either exactly.
Wide coefficients admit exact positive row normalization for the numerical LP.
Rows in the automatically widened integer model have an exact finite check and
can stay in the model when their optional LP projection is unavailable. A
component that requires an unavailable LP projection remains unavailable. Under
zero feasibility tolerance, complete and mixed execution retain exact checks for
independent components whose rows admit projection. Feasibility connectivity
excludes the auxiliary objective definition. A refutation settles the conjunction,
while component satisfaction leaves the unavailable remainder undecided. Positive
tolerance requires source-wide coverage for a refutation. MPS source preparation
checks a row with no nonzero terms at zero activity and magnitude under its source
tolerance. With absolute tolerance alone, this also applies to rows whose terms
cancel. A side that excludes zero remains an explicit contradiction under the
original guard.
Under positive tolerance, MPS takes
[open linear branch-and-bound](18-linear-arithmetic.md#numerical-open-linear-search)
when bound closure leaves an integer side open.

## Tolerance publication

Witness checks use exact rational arithmetic on the captured source numbers. Zero
tolerance uses the written decimals. Positive tolerance checks the retained
binary64 numbers as exact dyadic rationals, including when a binary64 product or
sum would overflow. Row `r` permits
`max(absolute * 2^-p(r), relative * max(abs(bound), sum(abs(a(i) * x(i)))))` and
column bounds `max(absolute, relative * abs(bound))`; integrality stays exact.
`p(r)` is the power-of-two exponent the LP engine's
[equilibration](21-lp-engine.md) kernel, with the engine's passes and no-scaling
window, gives row `r` of the source as written, and the absolute tolerance applies to
the scaled row `2^p(r) a·x`. The engine equilibrates its own working model, whose
presolved rows, cuts and auxiliary columns can take other exponents. Each source fixes
its exponents once from its coefficients, under the budget of the first reader that
needs them, and a matrix whose nonzero magnitudes lie in `[0.2, 5]` or that holds a
non-finite coefficient keeps every `p(r) = 0`. Witness acceptance, nominal-equivalence
qualification, the absolute-tolerance envelope and leaf search rows read the source's
exponents. Qualification owns sparse arrays of source columns and exact coefficients
in authored order, keeping repeated columns separate for relative slack. LP
relaxation rows, source and derived, carry no tolerance of their own: the
float LP's feasibility tolerance on its equilibrated working rows serves as the row
tolerance. At a fixed discrete leaf, a numerical contradiction on the nominal model
can trigger [completion over the original absolute bands](20-linear-programming.md#leaf-completion).
For binary64 LP and MPS with only integer columns, source preparation widens the working
rows and bounds before exact integer propagation when nominal equivalence cannot be
established and relative tolerance is zero, and solves the widened model in the
numerical mode. For mixed sources under the same policy, integer declarations and
rows over integer columns apply their absolute slack before rounding to the lattice
used by presolve and finite propagation. Rows involving continuous columns use the
numerical LP. With a relative component, the working integer bounds use the slack
of each declared side. Row sides with discrete activity and magnitude retain the union of the fixed-slack
comparison and the comparison using the weighted sum of absolute coordinate values.
A single lattice threshold suffices when the permitted slack cannot change that
threshold over the declared ranges. Otherwise guarded comparisons retain the
activity-dependent side, using the fixed-slack comparison whenever it holds.
Signed magnitudes use exact discrete comparisons and retain open endpoints. Private
coordinates have a unique assignment for each discrete source point and are
excluded from the reported witness. Numerical LP decisions remain floating-point.
The absolute-tolerance envelope can also be requested explicitly,
also for MPS with continuous columns. A requested envelope retains open sides and
indicators, is solved exactly and uses exact completion without adding another slack.
Its native accepted-set bounds have scope `absolute-tolerance-envelope`; nominal
source bounds keep their separate scope.
Under the default policy both reduce to the scaled absolute slack, which follows a
row's coefficients rather than its activity, so a row whose terms are large but cancel
is held to the same slack as any row of its coefficients; a relative component makes
the slack grow with the activity. `LinearSourceWitness.exact` records whether the
accepted point satisfies every row and bound without slack, and
`LinearSourceWitness.violation` is its largest miss in source units. Cancellation
withholds the point.

A tolerance witness prints `c MPS source tolerance witness` and `c sourceViolation=`.
A numerical witness with zero violation says so in its witness comment.
When a row it misses by more than the absolute tolerance has a nonzero exponent, it
also prints `c feasibilityRowScale=` with schema `mps-row-scale-v1`, base 2 and the
nonzero exponents of exactly those rows, by row name, from
`LinearSourceWitness.scaledRowExponents`; otherwise it prints no such line. A row
absent from the line reads the absolute tolerance as written. A violation above the absolute
tolerance adds a `c warning:` line naming what admits it: a row's equilibrated scale,
or under a relative component either one. The warning never withholds the point or
the verdict, and `c numericalSemantics=` keeps its key set.

Rendering prints the checked witness's coordinates as they are.

With positive feasibility tolerance, completed native optimization and refutation
report `OPTIMUM FOUND` and `UNSATISFIABLE` under numerical certification policy.
A nominal leaf contradiction under the absolute policy needs the original-source
band check where nominal equivalence has not been established.
The final optimizing point must pass original-source checks and the native
terminal must cover the unrestricted model. The native optimal point's source
objective must agree with the native optimal value within the optimality gap,
scaled by its objective term magnitudes, so two evaluations of one optimum that
differ by rounding still report the optimum. A different accepted point that
improves on it must agree with the native value within the feasibility slack; when
it does not, the result prints `SATISFIABLE` with that point as the incumbent. An
objective over integer columns alone is evaluated exactly on both sides and must
agree exactly. A zero gap does not make a float-certified leaf optimum exact: that
certificate keeps its own fixed float tolerance. Interrupted search, rejected
terminal witnesses and restricted acceptance filters cannot supply these native
completion claims.

A positive gap also ends finite optimization, as described under
[search termination](09-search.md#optimality-gap). The finite route maps it onto the
working objective through the source objective scale and the presolve objective
adjustment, and applies it only to a model with a discrete coordinate, whose search
has nodes to bound. A native optimum within the gap carries its proved bound, and
the source outcome reports it optimal only when that bound, in original units,
closes the gap of the reported source point; `LinearSourceOutcome.gapBound` keeps
the bound, and `nativeGapBound` keeps a native gap optimum's bound whether or not the
source confirms it. Such a result prints `OPTIMUM FOUND`, `optimizationStatus=gap-optimum`
and the bound as `objectiveBoundDirection`, `objectiveBound` and
`objectiveBoundStrict=false`; an unconfirmed native gap optimum prints its scoped
native status as `gap-optimum`. A gap optimum states only what the run proved, so it
may also be exact. Numerical open linear and polynomial search use float LP bounds
to close the gap. Exact theories close their bounds with source certification.

`optimizationStatus=tolerance-optimum` identifies numerical optimality. An exact
point alone does not establish an exact optimum. `attained-optimum` requires an
exact source bound attained by the point, including an independently checked bound
over the accepted set; a native finite optimum supplies one only under exact LP
certification. `LinearSourceOutcome.numericalClaims` records whether terminal statuses
use numerical tolerance policy, and output identifies that scope.

Zero tolerance, including `--exact`, requires exact original-source certification.
Native proof metadata retains its nominal-source or working-model scope when no
qualified claim is available. Objectives reflect the captured numeric authority and
stay in source units. Output identifies caller declaration scope in both modes.

`UNBOUNDED` requires a checked source recession proof under either policy. Under
zero tolerance a native unboundedness claim qualifies when the lowered model equals
the source exactly and the base point passes without slack. A native ray, from a
ray claim under either policy or from finite search under positive tolerance,
qualifies on its own when its base point passes the original-source checks under
the captured tolerance and the ray, read in the exact source coefficients,
strictly improves the objective, moves an integer column only by a whole step,
moves no indicator guard, moves no column towards a declared bound, and keeps the
slope of every unguarded row and every row whose indicator guard holds at the base
point on its bounded sides, whether or not that row is tight there. Such a ray
keeps every residual of the base point from growing, so the tail of its whole multiples
stays accepted. Under positive tolerance a row slope within the rounding of its
binary64 sum counts as level, as the engine read the row, both in the source check
and when finite search lifts the engine's float ray from a float base point. A ray
that fails the check leaves a feasible point without an unboundedness claim.

## Routing and result strength

MPS lowers its captured source to the same factor model other sources use and
takes the shared route; the linear source stays attached to qualify claims in
original units. Purely continuous sources use the finite LP lane with its
tolerance guarantee. Bounded integer sources keep finite search with numerical
completion, and numerical bound closure can prove missing integer sides. The
prepared plan keeps original declarations and objective direction separate from
derived bounds and the engine's minimized objective.

Open integer declarations keep their missing sides. At positive tolerance the
linear traversal uses float LP bounds and infeasibility. At zero tolerance the
exact linear theory supplies source certificates. Integer branching splits
fractional coordinates at their floor and isolates unresolved indicator values
when their rows are needed. Optimization needs coverage of every branch that
can improve its source-checked incumbent. An unbounded result requires a
source-checked base and an integrality-preserving improving ray.
Explicit LS and ALNS under exact semantics publish checked incumbents from
open neighborhoods.

Every candidate is checked against original rows, bounds, indicators and
integrality before publication, with its objective recomputed from original
numbers. A rejected final witness cannot promote an earlier point to an optimum,
and a source-inexact proposal supplies no refutation, bound or optimum authority.
See [PreparedLinearSource](../klause/src/commonMain/kotlin/com/eignex/klause/solver/pipeline/PreparedLinearSource.kt)
and [MpsMode](../klause-cli/src/commonMain/kotlin/com/eignex/klause/cli/MpsMode.kt).

Sequential mixed optimization pools over a linear source append bounded numerical
frontier and joint-repair workers; [portfolios](14-portfolio.md) defines their
admission and proof transport.

## SMT-LIB source semantics

The SMT-LIB frontend preserves declarations, formulas, names and objective direction.
Its literals are exact rationals and its integers and reals are open unless the
source or an applicable semantic override constrains them. Shared setup selects the
arithmetic mechanism.

### Supported models

`SmtLib.parse` returns one `SmtLibProblem` with a `SourceAttachment`, declared name
maps and the original objective and direction. Callers pass
`SmtLibProblem.source` to [source setup](23-api.md#source-setup), as the CLI does;
the frontend never classifies a source by the solver it will need. Interruption
throws `CancellationException` before any source is published.

The SMT-LIB 2.7 target is quantifier-free formulas over Boolean logic, exact
integer and real arithmetic, and fixed-size bitvectors. Formulas can mix these
sorts, including through `ubv_to_int`, `sbv_to_int` and `(_ int_to_bv m)`.
See the theory declarations for [Core](https://smt-lib.org/theories-Core.shtml),
[Reals_Ints](https://smt-lib.org/theories-Reals_Ints.shtml) and
[FixedSizeBitVectors](https://smt-lib.org/theories-FixedSizeBitVectors.shtml).
The target describes the source language. A solve can return `unknown` when
the admitted constraints exceed the available reasoning or execution budget.

Use `minimize` or `maximize` to specify one arithmetic objective. The supported
expressions include affine and quadratic forms, depending on the
admitted arithmetic fragment. The real-function extension provides unary
`exp`, `log`, `sin`, `cos` and the constant `pi`. Function constraints can
accompany an arithmetic objective. An objective containing a transcendental
function returns `unknown`. See [Results and objectives](#results-and-objectives).

`SmtLib.parse` accepts at most one `check-sat` or `check-sat-assuming` command and
one arithmetic objective (`minimize` or `maximize`). Boolean assumptions become
assertions for that single source. The parser accepts `get-model` and
`get-objectives` request markers. Interactive requests and repeated checks use
[command sessions](#command-sessions).

The frontend also has ground encodings for free sorts, uninterpreted functions
and extensional arrays, including nested arrays and arrays used as indexes or
function arguments and results. Datatype declarations, `match`, term quantifiers,
floating-point, string and regular-expression terms, and higher-order maps are
rejected. Real powers require nonnegative integer exponents.

### Bitvector lowering

Bitvector semantics follow SMT-LIB 2.7's
[FixedSizeBitVectors revision of 2025-09-09](https://smt-lib.org/theories-FixedSizeBitVectors.shtml)
and [QF_BV derived operators](https://smt-lib.org/logics-all.shtml#QF_BV).
Fixed-width bitvectors retain their declared positive width as Boolean coordinates,
with no machine-word packing. Bitwise operators, modular arithmetic, comparisons,
division, signed remainder and modulo, symbolic shifts and overflow predicates lower
to shared Boolean circuits. Concatenation, extraction, extension, repetition and
indexed rotations preserve the source bit order. Division by zero and shifts by at
least the word width retain the SMT-LIB values.

`ubv_to_int` and `sbv_to_int` use exact weighted Boolean sums; `(_ int_to_bv m)` channels
`x = unsigned(bits) + 2^width*k` with a fresh open integer quotient `k`. The source
integer remains open.
Private bits reconstruct width-correct source binary values, and an independent
arbitrary-precision evaluator checks each original bitvector operation against its
encoded inputs and output before a reconstructed model is published. Circuit width,
gate and work budgets stop admission cleanly, including constant-folded operations.

### Ground functions and type parameters

Free sort constructors, sort aliases and typed ground functions are resolved before
scalar lowering. Builtin rewrites preserve selected numeric ranks through composite
capture, including Real qualifications whose arguments are integer literals.
Definition arguments and results retain declared Real ranks with explicit
integer-to-real coercions, including later queries on the retained model.
Retained query evaluation records source result ranks in one typed traversal per
query or specialized definition body. A selected conditional branch retains
the common branch rank before enclosing polymorphic function lookup; lookup
selects the instantiated source rank before inspecting its fixed interpretation.
Each ground application receives a private result and typed argument coordinates.
Named coordinates at the selected source parameter rank are reused directly;
other arguments receive fresh typed captures. Congruence requires equal results
whenever evaluated arguments are equal, including exact arithmetic arguments.
The reducer can take representatives from an unconditional `distinct` assertion
for each free sort. When these representatives cover every application argument
and every representative tuple has an application, the reducer shares lookups
into those applications. A known table range can cover results used as later
arguments. Other ranks use pairwise congruence. Free sort identities have finite
representative domains and interpreted arithmetic domains remain open.
Model recipes restore original ranks, typed domain values, function entries and
total defaults while public scalar maps retain original scalar sorts.
Unobserved arguments share an observed result as the total default at the same
function rank; functions without applications receive a fresh typed result.

Admission exposes ground helper bodies before scalar compilation when arrays or
partial logarithm checks require it. The direct scalar lowering route evaluates each
lexical `let` binding and each `define-fun` argument once, reusing its compiled
value throughout the body.

Global sort parameters retain their universal source obligations. Necessary ground
instances can refute them; finite instance satisfaction alone supplies no SAT
certificate. Boolean schema tautologies admit interpretation-independent checking.
Pure free-function, equality and Boolean schemas also admit one shared Boolean
archetype transported to two distinguished values of each instantiated sort.
Definitions whose bodies contain type parameters absent from their
ranks carry universal coherence obligations even when unused. Uncertified schema
obligations withhold SAT and terminal claims through the source witness validator.

Reconstructed polymorphic models retain immutable family recipes. A later query
can instantiate an unobserved rank from the same chosen interpretation; known
ranks resolve their distinct private binding keys. Partial model output preserves
the source function name and concrete rank of every returned instance.

### Command sessions

`SmtLibSession` owns command-stream state separately from single-source admission.
It supports repeated `check-sat` and `check-sat-assuming` calls, `push`, `pop`,
`reset` and `reset-assertions`. Each check rebuilds one active assertion snapshot.
Assumptions last for that check only. Assertion levels scope declarations and definitions as well as assertions.
Global declarations enter the base signature in source order and survive stack
operations and `reset-assertions`; `reset`
restores the initial state, including options. `:print-success` defaults to false,
and model production must be enabled in start mode. `get-model` and `get-value`
read the same checked interpretation until the context changes. `get-assertions`
and `get-assignment` require their respective production options. Assignments
give the values of Boolean named terms. One arithmetic objective may be active
across the entire stack. `pop` removes an objective declared at a removed level,
and `reset-assertions` and `reset` clear the objective. The session responds
`unsupported` to `get-objectives`. Enabling optional proof,
core or unsat-assumption production also responds `unsupported`. Querying disabled
production is a protocol error. Unsupported standard options retain their specified
default in `get-option`.

Each command validates syntax, declaration order and expression sorts before it
changes the session. Protocol errors preserve the previous assertion context and
checked model. Preparation and normalization share the command's execution control;
interruption restores its context and a stopped query reports `unknown` without a model.
`get-assertions` preserves original annotations. Regular and
diagnostic channels route independently to stdout, stderr or append-file sinks;
switching destinations closes the previous owned sink, and reset restores both defaults.

Annotations normalize before typed capture. Closed `:named` subterms introduce
nullary definitions in postorder, while other metadata leaves the term unchanged.
The scope infers each named body's sort and registers its typed definition in one
operation; the containing command still validates its own lexical context.
Explicit binding entry and exit frames share counted lexical names, keeping live
scope storage linear in nested bindings; annotation and closedness walks charge
the same execution control. The annotation walk reuses list cursors; both walks carry
unbound atoms directly. The annotation walk also carries singleton binding names directly.
The typed scope walk reuses evaluation cursors across single-binding `let` values and
bodies, with continuations retaining the enclosing lexical scope.
Literal tokens are classified before canonical term-name lookup. Qualified
function names, sorts and indexes do not capture surrounding term binders.
`define-const` abbreviates a nullary `define-fun`. Named definitions share the
declaration lifetime, including names introduced by assumptions and value queries.

`reconstructSessionModel` captures owned scalar values, composite recipes, native
exact-real authorities and underspecified total-function tables while the checked
assignment remains available. Later `get-value` terms evaluate in that fixed
interpretation, including new polymorphic ranks. Evaluation shares the invocation
control; an unavailable certificate or exhausted representation reports an explicit
query error without replacing the retained model.

Recursive command-session definitions use necessary ground equations for
refutation. Initial instances use false or zero literals for Boolean, integer,
real and bitvector arguments. Other sorts use fresh constants. A satisfying
result requires either a total interpretation whose equations pass a counterexample
check, or a checked integer ranking that proves all recursive calls decrease for
arbitrary inputs, followed by evaluation of the source assertions.
Call collection expands parallel lets and tracks conditional guards throughout
definition bodies.
Ground evaluation uses an explicit work stack and a resource allowance; exhausted
work yields an inconclusive result and supplies no recursive completion claim.

### Declaration policy

`smtLibSemantics` declares exact rational literals, continuous reals and open
integer and real declarations. Endpoint overrides constrain every original
declaration of that sort, including unused ones; assertions remain additional
constraints, and an explicit open replacement never removes an asserted
inequality. Linear factors keep real endpoints as exact comparisons and snapshots
keep them as formula atoms. Tolerance, optimality-gap and absent-value overrides
are rejected.

### Lexical scope and refusals

Admission captures one typed source before choosing factor or exact-formula
lowering. Its iterative lexical walk interns terms by their resolved symbol,
argument identities and structured sort, retaining a shared graph independently
of either compiler. Sorts distinguish Boolean, integer, real, fixed-width words,
arrays and named sort applications; recognizing a sort does not admit an encoding
for its operators. Integer-to-real promotion is allowed; Boolean/numeric and real-to-integer
coercions are rejected. Logic declarations do not choose a representation. Quoted
and bare spellings of a symbol share one identity, and a negative numeral must be
written `(- n)`. A semicolon starts a line comment even when it directly follows a
bare token.

Structured sort equality, hashing and rendering use explicit work stacks. Frontend
interning and composite sort-key operations charge their current execution control
for structural work. A shared builtin result-sort helper keeps post-reduction
bookkeeping consistent through composite lowering, including qualified and indexed
operators and mixed numeric conditionals. Lexical scope, user ranks and source
well-sortedness remain owned by the typed admission walk.

Parallel `let` values read the enclosing scope. Typed nonrecursive `define-fun`
macros capture their definition scope and check argument sorts even for unused
arguments. Recursive definitions require the command-session path. Assertions see only the declarations visible
at their command. Compiler binding tables are discarded after lowering; the owned
typed source and original declaration order and spellings remain attached.

Reduction passes carry transformed commands, original declarations, named private
recipes and original-source checks together. Every pass and fallback shares the
same execution control, so representation changes do not reset an encoding
budget. Caller endpoint overrides apply only to original scalar declarations;
private reduction coordinates keep the bounds supplied by their encoding. Only
original zero-arity numeric declarations receive caller endpoint overrides;
numeric function results do not acquire universal bounds from that policy.

`SmtLibProblem.reconstructModel` reads retained scalar coordinates by name and
composes source-owned recipes into scalar, word, function and constructor values.
The CLI uses that surface for finite and open assignments and prints only original
bindings; public scalar name maps also exclude private encoding coordinates.
Composite reductions attach their source checks through the common source witness
validator, which checks library and CLI candidates before publication and final
claims. Reconstruction repeats those checks before rendering. The common pipeline
also checks scalar arithmetic witnesses against their captured source. Check work
uses the solving invocation's allowance, and interruption withholds the entire
reconstructed model and its terminal claim.
Source checks and rendering use the same exact-value formatter, including rational,
algebraic and symbolic coordinates carried by native assignments or samples.
Different exact terms can denote the same real; their text does not establish
mathematical equality or disequality.

### Ground arrays

After ground function exposure, arrays lower through read-over-write constraints,
index congruence and reified extensional equality. A top-level equality binding an unaliased declared base array to an acyclic
array term turns that base array into an alias directly. A reified comparison
between arrays that share a DAG dominator reduces directly to pointwise equality
at the store write indexes above that dominator without introducing a
disequality witness. Other reified comparisons carry a disequality witness that
follows one index path through nested arrays to distinct scalar values. Positive
equality, index congruence and base-array reads emit guarded read agreements;
reads that descend through nested store or conditional arrays become alias or
conditional array terms rather than introducing agreements. Reads propagate
downward through store, conditional and alias operands, skipping provably
distinct literal, constant-offset, concatenation, extension and unconditionally
asserted distinct index pairs; store write indexes and upward support links
enter closure only for arrays participating in an extensional agreement. Reads of base arrays enforce index congruence, which pointwise store and
conditional equations preserve; two-dimensional base arrays not participating in
an extensional agreement emit direct pairwise outer-and-inner index congruence
without cross-propagating unrelated inner reads. The encoding does not enumerate
a bitvector address space or assume that a free sort is infinite. Scalar indexes
and elements retain their source sorts and open bounds.

Reconstruction gives every base array a total finite-store interpretation, sharing one
typed default coordinate per element sort, and reconstructs store, conditional and
alias arrays functionally from their operands. Nested defaults and private arrays
introduced by other reductions participate in the same closure. Source checks
validate reads, stores, conditionals and equality through certified semantic value
comparison, including native algebraic real indexes. An unavailable comparison
withholds the witness. Model rendering uses store/constant-array terms; the
constant-array input extension is unsupported.
Polymorphic family queries instantiate unobserved array ranks as typed total
arrays, carrying the same semantic comparison and element-point interpretation.

### Linear and conditional lowering

Boolean lowering folds constants and literal identities in AND, OR and IFF, so
empty, duplicate and complementary operands keep their meaning without extra
gates. Comparison literals are shared within a parse only when their folded exact
rows agree completely.

Real and mixed comparisons retain exact `Linear` rows with exact coefficients,
strictness and Boolean reification, without frontend digit columns; numerical
projections may decline values they cannot represent. Integer-only rational
comparisons keep exact denominator-cleared thresholds.

Integer conditionals (`ite` and decision lists) retain native `Element` relations
over branch values when finite, sharing one choice index across wide digit columns.
A result with an open bound instead keeps guarded exact equalities to its branches.
Affine real conditionals retain real `Element`. Comparisons against a conditional
can lower to Boolean tests of its branches when the branch images are small, and
definitions no surviving constraint needs are dropped after a dependency fixpoint.
For up to eight Boolean inputs, a scalar defined by consistent, complete cases also
supplies a verified affine row beside the source factors.

The exact real component certifies difference fragments through the shared
[linear LP route](18-linear-arithmetic.md#linear-real-arithmetic).

### Integer division

Supported constant-divisor `div` and `mod` retain `DivMod` (using its wide affine
form beyond signed-word range), and supported absolute values retain `Abs`. Source
admission tries
these factor representations and exact polynomial capture before applying general
arithmetic reduction to an otherwise unrepresentable term.
The general reduction introduces open integer quotient and remainder coordinates.
A nonzero divisor requires the exact equation `a = b*q + r` and
`0 <= r < abs(b)`, including negative divisors. A zero divisor leaves the two
results independently unspecified; application congruence requires equal arguments
to give equal quotient values and equal remainder values. Real division similarly
requires `b*q = a` for nonzero `b` and retains total function consistency at zero.
No range for the operands or outputs is guessed.

`to_int` introduces an open integer coordinate `q` with `q <= x < q+1`, and
`is_int` compares the original value to that floor. The operands may be nonlinear.
Indexed divisibility uses the exact Euclidean remainder relation for any positive
numeral index. General arithmetic reduction expresses integer absolute values as a
sign conditional.

The standard integer operator `**` retains an integer output and its full integer
semantics. Zero exponents give one, including `0**0`; negative exponents give zero
except at bases one and minus one. Fixed negative exponents use integer conditions
on those two unit bases and retain the independent power witness check.
Positive exponents at other bases use the existing exact exponential and logarithm
expressions for the absolute magnitude,
with Euclidean parity controlling the sign. The logarithm's argument is positive
on every branch. The `^` extension keeps fixed nonnegative powers. Original
operation checks independently validate retained quotient, floor and power values
before a witness is published.
Arithmetic operands containing the partial logarithm extension retain their
conditional activation, including the auxiliary equations and original checks.
Mandatory constant equalities can substitute exact source coordinates before
arithmetic reduction; their original defining equalities remain in the encoded
source. Closed arithmetic and certified function enclosures simplify exact floors
without introducing a finite search window. Zero-division interpretations retain
the selected ground results and one total default for later fixed-model queries.
Constant substitution distinguishes lexical literals from quoted source names.
Rational recognition uses an explicit work stack and the containing execution
control for every node, including deeply nested negations and divisions.

### Polynomial source lowering

Bounded representable products keep `Product` in its integer (Int × Int),
mixed (Int × Real) or real (Real × Real) kind. Nonlinear lowering
first closes integer bounds from exact unconditional linear premises; compound
integer operands receive exact defining equalities, and bounded fixed powers above
one retain `Power`. Scalar multiplication stays linear. Refuted integer premises
retain an explicit contradiction for shared routing after full source validation;
they do not trigger nonlinear fallback. Open or overflowing integers keep typed arbitrary-precision
coordinates for [nonlinear integer execution](19-nonlinear-arithmetic.md), and finite
mixed products compose through [exact polynomial completion](19-nonlinear-arithmetic.md#shared-model-composition).
A source outside the factor representation keeps an exact expression snapshot with
its original names; the same attachment carries factor sources and the exact real,
integer-polynomial and function snapshots.

`ir.PolynomialExpression` retains exact rational leaves, source real identities,
sums, products and nonnegative integer powers, and `ir.PolynomialRealFormula` adds
Boolean structure over polynomial relations. Normalization belongs to the
polynomial kernel; structural equality describes the owned graph, not algebraic
equivalence. `VarRemap` preserves coefficients, relations and polarity, and
removing a referenced variable declines.

Numeric conditionals keep a selection relation with their guard and ordered
branches; `distinct` keeps its operands as `AllDifferent` (bare integer variables
or exact affine operands). Objectives keep affine metadata when representable,
exact quadratic metadata otherwise, and their whole expression for function
objectives.

`exp` is the real exponential, `log` the natural logarithm on strictly positive
arguments, and `sin` and `cos` use radians. Every atom must have defined terms, so
negation cannot make an invalid `log` term satisfiable, and domain obligations stay
inside their conditional branch. There is no delta or tolerance mode. Function
constraints run through traversal, LS, ALNS and portfolios with original-source
checks. Traversal can optimize a polynomial objective with a checked rational
value. See the
[transcendental theory](19-nonlinear-arithmetic.md#transcendental-real-arithmetic).

### Results and objectives

The CLI renders exact rational values, algebraic `(root-obj p k)` values and
symbolic function values in original coordinates; private auxiliaries are never
printed. Closed transcendental coordinates use `((_ klause-real exp) value)`,
`((_ klause-real log) value)`, `((_ klause-real sin) value)`,
`((_ klause-real cos) value)` and `((_ klause-real pi))`. These constructors have
fixed mathematical meanings independent of input helper names, and a decimal
approximation never replaces their authority.

Optimization emits `; objective=<value>` for each published incumbent and
`; optimizationStatus=<status>` at completion (the verdict, such as `optimal`,
`best-found` or `unbounded`), without needing `-s`; `sat` alone never claims
optimality. Incumbents stream as they are accepted, each with its complete model. Exact objectives print as
arbitrary-precision integers or reduced `numerator/denominator` text. Linear
integer optimization uses the complete theory route when its objective range
exceeds binary64's consecutive integers.

Linear and quadratic objectives report a separate `objectiveBound`, `objectiveBoundDirection`
and `objectiveBoundStrict` when a global bound is checked. An unattained boundary
reports `optimizationStatus=unattained-infimum` or `unattained-supremum` beside a
feasible incumbent, and is never printed as a model. Local search and ALNS report
`best-found`.

Open integers keep arbitrary-precision bounds, and a relaxation witness never
establishes integrality: shared search splits fractional integers at exact
thresholds. Strict real inequalities need an interior witness or an exact
strict-feasibility refutation. Budgets can leave a solve unknown.

---

Previous: [4. Finite formats and FlatZinc](04-finite-formats.md) · [Contents](README.md) · Next: [6. Sessions and resources](06-sessions.md)
