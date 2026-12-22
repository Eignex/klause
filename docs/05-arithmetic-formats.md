# 5. LP, MPS and SMT-LIB

LP and MPS describe linear and mixed-integer programs with decimal coefficients.
SMT-LIB describes formulas over exact, potentially unbounded arithmetic. Each
captures a source interpretation independently of the execution representation.

## Reading LP files

`Lp.parse` captures the parsed affine objective, linear rows, ranged rows, indicators,
column bounds, integer declarations, ordered sets, general constraints, quadratic blocks
and expression trees in an immutable `LpModel` (`DeferredSource`) without sorting
weights, building piecewise segments or constructing solver rows. Lowering into a
`LinearSourceProblem`, `QuadraticSourceProblem`, `TranscendentalProblem` or exact factor
model runs during budgeted `SourceSetup.prepare` under the caller's `ExecutionControl`,
leaving the parsed `LpModel` reusable across interrupted or repeated preparations. Terms and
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
Exact lowering can fold declaration singletons. Numerical source bands apply
to the original rows and declarations before product links are installed.

LP and MPS share quadratic assembly, semi-range declarations and the mapping
from original columns to working coordinates. LP supplies terms by row index.
MPS resolves matrix names and applies its coefficient policy as each term is
visited. Both `LpModel` and `MpsModel` implement `DeferredSource`, so the CLI
passes the parsed model to `SourceAttachment` and `SourceSetup.prepare` runs
extension capture, quadratic assembly and exact or numerical lowering under the
caller's preparation control. Interrupted preparation publishes no partial model.

LP and MPS capture SOS weights in ascending order, with unweighted MPS sets
using member order. An SOS1 permits one
nonzero member, and an SOS2 permits two adjacent nonzero members. The shared
lowering preserves those alternatives and the active range of
semi-continuous and semi-integer declarations. At positive tolerance the open float route uses
source bands for rows and declarations in each region. The inactive range uses
absolute slack, and the active endpoints use their absolute or relative bound
slack. An interior float query can supply a checked witness at a numerical
boundary while the original query supplies the objective bound. Witnesses omit
private selectors.

General constraints in LP or the MPS `GENCONS` section can state a minimum,
maximum, absolute value, zero norm, one-norm, infinity norm, conjunction or disjunction. Extrema
share the envelope and selector lowering used for real arithmetic. Conjunctions
and disjunctions impose binary declarations and use exact integer relations.
Extrema and the one-norm allow absolute slack or relative slack proportional
to the sum of the magnitudes of the reported result and the expected value.
The zero norm counts coordinates whose values differ from zero and applies the
same band to the count. With zero absolute tolerance, an operand whose bounds
are both zero contributes zero to the count. Numerical zero norms search the
strict sign regions. All-integer sources can use the finite route.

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
relations. Negative fractional powers exclude zero. Positive powers admit zero
with result zero. Euclidean norms retain a nonnegative principal value. A
logarithm requires a strictly positive input. Base one gives a constant exponential
and is outside the logarithm's base domain. Numerical graph bounds and witness
proposals preserve source domains and acceptance in result units. A tangent
interval that may cross a pole leaves its image open.
Exact general functions, including Euclidean norms, use the
[real-function theory](19-nonlinear-arithmetic.md#transcendental-real-arithmetic).
The shared function source retains the ordinary LP or MPS factor view.
An indicator column keeps an integer coordinate for function arguments,
objectives and output. A separate Boolean literal activates its guarded rows.
Euclidean norm enforces its squared equality
and a nonnegative result. The CLI reports `UNKNOWN` under positive feasibility
tolerance for functions outside the numerical quadratic lifting. Explicit
requests for a piecewise function approximation are rejected.

An `NL` general constraint binds a result column to an expression tree.
LP writes each node as a parenthesized opcode, datum and parent index. MPS
writes the same fields as node records after the result column. Trees validate
shape and arity before lowering. Division and logarithm apply
their implicit source domains before the result band. Numerical execution bounds
the expression through the float spatial graph and checks its value at source
coordinates.
The LP `Nonlinear Objective` and MPS `NLOBJ` sections add a tree to the
ordinary objective. The LP `Nonlinear Constraints` and MPS `NLCONS` sections
compare each tree with a scalar row side. Numerical tolerance applies to the
evaluated row sides. The expression's domain restrictions remain hard.
A declaration supplies a constant inside a power operand only when its effective
range (including source slack and integrality) admits exactly one value. When
both base and exponent remain variable, `POW` lowers through
`exp(exponent * ln(base))` with the positive-base domain restriction
(`base > 0`, or `base = 0` with nonnegative exponent where `0^0 = 1`). A base of
one still retains the exponent's domain restrictions. Numerical constant
objective expressions contribute to the objective offset.
An affine MIP source with no remaining graph definitions or domain predicates
uses the ordinary linear source pipeline.

## Reading MPS files

`Mps.parse` reads the standard sections: `NAME`, `OBJSENSE`, `ROWS`, `COLUMNS`,
`RHS`, `RANGES`, `BOUNDS`, `INDICATORS`, `SOS`, `GENCONS`, `QUADOBJ`, `QMATRIX`, `QCMATRIX`,
`NLOBJ`, `NLCONS` and `ENDATA`. Fields are whitespace
separated, so fixed-column files whose names contain spaces are not supported.
Row types are `N`, `L`, `G` and `E`; the first `N` row is the objective and later
free rows are ignored. An `N` row carrying priority, weight or tolerance fields declares a
multi-objective model and is rejected. `OBJSENSE` takes `MIN`, `MINIMIZE`, `MAX` or
`MAXIMIZE` on its header or data line, and any other or contradictory value is rejected.
`LAZYCONS` rows are ordinary constraints, `USERCUTS` are skipped, and anything after
`ENDATA` is ignored.

Columns between `'MARKER'` `INTORG` and `INTEND` lines are integers. `BOUNDS` accepts
`UP`, `LO`, `FX`, `FR`, `MI`, `PL`, `BV`, `UI`, `LI`, `SC` and `SI`. The latter two
declare semi-continuous and semi-integer ranges with an active lower bound of
one when omitted. `INDICATORS` lines read
`IF <row> <column> <0|1>`: the row holds when the integer column takes that value and
is free at every other value of a wider column. The trigger must equal zero or one as
an exact rational, and a continuous column is malformed.

Differently named sets within `RHS`, `RANGES` or `BOUNDS` are alternative vectors. Each
section applies the first set it names and skips the others. An entry may omit the set
name when the section names at most one set; beside alternatives it is ambiguous and
malformed.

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
one half to the matrix form. `Mps.parse` records raw matrix entries without
combining or validating them; budgeted preparation coalesces duplicate entries,
validates each matrix separately when both objective encodings occur, rounds
combined entries once in numerical mode and checks their symmetry. `QCMATRIX` names a
constraint and requires a symmetric matrix with no half multiplier. Constraint
magnitude thresholds apply to each combined algebraic coefficient. The quadratic
expression is added to the linear row in `COLUMNS`. `MpsModel.toProblem` and
exact deferred preparation link shared product coordinates to their operands for
exact execution. Numerical deferred preparation captures a `QuadraticSourceProblem`
with the original rows and objective. Its spatial
relaxation widens the original sides before linking products and evaluates each
incumbent in the original coordinates. Generated product and objective links
carry no additional source slack.

## Reading AMPL NL files

`AmplNl.parse` captures ASCII and IEEE binary `b`, `z` and `h` NL models,
including the uppercase variants, into an immutable `AmplNlModel` (`DeferredSource`)
as a raw syntax document without expression lowering or constant power folding. Lowering
into a canonical `SourceAttachment` (including numerical quadratic lifting and budgeted
constant-exponent evaluation) runs during `SourceSetup.prepare` under the caller's
`ExecutionControl`. The header partitions
declaration-order coordinates by type. Bounds come from the variable and row
bound records, and a row body or objective combines an expression graph with
its sparse linear terms. Jacobian entries can carry explicit positions when
the column counts are absent. Initial guesses and advisory
suffixes are read without changing the model. The CLI uses ordinal column names
and selects the reader by `.nl` or `--format nl`.

Affine sources use the linear source pipeline. Polynomial bodies, logical
constraints, common expressions, piecewise-linear terms and complementarity use the
canonical polynomial source. Complementarity at coincident variable bounds
accepts either sign of the algebraic body while keeping its domain active.
Square root and fractional powers use their principal real values. A quotient
requires a nonzero denominator. Fixed negative integer powers use reciprocals,
and variable powers with a positive constant base are supported. Exponential,
logarithmic, trigonometric and hyperbolic functions supported by the real-function
theory use the same expression graph. Conditionals and
short-circuit logical operations guard the domains of their unevaluated operands.
Inverse hyperbolic functions use logarithms and principal square roots with their
source domains. Arctangent uses the principal real branch over all real inputs.
Exact two-argument arctangent uses the signs of both operands and selects the
axis values directly. ASCII and IEEE binary values retain a written zero's sign
for this branch selection, including through common expressions and selected branches.
The reader rejects a branch-sensitive use when it cannot capture the zero sign.
Inverse sine and cosine use their principal branches on the closed unit interval.
Exact logistic and direct inverse hyperbolic sine and tangent objectives can
check strict improvement in operand order. The original expression still determines
the checked objective. Inverse hyperbolic tangent has the open domain `(-1, 1)`.
Free algebraic rows impose no domain constraints. Exact capture attaches a common
definition's equality and domain to its uses, including references in the linear
part of another definition. A bounded row, complementarity condition, logical row
or objective can still require a definition shared with a free row.
Function objectives use a private real coordinate linked to the source expression.
Exact optimization carries the evaluated value through the strict cutoff and
reports algebraic and symbolic objective values in original units.
Binary floating-point values retain their encoded precision in either byte order.
The binary `h` encoding admits 64-bit coordinate indices and dimensions within
the model's representable range.
With a positive feasibility tolerance, polynomial expressions, quotients,
principal square roots, exponential and logarithmic expressions, extrema, complementarity and common definitions use
shared quadratic lifting and float LP decisions. Graph definitions, including quotient domains, extrema and piecewise-linear
terms, are hard relations. Piecewise-linear terms keep their zero anchor.
Source row sides receive the configured tolerance, and witness checks use the
original variables, rows and objective. Complementarity chooses
an active variable bound with the corresponding body sign or a zero body.
It uses the declaration tolerance at an endpoint and checks the body in its
own units. For absolute-tolerance satisfaction, a refused float point at a fixed discrete
leaf can trigger an interior query over the declaration and row bands with the
same complementarity guards and hard graph links. The original source check qualifies the proposal.
Logical rows use reified comparisons and Boolean clauses. Logical truth
uses the original operands without feasibility slack. Counting and numeric
conditionals preserve the hard selection relation.
Inactive operands' domains remain free, and checks evaluate the same guards.
Exponential and logarithmic expressions, including base-ten logarithms, keep
their source meanings. Source checks can retain algebraic or symbolic
intermediates and exact objective values.
The exponential and logarithm links also express powers with a positive fixed
or variable base (`exp(exponent * ln(base))`, with `0^y` guarded by `y >= 0`)
and non-integer rational powers. Hyperbolic sine, cosine, tangent, inverse
hyperbolic sine, cosine, tangent and logistic use direct `Elementary` graph
operators evaluated and relaxed through the unified nonlinear function table
rather than multi-variable exponential or root decompositions. Inverse
hyperbolic cosine includes the endpoint one, and inactive domain restrictions
remain free. Circular functions use shared spatial image links with Payne-Hanek
range reduction for large finite arguments. Inverse sine and cosine
retain their closed unit argument domain under the same evaluation guards.
Two-argument arctangent bounds the principal angle in its two-operand box and
retains the input zero signs at the cut. Its source check evaluates the angle
from both reported operands.
The model reader and `AmplNl.checkWitness` share header and record decoding,
including sparse term offsets, bounds and the iterative prefix expression
reader. The checker builds its own expression tree from the records. It reads
literals under the same rule: zero tolerance keeps the decimals an ASCII file writes,
and a positive tolerance or a binary file uses binary64 numbers. It
evaluates a candidate against variable bounds, algebraic and logical rows
and the objective independently of solver lowering. Binary columns intersect
their written bounds with `[0, 1]`, including at complementarity endpoints.
Free rows impose no domain conditions. Common expressions used by bounded rows,
complementarity, logical constraints or the objective still require evaluation.
Other analytic functions and partial domains require zero feasibility tolerance.
Unsupported operations and suffixes are input errors.

## Declared policy

`MpsModel.declaredSemantics` captures source defaults and declares `DECIMAL_LITERALS` for a
zero-tolerance parse or `BINARY64_LITERALS` for a positive-tolerance parse;
`MpsModel.semantics` holds the effective semantics resolved with the parse overrides.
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

`MpsModel.copy` preserves the exact source numbers of unchanged entries.
Replacement entries use their supplied binary64 values.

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
rows over Boolean literals. A binary indicator lowered directly to a Boolean
retains a unit clause for each value excluded by its bounds. Integer-backed
indicators use inequality reifications. Numerical rows
enabled by a Boolean pin retain that premise, so retraction removes their authority.
Objectives over integer backings have an exact mapping back to their original
units.
Wide coefficients admit exact positive row normalization for the numerical LP.
Rows in the automatically widened integer model have an exact finite check and
can stay in the model when their optional LP projection is unavailable. A
component that requires an unavailable LP projection remains unavailable. Under
zero feasibility tolerance, complete and mixed execution retain exact checks for
independent components whose rows admit projection. A refutation settles the
conjunction, while component satisfaction leaves the
unavailable remainder undecided. Positive tolerance requires source-wide
coverage for a refutation. Contradictions from zero-activity rows retain their
original guard and source tolerance.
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
presolved rows, cuts and auxiliary columns can take other exponents. Each source
fixes its exponents once from its coefficients, independently of
its working models and search state. Witness acceptance, nominal-equivalence
qualification, the absolute-tolerance envelope and leaf search rows all read
those source exponents. Relative slack counts authored term activities, including
repetitions. LP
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
The encoding preserves activity-dependent slack where needed, and all private
coordinates have a unique assignment for each discrete source point. Numerical
LP decisions remain floating-point.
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
and [MpsMode](../klause-cli/src/commonMain/kotlin/com/eignex/klause/cli/mode/MpsMode.kt).

Sequential mixed optimization pools over a linear source append bounded numerical
frontier and joint-repair workers; [portfolios](14-portfolio.md) defines their
admission and proof transport.

## SMT-LIB source semantics

The SMT-LIB frontend preserves declarations, formulas, names and objective direction.
Its literals are exact rationals and its integers and reals are open unless the
source or an applicable semantic override constrains them. Shared setup selects the
arithmetic mechanism.

### Supported models

`SmtLib.parse` parses SMT-LIB commands deadline-free into an immutable
`SmtLibDocument` (`DeferredSource`) without running theory reductions, bitvector
expansion, bound inference or arithmetic rewrites. Callers attach the document with
`SourceAttachment(document, settings)` and pass it to [source setup](23-api.md#source-setup),
as the CLI does; the frontend never classifies a source by the solver it will need.
Budgeted preparation lowers the document under the caller's `cancellation` and
`boundCancellation`, placing the resulting `SmtLibProblem` on `DeferredSourceOutcome.Ready.metadata`
(retained on `PreparedSourceInvocation.deferredMetadata`). Interruption or representation
limits decline cleanly without invalidating the parsed document.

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
encoded inputs and output before a reconstructed model is published. Bitvector
lowering charges width, coordinate and gate work against the caller's preparation
control rather than enforcing private circuit caps, declining cleanly as undecided
when the budget or representable width is exceeded.

### Ground functions and type parameters

Free sort constructors, sort aliases and typed ground functions are resolved before
scalar lowering. Builtin rewrites preserve selected numeric ranks through composite
capture, including Real qualifications whose arguments are integer literals.
Definition arguments and results retain declared Real ranks with explicit
integer-to-real coercions, including later queries on the retained model.
Retained query evaluation respects the same typed ranks, including the common
rank of selected conditional branches in polymorphic calls. Ground functions use
private result coordinates and enforce congruence whenever their evaluated
arguments agree. Finite representative domains can admit shared application
tables. Interpreted arithmetic domains remain open. Model recipes restore original
ranks, typed domain values, function entries and
total defaults while public scalar maps retain original scalar sorts.
Unobserved arguments share an observed result as the total default at the same
function rank; functions without applications receive a fresh typed result.

Admission exposes ground helper bodies when composite or partial-function
checks require them.

Global sort parameters retain their universal source obligations. Necessary ground
instances can refute them; finite instance satisfaction alone supplies no SAT
certificate. The source witness validator checks Boolean schema tautologies under
the candidate's allowance, so a ground refutation needs no universal proof.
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
`reset` and `reset-assertions`. `SmtLibSession.forIncremental` (used by the CLI)
drives a persistent `SmtTermSession` for supported ground EUF, linear arithmetic
and extensional array sessions, keeping learned clauses and theory lemmas alive
across `push`/`pop` and repeated checks and extracting `get-unsat-core` and
`get-unsat-assumptions` directly from the CDCL(T) assumption core. Commands or
logics outside that ground fragment (such as bit-vectors, nonlinear or
transcendental arithmetic, objectives, recursive definitions or quantifiers)
fall back transparently to the snapshot solver; `SmtLibSession.forSnapshots`
always rebuilds one active assertion snapshot per check. Text callbacks receive
rendered commands.
The session retains lexical validation across checks. Each check prepares its own
bounds and route from the active assertions and that query's assumptions.
Assertion levels scope declarations and definitions as well as assertions.
Global declarations enter the base signature in source order and survive stack
operations and `reset-assertions`; `reset`
restores the initial state, including options. `:print-success` defaults to false,
and model production must be enabled in start mode. `get-model` and `get-value`
read the same checked interpretation until the context changes. `get-assertions`
and `get-assignment` require their respective production options. Assignments
give the values of Boolean named terms. One arithmetic objective may be active across the entire stack. `pop` removes an
objective declared at a removed level, and `reset-assertions` and `reset` clear
the objective. `get-objectives` reports the active objective's value after a
non-unsat check. `:produce-unsat-cores` and `:produce-unsat-assumptions` are
start-mode options; when enabled, `get-unsat-core` extracts a proven-unsat subset
of top-level `:named` stack assertions and `get-unsat-assumptions` extracts a
proven-unsat subset of the preceding `check-sat-assuming` assumptions directly
from the incremental assumption core or, on snapshot fallback, using
QuickXplain over the snapshot solver. `:random-seed` (start-mode only),
`:reproducible-resource-limit` (per-query deterministic resource limit, `0`
disables) and `:verbosity` (diagnostic channel verbosity) are supported numeral
options. `get-info :all-statistics` reports statistics from the latest unchanged
query context. Enabling optional proof production responds `unsupported`.
Querying disabled production is a protocol error. Unsupported standard options
retain their specified default in `get-option`.

Each command validates syntax, declaration order and expression sorts before it
changes the session. Protocol errors preserve the previous assertion context and
checked model. Preparation and normalization share the command's execution control;
interruption restores its context and a stopped query reports `unknown` without a model.
`get-assertions` preserves original annotations. Regular and
diagnostic channels route independently to stdout, stderr or append-file sinks;
switching destinations closes the previous owned sink, and reset restores both defaults.

Closed `:named` subterms introduce nullary definitions in lexical scope. Other
annotations preserve the term. Qualified function names, sorts and indexes do
not capture term binders. `define-const` abbreviates a nullary `define-fun`. Named definitions share the
declaration lifetime, including names introduced by assumptions and value queries.

`reconstructSessionModel` captures owned scalar values, composite recipes, native
exact-real authorities and underspecified total-function tables while the checked
assignment remains available. Later `get-value` terms evaluate in that fixed
interpretation, including new polymorphic ranks. Evaluation shares the invocation
control; an unavailable certificate or exhausted representation reports an explicit
query error without replacing the retained model.

A rendered model defines the declared symbols and leaves source definitions out, since the
source already fixes them and a replay against it rejects a second definition. `get-value`
still evaluates them. A recursive function whose calls provably terminate is left to
the source too. Otherwise the model defines it by the total interpretation the solver chose
and checked, preceded by the helpers that interpretation uses.

Recursive command-session definitions use necessary ground equations for
refutation. A satisfying result requires either a total interpretation whose equations pass a counterexample
check, or a checked integer ranking that proves all recursive calls decrease for
arbitrary inputs, followed by evaluation of the source assertions.
Ground evaluation and its counterexample checks share the command's resource
allowance. Exhausted work yields an inconclusive result.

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

The typed source owns lexical scope, well-sortedness and resolved ranks through
composite lowering. Structural operations remain subject to the same execution
control.

Parallel `let` values read the enclosing scope. Typed nonrecursive `define-fun`
macros capture their definition scope and check argument sorts even for unused
arguments. Recursive definitions require the command-session path. Assertions see only the declarations visible
at their command. Compiler binding tables are discarded after lowering; the owned
typed source and original declaration order and spellings remain attached.

Reduction passes carry transformed commands, original declarations, named private
recipes and original-source checks together. After composite reduction, factor,
formula and objective lowering share the decoded scalar signatures and terms.
Every pass and fallback shares the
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
index congruence and reified extensional equality. A general extensional
disequality uses a witness path to distinct scalar values. Equality closes the
needed read support. Aliases, stores and nested arrays preserve these obligations.
The encoding neither enumerates bitvector address spaces nor assumes infinite
free sorts. Scalar indexes and elements retain their source sorts and open bounds.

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

Boolean lowering preserves constant, duplicate and complementary operands.
Exact linear preparation can derive affine links from complete guarded tables
of real equalities. These implied links belong to the private working model.

Real and mixed comparisons retain exact `Linear` rows with exact coefficients,
strictness and Boolean reification, without frontend digit columns; numerical
projections may decline values they cannot represent. Integer-only rational
comparisons keep exact denominator-cleared thresholds.

Integer conditionals (`ite` and decision lists) retain native `Element` relations
over branch values when finite, sharing one choice index across wide digit columns.
A result with an open bound instead keeps guarded exact equalities to its branches.
Affine real conditionals retain real `Element`.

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
except at bases one and minus one. Positive exponents at nonunit bases preserve magnitude and Euclidean sign
parity, with the logarithm defined on every branch. The `^` extension keeps
fixed nonnegative powers. Original
operation checks independently validate retained quotient, floor and power values
before a witness is published.
Arithmetic operands containing the partial logarithm extension retain their
conditional activation, including the auxiliary equations and original checks.
Exact arithmetic simplification preserves original defining equalities and never
introduces a guessed finite domain. Zero-division interpretations retain selected
ground results and a total default for later fixed-model queries.

### Polynomial source lowering

Scalar multiplication stays linear. Products retain their integer, mixed or
real operands in `Product`, and fixed powers above one retain `Power`.
Capture reads direct declaration bounds and gives compound integer operands
exact defining equalities. Immediately after parsing, a result can still have
open bounds even when other assertions imply a finite range. Its column already
exists, so a client can bind an objective before choosing an execution route.
[Shared preparation](08-presolve-reductions.md#source-routing-and-encoder-selection)
can prove the missing bounds or refute the premises after the entire input
has been validated. Open or overflowing integers keep arbitrary-precision
coordinates for [nonlinear integer execution](19-nonlinear-arithmetic.md).
Finite mixed products compose through [exact polynomial completion](19-nonlinear-arithmetic.md#shared-model-composition).
A source outside the factor representation keeps an exact expression snapshot with
its original names; the same attachment carries factor sources and the exact real,
integer-polynomial and function snapshots.

[SmtScalarCapture](../klause/src/commonMain/kotlin/com/eignex/klause/formats/smtlib/SmtScalarCapture.kt)
binds the selected representation after all column remapping. Each arithmetic
reduction has its own scalar declarations, including private coordinates used
by its reconstruction checks. The public name maps expose only original
declarations, with their source spelling. An open product already names its
operands and result in the captured factors, so the exact open encoder can use
the same coordinates when preparation cannot prove finite bounds.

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
printed. An algebraic root prints as a rational when exact substitution inside its isolating
interval certifies one, and as `root-obj` when it is irrational or the candidates are too large
to check. Closed transcendental coordinates use `((_ klause-real exp) value)`,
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
