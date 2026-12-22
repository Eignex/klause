# 4. Finite formats and FlatZinc

DIMACS, WCNF, OPB/WBO and XCSP3 describe Boolean or finite-integer models. FlatZinc
adds floats, search annotations and an output model. Each frontend streams a source
document, lowers it to factors and keeps names and objective direction for rendering.

## Source models and objectives

Every parser reads a `CharSource` line by line or token by token, so a whole input
file is never held as one string. Malformed input raises a format-specific
`FormatException` subclass (`DimacsFormatException`, `OpbFormatException`,
`UnsupportedXcsp3Exception`), which callers can catch uniformly.

Each format declares exact [typed source semantics](02-model.md#typed-source-semantics)
(`dimacsSemantics`, `wcnfSemantics`, `opbSemantics`, `xcsp3Semantics`) with no
numeric-range, float, tolerance or optional-value policies, so those caller
overrides are rejected before lowering. The lowered result exposes its captured
interpretation as a `SourceSemanticsOwner`.

## DIMACS CNF

`Dimacs.parse` reads a `p cnf <variables> <clauses>` header followed by
zero-terminated clauses of signed variable indexes. Comment lines start with `c`.
A `%` line opens the trailing block some files carry, after which a lone `0` is an
end-of-file sentinel rather than a clause. The parser requires exactly one header
before the body, literals within the declared variable range, a terminating `0` on
the last clause and a clause count matching the header.

The resulting `CnfDocument` preserves the raw clauses and implements `DeferredSource`.
Budgeted preparation (`SourceSetup.prepare`) lowers each clause to a `Clause` factor
over 0-based Boolean variables under the caller's `ExecutionControl`; an empty clause
refutes directly during preparation without allocating a synthetic marker variable.

## WCNF

The WCNF parser accepts both the header form `p wcnf <variables> <clauses> [top]`
and the headerless form, in which hard clauses start with `h` and the variable count
grows with the literals seen. Each other clause starts with a nonnegative weight;
with a header, a weight at or above `top` marks a hard clause. An empty hard clause
makes the instance unsatisfiable; an empty soft clause is always violated and adds
its weight to a fixed cost; a zero-weight soft clause imposes nothing.

`Dimacs.parseWcnf` captures raw hard and soft clauses, weights and fixed cost in a
`WcnfDocument` implementing `DeferredSource`, without constructing factors, normalizing
soft clauses or adding contradiction markers during loading. Budgeted preparation
builds hard `Clause` factors, refutes empty hard clauses directly, normalizes copies of
the soft clauses (dropping tautologies) and attaches a `WeightedClauseSource` in
original Boolean coordinates. The combined fixed cost of empty soft clauses fits a
signed 64-bit value, and assignment costs sum exactly even when they exceed that range.

The source objective remains attached even when the hard model has no clauses.
Local search can score weighted violations directly. Complete workers can use a
private linear objective with priced unit channels and guarded soft clauses, sharing
`WeightedUnitCosts` in `lowering` for uniform unit costs that fit signed 64-bit values.
Every source point extends at its exact cost. A private point projects to a source
point of equal or lower cost. The working objective supports ordinary bounds,
and publication recomputes exact costs in original coordinates.

## OPB and WBO lowering

OPB statements end with `;`. `min:` introduces the objective, and every other
statement is a relation `terms op bound` with `>=`, `<=` or `=`. A term is an
integer coefficient followed by one or more literals `xN` or `~xN`; several literals
form a product, the conjunction of those literals. Lines starting with `*` are
comments, and the variable count is the largest index referenced. WBO adds a
`soft:` header with an optional top cost and soft relations prefixed by a bracketed
nonnegative cost. Coefficients and bounds are parsed at arbitrary integer width.

`Opb.parse` streams statements in one forward pass into an immutable `OpbDocument`
implementing `DeferredSource`, keeping signed-word single-literal terms in compact
primitive arrays without Tseitinization, row hardening or dense objective allocation
during loading.

Budgeted preparation (`SourceSetup.prepare`) reserves declared variables in
`ProblemBuilder` and uses the shared Tseitin encoding for each distinct product,
recording each AND indicator as a `BoolFoldDefinition` for consumers that maintain
Boolean definitions. A hard relation becomes `PseudoBoolean`; a soft relation becomes
`ReifiedPseudoBoolean` with a fresh satisfaction literal, and its cost enters the
objective on the negation of that literal. A soft top adds the hard relation that the
total violated cost stays below the top. With a positive top and nonnegative costs, a
penalty at or above the top rules out a violation and enters the hard model directly.
The remaining soft rows supply the objective penalties and the terms of the top
constraint.

Coefficient width allocates no integer channels and selects no other relation;
[weighted Boolean consumers](02-model.md#weighted-boolean-relations)
choose their arithmetic from the same exact constants. Objective normalization
combines repeated and complementary literals, negation offsets and soft penalties
with exact integers; when final coefficients or the constant exceed signed 64-bit
values, preparation returns `Declined` with `RepresentationDeclined`.

## XCSP3 lowering

`Xcsp3.parse` streams the XML instance in one forward pass, materializing only one
variable, constraint or objective subtree at a time. Variables are integer `var`
and `array` declarations; arrays declare one variable per cell, named `x[i][j]`,
and may give different cells different domains. The frontend accepts at most one
`minimize` or `maximize` objective. A `sum` carries its coefficients directly.
For `minimum`, `maximum` and `nValues`, each optional constant coefficient scales
its term before `ArrayMinMax` or `NValue` reads it. Multiple objectives and
unsupported variable kinds, constraints and objectives raise `UnsupportedXcsp3Exception`.

Constraints keep their global structure where Klause has a matching factor:

| XCSP3 constraint | Retained relation |
|---|---|
| `extension` | Positive tables become `Table` and negative tables become `ConflictTable`, both retaining wildcards and ranges in short tuples without parse-time complementation |
| `intension` | Linear relations become `Linear` (unconditional or reified); disjunctions of single-variable comparisons become one `ComparisonClause`; other Boolean structure uses Tseitin literals |
| `sum`, `count`, `knapsack`, `binPacking` | Exact linear rows over the terms or over reified 0/1 channels; `count` needs one constant value, `binPacking` constant sizes with constant per-bin limits or loads, or a compact `BinPacking` factor for a `le`/`lt` capacity condition |
| `allDifferent`, `allEqual`, `ordered`, `instantiation` | `AllDifferent` (with `except`, per row and column for matrices), `AllDifferentTuples` for multiple lists, pairwise equalities, `Increasing` chains (or difference rows with lengths) and fixings |
| `element`, `channel`, `minimum`, `maximum` | `Element` (including constant and variable matrices), `Inverse` and channel rows, `ArrayMinMax` with optional index |
| `cardinality`, `nValues`, `precedence`, `lex` | `GlobalCardinality` (with `closed`), `NValue`, `ValuePrecede`, `LexLess` chains including matrix rows and columns |
| `regular`, `mdd` | `SparseRegular` automata over original signed-word symbols; a cleanly layered MDD becomes an `Mdd`, other diagrams fall back to `SparseRegular` |
| `cumulative`, `noOverlap`, `circuit` | `Cumulative` with a `le` capacity, unit `Cumulative` for one-dimensional no-overlap, `Diffn` for rectangles and pairwise separation for higher dimensions, `Circuit` with subcircuit semantics and a size constraint |
| `group`, `block` | Instantiated per argument row |
| `slide` | One instance per window of a single list, with `offset` and `circular`; ambiguous circular windows over three or more variables are rejected |

Some forms are rejected because the retained factor cannot express them, such as
`zeroIgnored="false"` no-overlap, nondeterministic `regular` automata and `binPacking`
conditions other than an upper capacity.

An ignored zero length exempts the whole box from separation. Automata keep
signed-word transition labels in sparse form (`SparseRegular`) without
materializing a states-by-alphabet table or symbol-index channels during parsing;
layered diagrams use them directly as `Mdd`. Budgeted structural presolve may
lower narrow `BinPacking`, small closed `ConflictTable` and small dense
`SparseRegular` factors onto linear/pseudo-Boolean rows, complemented `Table`
and dense `Regular` respectively while leaving wider or interrupted factors
intact.

A logical operand of an `intension` is a relation, another logical expression, the
literal 0 or 1, or a variable whose declared domain lies within 0..1. The format
assigns no truth value to other integers, so any other operand is rejected.

Multiple `allDifferent` lists retain ordered tuple distinctness in one factor,
without auxiliary coordinates or pairwise clauses. Repeated coordinates and
declared domains stay intact. Tuple exceptions and tuple reification attributes
are unsupported and raise `UnsupportedXcsp3Exception`.

Scalar `allDifferent` retains one native relation, including excepted values and
wide finite domains. Matrix rows and columns use the same span-independent path.
A single position imposes no constraint, and an empty list or matrix is rejected.

### Expressions and selection

XCSP3 allocates columns and constructs finite integer expression relations through
shared `lowering` helpers on `ProblemBuilder`. Syntax recognition, signed-word
admission, source index offsets, constraint classes and definition hints belong to
the frontend.

Wide integer expressions retain exact digit-based affine forms instead of
requiring an unrepresentable signed-word column. A native operation that requires
one column declines if its operand still needs a wider range.

Integer conditionals retain a native `Element` over their else and then values
with a 0/1 condition channel. Constant and variable matrix selection retain native
`Element` factors with row-major index equalities and per-axis bounds, so an
invalid column never selects another row's cell. Vector selection and indexed
extrema read `list@startIndex`, and matrix selection reads
`matrix@startRowIndex` and `matrix@startColIndex`; conflicting offsets and
`rank="first"`/`"last"` selection decline. Channels preserve each list's index
offset in inverse mappings and partial implications.

Boolean-valued arithmetic terms use 0/1 channels. Shared equality indicators,
affine auxiliaries and selection results retain typed definitions, so [local
search](12-local-search.md#maintained-literal-channels) can derive them from their
inputs. Source factors remain the authority for every constraint.

### Arithmetic relations

Constant set membership uses interval-based encodings with both directions
retained for reification and nesting.

Top-level integer distance disequalities against constants may lower directly
to signed-difference rows. Nested or reified distance expressions retain their
arithmetic relation.

The source keeps the pairwise rows. [Structural presolve](08-presolve-reductions.md#structural-reductions)
can recognize collective affine distinctness. Reified and soft constraint
attributes are unsupported, including group templates and streamed group/block
containers.

An implicit `precedence` chain uses the sorted union of declared values.
Only the first n values can occur in n positions, since each first occurrence
requires all its predecessors. Lowering merges domain runs up to this prefix
and forbids the remaining suffix with upper bounds.

`pow(base, exponent)` retains `Power` with a fixed nonnegative integer exponent;
variable, negative and fractional exponents are unsupported. `div` and `mod`
retain a shared truncating `DivMod`: nonzero signed-word constants are admitted,
and a variable divisor requires a nonnegative dividend and positive divisor (see
[integer division relations](02-model.md#integer-division-relations)).
`nValues` retains `NValue`, including `<except>` and distinct-count objectives,
without enumerating the domain span (see
[distinct-value counts](02-model.md#distinct-value-counts)).

### Constraint classes

A `class` attribute applies to its constraint and to everything nested inside a
classed `block`, `group` or `slide`, including group and slide templates; nested
classes combine and end with their element. `symmetryBreaking` and
`redundantConstraints`, and their hyphenated spellings `symmetry-breaking` and
`redundant-constraints`, mark the emitted factors in `Problem.impliedFactorMask`;
any `symmetryBreaking` constraint sets `Problem.hasSymmetryBreaking`, even when it
only restricts domains. Other classes are inert. A shared definition stays marked
only while every constraint that reads it is classified, and a recovered affine `AllDifferent`
only when all its source rows are. Classified constraints stay enforced; the two
fields feed the same local search weights and presolve symmetry gate as
[FlatZinc's source annotations](#source-annotation-constraints).

## FlatZinc

FlatZinc is MiniZinc's flat constraint language. The frontend keeps source names,
constraints, search annotations and output reconstruction. Float components retain
their source arithmetic, accepted within the declared tolerance or exactly.

### Declared semantics and caller ranges

`flatZincSemantics` declares binary64 literal authority, continuous reals,
`[-1000000, 1000000]` for unranged integer declarations, open endpoints for
unranged floats and `SourceTolerance(absolute=1/10000000)`, an absolute slack with
no relative component. Parsing resolves `SemanticOverrides` before declaration
planning and keeps both defaults and effective policy in `FlatZincProgram.semantics`.

Endpoint replacements apply only to unranged scalar and array declarations; an
explicit source range or value set, including one introduced by a ranged alias,
stays authoritative. `BoundOverride.Open` keeps a genuinely open side, and the
finite placeholder endpoints carry no source-bound authority. Rational real
endpoints must be exactly representable in binary64 and are never rounded.

Scalar float aliases and initialized float arrays share the original real
coordinate. Their declared ranges intersect on that coordinate. If the intervals
are disjoint, the alias bounds remain separate rows so the feasibility tolerance
can still admit a point.

When effective endpoints differ
from the defaults, the output protocol prints them and withholds default-source
refutation, unboundedness and optimum markers.

### Integer relations

Integer min/max predicates retain `ArrayMinMax`; integer and Boolean array selection
retain one-based `Element` relations with ordered repeated entries. Set relations
preserve membership even when input and result universes differ. Integer set
membership keeps signed-word values.

`int_div` and `int_mod` share truncating
[DivMod](02-model.md#integer-division-relations) relations for identical operands,
linking separately declared outputs by exact equalities. A divisor domain containing
zero keeps its nonzero alternatives. When only `int_mod` is posted and
`(Long.MIN_VALUE, -1)` is in domain, lowering keeps a remainder-only entry without a
representable quotient so remainder `0` remains feasible unless `int_div` also
requests a quotient for the same operands.

`all_different_int` and `alldifferent_except_0` retain native `AllDifferent`
over signed-word domains. Half-reified integer comparisons (`int_*_imp`) and linear
constraints (`int_lin_*_imp`) lower directly to implied `Linear` rows over their guard
literal. Fixed nonnegative integer powers retain `Power`; exact
float powers use polynomial completion.
Variable or negative exponents decline.

### FlatZinc Boolean channels

`bool_lin_eq` and `bool_lin_le` retain `PseudoBoolean` relations with signed-word
coefficients and bounds, including negative coefficients. Repeated Boolean operands
and constants keep their source meaning; activity sums use exact arithmetic even
when they exceed signed-word range. These predicates allocate no integer channels.

The frontend posts `bool2int` channels and weighted integer sums independently.
[Structural presolve](08-presolve-reductions.md#structural-reductions) can express
zero sums as Boolean conjunctions regardless of declaration order.

### Source annotation constraints

`redundant_constraint` and `symmetry_breaking_constraint` (and their `fzn_`
spellings) keep their Boolean requirement. Wrappers and the `klause_redundant` and
`klause_symmetry` annotations mark the emitted factors in `Problem.impliedFactorMask`,
and symmetry declarations set `Problem.hasSymmetryBreaking`. Local search seeds a
lower violation weight for these factors, and presolve reads the symmetry flag
before adding its own breaks; the factors stay enforced for every consumer.

### Source definitions

`FlatZincProgram.definitionHints` retains `defines_var` targets and their relation
data in compiled source coordinates, with constants, aliases, repeated roles and
polarity. Unrecognized orientations remain reference hints. Parsing does not order
a definition graph; [definition materialization](12-local-search.md#source-definition-materialization)
does that on request. Source constraints enforce every relation independently of
these annotations.

### Native predicate coverage

The MiniZinc library in `klause-mzn-lib` declares which predicates Klause handles
natively; everything else arrives as MiniZinc's standard decomposition. Its
`redefinitions.mzn` is the authoritative advertised surface: Boolean, integer and
float linear predicates and the supported globals. Every declaration needs a
matching parser and lowering path. Fixed nonnegative integer `pow` emits
`klause_int_pow`, and its reification reifies only the equality to the result.
The `bin_packing_load` decomposition annotates each bin's load equality as the
`defines_var` of that load, so local search derives loads from the assignment
instead of searching them.

#### Exact globals and real composition

`--exact` keeps finite globals native. An `int2float` connection adds arithmetic
participation without replacing a finite global by relaxation rows. Linear or
polynomial completion respects the finite choices; complete traversal combines their
certified results. [Factor ownership](02-model.md#factor-projection-selection)
defines the composition rule.

| Family | Retained enforcement |
|---|---|
| Distinctness, equality, membership, sorting and counts | `AllDifferent`, `SymmetricAllDifferent`, `Sort`, `GlobalCardinality`, `NValue`, equality channels and cardinalities |
| Selection, extrema and permutations | `Element`, `ArrayMinMax`, `Inverse` with source index offsets |
| Ordering and precedence | `Increasing`, `LexLess`, `ValuePrecede` |
| Geometry, scheduling and graphs | `Diffn`, `Cumulative`, `Circuit` with the declared zero-size/cycle semantics and `RootedTree` |
| Tables and languages | `Table`, `Regular`, `Mdd` (preserving interval edge labels without expanding ranges) |
| Packing, window sums and sets | Exact assignment/membership indicators, clauses and weighted rows |

The library normalizes circuit and symmetric-permutation indexes before flattening;
FlatZinc successors are one-based independently of their value bounds. Empty counted
arrays require zero occurrences, and occurrence bounds are intersected with array
length before narrowing. Global cardinality and `distribute` over an empty base
lower variable counts to equalities with zero and require each fixed interval to
contain zero. Strict disjunctive scheduling adds separation for zero-duration
tasks: they may touch an endpoint but cannot lie inside another task. Ordinary
disjunctive scheduling permits that placement.

Asserted optional disjunctives with at least two fixed strictly positive durations
retain a unary `Cumulative` through `klause_disjunctive_opt`. The library forwards
the original `occurs` literals and `deopt` starts; it adds no absent-value
canonicalization. A statically absent task uses an ignored constant start, so
`deopt(<>)` is never evaluated. Repeated starts, durations and presence channels
keep their positions. Ordinary and strict forms agree on this positive-duration
fragment. Zero or variable durations, smaller arrays and whole-constraint
reification or negation keep the standard exact decompositions, including strict
zero-task separation. Output reconstruction keeps the compiler's original mapping.

Asserted undirected MiniZinc trees retain the root and the ordered node and edge
selections in `klause_tree`. The library normalizes vertex identifiers to one-based
positions. The selected edges must connect the selected vertices without cycles,
and the root must name a selected vertex. The LP view keeps endpoint implications
and the tree edge count as implied rows.

Set universes and constant members require signed 32-bit values; ordering excludes
`Int.MIN_VALUE`. Automaton indexes, inverse offsets and constant GCC occurrence
bounds also require signed 32-bit parameters. Window sums and counted values keep
signed-word bounds. Open integers in CP-only globals and integer negative/variable powers remain
unsupported. The advertised predicate list lives in
[redefinitions.mzn](../klause-mzn-lib/share/minizinc/klause/redefinitions.mzn).

### FlatZinc floats

Canonical compilation retains original real declarations and real relations.
`FlatZincProgram.problem`, `sourceProgram` and `sourceAttachment()` share
one source frame. Setup selects the source's finite, linear, polynomial or heuristic
route under the declared feasibility tolerance, or exactly at zero tolerance. A route
without an admitted strategy returns undecided.

Supported float operations retain exact relations: strict and reified comparisons,
real `Abs`, real `ArrayMinMax`, constant-array real `Element`, constant scaling,
products and division (a product with a nonzero divisor), integer and variable
powers (`float_pow`), and the standard transcendental builtins (`float_sqrt`,
`float_exp`, `float_ln`, `float_log2`, `float_log10`, `float_sin`, `float_cos`,
`float_tan`, `float_asin`, `float_acos`, `float_atan`, `float_sinh`, `float_cosh`,
`float_tanh`, `float_asinh`, `float_acosh`, `float_atanh`) as `RealFunction`
factors routed to numerical spatial branch-and-bound. Parsing retains only the
original relations. At zero feasibility tolerance
[route preparation](07-presolve.md#pipeline) infers finite float choices into
`RealFiniteDomain` memberships and annotates real `Product` operands under its stop
control. Products without choices go to
[polynomial completion](19-nonlinear-arithmetic.md#polynomial-real-arithmetic). Linear
consumers install alternatives privately; an LP relaxation alone never establishes
membership or a product.

At zero feasibility tolerance, [route preparation](07-presolve.md#pipeline)
can derive integer predicates and product equalities from affine float images.
With a positive tolerance, the private finite view keeps auxiliary integer
products for local search. Their values cannot constrain the real results
because the defining float rows admit slack. A product keeps its authored real
operands, including those defined by `int2float`, a scaling row, a constant selection
or a fixed declaration. Replacing one by its nominal value would discard slack that
the other operand scales, so these products use numerical polynomial completion.
Local search and ALNS, which cannot run that completion, search the nominal substitution
for witnesses checked against the source. They draw no refutation, bound or optimality
claim from it.

`float_min`, `float_max`, `array_float_minimum` and `array_float_maximum`
retain real `ArrayMinMax` across tolerances. Finite numerical satisfaction and
optimization introduce private selectors during preparation. Enumeration
keeps the source coordinates so a tied extremum contributes one assignment.

Local search and ALNS publish source-accepted points and incumbents. Their own search
establishes no optimum or enumeration completeness; presolve and root propagation
can refute the source. All-solutions requests enumerate the discrete projection when
finite execution supports it, using complete backtracking. Linear, polynomial and
heuristic routes without an enumeration surface return unsupported without publishing
a completeness marker, including requests made with local search or ALNS.

The original arm is numerical under the declared tolerance. Finite LP deductions are
[numerical](21-lp-engine.md#numerical-and-exact-deductions), and a real
completion needs no exact certificate when every real declaration and every relation
over a real coordinate holds within the slack. Rows measure it as
[MPS rows do](05-arithmetic-formats.md#tolerance-publication). On the finite lane and
the polynomial route an unconditional strict row `a·x < b` is the closed row `a·x <= b - 1e-6`, which reads
no slack. This fixed margin applies to every positive feasibility tolerance, including
a relative-only tolerance; zero tolerance keeps the row strict. The gap is measured in
the units of the row as written, so `2x - 2y < 0` keeps `y - x >= 5e-7`.
A declared slack at or above the margin can absorb this separation through a neighbouring
non-strict row: `x < y` beside `y <= x` can then be satisfiable. The strict row itself
keeps the full margin without widening. A reified strict row, a disequality and a
row whose reifying Boolean is false hold exactly. A finite
membership admits a value within the slack of a member, measured as a bound. Absolute
value, minimum, maximum, selection, an integer times a real, a real product and a power
state `r = f(x)` and read the slack as the row `r - f(x) = 0`: the residual
`abs(r - f(x))` stays within `max(absolute, relative * (abs(r) + abs(f(x))))`, which
the default policy makes the absolute slack at every magnitude. Selection from constants is
the row `r = c`. A product whose operand has finite choices selects one member: the
operand lies within the slack of it and the product row holds within the slack, with
choice guards naming the member. Relations over integers and Booleans alone never read
the slack. `capturedRealAcceptance` owns this check and `RealToleranceScope` defines
each reading. Real coordinates that share a relation form a component, and a component
with a relation that has no reading, such as a disjunction of several equalities, holds
exactly, its declarations included.

A backtrack leaf offers its float completion first: the float point of the leaf LP,
which acceptance must admit. A positive tolerance runs no exact completion, so a refused
or non-optimal float point leaves the leaf undecided, and a search that ends with
undecided leaves and no answer reports unknown. An infeasible leaf LP refutes the leaf and keeps its lemma; a
numerical refutation is the engine's, under its own scaled tolerance
([numerical deductions](21-lp-engine.md#numerical-and-exact-deductions)). The LP states
the envelope of an absolute value or finite membership and the closure of a disjunction,
disequality or strict row. A declared singleton or a constant-array element selected by
the leaf's integer index supplies an affine product row. Source acceptance checks the
complete point. Minimization completes its leaves
the same way when the objective reads no real coordinate. At zero tolerance a leaf with
an absolute value, finite membership or choice product that the leaf LP leaves undecided
is completed by an exact search over the linear encodings of the source relations at the
leaf's discrete point, whose refutation stands. Local-search and ALNS workers
[complete candidates](13-neighborhoods.md#continuous-candidate-completion) the same way.

A leaf whose objective reads a real coordinate keeps the leaf LP's optimum when the LP
certifies it. Under a positive tolerance that is the float vertex of the stated rows
that acceptance admits; a leaf the float LP cannot settle stays undecided, and an
uncertified point acceptance admits stands as an incumbent without an optimality proof.
At zero tolerance, an LP optimum outside the source relation or an uncertified
completion requires exact leaf optimization. This search considers the full
discrete-conditioned source and can certify an attained optimum or a lower
bound for an unattained infimum. The run reports an optimum only when its best
is at or below every such floor. Under a positive tolerance the node
bounds that prune and propagate are the engine's numerical bounds
over the relaxation's [plain rows](20-linear-programming.md#numerical-authority) under
the engine's own tolerance, so a subtree whose only improvement lies at points the
source slack admits beyond that tolerance can be pruned. The leaf search retains
its cutoff and state across slices and charges work
to the same containing allowance. Cancellation retires unfinished search without
a proof.

A source without integer columns takes the finite lane under a positive tolerance and
the [linear theory](18-linear-arithmetic.md) at zero tolerance; an MPS source takes the
finite lane in both modes. On the finite lane its Booleans and clauses are searched by
Boolean backtracking with a real completion at each leaf. Such a source routes to the
linear theory when it states an open set over reals (a disequality, a reified row,
whose false side is a strict complement, or a strict row at zero tolerance),
since leaf completion attains no supremum, and when all solutions are requested. The
finite lane, for sources with integer columns too, states each unconditional strict row
as its closed row, so every engine on the original source decides the row acceptance
reads. An optimum against it is attained. With a positive tolerance, selector rows
enforce each real minimum and maximum during search. In a source with
integer columns, a reified non-strict row takes the finite lane and its false side
holds exactly there. A source the finite lane cannot complete, such as one with an open
integer or, under `--exact`, an extremum, routes to the linear theory. A real product
without finite choices or a power above one routes to the polynomial theory, which
states each unconditional strict row as its closed row. With a positive feasibility
tolerance, open affine sources use
[numerical branch-and-bound](18-linear-arithmetic.md#numerical-open-linear-search)
and polynomial sources use
[numerical spatial branch-and-bound](19-nonlinear-arithmetic.md#tolerance-sources).
The Boolean traversal selects reified rows and both sides of disequalities.
The float LP decides node bounds and infeasibility, and points pass the FlatZinc
source check. A resource stop or unresolved search returns an incomplete result.

`--exact` zeroes the tolerance, so completion and LP certification are exact. It
preserves continuous variables and open bounds, routes linear
satisfaction through the shared real/mixed theory and requires exact certification
for continuous objectives. Unsupported exact models decline. Overflow during lowering and integer constants that
binary64 cannot represent decline with a diagnostic.

#### Rounded FlatZinc bounds

Exact mode checks mathematical arithmetic over parsed binary64 literals and keeps
every declared bound. For example, binary64 `0.01 * 200` exceeds `2.0` by
`3/72057594037927936`: rounding the result to `2.0` violates the defining row.
The real rows and declared bounds retain those exact binary64 literals. An image
within the declared slack of its bound is accepted under the numerical policy;
zero tolerance requires the exact defining relation and bound together.

### MiniZinc output rendering

FlatZinc assignments come from the explicit output clause or the declarations
marked `output_var` and `output_array`. A model with an empty output specification
still emits a solution separator.

Exact coordinates are emitted as `% klause-exact:` comments beside
MiniZinc-compatible decimal assignments. Rational coordinates retain their fraction;
irrational coordinates use `root(index;[c0,c1,...])`, naming the selected real root
of the rational polynomial in ascending coefficient order. High-degree definitions
use `root(index;{degree:coefficient,...})` with nonzero terms. Under a positive feasibility
tolerance, decimal assignments are checked jointly against all source real declarations
and relations, both as binary64 values and as exact decimal text.
`% klause-float-rounding: x = tolerance` identifies an adjusted coordinate. Failure to
find a checked point withholds the solution block with an explicit publication error.
Exact-coordinate comments retain the original witness, independently of this decimal point.
For optimization, `% objective=` reads the named source objective from this same
published decimal assignment. At zero tolerance it instead uses the exact coordinate
when available. `% klause-exact: _objective` always describes the exact-coordinate
comments; `_objective` assignments requested by the output protocol use the decimal
coordinate. The `.ozn` applier uses the same bindings and objective metadata.
At zero tolerance, decimal assignments are display approximations: each prints its
nearest binary64 value, an algebraic one once
its [narrowed interval](22-exact-arithmetic.md#binary64-values-of-algebraic-scalars)
settles it. `% klause-float-rounding: x = undetermined` marks a coordinate whose
narrowing ran out of allowance, printed as its interval's rounded midpoint, and
`overflow` one past binary64, printed as the largest finite value of its sign. The
fraction or root description retains source authority.
A completion that carries only binary64 coordinates emits decimal assignments.
Float component comments identify source real coordinates. With `-s`, a source
declaring float variables reports `floatApproximation=false`. Accepted source
satisfaction and completed optimization use the standard terminal marker;
interrupted optimization keeps its incumbent without an optimum marker, and an
unsupported source operation remains UNKNOWN.
Caller declaration-range overrides still withhold default-source completion claims.

The MiniZinc `OznEvaluator` renders bindings through the parsed `.ozn` output
model with signed 64-bit integers. `OznApplier` adds metadata and solution
separators. `array1d` through `array6d` keep contiguous index sets and
row-major order, and subscripts are checked against every axis. Ranges stay
symbolic; expansion, comprehensions and Cartesian products are limited to
1,000,000 elements. Overflow, unsupported sizes and invalid subscripts raise
`OznParseException` without publishing a partial solution block.

The CLI's optional complete-assignment comments retain original named integer and
Boolean coordinates after reconstruction, including variables absent from the output
model, and the original objective. A framed block precedes the solution separator;
it carries no validation or proof claim. Capture admits at most 65,536 names, four
MiB of name characters and eight MiB of assignment text. Float or set coordinates
and exceeded limits emit an unavailable marker instead of a partial block. Capture
is disabled by default and spends the invocation's output work and time.

---

Previous: [3. Input semantics and the schema DSL](03-input-semantics.md) · [Contents](README.md) · Next: [5. LP, MPS and SMT-LIB](05-arithmetic-formats.md)
