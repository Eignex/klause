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

The resulting `CnfDocument` lowers each clause to a `Clause` factor over 0-based
Boolean variables. An empty clause lowers to a fresh marker variable constrained
both true and false, so the contradiction stays an ordinary factor.

## WCNF

The WCNF parser accepts both the header form `p wcnf <variables> <clauses> [top]`
and the headerless form, in which hard clauses start with `h` and the variable count
grows with the literals seen. Each other clause starts with a nonnegative weight;
with a header, a weight at or above `top` marks a hard clause. An empty hard clause
makes the instance unsatisfiable; an empty soft clause is always violated and adds
its weight to a fixed cost; a zero-weight soft clause imposes nothing.

`Dimacs.parseWcnfSource` captures the hard factors and the weighted clauses in
original Boolean coordinates. Soft clauses own their distinct literals and a
weight. Tautologies carry zero cost. The combined fixed cost of empty soft
clauses fits a signed 64-bit value, and assignment costs sum exactly even when
they exceed that range.

The WCNF CLI attaches that source objective even when the hard model has no
clauses. A source composed entirely of unit penalties uses the ordinary
linear objective path when the sum of its fixed cost and penalties is at
most 2^53. Equal weights fold into the source columns. When weights differ,
objective-aware preparation prices exact two-way unit channels in a working
model, using their definitions for the local-search gradient. The source
reconstruction drops the channel columns. Other sources retain their original
Boolean coordinates and local search scores violations directly. A
worker that needs a linear objective uses a private view in which foldable
unit costs enter the Boolean objective when all weights agree. Other unit
costs use a positively priced literal with a two-way channel for branching and
propagation. Each longer soft clause uses a positively priced guard. Every
source point extends at its exact cost. A point in the private view projects
to a source point of equal or lower cost. Complete workers can use their
regular objective bounds. Published points use original coordinates and their
exact source costs.

`Dimacs.parseWcnf` also exposes the document API. Its `toProblem` method gives
callers the linear encoding with the equivalence clauses and Boolean fold
definitions that fix the cost at every feasible point in that encoding.

## OPB and WBO lowering

OPB statements end with `;`. `min:` introduces the objective, and every other
statement is a relation `terms op bound` with `>=`, `<=` or `=`. A term is an
integer coefficient followed by one or more literals `xN` or `~xN`; several literals
form a product, the conjunction of those literals. Lines starting with `*` are
comments, and the variable count is the largest index referenced. WBO adds a
`soft:` header with an optional top cost and soft relations prefixed by a bracketed
nonnegative cost. Coefficients and bounds are parsed at arbitrary integer width.

The parser consumes one semicolon-terminated statement at a time. Direct loading
from a regular file makes a first pass to find the largest source variable index
and final soft top. Auxiliary variables follow the source variables. The second
pass lowers each statement in order before reading the next, releasing its syntax
and temporary term arrays. One-shot streams lower from a parsed source document.

Lowering gives each distinct product one shared AND indicator, recorded as a
`BoolFoldDefinition` for consumers that maintain Boolean definitions. A hard
relation becomes `PseudoBoolean`; a soft relation becomes `ReifiedPseudoBoolean`
with a fresh satisfaction literal, and its cost enters the objective on the negation
of that literal. A soft top adds the hard relation that the total violated cost
stays below the top. With a positive top and nonnegative costs, a penalty at
or above the top rules out a violation. Its predicate enters the hard model
directly. The remaining soft rows supply the objective penalties and the
terms of the top constraint.

Coefficient width allocates no integer channels and selects no other relation;
[weighted Boolean consumers](02-model.md#weighted-boolean-relations)
choose their arithmetic from the same exact constants. Within one streaming load, short
signed-word hard rows with identical ordered coefficients and bounds can share
immutable constants. Objective normalization
combines repeated and complementary literals, negation offsets and soft penalties
with exact integers; only the final coefficients and constant must fit signed
64-bit values, or `OpbLoweringException` is thrown.

## XCSP3 lowering

`Xcsp3.parse` streams the XML instance in one forward pass, materializing only one
variable, constraint or objective subtree at a time. Variables are integer `var`
and `array` declarations; arrays declare one variable per cell, named `x[i][j]`,
and may give different cells different domains. The frontend sorts and merges
declared integer values and ranges into runs, then builds each `IntDomain` under
the configured storage policy without enumerating gaps. Only the first objective is
used: `minimize` or `maximize` over a `sum` (with optional coefficients), a
`minimum`/`maximum` through an `ArrayMinMax` auxiliary, or an `nValues` count.
Any other variable kind, constraint or objective type is rejected with
`UnsupportedXcsp3Exception`; the frontend never drops a constraint it cannot encode.

Constraints keep their global structure where Klause has a matching factor:

| XCSP3 constraint | Retained relation |
|---|---|
| `extension` | Positive tables become `Table` with wildcards and ranges in short tuples; negative tables are complemented into a `Table` when the domain product is at most 10^6 and become nogood clauses otherwise |
| `intension` | Linear relations become `Linear` (unconditional or reified); disjunctions of single-variable comparisons become one `ComparisonClause`; other Boolean structure uses Tseitin literals |
| `sum`, `count`, `knapsack`, `binPacking` | Exact linear rows over the terms or over reified 0/1 channels; `count` needs one constant value, `binPacking` constant sizes and a `le` capacity, constant per-bin limits or loads |
| `allDifferent`, `allEqual`, `ordered`, `instantiation` | `AllDifferent` (with `except`, per row and column for matrices), `AllDifferentTuples` for multiple lists, pairwise equalities, `Increasing` chains (or difference rows with lengths) and fixings |
| `element`, `channel`, `minimum`, `maximum` | `Element` (including constant and variable matrices), `Inverse` and channel rows, `ArrayMinMax` with optional index |
| `cardinality`, `nValues`, `precedence`, `lex` | `GlobalCardinality` (with `closed`), `NValue`, `ValuePrecede`, `LexLess` chains including matrix rows and columns |
| `regular`, `mdd` | `Regular` automata; a cleanly layered MDD becomes an `Mdd`, other diagrams fall back to an automaton |
| `cumulative`, `noOverlap`, `circuit` | `Cumulative` with a `le` capacity; one-dimensional no-overlap as unit `Cumulative`, boxes as `Diffn`; `Circuit` with subcircuit semantics and a size constraint |
| `group`, `slide`, `block` | Instantiated per argument row; groups reuse one parsed automaton or support table across rows |

Some forms are rejected because the retained factor cannot express them, such as
`zeroIgnored="false"` no-overlap, a `circuit` with a nonzero start index and
`binPacking` conditions other than an upper capacity.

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

Auxiliary bounds use exact affine sums and corner products. When a nested product
exceeds a signed word, exact defining rows split its operands into signed digit
representations. Native products multiply the digits, and the weighted sum stays
affine for subsequent arithmetic or comparison. Wide absolute values use that
same digit representation with an affine `Abs` relation when the operand can take
both signs. A native operation that requires one column reports an unsupported
materialization if its operand still needs a wider range.

Integer conditionals retain a native `Element` over their else and then values
with a 0/1 condition channel. Constant and variable matrix selection retain native
`Element` factors with row-major index equalities and per-axis bounds, so an
invalid column never selects another row's cell. Vector selection and indexed
extrema read `list@startIndex`; conflicting offsets and `rank="first"`/`"last"`
selection decline. Channels preserve each list's index offset in inverse mappings
and partial implications.

Boolean-valued arithmetic terms use fresh 0/1 integers tied to their source literal
by a reified equality. Unit equality terms `x = v` of sums and sum objectives and
`binPacking` memberships share one such indicator per `(x, v)` within a compile.
Counts reuse those indicators, and counting ones over a declared binary integer
uses the integer itself. An eligible declared count result owns the sum directly;
count results and reused channels carry typed definitions.
Direct products of a Boolean and an integer use their declared equality output
instead, and an extremum whose condition is `(eq, v)` posts its `ArrayMinMax`
onto `v`. Top-level intension equalities with `min` or `max` also retain the
declared result in either orientation, unless it occurs within the operands.
The frontend records which auxiliaries, selection results and affine
outputs are functionally defined, so
[local search](12-local-search.md#maintained-literal-channels) can derive them
from their inputs instead of searching them. `Xcsp3Problem.definitionHints` adds
[typed relations](02-model.md#source-definition-hints) for materialized affine
terms, declared `binPacking` loads, extremum results and the shared indicators,
which local search materializes without the factor-shape guards that bare
references need. Source factors remain the authority for every constraint.

### Arithmetic relations

Comparison disjunctions normalize unit coefficients and strictness over exact
integers. Comparisons that hold for every signed-word value satisfy the
disjunction, and comparisons that hold for none drop out of it.

Constant set conditions and intension membership normalize their sets into
disjoint inclusive intervals, merging overlaps and adjacent members. Membership
is a disjunction of singleton equalities and pairs of bounds. Reified bounds and
Boolean connectives keep both directions of this relation for negation and nested
expressions. The encoding grows with the number of intervals.

Top-level `ne(dist(x,y),k)` with a constant integer `k` posts exact linear
disequalities for the two signed differences, without materializing the distance.
Zero needs one disequality; a negative distance is impossible, so its disequality
imposes no constraint. Nested and reified distance expressions keep their arithmetic
relation. The equivalent top-level `ne(abs(sub(x,y)),k)` form uses the same rows.

Complete connected groups of unconditional unit-coefficient affine disequalities
can additionally retain collective distinctness, even when the source uses no
global. Recognition checks every pair against exact offsets anchored at one
variable. Ambiguous triangles and incomplete or inconsistent groups decline.
It indexes at most 65,536 rows, 512 variables, 32,768 distinct labelled edges and
eight labels per pair, and spends at most one million adjacency/label probes with
cooperative cancellation. Exceeding collection limits discards the optional index;
no source row is removed. Reified and soft constraint attributes are unsupported
and rejected, including group templates and streamed group/block containers.

Each admitted group retains one exact affine `AllDifferent` over the original integer
coordinates and replaces every indexed source row with its verified pair label,
including duplicate and reversed rows. Other labels and uncommitted groups retain
their source rows. The global and its covered-row removals commit together;
cancellation can leave completed groups committed without changing other rows.
No auxiliary domains, equality channels or definition hints are
materialized. Finite matching/Hall propagation applies bounds and hole deductions
directly to source domains; lazy reasons read those domains at the deduction's
trail position. Offset arithmetic remains exact beyond signed-word endpoints.
Recovery cancellation skips uncommitted optional work.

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

When effective endpoints differ
from the defaults, the output protocol prints them and withholds default-source
refutation, unboundedness and optimum markers.

### Integer relations

Integer min/max predicates retain `ArrayMinMax`; integer and Boolean array selection
retain one-based `Element` relations with ordered repeated entries. Within one
FlatZinc compilation, Boolean element entries and results share a 0/1 integer
view per signed literal. The view's defining factor is ordinary if any of its
lookups is ordinary, independent of their order. Set selection
shares one index across membership indicators and forbids members outside the result
universe. An intersection forbids inputs from sharing any member outside the result
universe. Integer set membership keeps signed-word values.

Set difference requires every left-hand member outside the result universe to
belong to the right input.

`int_div` and `int_mod` share truncating
[DivMod](02-model.md#integer-division-relations) relations for identical operands,
linking separately declared outputs by exact equalities. A divisor domain containing
zero keeps its nonzero alternatives.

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

The frontend recognizes `bool2int` channels independently of constraint order.
Nonnegative weighted sums of channelled integers constrained to zero lower to
Boolean conjunctions over the complemented inputs; reified sums use the shared
clause encoder. Positive bounds and signed sums keep arithmetic propagation. If the
eligible rows would expand to more than 32,768 clauses in total, all of them keep
arithmetic propagation, so constraint order never selects a partial encoding.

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
| Tables and languages | `Table`, `Regular`, `Mdd` |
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
signed-word bounds. Open integers in CP-only globals, variable/negative powers and
arbitrary real functions remain unsupported. The advertised predicate list lives in
[redefinitions.mzn](../klause-mzn-lib/share/minizinc/klause/redefinitions.mzn).

### FlatZinc floats

Canonical compilation retains original real declarations and real relations.
`FlatZincProgram.problem`, `sourceProgram` and `sourceAttachment()` share
one source frame. Setup selects the source's finite, linear, polynomial or heuristic
route under the declared feasibility tolerance, or exactly at zero tolerance. A route
without an admitted strategy returns undecided.

Supported float operations retain exact relations: strict and reified comparisons,
real `Abs`, real `ArrayMinMax`, constant-array real `Element`, constant scaling,
products and division, a product with a nonzero divisor. Finite float choices
become `RealFiniteDomain` memberships, products with a finite operand keep
real `Product` with the declared values, and
unrestricted products go to [polynomial completion](19-nonlinear-arithmetic.md#polynomial-real-arithmetic). Linear
consumers install alternatives privately; an LP relaxation alone never establishes
membership or a product.

At zero feasibility tolerance, affine float images can also derive exact integer
predicates. A positive tolerance keeps the real comparison without that substitution:
the defining float rows admit slack, so their affine image need not be exact.

`float_min`, `float_max` and the native `array_float_minimum` and `array_float_maximum`
state one extremum over all their operands. A positive tolerance states it in selector
form, through `lowering.lowerRealExtremum`, instead of as real `ArrayMinMax`. The result
bounds every operand. One Boolean selector per operand picks the operand the result
equals through an implied `Linear` row, and a `Cardinality` constraint requires exactly one
selector to hold. Search branches on the selectors while the float LP enforces the rows, so
no extremum is left for a leaf to settle. Zero tolerance keeps real `ArrayMinMax` for the
exact routes.

The [FlatZinc transcendental builtins](https://docs.minizinc.dev/en/stable/lib-flatzinc-float.html)
`float_exp`, `float_ln`, `float_log2`, `float_log10`, `float_sin`, `float_cos`,
`float_tan`, `float_asin`, `float_acos`, `float_atan`, `float_sinh`, `float_cosh`,
`float_tanh`, `float_asinh`, `float_acosh` and `float_atanh` are unsupported.
In both default and exact mode, loading one raises `UnsupportedFlatZincException`
with `unsupported FlatZinc builtin` and the predicate name. FlatZinc does not lower
these predicates to the [transcendental theory](19-nonlinear-arithmetic.md#transcendental-real-arithmetic).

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
the default policy makes the absolute slack at every magnitude. A power
too wide to form is decided from bit lengths where its magnitude settles the row.
Selection from constants is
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
At zero tolerance the LP's optimum can lie off a relation it states only by envelope or
closure; such a leaf, or one with an uncertified completion, is minimized by the exact
search extended with the objective. Each round asks the search for a point
below the incumbent, stated as the strict row `c * x < incumbent`, so the search refutes
every partial choice whose relaxation cannot beat it. The disjunct each relation takes
at that point, and the side of each disequality, leave a polyhedron inside the search
model, and the exact LP over it gives the next incumbent. A refutation proves the
incumbent optimal, or the leaf infeasible when there is none. A polyhedron whose strict
row keeps it from its infimum contributes that infimum as the row `c * x <= infimum`, so
another polyhedron that attains it still decides the leaf. A refuted infimum is the
leaf's floor: its point stands as an incumbent, and the run reports an optimum only
when its best is at or below every such floor. Under a positive tolerance the node
bounds that prune and propagate are the engine's numerical bounds
over the relaxation's [plain rows](20-linear-programming.md#numerical-authority) under
the engine's own tolerance, so a subtree whose only improvement lies at points the
source slack admits beyond that tolerance can be pruned. The
rounds are leaf search work: the minimize path charges them to its slice and can
pause inside a round. The pending leaf retains its cutoff, shared search trail and
branch stack, candidate cell, incumbent and least unattained infimum. Resuming advances
that same round under the cumulative work and containing cancellation scope; it does
not rebuild the search or renew an allowance. Encoding, propagation and exact cell
certification are atomic between safe checkpoints, and their overspend is charged to
later slices. Closing or reseeding the worker releases the pending round. A run-end
stop retires its unfinished search and decides nothing, and a refutation that finishes
as the stop fires is not trusted.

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
and relations, both as binary64 values and as exact decimal text. If nearest rounding
fails, the writer tries adjacent binary64 values within a bounded publication allowance;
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

`OznApplier` renders bindings through the parsed `.ozn` output model with signed
64-bit integers. `array1d` through `array6d` keep contiguous index sets and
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
