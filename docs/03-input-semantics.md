# 3. Input semantics and the schema DSL

A frontend preserves source declarations, relations, objective and names in a shared
model. Numeric interpretation belongs to the captured semantics; execution selection
belongs to the pipeline. This chapter defines the common contract and the Kotlin
schema frontend. The next two chapters cover file formats.

`lowering` owns the shared problem builder, Boolean encodings, implied-factor
tracking and checked integer expression bounds. Each frontend decides how to
represent a source expression whose bounds exceed its coordinate range.
Whole-model recognition works on captured factors in preparation, where it
can spend the solve allowance and leave the source intact on interruption.

## Source contracts

| Source | Detailed contract |
|---|---|
| Kotlin schema DSL | [Schema lowering](#schema-lowering): float representation, exact products and refused contexts |
| Problem serialization | [Problem serialization](#problem-serialization) preserves any `Problem` and its captured semantics |
| DIMACS, WCNF, OPB/WBO and XCSP3 | [Finite formats](04-finite-formats.md): encodings and objectives |
| FlatZinc | [FlatZinc semantics](04-finite-formats.md#flatzinc): Boolean channels, source real arithmetic and reconstruction |
| MPS | [MPS semantics](05-arithmetic-formats.md): decimal correspondence, exact certification and tolerances |
| SMT-LIB | [SMT-LIB semantics](05-arithmetic-formats.md#smt-lib-source-semantics): admission, lowering and exact models |

## Numeric authority and execution selection

Formats declare their defaults as
[typed source semantics](02-model.md#typed-source-semantics) that caller overrides
replace before lowering; [source setup](23-api.md#source-setup) consumes them.
MPS attaches its original linear snapshot to the same setup, which routes its lowered
model like any other source and qualifies results under its captured certification policy.

| Source | Numeric authority |
|---|---|
| Library IR and schema DSL | Declared integers, binary64 rational real coefficients and explicit exact objective coefficients |
| FlatZinc and compiled MiniZinc | Float components use binary64 rational literals, accepted within the declared tolerance or exactly at zero tolerance |
| SMT-LIB | Exact numerals, lexical scopes and original declarations; no invented integer domains |
| MPS | Decimal authority at zero tolerance and binary64 authority at positive tolerance, with source indicator conditions and objective units |
| XCSP3 | Finite integer arithmetic only |
| DIMACS/WCNF and OPB/WBO | Boolean declarations and exact integer weights |

An exact source representation does not select an arithmetic engine. Completion
consumes captured encoder support, and a numerical representation limit can
withhold one projection while the source model stays the same. See
[encoder composition](17-theories.md#extension-roles-and-completeness).

## Finite and open models

A frontend admits only syntax it can preserve losslessly under its declared
semantics. A supported model can still receive UNKNOWN from an incomplete or
resource-limited solve; unsupported syntax keeps its own diagnostic.

Source routing chooses a finite solve, an open-theory solve, a refutation or an
unsupported result. It can first prove that open integer sides have finite bounds,
using a slice of the preparation allowance; failure to close a bound never replaces
it with a guessed domain. `--param open-bound-proof=false` disables that proof for
MPS, SMT-LIB and exact FlatZinc.
A positive feasibility tolerance selects numerical branch-and-bound for admitted
open linear MPS and FlatZinc models and numerical spatial branch-and-bound for
polynomial factor sources. A numerical bound proof can narrow open sides during
route selection.

A typed linear source with only integer declarations uses exact working rows and
bounds widened by its absolute feasibility slack when the nominal model does not
cover the accepted points. Preparation applies the slack in source units before
clearing denominators or rounding integer bounds. Exact finite checking can own an
integer row whose optional LP projection underflows. Relative slack that changes
the accepted set leaves nominal finite refutations and optima without source authority.

`-e` selects complete traversal, local search, ALNS or a mixed portfolio over the
selected route. Supported linear and polynomial sources keep the same constraints
and objective across those strategies. FlatZinc floats keep their original source.
SMT-LIB can fall back to open local search
for an unsupported fragment, supplying witnesses without a completeness claim;
exact FlatZinc declines unsupported open fragments. MPS keeps finite search for
bounded integer choices and the exact linear theory for surviving open integers (see
[MPS semantics](05-arithmetic-formats.md#routing-and-result-strength)).

## Solving coverage

This is current execution coverage, separate from what a frontend can parse.
The format chapters define source-specific admission and strategy limits.

| Model family | Mechanisms | Boundary |
|---|---|---|
| Boolean and finite integer factors | Finite propagation and backtracking; local search and portfolios | Refutations and optima require completed traversal and proof checks |
| [Difference logic](17-theories.md#difference-logic) | Shared exact linear checks with integer difference propagation | Open integer and rational real coordinates |
| [Linear real arithmetic](18-linear-arithmetic.md) | Exact real theory or certified LP completion | Bounds, strictness and Boolean structure stay authoritative |
| [Linear integer arithmetic](18-linear-arithmetic.md#linear-integer-arithmetic) | Shared search, exact linear checks, integer reductions and branching | Open integer state stays theory-owned |
| [Linear mixed arithmetic](18-linear-arithmetic.md#linear-mixed-arithmetic) | Exact linear checks with integer branching | Relaxation feasibility alone does not establish integrality |
| [Nonlinear integer arithmetic](19-nonlinear-arithmetic.md) | Exact integer candidates and repairs; quadratic optimization by integer branching | Incomplete; exhausted allowances yield UNKNOWN |
| [Polynomial real arithmetic](19-nonlinear-arithmetic.md#polynomial-real-arithmetic) | Exact conditioned completion or numerical spatial branch-and-bound | Finite factors and affine numerical objectives compose |
| [Transcendental real arithmetic](19-nonlinear-arithmetic.md#transcendental-real-arithmetic) | Exact function completion beside native finite factors, shared traversal and LS/ALNS | Incomplete; traversal can improve rational-valued polynomial objectives; an undecided cutoff leaves best-found |
| [Quadratic optimization](19-nonlinear-arithmetic.md#quadratic-objectives) | Checked convex bounds, objective-image completion and integer splits | Nonconvex or unresolved branches withhold global claims |

A relaxation supplies deductions, not support for omitted source constraints.
[Factor capabilities](../klause/src/commonMain/kotlin/com/eignex/klause/solver/FactorExecutionCapabilities.kt)
list the implemented engine roles.

## Arithmetic role preservation

Arithmetic products retain every operand occurrence and the separate result role,
including coordinates shared by several roles, and remapping preserves those
positions. Native projections and selected encodings describe the same source
equation. Bounded integer/real products keep finite completion when available.

Schema multiplication, FlatZinc `int_times` and XCSP3 `mul` retain repeated operands
and result aliases. Fixed nonnegative powers from the schema, FlatZinc, SMT-LIB
and XCSP3 retain `Power`. SMT-LIB can capture an open integer operand or result
for bound closure during setup. Polynomial snapshots keep native power expressions.
MPS, DIMACS and WCNF have no product path. OPB/WBO monomials are
conjunctions: repeated literals are idempotent and complementary literals make the
term false.

## Absolute-value source forms

Schema integer `abs` and `realAbs`, FlatZinc `int_abs` and `float_abs`, SMT-LIB
integer `abs` and XCSP3 `abs`/`dist` retain [absolute-value relations](02-model.md#absolute-value-relations)
as `Abs`, using its wide affine form for wide SMT-LIB and XCSP3 operands and its
real form for FlatZinc floats.
SMT-LIB real `abs` is unsupported, and the other file formats have no absolute-value
syntax.

## Execution metadata

`ir.SearchHints` carries ordered Boolean/integer variable groups, selection intent,
fallback policy and solution guidance. Frontends translate syntax into these groups
before finite execution; real columns never enter integer branch groups, and
backtracking owns selector allocation.

## Problem serialization

`formats.ProblemSerializer` implements `KSerializer<Problem>` for native problem
interchange. Pass `ProblemSerializer.default` to CBOR or ProtoBuf with default options,
or register it contextually for a `@Contextual Problem` field in a serializable record.
The binary formats carry the document fields and typed factor payloads, with exact-real
expressions encoded as typed operations. Construct a `ProblemSerializer` with the same
custom registry for both writing and reading when a model uses additional factors.

`formats.json.ProblemJson` writes a `Problem` as one document and reads it back
unchanged, whether the model came from the IR, the schema compiler or a file format.
Decoding a written document and encoding the result reproduces it exactly.

```json
{"bools": 2,
 "ints": [{"lower": 0, "upper": 9, "values": [[0, 2], [7, 9]]}, {"upper": 5, "box": [[-100, 5]]}],
 "reals": [{"lower": 0.0}],
 "factors": [{"clause": {"literals": [0, 3]}},
             {"linear": {"vars": [0, 1], "op": "LE", "coefficients": [1, -1], "bound": 4}}],
 "implied": [1]}
```

Variables are column ids, and a Boolean literal is the `Lit` code `2·variable + negated`.
Typed factor payloads carry Boolean literals, integer columns and real columns separately rather
than exposing internal `Term` bit packing. An absent integer or real
bound is open. `values` lists a declared value set as disjoint `[lo, hi]` runs, so a
sparse column costs its run count rather than its span; `box` lists the finite fallback
box a lane materialized for a column with an open side, which declares nothing. Real
bounds keep their binary64 values, signed zeros included. The document also carries
implied-factor indices, `symmetryBreaking`, non-default resource `settings` and the
declared and effective source `semantics`, each omitted at its default.

Each factor is `{key: payload}`, written by the `factor.codec.FactorCodec` registered for
its exact class, so native kinds and options survive without decomposition or narrowing.
Constants keep the width they were built at: 64-bit integers are numbers, wider
integers and exact rationals are decimal strings such as `"-3/4"`, and binary64
constants use the shortest exact decimal. `FactorCodecs.builtin` covers every factor a
source model can hold. Engine projections appended to a prepared model
(`ExactSearchRow`, encoded theory rows and objective bounds) carry
derived search state and have no codec.

A custom factor persists by registering a codec with a serializable payload class:

```kotlin
val json = ProblemJson(FactorCodecs.builtin + factorCodec<Parity, ParityPayload>(
    "parity", { ParityPayload(it.x, it.even) }, { Parity(it.x, it.even) }))
```

Keys, factor classes and payload classes are unique within a registry. Encoding a
factor whose class has no codec, or decoding a key that names none, raises
`MissingFactorCodecException` with the factor's path, such as `$.factors[3]`. Decoding
is strict: unknown fields, malformed runs, incomplete constant groups and factor or model
invariants fail as `JsonFormatException` at their document path. `jsonSchema()`
returns the draft 2020-12 JSON Schema of the documents an instance reads, including
its registered payloads.

## Schema lowering

The Kotlin DSL compiles named declarations and constraints and retains typed handles
for decoding source assignments.

### Declaring and compiling a schema

A schema is a `VariableSchema` subclass. Its delegated properties declare Boolean,
integer, float, nominal and set variables (`boolVar`, `intVar`, `floatVar`,
`nominal`, `setVar`, with optional `opt…` forms), and `constraint` blocks state
relations over them:

```kotlin
class Order : VariableSchema() {
    val a by intVar(min = 1, max = 3)
    val b by intVar(min = 1, max = 3)
    val c by intVar(min = 1, max = 3)
    val unique by constraint { allDifferent(a, b, c) }
}

val schema = Order()
val compiled = schema.compile()
for (sample in BacktrackSolver(compiled).enumerate().take(5)) {
    println(compiled.decode(schema.a, sample))
}
```

`compile()` lowers the declarations into a `Problem` and returns a `CompiledSchema`.
Integer and Boolean variables use finite representations; optional variables add
presence literals and guards, and constraints over them lower to reified or
aggregation-aware forms. `CompiledSchema.decode` maps a sample back to each handle's
Kotlin value, testing presence first for optional handles.

Integer declarations take 64-bit endpoints (`intVar(min: Long, max: Long)`), an open
side (`openIntVar`) or a sparse value set (`intVar(values)`); an open side becomes an
open `Problem` column. A `floatVar` with an infinite bound is open on that side.
`impliedConstraint` and `symmetryBreakingConstraint` mark the factors their relation
posts as implied, and the latter also sets `Problem.hasSymmetryBreaking`.

### Native factors

The DSL reaches every factor a `Problem` can hold. `factor(relation, bools, ints,
reals)` posts any factor built over local ids `0 until n` of each namespace, binding
id `i` to the `i`-th declared variable of the matching list; `factor(node, …)` takes
the same relation as a factor-codec JSON node. The schema stores the node in the
[problem document](#problem-serialization) factor vocabulary, and compilation decodes it with the
registry passed as `compile(factorCodecs = …)`, renames the ids to the compiled
columns and posts the factor unchanged. A native factor is asserted at the top level
only.

Named builders cover the common native relations: `lexLeq`/`lexLt` (one
lexicographic factor at the top level, comparisons when reified), `valuePrecede`,
`allDifferentTuples`, `allDifferentExcept`, `nValue` with excepted values, exact
mixed affine `distinct`, arbitrary-width `linear` and `pseudoBoolean`, rational
`exactLinear`, `cumulative` with variable durations, demands and capacity, and the
real relations `realAbs`, `realMin`, `realMax`, `realElement` and `inValues`.
`nValue` accepts a literal or integer expression as its count target; schema JSON
retains that expression in its `nValue` node. Absent optional integers use zero
when declared, the least declared nonnegative value otherwise, or the greatest
declared negative value when the domain contains no nonnegative value. Their pins
retain 64-bit values exactly.
Compiling a schema and writing its `Problem` as problem JSON therefore covers the
same declarations, factors and options as the problem document itself:

| Problem JSON | Kotlin DSL |
|---|---|
| Boolean columns | `boolVar`, and the indicators of presence, nominal and set variables |
| Integer range, 64-bit or open | `intVar`, `openIntVar` |
| Integer value set | `intVar(values)` |
| Real column, open or closed | `floatVar` |
| Any built-in or registered factor | `factor(relation, …)` or a named builder |
| Implied factors, symmetry declaration | `impliedConstraint`, `symmetryBreakingConstraint` |
| Settings and source semantics | `compile(config, semanticOverrides)`; the declared format is `SCHEMA` |

An open column's fallback `box` is not a declaration; the DSL leaves it at the full
signed-word range.

`CompiledSchema` retains one original source binding; `sourceId` and `sourceRealId`
refer to its original namespaces. Source solver factories compile a schema once and
attach fresh invocation state per operation. A private view cannot suppress an
admitted original complete arm, and decoders reject a foreign frame.

Helper objectives keep their finite native frame plus a pairing to original typed
coordinates. Source `optimize` resolves it through the exact quadratic carrier,
including coefficients wider than binary64's integer precision, and
`CompiledSchema.sourceObjective` exposes the exact objective. `optimizeOpen` uses a
lossless linear mapping when representable and otherwise returns unsupported.

### Schema JSON

`definition()` snapshots a schema as a `SchemaDef` of `SchemaEntry` rows, the model
the compiler reads. Its JSON form gives each node one operator key holding its
operands: a named reference is `{"ref": name}`, an integer literal is a bare number,
positional operands follow the Kotlin field order and other nodes name their fields
with defaults omitted. `JsonSchema.parse` reads such documents and
`JsonSchema.jsonSchema()` returns the draft 2020-12 JSON Schema derived from the
same serializers.

```json
{"entries": {
  "size": {"int": [1, 10]},
  "shift": {"nominal": ["day", "night"]},
  "nightMinSize": {"constraint": {"implies": [
    {"nominalEq": ["shift", "night"]},
    {"ge": [{"ref": "size"}, 3]}]}}}}
```

| Vocabulary | Keys |
|---|---|
| `SchemaEntry` | `bool`, `presence`, `nominal`, `int`, `intDomain`, `float`, `set`, `multiple`, `constraint`, `implied`, `symmetryBreaking` |
| `IntExpr` | `ref`, literal, `add`, `mul`, `truncDiv`, `truncMod`, `pow`, `abs`, `min`, `max`, `if`, `element`, `card` |
| `BoolExpr` logic | `ref`, `notRef`, `nominalEq`, `not`, `and`, `or`, `xor`, `implies`, `iff`, `atMost`, `atLeast`, `cardinality`, `pseudoBoolean` |
| `BoolExpr` relations | `le`, `lt`, `ge`, `gt`, `eq`, `ne`, `floatLinear`, `realEq`, set `in`, `labelIn`, `subset`, `disjoint`, `setEq` |
| `BoolExpr` globals | `allDifferent`, `symmetricAllDifferent`, `inverse`, `table`, `regular`, `costRegular`, `mdd`, `costMdd`, `circuit`, `subcircuit`, `cumulative`, `cumulativeVars`, `disjunctive`, `sort`, `increasing`, `diffn`, `lexLess`, `nValue` and the `…Opt` presence forms |
| `BoolExpr` native | `factor`: a factor-codec node with its `bools`, `ints` and `reals` bindings |
| `SetExpr` | `ref`, `elements`, `labels`, `union`, `intersect`, `diff` |
| `ContinuousRealExpr` | `affine`, `mul`, `pow` |

Integer vocabularies accept only integer literals; `floatLinear` keeps binary64
coefficients, and exact real expressions form their own vocabulary. Decoding is
strict: unknown keys, wrong operand counts and constructor invariants fail at their
document path, such as `$.entries.size.int[1]`. `ModelJson.catalog` composes the
vocabularies into other compact formats; non-JSON formats keep the sealed-class
representation.

### Renaming references

Each expression family and `SchemaEntry` has `mapReferences`, which rewrites every
variable reference: integer, Boolean, set and continuous operands, global arrays,
optional-form presence lists and the value a `presence` entry gates. Nominal labels
are values and stay unchanged. `SchemaDef.renameDeclarations` applies one function
to the entry keys and to every
reference inside the entries, preserving order, and rejects two entries mapped to
one name. A rename that merges two coefficients of one continuous affine term is
rejected, since adding them would round in binary64.

### Portable expressions

Schema JSON and Kumulant share one expression profile, so a fragment such as
`{"ge": [{"ref": "value"}, 0]}` is a schema constraint or a statistical filter. The
host fixes the numeric environment: schema integer expressions evaluate exactly,
Kumulant scalar expressions in binary64, rounding each node in the nesting given. A
key names one mathematical operation everywhere; an environment that cannot
evaluate it rejects the expression rather than reinterpreting it.

| Shape | Keys |
|---|---|
| reference | `{"ref": name}` |
| literal | bare number |
| single bare operand | `abs`, `not` |
| two operands, left then right | `add`, `mul`, `min`, `max`, `pow`, `and`, `or`, `lt`, `le`, `eq`, `ge`, `gt` |
| condition, then, else | `if` |

A schema binds each reference to the declared variable of its operand's sort, and
compilation fails naming an unbound one. An integer literal is a number with an
integral value in 32-bit range, in any notation such as `100`, `100.0` or `1e2`, and
`pow` takes a nonnegative integer literal exponent with `0^0 = 1`. Literals such as
`2.5`, and any other exponent, are binary64 only, and integer vocabularies reject
them. Both environments write integral values as integer tokens, so integral
fragments stay portable. Two-operand keys take exactly two operands in binary64,
where a longer list would hide the rounding order. Integer vocabularies also decode
`add`, `min`, `max`, `and` and `or` over any nonempty list, and name truncating
division `truncDiv` and `truncMod`, whose remainder takes the dividend's sign.
`div` is binary64 division with IEEE 754 non-finite results, and integer
vocabularies reject it. Klause's other keys, and Kumulant's `sub`, `neg` and
transcendental functions, are extensions of one side.

Schema JSON writes the Kotlin DSL's integer and Boolean trees in portable shapes.
`add`, `min`, `max`, `and` and `or` nodes with more than two children nest to the
left, so `x + 1 + 2` is `{"add": [{"add": [x, 1]}, 2]}`. Subtraction adds the
negated operand, and negation and constant multiplication are `mul` with the integer
constant first, so `x - y` is `{"add": [x, {"mul": [-1, y]}]}`. Integer evaluation
is exact, so the nesting never changes a value. Decoding keeps every grouping except
an `add`, `and` or `or` chain nested in the first operand, which merges into its
parent as the DSL's `+`, `and` and `or` build it, and reads `mul` with a numeric
left operand as a scaled term. Canonical documents therefore re-encode unchanged,
and trees built with the DSL operators and receiver helpers such as `x.min(y)`
decode to the trees that encoded them; an n-ary `minOf` or `maxOf` decodes as its
nested chain.

The Kotlin builders of both libraries spell the shared operations alike: infix
`lt`, `le`, `eq`, `ne`, `ge` and `gt` with a literal on either side, arithmetic
operators with literal operands, the receiver helpers `x.abs()`, `x.min(y)`,
`x.max(y)` and `x.pow(n)`, and `ifThenElse(cond, then, otherwise)` with literal or
expression branches. Integer `/` and `%` build `truncDiv` and `truncMod`, and
`minOf` and `maxOf` build the variadic integer forms. Each library keeps its own
nodes, so equal spellings can still encode differently: Klause writes `ne` with its
own `ne` key.

### Integer extrema and selection

Nested integer `min`/`max` expressions retain `ArrayMinMax` factors over their
operands, including repeated references. Array selection retains a zero-based
`Element`, and integer conditionals channel their condition to a 0/1 index over an
`Element` of the else and then values. Reified surrounding comparisons keep the
original condition polarity. Reified `nValueOpt`, `cumulative` and `cumulativeOpt`
retain compact `Reified` wrappers around `NValue` and `Cumulative` over full-width
64-bit columns without enumerating domains or horizons at compile time; structural
presolve decomposes them under the preparation budget when needed. Reified `circuit`
and `subcircuit` retain `Reified` wrappers around `Circuit`, so the successors alone
decide the relation and an out-of-range successor makes it false. Finite consumers
use native filtering and scoring; arithmetic consumers use the
[selection encodings](02-model.md#factor-projection-selection).

Shared `lowering` helpers on `ProblemBuilder` construct finite integer auxiliaries,
affine defining equalities, Boolean-to-integer channels and native arithmetic and
selection relations for the schema and XCSP3 frontends. Schema lifting reports
a materialization error when a native product or absolute
value requires a result beyond one signed-word column. Frontends retain source
names, diagnostics and definition hints. Schema and FlatZinc lowering refer to a
generated column by id alone, so it never enters a source name map and no declared
spelling can alias it.

### Integer division

Integer `/` and `%` share one truncating `DivMod` relation for the same operands,
so quotient and remainder stay correlated. The schema requires the denominator
domain to exclude zero. See [integer division relations](02-model.md#integer-division-relations).

### Schema floats

`schemaSemantics` declares binary64 literal authority, continuous reals and
absent-value canonicalization. Compilation resolves `SemanticOverrides` and
keeps the result on `Problem.semantics`. Every declaration states its range,
including open sides, so undeclared-range overrides do not apply. Compilation
preserves real bounds, strict comparisons, disequalities, reified rows and nonlinear
relations. `CompiledSchema.problem` retains these source coordinates; float
handles decode real values and build objectives over their original real columns.
Source strategies select complete arithmetic or finite leaf completion where
available; unsupported operations return undecided.

### Product representations

| Form | Source relation | Execution |
|---|---|---|
| `Product` (`INTEGER`) | Int × Int → Int | Finite propagation and search |
| `Product` (`MIXED`) | Finite Int × Real → Real | Exact linear completion once the integer is fixed; LP relaxation otherwise |
| `Product` (`REAL`) | Real × Real → Real | Exact polynomial completion beside finite factors |

The DSL admits product equalities such as `(x * x * y) eq z`, `(x * y) eq 2.0`
and `((x + 0.5) * y) eq z`; multiplication by a constant stays affine.
`ContinuousRealEquality` reuses equal subexpressions and lowers to products and
exact affine rows without floating multiplication. Boolean reification of these
equalities is unsupported.

---

Previous: [2. Model representation and ownership](02-model.md) · [Contents](README.md) · Next: [4. Finite formats and FlatZinc](04-finite-formats.md)
