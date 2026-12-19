# 2. Model representation and ownership

A source model is an engine-neutral set of declarations, factors and an objective.
Preparation builds finite, heuristic and arithmetic views of it. Source data stays
unchanged while a solve uses it; live operations own mutable state and publish
immutable assignments. A view alone authorizes no result.

## Source declarations and factor data

`Problem` stores source integer declarations as bounds and, where necessary,
`SourceIntDomains` value sets. Mutable search domains belong to `BakedProblem` and
the propagation session; a declaration assigns no engine ownership. Domain tables
record whether their endpoint storage is stable or shares a live array. Views
carrying a shared table retain that distinction even when their model type changes.
Run-backed integer domains subtract sorted exclusions by splitting their present
runs. The work depends on the runs and exclusions, even when the represented
values would fit an indexed span.

A `Problem` owns its structural arrays. `Problem.of` captures the factor array,
implied mask and real bounds once; the list form of `withFactors` captures its factor
list and mask and carries the real bounds from its source. Internal builders transfer
fresh or already-owned arrays through internal constructors without a copy and never
write them afterwards, so derived models may share a source's arrays. Reads return
that storage without allocating, and readers never write it. `Factor` payloads stay
borrowed read-only: every factor, built-in or custom, keeps its payload, membership
and structural key unchanged while any model, plan, lazy operation or proof uses it.
A rewrite creates a fresh source scope.

Real coordinates are declared the same way. `RealFiniteDomain` retains an immutable
finite set of exact binary64 values for one real coordinate. `Power` retains a fixed
nonnegative integer exponent over integer or real coordinates; real powers are
enforced by a selected arithmetic encoder.

## Typed source semantics

A source model records how its syntax must be read. `ir.SourceSemantics` describes
numeric literal authority, float interpretation, default undeclared ranges, source
feasibility tolerance, optimality tolerance, absent optional values and magnitude
conventions. A format declares only the policies that apply to it, and a caller cannot
introduce an absent one.

`SemanticOverrides` replaces applicable policies before lowering. `BoundsOverride`
replaces either default endpoint independently (`BoundOverride.Open` removes one);
declarations with an explicit range keep it (see
[MPS semantics](05-arithmetic-formats.md#declared-policy)). `SourceTolerance` declares slack as
`max(absolute, relative * scale)`, where a row's scale is the larger of its finite
bound magnitude and the sum of absolute term activities. Zero components require
exact checking, and integrality is always exact.
`OptimalityTolerance` declares the optimality gap `max(absolute, relative * scale)`,
with a relative component below one. Optimization ends when a bound the run proved,
`b`, lies within the gap of the incumbent value `z`: `abs(z - b) <= max(absolute,
relative * abs(z))` in source units. This is the absolute-or-relative rule of MIP
solvers, measured against the incumbent and independent of the objective
direction, so a zero incumbent closes within the absolute floor alone and a
negative one by its magnitude. Two evaluations of one point's objective, a source
value `v` and a native value `p`, agree when `abs(v - p) <= max(absolute, relative *
scale)`, where `scale` is the sum of the point's absolute objective term activities,
constant excluded. Zero components require a closed bound and equal values, and an
exact feasibility tolerance makes the effective gap zero.

`EffectiveSourceSemantics` keeps both the defaults and the effective policy.
`relaxesFeasibility` marks a positive feasibility tolerance and `hasOverrides` records any
change; neither supplies proof authority. Source rewrites, baking, presolve views
and private projections preserve this capture, and it selects no route or engine.

Every result carries the interpretation it was produced under: samples, witness
certificates and verdicts expose nullable `semantics`, even when interrupted
without an assignment. Changing witness coordinates discards the old certificate,
and the qualification never promotes a verdict's proof authority.

## Configuration and resources

`ProblemSettings` carries immutable resource metadata, such as the domain-storage
threshold, pre-bake span gate and automatic LP size limits, through source
rewrites and projections. None of it alters the declared solution set. Schema
compilation and format entry points resolve `KlauseConfig.current` once or accept
explicit settings; search effort stays in per-call backend parameters.

## Published assignments and objectives

`Sample`, exact theory assignments and reconstructed witnesses own immutable
coordinates. Array getters return independent buffers, and scalar reads retain
exact integer and rational authority. Replacing coordinates requires a fresh
witness check. `Sample.symbolicReals` retains exact analytic expressions for
transcendental coordinates (see
[exact analytic real coordinates](22-exact-arithmetic.md#exact-analytic-real-coordinates)).

Public linear objective constructors copy caller-supplied coefficient arrays.
Internal builders can transfer ownership of finished coefficients, and engine
objectives can share the captured buffers of a lowered specification. Public
getters return independent copies. Incumbent extensions supply immutable assignment
and objective payloads, or capture producer state in their verifier before acceptance.

## Quadratic objective representation

`ir.QuadraticObjectiveSpec` captures an exact rational constant and ordered
`QuadraticObjectiveTerm` values over typed source IDs. An affine term denotes
`coefficient * first`; a product denotes `coefficient * first * second`, with a
repeated coordinate expressing a square. Coefficients are literal reduced
rationals, and direction belongs to the invocation. Linear objectives bridge into
this representation with unchanged IDs. The
[certificate kernel](22-exact-arithmetic.md#exact-quadratic-certificates) checks
rational convex subproblems, and [polynomial real arithmetic](19-nonlinear-arithmetic.md#polynomial-real-arithmetic)
owns quadratic optimization results.

## Optional completed-result evidence

Completed satisfaction and minimization results can retain optional
`SourceResultEvidence`. It binds exact claims to the original revision, restrictions,
objective and semantics; [derivation checking](16-evidence.md) owns proof coverage.

## Source relations

Factors retain source relations through remapping. Propagation, scoring and
arithmetic consumers build separate projections; a relaxation never enforces a
factor. The relations below describe their semantic distinctions. Consumer mechanics
belong to [propagation](09-search.md#finite-propagation),
[local search](12-local-search.md) and [theory encoding](17-theories.md).

### Source definition hints

Boolean fold definitions own their member literals. A source attachment captures
the list of definitions and shares its immutable entries.

`ir.DefinitionHint` records an integer or Boolean output orientation and its source
relation data, with operand order, constants, multiplicity, strictness and
polarity. Reference hints retain annotations whose functional form is unavailable.
Source factors remain the authority for all constraints. `DefinitionHint.remap`
renumbers every role; a removed required coordinate declines the hint rather than
inventing a value, unless [presolve](07-presolve.md#guarantees-and-source-mappings)
rebuilt it exactly from retained columns. [FlatZinc](04-finite-formats.md#source-definitions)
and [XCSP3](04-finite-formats.md#expressions-and-selection) produce these records, and
[local search](12-local-search.md#source-definition-materialization) materializes its
private view only when requested.

### Distinct integer positions

`AllDifferent` retains integer positions, optional-presence literals and excepted
values. Excepted values may repeat; optional positions participate only when present.
Finite propagation uses matching, bounds or fixed-value deductions according to the
domain representation. Linear and polynomial encoders preserve all three forms.
Hall and assignment cuts require plain mandatory distinctness.

`AllDifferentTuples` retains equal-width ordered rows, including repeated integer
coordinates. Rows must differ in at least one position; values may repeat within a
row. Its representation and engine preparation use space proportional to the source
coordinates, without tuple-pair or domain-product enumeration. Finite propagation
rejects identical variable rows and hashes fully fixed rows, explaining a clash
from the two rows' bounds. This gives an exact assignment check without partial-row
filtering. Local search maintains tuple multiplicities and grades the excess above
one per tuple. A move updates every row reading its coordinate once; zero-count
entries are removed, so state does not retain the walk's history. Full tuple values
resolve hash collisions. Factor preparation and propagation visits remain atomic
linear scans between the engine's cancellation polls.

### Distinct-value counts

`NValue` retains counted positions, target, comparison mode, optional presence and
excluded values. For mandatory positions without exclusions, an exact fixed target
of one reduces to equality and a target at the list arity to `AllDifferent`,
independently of domain span. Finite consumers maintain exact counts; the LP value
hull is a relaxation, and open arithmetic encoders claim no NValue coverage.

### Integer division relations

`DivMod` retains a dividend, literal or variable divisor, quotient and remainder.
`TRUNCATING` rounds the quotient toward zero and gives a nonzero remainder the
dividend's sign; `EUCLIDEAN` requires a nonnegative remainder. Both require a
nonzero divisor, the exact equation
`dividend = divisor * quotient + remainder`, and remainder magnitude smaller than
the divisor's. For values wider than a signed word, `DivMod` also carries an exact
affine digit-view form over a literal divisor so arbitrary-width values remain on
the factor and never enter `IntDomain`, the trail or the LP core.

Frontends share outputs only for identical operands and convention. Schema,
FlatZinc and XCSP3 compilation use a private `lowering.DivModRelationIndex`, keyed
by dividend, divisor coordinate or constant, and convention. Additional outputs get
equality aliases; the index is discarded before solving.
`lowering.DivModEncoding` owns the formulas: linear encoding requires a literal or
fixed divisor, polynomial encoding retains every sign case, and difference encoding
is unsupported. [Local search](12-local-search.md#definitions-and-repairs) maintains
eligible outputs and correlated repairs.

### Absolute-value relations

`Abs` retains `result = |operand|` over integer coordinates, real coordinates, or
wide exact affine integer expressions (keeping arbitrary-width digit sums on the
factor). Linear encoding requires nonnegativity and the disjunction of positive
and negative equalities; polynomial encoding retains the same formula. Aliases and
remapping preserve operand and result roles.

### Extrema and element relations

`ArrayMinMax` and `Element` each cover both integer and real coordinates, and
their linear, difference (integer forms) and polynomial encoders share relation
construction in `lowering`. An extremum bounds every operand and equals at least
one of them; an element guards each selected equality by its exact integer index
value. Native finite projections remain available alongside arithmetic participation
for integer forms, while real `Element` retains integer index-bound propagation.

For real-valued `ArrayMinMax` and `Element`, implied inequalities form a
relaxation and complete encoders also require the selected equality. With a
positive feasibility tolerance, finite satisfaction and optimization use
`lowering.lowerRealExtremum` to state each real extremum as linear rows and
implied `Linear` rows over Boolean selectors. The float LP enforces those rows as search
chooses an attaining operand. Numerical enumeration over the original discrete
coordinates keeps the real extremum leaf-enforced, so ties add no discrete
assignments.

### Linear relations

`factor.arithmetic.Linear` is the single linear factor kind. Terms span separate
Boolean, integer and real column namespaces, stored in canonical column order with
repeated columns summed and zero-sum terms dropped; empty rows are permitted.
Structural hashing orders remapped terms by namespace and full column ID, coalescing
aliases and dropping zero sums, including synthetic IDs used in symmetry refinement.
A binary64 coefficient retains its authored contributions per column, with negative
zero normalized to positive zero, so exact arithmetic reads the rational sum and
source-tolerance checks keep the authored coefficient magnitudes.

The right-hand side is either an interval with at least one finite endpoint (optional
lower and upper bounds, each with a strictness flag) or an excluded point (`!=`).
Equal closed endpoints state equality (`=`), and distinct finite endpoints state a
ranged row sharing one coefficient vector. Strictness stays open only when real
columns or binary64 constants are present; integral rows without real columns
normalize strict `< b` to `<= b - 1` and `> a` to `>= a + 1`, promoting to arbitrary
precision on signed 64-bit overflow. One-sided lower-bounded rows (`>=` or `>`)
canonicalize to upper-bounded rows (`<=` or `<`) by exact negation across every
reification mode and storage width, promoting `Long.MIN_VALUE` constants to arbitrary
precision before negation so canonical counterparts share a structural key. Exact
checks and positive-tolerance checks (activity slack, equilibration scale, strict
margins and false-branch complements) are invariant under this negation. For exact
ranged intervals whose sides have distinct original denominators, per-side source
divisors are retained so tolerance checks rescale each side to its authored scale
while reusing sides whose divisor is one.

Each `Linear` row carries a reification mode (`NONE`, `IMPLIED` or `EQUIVALENT`)
and, for `IMPLIED` and `EQUIVALENT`, an activating Boolean literal. `NONE` asserts
the row unconditionally; finite propagation over a ranged interval computes the
activity range once and records which side justified each inference. `IMPLIED`
asserts `lit -> row` over a single comparison or a ranged interval and leaves the
row unrestricted when `lit` is false. Its `linearForm` is absent so unconditional
linear consumers never treat a guarded row as implied; LP premises, tolerance checks
and theory encoders read the guarded form directly. Finite integer-only single-comparison
implied rows keep native one-way bounds propagation (compact or wide), guarded integer
conflict learning, incremental local-search scoring, and forward big-M LP emission when
`lit` is unpinned. `EQUIVALENT` asserts `lit <-> row`
in both directions over a single comparison; integer-only rows keep native
biconditional propagation (compact when activity and complement arithmetic fit signed
64-bit bounds, wide otherwise) rather than decomposing into two implied rows.

Coefficients and bounds are stored at the narrowest exact width. Compact 64-bit
storage holds word-sized coefficients (unit, 32-bit or 64-bit packed) and `Long`
endpoints when every value fits signed 64-bit range. Arbitrary-precision storage
holds `BigInt` values cleared by positive denominator LCM (or negated `Long.MIN_VALUE`
constants) outside 64-bit range; the numerical LP projection emits representable
scaled or outer-rounded rows when possible and otherwise weakens the relaxation,
leaving enforcement to wide propagation or the selected exact linear or polynomial
consumer. Binary64 float storage holds finite `Double` coefficients and endpoints
with authored per-column contributions, with or without real columns, enforced by LP
completion and source checks rather than CP propagation.

### Weighted Boolean relations

`Clause` exposes sorted distinct literals in its structural row and retains the
first-occurrence order for watch traversal and search. Two-literal inputs share
one buffer between both orders. The polynomial encoder emits the Boolean
disjunction directly, without private numeric indicator coordinates.

`PseudoBoolean` and `ReifiedPseudoBoolean` retain exact integral coefficients,
literal polarity, comparison and right-hand side. Repeated identical literals
contribute one term with their combined weight. `Cardinality` represents each
repeated literal by its multiplicity in the linear view. A reified relation
keeps both directions of equivalence. Signed-word rows keep coefficients in their
compact representation and materialize an array for consumers that request one.
Hard pseudo-Boolean factors retain authored terms separately when coalescing
changes them and supply a linear form on demand. Order-preserving remaps can
reuse immutable coefficients. Weighted Boolean rows expose a tagged `LinearRow`
for exact theory installation. Native projections use `Long` arithmetic
only when activities and residuals fit it, and exact coalesced sums otherwise.
Presolve lifting, clique and knapsack bounds and LP rows admit only what they can
represent; a declined projection leaves finite enforcement intact.
[Finite formats](04-finite-formats.md#opb-and-wbo-lowering) defines OPB/WBO
objective normalization.

### Affine distinctness

`AllDifferent` also accepts exact affine `Operand` lists over integer, Boolean and
real coordinates with arbitrary-width rational coefficients, beside bare integer
variables with optional presence, excepted values and bounds-consistency mode. An
optional activator on the affine form is equivalent to the whole relation, so a false
activator requires a collision.
Unguarded unit integer operands `x + c` use original-coordinate matching/Hall
filtering with exact integer offsets and historical source bound/hole reasons.
Other finite operands and reified relations retain pinned checking. Local search grades collisions exactly
over finite points, while real-coordinate scores are binary64 heuristics.
Affine distinctness supplies no numerical relaxation. Linear encoders expand it into exact
pairwise comparisons, and polynomial encoders defer the expansion to query
normalization. Finite sources with complete native support stay with their finite
owner.

### Products

`Product` retains `result = a * b` in three coordinate kinds: integer (`Int × Int → Int`),
mixed (`Int × Real → Real`), and real (`Real × Real → Real`). A real `Product` may also capture a
declared finite operand domain with Boolean literals equivalent to each operand
value. The linear encoder installs an exact value cover, guarded product rows and
guard equivalences; the polynomial encoder enforces the same domain, guards and
product. Witness checks include the product, domain and guards, and rays keep the
finite operand fixed. Unguarded real products receive no LP completion authority.

## Engine projections and factor capabilities

Preparation selects the primary owner of every coordinate and factor before opening
engine state. Participation can overlap; primary ownership cannot.
Preparation requires exactly one primary owner for every canonical factor and
rejects foreign factor indices before constructing operation admission.
`SourceAttachment` retains the original model and semantics;
[source setup](23-api.md#source-setup) binds the operation and prepares execution.
Interrupted preparation exports no partial plan.

### The prepared plan

`Problem.prepareExecutionPlan()` selects immutable ownership and completion data
before search. Source setup attempts sound open-bound closure before final nonlinear
admission. A relation's encoder support and available finite completion select the
arithmetic language; a factor class alone does not require polynomial traversal.

`PreparedSourcePlan` retains the original source, canonical execution model,
coordinate mappings, component descriptors and objective direction. Its sealed
payload is finite/linear (`ComponentPlan`), polynomial (`SharedPolynomialModel`),
nonlinear-integer (see [its chapter](19-nonlinear-arithmetic.md#solving-and-composition)),
transcendental or declined. That payload is the plan's only route representation:
`kind` and `decline` both read it, and rebinding an objective never
changes it. Preparation invents no finite bounds for open integer
declarations: variables owned by an open theory never become finite CP domains,
and continuous coordinates are never integer branch candidates.

`LinearSourceProblem` retains the original rational terms, bounds, row sides,
indicator pins and affine objective before normalization. Plans belong to the
actual source object, so a rewrite needs a new plan or the objective-round adapter,
which checks that only the appended bound row changed.

### Opening components

Search preparation binds each component descriptor to its source and opening
factory, checking unique primary ownership of factors and coordinates first.
Factories retain read-only source fragments; every opening creates separate
mutable components and an atom registry.

`PreparedSourcePlan.capabilities` reduces the components' execution contracts, and
`admission(strategy, operation)` reports participating arms, procedure
completeness, claim authority and explicit unsupported causes. LS and ALNS offer
checked witnesses only. Resource exhaustion belongs to invocations, not admission.

Built-in factor capabilities are declared in `solver/FactorExecutionCapabilities.kt`.
They distinguish unsupported routes, deliberate inertness, filtering strength,
complete checks, heuristic scores and relaxation families, and certify nothing.
Engine-specific caches belong to the projection that built them.

Every required factor has an enforcing owner. Finite factors can retain native
propagation and checking beside an arithmetic completion; they need no arithmetic
encoder merely because another factor uses reals. A heuristic score, inert role or
sound relaxation never supplies the missing enforcement. Strategy and operation
admission requires every installed component's checks, independently of filtering
strength or search guidance.

### Factor projection selection

`FactorProjectionProviders.prepare(problem)` captures immutable propagation,
scoring, relaxation and theory encoder descriptors against one canonical `Problem`.
Within a selection, built-in propagation, scoring and relaxation descriptors are
shared by capability. Large built-in selections with a single descriptor store it
once for the whole role. Selections with several repeated descriptors use byte
codes, with direct per-factor storage for custom or highly varied selections.
Augmented projections keep the captured descriptors for their source prefix and
share built-in descriptors by capability for the appended factors.
Identity projections share the captured tables when the view retains the
coordinate counts and the same factor objects in order. A shared immutable array
establishes the order. The projection checks separate arrays element by element.
Factories receive the factor in the requested engine view when opened. Theory
selection reads the integral row contract of weighted
Boolean factors without building the linear view used by encoder installation.
A null descriptor marks an unsupported role and an explicit inert descriptor a
deliberate absence. A rewritten model selects against its own factors; a certified
deletion may retain built-in descriptors through the checked
[retained-factor mapping](08-presolve-reductions.md#source-routing-and-encoder-selection).

Direct and equivalent encoders enforce the whole factor; conditioned encoders
require captured source pins; relaxation-only descriptors confer no ownership.
Acceptance is eligibility only: installation and complete-fragment checks still
decide which consumer enforces the source. `factorOwner` names the primary
enforcing path and `factorEncoded` records additional arithmetic participation, so
one continuous relation cannot promote unrelated finite factors. Private
temporaries have one acyclic definition and are stripped before publication.
Forced finite plans derive factor ownership from the captured propagation selection
and clause kind. Component descriptors retain contiguous index ranges or primitive
index buffers, so the routing and rewritten plans can coexist without boxed copies
of each factor and coordinate index.

`PreparedFactorProjections.capabilities(factorId)` exposes the captured deduction,
assignment-check, scoring and relaxation roles. `encoder(factorId, target)` exposes
whole-relation representation and its required pins. Read these alongside the
plan's `factorOwner(factorId)` and `capabilities.admission`, rather than treating any
single role as a supported-model flag.

| Relation | Native finite enforcement | Complete linear encoding | Complete polynomial encoding |
|---|---|---|---|
| `Clause`, `Cardinality`, `PseudoBoolean`, `ReifiedPseudoBoolean` | Yes | Yes | Yes |
| `ReifiedCardinality`, `Xor`, `GaussianXor` | Yes; Gaussian rows can have inert scoring beside source checks | No | No |
| `Linear` | Integer forms (unconditional, implied and equivalent); continuous forms need source completion | Yes | Yes |
| `AllDifferent` | Yes for finite coordinates | Yes | Yes |
| `Increasing`, `ComparisonClause` | Yes | Yes | Yes |
| `Product` | Integer form; mixed and real forms need continuous completion | Conditioned integer operand (mixed) or declared finite operand choices (real) | Yes |
| `Abs`, `Element`, `ArrayMinMax` | Integer forms (and integer index bounds on real `Element`); real forms need completion | Yes | Yes |
| `DivMod` | Yes (coordinate and wide affine forms) | Literal or conditioned divisor; wide affine form has a literal divisor | Yes |
| `Power` | Integer form | Affine exponent or conditioned integer base | Yes |
| `RealFiniteDomain` | Empty membership refutes; other cases need completion | Yes | Yes |
| `ExactRealEquality` | No finite projection | No | Algebraic values; symbolic values need function completion |
| `Cumulative`, `Diffn`, `Circuit`, `Table`, `Regular`, `Mdd`, `GlobalCardinality`, `NValue` | Yes | No | No |
| `AllDifferentTuples`, `Inverse`, `SymmetricAllDifferent`, `ValuePrecede`, `Sort`, `LexLess` | Yes | No | No |
| `SymmetryHandling` | Restricts finite representatives | No | No |

Descriptors retain variant-specific restrictions; the table describes relation
families. Both polynomial and function completion can keep finite globals native.
Whole-source open-integer polynomial conversion instead needs an encoder for
every factor. The finite function peer projects bounded integers. Factors that
read an open integer need a complete arithmetic encoding. Unsupported factors
retain their original index in the preparation decline.
Finite projected operations use complete cells even under a heuristic caller
strategy. Polynomial and function snapshots retain their own operation surfaces;
an encoder does not install counting, enumeration or sampling. Encoder availability
does not bypass installation or a finite completion's numerical gates.
Finite real completion distinguishes representable exact rows from wide strict
rows, and leaf-enforced extrema from unmarked extrema. A complete arithmetic
encoding can be available while that numerical finite path declines.

`PropagationProblem(problem, selection)` and `LocalSearchProblem(problem, selection,
domains)` open mechanisms from that capture, and `problem.bake(providers)` binds
them to the finite projection for one invocation. Missing deduction never
authorizes an assignment: original factors are checked at complete points where a
complete check exists, and execution stays unknown otherwise.
Admission and pinned original-factor checking share the selected complete-check
rule. A real factor without an exact propagation check requires source validation
after LP completion; this follows its captured role rather than a factor-class list.

### Search state ownership

Shared search exchanges Boolean literals, exact integer bounds and typed theory
decisions. Each component contributes only its owned source coordinates; missing or
multiply represented coordinates withhold publication.
[Typed contributions](23-api.md#typed-contributions) define the assembly boundary,
and [coordinate agreement](11-search-policies.md#arithmetic-coordinate-agreement) defines
checks between registered arithmetic peers.

### Finite execution options

`ExecutionOptions` captures immutable typed settings independently of models,
workers and allowances. Library callers bind `ExecutionOption` keys directly;
frontends parse remaining `key=value` parameters once, the last duplicate winning.
Malformed values keep their diagnostic until a route consumes them. Each plan gets
a fresh consumption view and produces worker factories, and every worker builds
its own mutable selectors. Node allowances, cancellation and lane counts remain
invocation arguments owned by [resources](06-sessions.md#resource-allowances) and
[portfolios](14-portfolio.md).

When preparation selects a finite route, `open-linear-incremental` stays at the
source boundary and is omitted from finite engine settings. This filtering covers
both default requests and application-supplied finite requests.

---

Previous: [1. Introduction](01-introduction.md) · [Contents](README.md) · Next: [3. Input semantics and the schema DSL](03-input-semantics.md)
