# 17. Theory services and difference logic

A theory enforces an arithmetic fragment under shared search decisions and contributes
coordinates or conflicts. The common contract below applies to difference, linear,
polynomial, nonlinear-integer and transcendental services. Finite propagation keeps
Boolean/integer domains; arithmetic components own open integers and reals.

## Theory directory

| Theory | Source fragment | Main mechanism |
|---|---|---|
| [Difference logic](#difference-logic) | Integer and real difference constraints | Shared exact linear arithmetic |
| [Equality, uninterpreted functions and arrays](#equality-uninterpreted-functions-and-arrays) | Ground EUF, extensional arrays and arithmetic sharing | Proof-producing congruence closure, Nelson-Oppen sharing and lazy array lemmas |
| [Linear real arithmetic](18-linear-arithmetic.md) | Linear real constraints with Boolean structure | Exact rational LP checks |
| [Linear integer arithmetic](18-linear-arithmetic.md#linear-integer-arithmetic) | Linear integer constraints with Boolean structure | Linear real checks plus integer reductions and branching |
| [Linear mixed arithmetic](18-linear-arithmetic.md#linear-mixed-arithmetic) | Coupled linear integer/real constraints | The integer route with real completion and point recovery |
| [Nonlinear integer arithmetic](19-nonlinear-arithmetic.md) | Polynomial Int/Real/Bool satisfaction and quadratic objectives | Incomplete integer search with exact polynomial real completion |
| [Polynomial real arithmetic](19-nonlinear-arithmetic.md#polynomial-real-arithmetic) | Polynomial real constraints, optionally beside finite factors | Exact algebraic completion and cylindrical algebraic decomposition |
| [Transcendental real arithmetic](19-nonlinear-arithmetic.md#transcendental-real-arithmetic) | exp/log/sin/cos constraints with mixed declarations | Certified incremental linearization and symbolic checks |

Linear integer and mixed services add integrality to the real-linear machinery.
Nonlinear integer search fixes candidates for polynomial real completion;
transcendental reasoning refines LP scopes with certified function bounds.
[Input semantics](03-input-semantics.md#solving-coverage) records route limits.

## Extension roles and completeness

`Theory<A>` checks one source fragment in a batch under a complete Boolean
assignment and active semantic bounds. `TheorySearchComponent<A>` bridges that
service into shared decisions, propagation, complete checks and retraction. A
decided batch answer is cached only while its conditions remain active.

`SearchComponent` is the common incremental participant contract for finite
propagation and arithmetic; incremental arithmetic need not implement `Theory`.
Optional branching, blocking and conflict capabilities extend that lifecycle.

`EncoderProvider` selects immutable whole-factor installers for a consumer's
`EncodingTarget`. `EncoderSupport` distinguishes direct, equivalent, conditioned,
relaxation-only and unsupported representations. `TheoryEncoding` supplies typed
source coordinates, original factor attribution and the receiving allowance.
Prepared relations are combined within one arithmetic owner before its checks.
[Provider extensions](23-api.md#projection-provider-extensions) define the public
obligations.

Installation follows four rules:

- **Preflight before allocation.** A request checks its entire ordered source scope
  before allocating a receiver. Unsupported and relaxation-only descriptors decline
  enforcement; an ineligible whole source does not suppress a separately admitted
  connected subset.
- **One charged scope.** Admission charges the containing work meter. A stop is
  latched for that preparation and withholds its fragments; a new scope cannot
  refresh the allowance.
- **No partial relations.** A failed or interrupted installation publishes no
  enforcing relation, and relaxation support cannot substitute for enforcement.
  Retracting a conditioning pin invalidates its derived state and witness.
- **Private definitions stay private.** Private existential real coordinates,
  affine values and Boolean formula names are scope-owned, exactly defined and
  omitted from source publication.

A linear consumer can complete an integer-conditioned encoder by covering every
value of its required finite declarations, keeping the integer guards on each
relation under its admission allowance. A completed linear or difference
installation can supply another linear consumer inside its prepared source scope.
Conditioned queries retain admitted difference relations when the linear kernel
accepts them, without requiring a second source encoder. Consumers share immutable
relations and attribution, while every opening owns fresh mutable state.

Participation and completeness are separate. A batch service can be sound and
incomplete; `TheoryCheck.Cancelled` leaves the fragment undecided, and an
indeterminate required leaf cannot justify source exhaustion.

An open linear request with independent factor blocks projects its objective
and declarations into each child, solving zero-objective blocks as satisfaction
and smaller blocks first. Each child receives a share of the finite allowances
and the same arithmetic policy. The parent joins witnesses (preserving a
complete joined incumbent if a timeout stops the final block), sums minimized
bounds and checks the gap once in the parent objective. An unbounded block
needs a feasible point in every other block. When an affine constraint is
strict, optimization keeps the whole traversal so an unattained limit retains
its checked approach in the original source coordinates. Explicit proof
contexts and numerical models with auxiliary declarations also retain
whole-source acceptance.

When an exact open factor source lacks a whole-source route, complete and mixed
execution retain complete arithmetic checks for independent connected components.
An unsupported numerical route leaves the source undecided. Connectivity
includes Boolean guards, encoder conditions, and integer and real coordinates. Each compact view
keeps its source declarations and selected encoders under a fresh remapping scope.
A component refutation proves the conjunction infeasible, including during
optimization because these checks carry no objective cutoff. Satisfaction retains
the complete components' exact coordinates and searches the remaining factors in
their compact source view. A joined witness requires checked assignments for every
factor and disjoint coordinate ownership; unused declarations receive an admitted
value. An undecided component withholds that composition. Optimization keeps its
whole-source objective search and never promotes component feasibility to an
optimum. Component checks and fallback divide finite execution allowances and
share the caller's cancellation, deadline and decision budget.

Encoding failures retain the consumer language, original decline and canonical
factor index. Condition failures also capture missing integer fixings and Boolean
pins, including contradicted pins. Preflight and installation use the same source
namespace; no supported prefix or partially emitted relation survives a decline.
Declaration-wide failures and containing stops can have no individual factor.
These diagnoses carry no infeasibility authority.

## Shared composition contract

[Prepared ownership](02-model.md#factor-projection-selection) lets propagation and
encoding consume the same factor while retaining one primary coordinate owner.
Arithmetic completion waits for authoritative finite choices. Native nonlinear
snapshots already contain their formulas.

Finite globals over bounded coordinates remain with their native owner in
polynomial and function composition. Factors that read open integer or real
coordinates need complete encodings in the shared arithmetic scope. Function
completion pins all finite Boolean and integer choices, and a checked witness
must agree with them. An undecided
required completion withholds exhaustion even when the finite search is exhausted.

Polynomial and function preparation share finite-peer eligibility and assembly.
The peer preserves original declarations, semantics, settings, factor order and
implied-factor marks; its selected mechanisms follow the canonical factor mapping.
Numerical finite-real prerequisites remain with their completion contract.

[Shared search](09-search.md) owns decisions, levels and retraction. Neutral
`SourceBoundAtom` predicates mean the same thing in every adapter; multiple
arithmetic groups use [coordinate agreement](11-search-policies.md#arithmetic-coordinate-agreement)
to check one contributed point. [Heuristic completion](13-neighborhoods.md#continuous-candidate-completion)
checks candidate restrictions without giving their refutations global authority.

## Results and proof authority

Each theory states its feasibility and objective authority separately. Witnesses
retain authoritative exact values; proofs must cover their invocation and every
required alternative. [Result guarantees](01-introduction.md#results-and-completeness),
[source validation](08-presolve-reductions.md#source-witness-validation) and
[LP certification](21-lp-engine.md#lp-certification) define shared checks.

## State and resources

Live assertions, arithmetic state and traversal belong to an invocation or worker;
source snapshots are read-only and published values outlive the workspace.
Retraction invalidates conclusions whose premises disappear. Native work spends the
containing [resource allowance](06-sessions.md#resource-allowances).

## Implementation

[Theory.kt](../klause/src/commonMain/kotlin/com/eignex/klause/theory/Theory.kt) and
[TheorySearchComponent](../klause/src/commonMain/kotlin/com/eignex/klause/theory/TheorySearchComponent.kt)
define the batch contract and its search bridge. The encoders in
[theory](../klause/src/commonMain/kotlin/com/eignex/klause/theory) translate source
factors into theory formulas. The linear and polynomial formula builders for
`AllDifferent` and `DivMod` live with their encoders. They use shared arithmetic
and expression helpers from `lowering`. Each theory lives in its own subpackage:
`theory.euf` (congruence closure, equality sharing and extensional arrays),
`theory.smt` (persistent incremental typed SMT term session),
`theory.qflra` (linear real, integer and mixed), `theory.qfnia`,
`theory.qfnra` and `theory.transcendental`.

## Difference logic

A difference constraint `x - y <= c` is an edge from `y` to `x` of weight `c`.
Integer difference rows use the [linear integer component](18-linear-arithmetic.md#integer-difference-rows).
Real difference rows use the [certified linear real route](18-linear-arithmetic.md).
In finite-domain search, difference rows propagate as linear factors and join
the node LP relaxation.

## Equality, uninterpreted functions and arrays

The `theory.euf` package provides live term-level `SearchComponent` engines that
participate directly in shared CDCL(T) search without altering finite-domain
`Problem` models:

- `CongruenceClosureComponent` maintains backtrackable equivalence classes over
  curried binary applications (Nieuwenhuis and Oliveras, 2007), watched equality
  literals, disequalities and distinct-constant groups. Merging classes
  propagates implied equalities and builds minimal proof-forest explanations for
  conflict learning. Terms, applications and watches allocated mid-search are
  permanent and re-indexed across backtracking.
- `EqualitySharingComponent` coordinates `CongruenceClosureComponent` with
  `IncrementalLiraComponent` via model-based Nelson-Oppen equality sharing.
  Merges between shared integer or real terms propagate eagerly into linear
  arithmetic through canonical shared equality literals; at candidate leaves,
  arithmetic equalities absent from congruence closure either propagate known
  disequalities back to arithmetic or trigger binary interface equality splits.
- `ArrayTheoryComponent` enforces McCarthy read-over-write and extensionality
  lazily on top of `CongruenceClosureComponent` using permanent dynamic lemmas
  through `SearchContext.addLemma` and cached Skolem witnesses for distinct
  array equivalence classes.
- `SmtTermSession` in `theory.smt` provides a persistent incremental typed SMT
  term API over one shared `SearchSession` hosting `CongruenceClosureComponent`,
  `IncrementalLiraComponent`, `EqualitySharingComponent` and
  `ArrayTheoryComponent`. Scope frames (`push`/`pop`), named assertions and
  `checkSat(assumptions)` share scope and assertion activation Booleans: popping
  permanently falsifies popped activation literals at root while preserving
  Tseitin definitions, theory atoms, pure theory lemmas and base-level learned
  clauses across queries.

---

Previous: [16. Original-source derivations](16-evidence.md) · [Contents](README.md) · Next: [18. Linear arithmetic](18-linear-arithmetic.md)
