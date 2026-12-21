# 8. Presolve reductions and validation

The preparation pipeline applies reductions under declared preservation guarantees.
This chapter describes the reductions and the source checks required before publication.

## Selected reductions

The passes listed under [Pipeline](07-presolve.md#pipeline) declare the
[preservation guarantees](07-presolve.md#guarantees-and-source-mappings) they keep;
the families below describe their premises. Passes spend the phase allowance as
they work. Interruption retains completed sound reductions and discards unfinished
analysis and transactions.

### Linear reductions

The fused changed-row sweep applies fixed-column substitution, single-variable
bound folding, indicator specialization, interval activity propagation, coefficient
strengthening and Diophantine tightening. It divides integral rows by their
coefficient gcd and restricts integer coordinates to implied residue classes.
Positive source feasibility tolerance requires outward binary64 arithmetic for
relaxed rows. Unconditional exact rows keep exact arithmetic.

Dependent-equality removal uses fraction-free elimination over unconditional exact
integer, real and mixed equalities, refuting rationally inconsistent blocks. It
removes only redundant whole equality factors. Other relations can supply premises.
Binary partition equations retain their propagation structure, and guarded,
disjunctive or tolerance-relaxed rows cannot enter exact elimination.

Sub-sum aggregation contracts a defining equality's partner terms to its output.
Row sparsification subtracts retained equalities from complete single-row factors
when this reduces representation size. Both keep their original definitions and
preserve every assignment. They retain the original rows when source feasibility
tolerance relaxes integer relations, since exact substitution would change the
independent source tolerance bands.

Affine singleton elimination and singleton inequality projection retain typed
reconstruction and keep source coordinates stable. Carried bound rows preserve
the eliminated column's declared limits, while the retained factors enforce
the substituted relation. Any unrepresentable or tolerance-relaxed substitution
declines. Projection stays off for solution-set-sensitive queries.

### Structural reductions

The `integer-structure` pass reads exact rows over closed integer columns
before local reductions can separate their premises. A complete component of
unit-difference disequalities with consistent offsets becomes an affine
`AllDifferent` over the original columns. Ambiguous or incomplete matches
keep their rows. Each recovered relation is implied only if all its rows are.

A positive weighted sum of Boolean-channelled columns is zero exactly when
all the corresponding literals are false. The pass replaces eligible zero
comparisons with units or a reified conjunction and retains the channels.
Negative upper bounds make the comparison false. The replacements and removal
of covered rows share a transaction, so interruption leaves the premises live.

Structural reduction calls each factor's `structuralReduce` hook against the
current matrix domains, preserving consumed declaration restrictions. Redundancy
and subsumption intersect parallel row bounds and remove duplicates before affine
elimination. Real parallel rows under positive feasibility tolerance must preserve
the unscaled source bands. Non-linear relations can supply implied rows as premises
without losing their own meaning. Clique and subset domination remove rows only
when their activity is already established by retained premises.

Comparison-clause folding combines sole-use reified indicators into one comparison
disjunction directly on the session matrix, querying live Boolean degrees and
conditional linear rows through the shared occurrence index and change cursors. It
requires both Boolean and integer columns before entry accounting; unrelated real
or open columns do not exclude integer comparisons. Finite preparation leaves a
clause reified in its source and finite rounds when
[binary-column substitution](#binary-integer-channels) would convert a 0/1 column one
of its comparisons reads: that comparison is a Boolean literal of the column, which
substitution keeps in the clause lane for search and learning, while the folded clause
would hold the column in the integer lane. Comparisons over columns substitution
cannot convert still fold. Explicit `+comparison-clause` folds every clause; open
preparation substitutes no columns and always folds them.
Reconstruction restores their truth after integer reconstruction and
before source checking, and excludes them from direct search/definition hints.
Duplicate-column merging replaces linear columns by their representable sum and
reconstructs the original values through an exact feasible split. Dual fixing
selects a bound when neither occurrences nor the objective prefer the opposite
direction. Boolean cover dominance extends it to positive-cost Booleans read only
by positive covers: a cheaper column covering every reader can replace a costly
one. Strictly decreasing costs make replacement chains acyclic. These reductions
preserve the required optimum or witness, and can change source multiplicity.

### Boolean reductions

Original-clause subsumption removes implied clauses and shortens others by
self-subsuming resolution. It preserves every assignment, including coordinates
shared with arithmetic factors.

Implication harvesting and finite probing share a propagation sweep, supplying
presolve, local search and relaxation consumers. Mutual implications merge
representatives and transitive binary clauses drop.

Bounded variable elimination resolves objective-free Booleans read exclusively by
clauses when the representation does not grow. Blocked-clause elimination removes
clauses whose resolvents on one literal are all tautologies. Both retain witness
reconstruction and can change source multiplicity.

At-most-one merging replaces complete pairwise exclusions with cardinality rows.
Repeated literals can impose stronger constraints and must remain enforced.
Default clausal optimization retains exclusions for native SAT propagation and
learning. `+amo-clique` or aggressive emphasis permits conversion. XOR unit
derivation uses bounded GF(2) elimination of XOR factors and exact integral
equalities to establish source pins or refutations.

### Symmetry and probing

Metered default finite satisfaction preparation runs a bounded integer-probing
pilot before finite rounds. Explicit integer-probe overrides select exhaustive
tiers or disable it.

Symmetry breaking verifies candidate transpositions by remapping factors, then
orders verified variable and value orbits while protecting objective coordinates.
Unread columns, source restrictions and objective domains constrain that admission.
Symmetry breaking stays off for solution-set-sensitive queries.

The finite `objective-symmetry` pass replaces the ordinary `symmetry` scan by default
for complete optimization routes with an exact current objective. It admits
variable permutations under the exact current replacement objective. Candidate
colors combine root domains or Boolean fixings with signed objective coefficients;
verification checks those declarations, every coefficient and the complete factor
multiset. Constant offsets are invariant. Scalar orders additionally require each
adjacent single transposition to pass verification, so a lockstep matrix orbit
receives only the existing generator lex and stabilizer propagation. Value symmetry
still protects objective domains. Protection-only contexts, real coordinates,
source symmetry annotations and solution-sensitive operations decline this pass;
local-search, mixed and ALNS routes run it only on an explicit `+objective-symmetry`. Unsupported objective semantics use
the ordinary scan with objective-column protection. Disabling `objective-symmetry`
also restores that scan. Counting, sampling and enumeration retain their solution
set. Discovery and verification share the preparation allowance. Permutation
verification must establish both factor and objective preservation.

Typed integer and Boolean rows remain exact under a format's floating-point
tolerance policy; that unused real tolerance does not exclude their symmetry scan.

Boolean probing retains failed-literal units and bounds implied by both polarities;
integer and open-range probing extend this to bounds and holes. Interval probing
works directly on the session matrix, preserving the numerical authority of
relaxed rows. Non-linear globals and sparse domains can use private propagation.
Interruption keeps unconditional deductions and retracts the active hypothesis.
Optional analysis is bounded by the phase allowance.

Source probing and symmetry defer to finite preparation for closed discrete-only
models. With real columns they may run in the source lane even when integer
columns are closed or absent; generator lex and value-precedence chains remain
finite-owned.

### Pre-bake LP bounds

The finite pipeline can use pre-bake LP bound tightening for coupled large-span
integer columns or mixed integer and continuous columns. Its queries spend the
presolve allowance and accepted bounds require an LP deduction under the selected
[numerical or exact policy](21-lp-engine.md#numerical-and-exact-deductions).

Numerical pre-bake LP checks and the root harvest take the engine's refutations and
bounds under its own tolerance, as node and leaf LP reasoning does.
The component proof before integer bound probing runs only in exact mode.

### Binary integer channels

Binary-column substitution turns single-variable reified relations over a 0/1
integer into Boolean equivalences when every reader supports the replacement,
reusing an existing channel literal where one exists. General reified rows,
value-reading globals keep their integers. Exact finite optimization first exposes
0/1 integer costs as a Boolean objective, reusing signed comparison literals or
adding exact equality channels. Fixed costs enter the constant when representable; signed coefficients coalesce
exactly. A fresh positive channel retains the source coefficient when signed reuse
or a constant shift exceeds the objective's storage width. Mixed
integer readers retain their columns and channels. Substituted values are
reconstructed from their literals, preserving original costs and source coordinates.
The rewrite-cost policy also projects binary costs within a mixed integer
objective when existing signed channels carry them exactly. It retains nonbinary
costs and any binary cost whose channel reuse would overflow, protecting their
integer columns from substitution. This mixed view adds no Boolean channels and
does not carry the pure binary-objective LP admission marker.
Continuous models, approximate semantics and solution-set-sensitive invocations
retain their objective form.

## Source routing and encoder selection

Routing attempts bound closure before declining nonlinear composition. Proved bounds
preserve declared holes and factor identities; surviving open sides remain
arithmetic-owned and unrelated finite globals retain their finite owner.
The LP can optimize an individual column while other sides stay open. Numerical
routing rounds a conservative floating dual bound on the integer lattice. If a
reduced cost touches a side with no finite bound, its cancellation must be free of
binary64 rounding before it can establish a finite range. Exact routing certifies
the bounds against the original rows.
Each preparation starts from the attached source. Invocation-local pins and
proved sides never become permanent source bounds.

After linear tightening, integer products and powers with bounded operands can
close missing result bounds. Each newly closed side wakes its dependent relations,
including affine rows between nonlinear terms. A range that overflows the integer
representation leaves its result open. Satisfaction and optimization, including
factor sources with quadratic objectives, share this probe and report its LP
work to the setup caller. Exact sources use exact LP bounds. A typed quadratic
result still needs its own engine's completion certificate.

Optional passes and bound closing run under the presolve phase token, while required
component installation runs under the containing invocation token. Exhausting the
phase can forgo reductions, but never skips a required encoder or turns an uncovered
source into a supported fragment. A stopped optional probe can retain certified
sides and leave the rest open for exact arithmetic. When the two allowances
coincide, setup polls through one scope so even a transient containing stop
interrupts required preparation. Source rewrites reselect encoders against the new
canonical factors; original value sets, reconstruction and assertion premises stay
authoritative after selection.

Source bound closing reports separate presolve observations for integer refutation,
LP feasibility and interval and LP bound tightening. The containing routing
observation covers the remaining row preparation, structural bounds and publication.
A step that returns under a containing stop can be recorded as complete when the
presolve allowance did not observe that stop.

An unchanged source can reuse its captured open component plan only with the
identical model object and factor-projection binding. A certified source deletion
can retain built-in descriptors and completed immutable linear or difference rows
through an ordered retained-factor mapping. Declarations, source coordinates,
semantics, settings and implied flags must agree, and reconstruction must be empty.
Ownership and complete-fragment admission are rebuilt against the reduced source;
retained rows receive its factor attribution while sharing immutable variable
metadata and condition snapshots. Private real auxiliaries, conditioned rows,
custom providers, changed dependencies, different bindings and resource
declines require fresh preparation. Selection, row preparation and ownership have
separate preparation observations. Each execution opens private search state.

Factor-backed polynomial execution runs the same source-safe schedule before
rebuilding polynomial ownership and encodings. Its typed source mapping reconstructs
Boolean and integer coordinates before original-source checking and publication,
including streamed optimization incumbents. Native formulas without a canonical
factor view keep their native preparation; disabling presolve is accepted on every
route, while individual reductions require their input representation.
Original-source checking after reconstruction spends the containing arithmetic
allowance and retains an already checked publication if later work stops.

## Source witness validation

`solver.validation` checks coordinates that no engine enforced against original source
obligations: caller-supplied starting points, relations an engine cannot propagate or
score and arithmetic completions. Integer search trusts
its own propagation and does not re-derive its leaves. A rejection refutes only the
point, and an interrupted check is indeterminate.

### Finite points

`FinitePointCheck` makes the full Boolean and finite integer point the private root of
a disposable propagation state and checks the selected original-source relations.
Caller pins and deduced restrictions are checked on the point itself. Built-in
propagators and occurrence indexes are shared across a checker's points. Prepared
custom providers keep their selected factories and required original checks.
Point checking can reuse the selected native clause projection and bypass
propagation construction for a factorless Boolean source. Unavailable required
checks and cancellation remain indeterminate.

Local search checks the relations it cannot score this way before publishing a
zero-violation candidate. A baked source with closed domains reuses one baked view of
those relations; open declarations and values outside the declared domains get
singleton domains for each candidate, so the relations alone decide it.
Exact point checking also validates integer absolute-value and distinctness
relations on authoritative arbitrary-width values. `AllDifferent` compares every
present position, preserving presence-literal polarity and exempt values, and
missing coordinates reject the point.

### Open and real coordinates

`verifyOpenWitness` checks discrete coverage, declared integer bounds and value sets,
then every original relation touching a real coordinate. With real variables but
no integer variables, a residual of built-in Boolean clauses is checked directly
on the complete assignment. Other discrete relations enter a singleton-domain
finite check. An unavailable real checker
stays indeterminate. It invents no bounds for open declarations, and
arbitrary-width integers go to their exact theory checker instead.
When the arithmetic route has no selected finite propagator, a private point check
can use a built-in original relation with exact pinned-check authority. This does
not install a finite search route. A missing complete original checker remains
indeterminate, without opening an unavailable propagator.

Linear execution can validate a point through its captured enforcing components
when an independent original checker is unavailable. The conditioned query fixes
every original Boolean, integer and rational real coordinate together; private
encoding coordinates remain existential and never enter the published point.
Only complete feasibility accepts the point. Refutation rejects that point alone,
and interruption remains indeterminate. Neighborhood checks retain their query
allowance across points; portfolio publication opens private query state under the
containing cancellation and work controls. An original rejection is never replaced
by this check.

`verifyRealCoordinates` checks authoritative rational coordinates against source
bounds and supported exact relations, including strict and reified rows. Missing
coordinates or a factor without a complete checker stay indeterminate; algebraic,
symbolic and wide-integer checks belong to their specialized owners. Visits are
charged to the caller.

Finite real domains compare their captured binary64 literals as exact rationals. An
isolated algebraic root matches a rational member when the literal lies inside its
isolating interval and zeroes its defining polynomial, without opening a polynomial
solver.

### Projected and tolerance-qualified witnesses

`verifyProjectedSourceWitness` combines original relation checking with integer
declarations and a private composed fixpoint over captured descriptors. A caller
callback can add a restriction but cannot replace relation coverage. Exact policy
uses the full original real graph. Nonzero tolerance reads every relation over a real
coordinate as [FlatZinc floats](04-finite-formats.md#flatzinc-floats) describe: rows
and residual readings hold within the slack, while strict rows, disequalities and rows
whose reifying Boolean is false hold exactly.

`finiteWitnessVerifier` combines the finite point check with exact real checking or
the caller's explicit tolerance policy, checking pins and deduced bounds directly on
the completed point. A tolerance callback requires complete finite real coordinates
and does not change exact evidence semantics. See
[model ownership](02-model.md#published-assignments-and-objectives) for coordinate
lifetimes.

Original linear checks use rational rows and declaration bounds before normalization.
Relative slack keeps cancelling terms separate; integrality is exact. Accepted
points record whether nominal relations also hold. Tolerance acceptance transfers
no nominal proof and carries a separate floating-completion permission, withheld at
zero tolerance. [MPS semantics](05-arithmetic-formats.md#tolerance-publication)
defines the publication policy.

### Dependencies

The shared services depend on source and factor descriptions, propagation, neutral
sample and verification contracts, exact rational arithmetic and model-facing exact
row views. They do not depend on pipeline, portfolio, backtracking, local-search,
evidence orchestration or concrete theories.

---

Previous: [7. Presolve preparation](07-presolve.md) · [Contents](README.md) · Next: [9. Search and propagation](09-search.md)
