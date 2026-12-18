# 8. Presolve reductions and validation

The preparation pipeline applies reductions under declared preservation guarantees.
This chapter describes the reductions and the source checks required before publication.

## Selected reductions

The passes listed under [Pipeline](07-presolve.md#pipeline) declare the
[preservation guarantees](07-presolve.md#guarantees-and-source-mappings) they keep;
the families below describe their premises. In both lanes a pass polls
after entry charging and meters factor, column, term, signature and rewrite visits
against the pass token, within fixed size and visit limits. Duplicate-column and
subsumption scans accumulate charges and poll at bounded checkpoints; native
allowance-backed scans reserve credit before advancing and settle used credit at
publication and exit; standalone scans poll at entry and before publishing.
Interruption keeps completed sound reductions and discards unfinished analysis:
duplicate-column aggregation and parallel-row / duplicate indexing discard unfinished
transactions, and structural reduction keeps only fully collected factor rewrites and
their bound tightenings, with factor hooks and structural-key construction atomic.

### Linear reductions

The fused changed-row sweep on the session matrix applies per-row reductions in one
visit per touched row, reading only dirtied rows and columns after round one:
fixed-column substitution, unconditional single-variable bound folding and indicator
specialization; interval activity refutation and vacuous-side dropping across Boolean,
integer and real rows, with activity bound tightening on Boolean and integer columns
(pure outward binary64 arithmetic under positive feasibility tolerance, exact arithmetic
otherwise, leaving real column boxes untouched during multi-variable activity sweeps);
coefficient strengthening; and
Diophantine modular tightening. Coefficient strengthening divides an integral row by its
coefficient gcd and rounds the bound inward, refuting indivisible equalities and dropping
indivisible disequalities via the shared coefficient-gcd divisibility check (including
`2^63`, accepting a zero coefficient vector only when the bound is zero). Bounded integer
and Boolean inequalities also clamp coefficient magnitudes against the complementary
cover threshold using checked arithmetic, declining overflow while retaining any
completed gcd reduction. Diophantine tightening restricts each coordinate of
`sum(a_i * x_i) = b` to its implied residue class, narrowing closed bounds even on wide
domains and carving interior off-class values on small finite domains (`span <= 4096`).
The equality stays to enforce the remaining relation.

Dependent-equality removal uses fraction-free elimination over unconditional exact
integer, real and mixed equalities and refutes rationally inconsistent blocks. Tagged
source coordinates keep the namespaces disjoint. Each surviving coordinate receives
a matrix column on its first encounter in a merged equality. The pass sorts each
row by those matrix columns for sparse elimination. Integral constants retain arbitrary
width; finite binary64 constants are read as exact rationals and their denominators
are cleared. Nonzero source feasibility tolerance excludes the pass wherever the slack can
relax a row: always for a source without a float interpretation, and for a source that types
its floats once it has a real coordinate. It drops only factors whose
whole meaning is one redundant equality; conjunctions and relaxations can supply
premises but remain intact. Binary partition equations retain their propagation and
branching structure, including scaled equations equivalent to `sum(x_i) = 1` over
declared integer bounds within zero and one. They still supply elimination premises.
Guarded or disjunctive rows are excluded. Row width, constant bit length and block
entries are bounded, and sparse elimination bounds row fill, total entries and
intermediate product bit lengths by the same limits; an exceeded bound discards the
unfinished elimination. Candidate and term visits
charge the phase allowance. Interrupted elimination publishes no deduction.

Sub-sum aggregation contracts a defining equality's partner terms to its output
variable, retaining the equality. A unit pivot and two distinct integer partners
are required; models with fewer than three integer columns skip entry analysis.
Rarest-partner incidence and row widths bound candidate scans by indexed size
and an absolute work cap. Definitions store sorted signed-word partner terms
and retain their traversal order for anchor selection and bounded matching.

Row sparsification subtracts retained unconditional integer equalities from complete
single-row factors, accepting only strictly fewer nonzero terms and permitting no
fill-in on multi-variable residuals. Positive target scaling
preserves the comparison; no domain, objective or variable elimination is involved.
Sparsification holds normalized candidates as sorted signed-word rows and
indexes the active equality's coefficients during its metered estimate.
Overlap incidence, width, ratio and checked coefficient-growth limits bound attempts.
If every term cancels, the constant comparison folds in place to a refutation or drops as a tautology.
Both row-rewrite passes operate directly on the session matrix's shared occurrence index and change
cursors, discard unfinished attempts and keep completed replacements
with their unchanged equality premises. They retain the original rows when source
feasibility tolerance relaxes integer relations: a relaxed equality cannot substitute
for an exact definition, and widening a replacement row does not preserve the independent
source bands. Typed integer relations remain eligible even in a model with real coordinates.

Affine singleton elimination and singleton inequality projection require reconstruction;
projection stays off for solution-set-sensitive queries.
An integer alias remaps factors that mention the eliminated column with one stored
source-target pair, updating matrix rows and non-linear factors in place. Source bound
rows carry the eliminated column's effective declared endpoints and fold single-variable
bounds directly into matrix columns. Other coordinates keep their identities.
Affine elimination reads the session matrix's shared occurrence index and change cursors,
metering matrix reads, occurrence traversals, pivot admission, row and factor rewrites,
and objective substitutions directly to the phase allowance, and declines rows that
positive feasibility tolerance relaxes.
Unrepresentable affine constants, partner coefficients or carried-bound arithmetic
retain the source definition. A residue projection whose numerator exceeds the
signed word retains its equality, since division can still yield a representable
source value. Partner spans must fit the bounded scan without subtraction overflow.
Singleton projection reads live integer degrees from the session matrix's shared
occurrence index and meters column, occurrence, candidate and rewrite scans through
the invocation token. The pass polls at bounded
strides and before publishing each row with its reconstruction; an interrupted
scan retains completed projections with their reconstruction.
Both lanes share the matrix scan. A closed relaxing side pins the projected column
at its domain endpoint and shifts the row bound. An open relaxing side tombstones
the inequality and reconstructs the projected column from the remaining terms.

### Structural reductions

Structural reduction calls each factor's `structuralReduce` hook under current
domains directly on the session matrix, visiting only dirty slots and non-clause
slots incident to changed integer columns after round one; source execution
restricts this to closed integer columns and retains clipped declaration bounds
when a rewrite consumes them. Plain linear rows and `Clause` slots skip
structural hooks, while `Cardinality`, unit-weight `PseudoBoolean` and non-linear
factors reduce in place. Small ground tables allocate survivor storage on the
first rejected tuple, copying the retained prefix once; unchanged tables keep
their tuple payload.
Redundancy and subsumption run ahead of affine elimination and maintain incremental
canonical parallel-row and two-tier non-linear duplicate indexes across rounds via the
session matrix's change cursor, processing only added, modified and tombstoned slots
after round one. Pure clauses stay out of linear buckets and use a fast two-tier
shallow-to-structural duplicate scan. Unconditional discrete integral rows normalize by
their coefficient gcd with a positive leading coefficient and use the shared
coefficient-gcd divisibility check; real and tolerance-relaxed rows normalize by max-abs
with a positive leading coefficient. Matching rows intersect their `[lower, upper]`
bounds in place on the surviving slot and tombstone duplicates, fusing meeting sides into
an equality and refuting empty intersections. Under positive feasibility tolerance, real
parallel-row merging stays purely in binary64 arithmetic, never refutes opposite bounds
that overlap within their feasibility slack band, and drops dominated rows without
rescaling survivors or distorting their unscaled tolerance envelopes. Non-linear factors
with implied linear relaxations offer bounds into matching buckets without tombstoning
the enclosing factor, while disjunctions supply no offers.
Clique-implied subsumption admits
only unconditional positive Boolean knapsacks and derives activity bounds from
retained clauses/cardinalities, so a dropped row cannot justify its own removal.
Strict-subset domination uses checked arithmetic for extra activity and scaled
bounds; an overflowing attempt supplies no reduction. Its independent `subsume-subset`
observation excludes cheap duplicate drops. Equal support widths skip comparisons;
an anchor-incidence index selects smaller rows. Source and finite rounds retain
completed comparisons and resume interrupted scans. Changed rows or activities
invalidate affected comparisons; unrelated changes leave them cached.
Normalized rows are stored as sorted primitive coefficients and interval sides per
factor occurrence across calls. Each call bounds row
width, normalization and comparison visits and retained failed pairs; upkeep linear in
the current rows and candidates is charged outside that cap, so bounded calls over an
unchanged model reach their comparisons.
Completed drops survive interruption.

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
Duplicate-column merging replaces matching linear columns by their representable
sum in place on the session matrix, widening representatives inside a matrix transaction
so interrupted merges roll back cleanly; an unrepresentable sum declines the merge, and a
call that declines every merge leaves the model unchanged. Both lanes group eligible
columns by canonical sorted-slot row signatures read directly through the shared occurrence
index and change cursors.
Source merging requires the sum to have the representative's
declared range and reads the actual endpoints of each declared value set.
Reconstruction computes the feasible split
interval and difference exactly, including at extreme source endpoints, and undoes
successive folds last first.
The quotient used for an open split rounds and clamps before converting to the
witness representation. A recovered integer outside the machine word stays
arbitrary precision.
Dual fixing selects a bound when neither occurrences nor the objective prefer
the opposite direction, pinning integer and Boolean columns directly into the session
matrix. Its shared safety scan reads the matrix and charges row, factor and term visits;
an incomplete scan supplies no fixings. Dual fixing changes the solution set.

Boolean cover dominance extends dual fixing: a positive-cost unfixed Boolean read
only by positive unconditional cover clauses can be pinned false if a strictly
cheaper nonnegative-cost column covers every one of its clauses. Other readers,
unit pins and finite root fixings exclude either column. Exact subset checks read
the session matrix's shared Boolean occurrence index directly; incomplete scanning
publishes nothing.
With a prepared objective index, the comparison cap uses its nonzero column
count alongside reader visits. The phase allowance charges the work performed.
Strictly decreasing costs make replacement chains acyclic, preserving an optimum.
Like dual fixing, this rule is excluded from complete-coverage queries.

### Boolean reductions

Original-clause subsumption removes a clause implied by a retained subset and shortens
clauses by self-subsuming resolution directly over the session matrix's clause
slots, shared occurrence index and change cursors, folding unit clauses into
Boolean column pins and empty clauses into refutations. It indexes clean Boolean
clauses of width at most eight, with separate candidate and literal visit caps.
Completed edits remain equivalent against the live database, preserving every
assignment and objective, including arithmetic-shared columns; counting needs no
reconstruction.

Implication harvesting and finite probing share the propagation sweep over live,
unfixed Boolean candidates. An empty set builds no probe root. Implication
harvesting supplies presolve, local search and linear relaxation consumers.
Mutual-implication cycles merge representatives in place on the session matrix
(remapping live linear rows and non-linear factors inside a transaction) and
transitive binary clauses drop. Interrupted reachability restores candidate edges,
and unfinished SCC discovery publishes no merges.

Bounded variable elimination resolves an objective-free Boolean occurring only in
clean clause slots on the session matrix when neither distinct clause count nor
literal volume grows, verifying purity through the shared occurrence index. Each
pivot is bounded in resolvent pairs, width and visits; an unfinished pivot publishes
nothing. A completed empty resolvent immediately refutes the model without
materializing an empty factor, even if later work is cancelled.
Blocked-clause elimination removes clauses whose resolvents on one literal are all
tautologies directly from the session matrix's clause slots. Each clause attempt
has a bounded visit count across candidates, opposite occurrences and literals;
each visit charges and polls the pass token. Incomplete blocking checks keep their
clauses, while completed removals retain their repairs. Both passes need witness
reconstruction and can change source multiplicity.

At-most-one merging reads binary exclusion clauses and Boolean at-most-one rows
from the session matrix and replaces pairwise exclusions with a cardinality row
when at least two factors drop. Cardinalities with repeated literals can impose
stronger limits than pairwise exclusions and stay in the model. Source merging
admits factor collection, conflict-graph setup, clique extension, subset pruning
and footprint matching against the phase grant. Interrupted analysis leaves the
matrix intact. Default clausal optimization retains exclusions for native SAT
propagation and learning. The `+amo-clique` pass or aggressive emphasis permits
conversion. XOR unit derivation uses bounded GF(2) elimination over live XOR
factors and exact integral equality rows in the session matrix, pinning forced
Boolean and 0/1 integer values directly into matrix columns and skipping unchanged
rounds via change cursors. Constant odd rows refute even when no columns remain;
interrupted collection or elimination publishes no deductions, and established
pins are not emitted again.

### Symmetry and probing

Metered default finite satisfaction preparation runs one bounded integer-probing
pilot before the finite rounds. Unmetered callers leave it unfunded. Its private
incremental root retains completed exclusions across probes. A fixed initial credit
funds the first calls and each failed probe earns more; probes and repairs share this
credit within the configured per-column and total caps, and the pilot stops at a fixed
fraction of the remaining phase work, itself capped. Bounds precede
interior values. A completed refutation remains terminal; incomplete coverage
records interruption. Explicit
integer-probe overrides select the exhaustive tiers or disable the pilot.

Symmetry breaking verifies candidate transpositions by remapping every factor, then
orders verified orbits while protecting objective columns and breaks verified value
orbits with value pins or value-precedence chains. Source symmetry seeds
live closed columns with the intersection of their model bounds and declared
values. It charges for clipped declarations and carries those restrictions
through the rewrite. Refinement and transposition checks share incidence.
Both lanes hold unread integer and Boolean columns fixed, including
columns retained only for reconstruction. Value-orbit discovery ignores unread
domains, and value pins and precedence chains use only columns with live factor
readers. Value orbits intersecting an active objective column's domain stay fixed.
Active-column scans charge and poll the pass token; an interrupted scan
posts no break. Symmetry breaking stays off for solution-set-sensitive queries.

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
set. Discovery and verification share the preparation allowance, with structural
size and refinement-work limits; singleton domain/cost seeds skip refinement.
One source-bound incidence snapshot serves all individualization leaves in a scan.
Each individualization starts from the refined partition and retains its canonical
color classes between splits; candidate verification remains independent of coloring.
The captured lex order places nonzero-cost coordinates before zero-cost coordinates,
retaining ID order within each group. Generator lex propagation, stabilizer expansion
and orbital fixing share that order. Factor remapping, structural keys and codecs
retain it; every orbit still has a minimum under this fixed order.
Orbital fixing retains immutable prefix orbits in per-factor engine state, bounded to
65,536 integer entries; trail changes only select the first unfixed position.
Typed integer and Boolean rows remain exact under a format's floating-point
tolerance policy; that unused real tolerance does not exclude their symmetry scan.

Boolean probing retains failed-literal units and bounds implied by both polarities;
integer and open-range probing extend this to bounds and holes. Interval probing
operates directly on the session matrix across Boolean, integer and real columns
(using outward binary64 arithmetic under positive feasibility tolerance, never
reverting to exact arithmetic) and skips unchanged rounds via change cursors.
Finite probing retains propagator-backed probing over non-linear globals and
domain holes while gating probe construction against the phase allowance.
Compilation, incidence, row and graph visits charge and poll the pass token. An
interruption retains completed unconditional deductions and retracts the active
hypothetical branch. Candidate, entry and representation limits bound optional
analysis, not solve time. Full cancellation polls occur at entry, root-row and
hypothetical-branch boundaries, and within scans at a fixed visit or work stride.
An interrupted scan can spend at most one polling stride beyond a stop;
hypothetical retraction always completes. Finite SAC ordering shares one lazy
propagator-filtered integer incidence index per ordering call; fixed columns
require no incidence. Interior-hole candidates follow present domain successors
in ascending order, skipping accumulated exclusions without enumerating numeric
gaps or materializing wide domains.

Source probing and symmetry defer to finite preparation for closed discrete-only
models. With real columns they may run in the source lane even when integer
columns are closed or absent; generator lex and value-precedence chains remain
finite-owned.

### Pre-bake LP bounds

The finite pipeline runs pre-bake LP bound tightening when a factor couples two
nonfixed integer columns whose spans exceed the large-span threshold, or couples a
wide integer column to a continuous one. It queries at most 64 columns, widest
first, and every accepted tightening requires an LP bound
([numerical or exact](21-lp-engine.md#numerical-and-exact-deductions)).
Under a presolve allowance, six consecutive queried columns without a retained
tightening end the bound stage. Each retained tightening renews the credit.
Each pre-bake LP charges relaxation assembly as rows and columns are emitted.
If assembly spends the slice, the solve of that relaxation is skipped.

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
Invocation-local pins never become permanent source bounds.

Optional passes and bound closing run under the presolve phase token, while required
component installation runs under the containing invocation token. Exhausting the
phase can forgo reductions, but never skips a required encoder or turns an uncovered
source into a supported fragment. Source rewrites reselect encoders against the new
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
Pure Boolean clause points use native clause propagation when the selected
factories permit it, without constructing the general watcher index.
Complete factorless Boolean points on built-in baked models check caller pins
and baked root deductions directly, without opening propagation. The witness
verifier keeps its source and objective checks for these points.
Cancellation or an unavailable required check returns indeterminate, and every exit
reports its propagation work to the caller.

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
charged to the caller, and rational powers compare normalized numerators and
denominators, using bit-length bounds to refute impossible equalities before
allocating.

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
