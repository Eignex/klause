# 18. Linear arithmetic

Linear constraints combine coordinates with constant coefficients and Boolean
structure. They generalize the difference rows of
[difference logic](17-theories.md#difference-logic) to arbitrary rational coefficients.
This chapter describes one linear component and the three theories built on it:
linear real arithmetic checks the active system exactly, linear integer arithmetic
adds integrality, and linear mixed arithmetic couples integer and real columns and
recovers a complete point from what the LP returns.

## Linear real arithmetic

Exact rational checks decide the active linear system, and shared search explores
the Boolean alternatives. Strict inequalities require an interior point, not a
point on the closure's boundary.

### Scope and boundaries

The pure-real route requires real variables, no source integer variables, and
factors wholly represented by admitted exact linear forms. Source bounds,
reification, disjunction and strictness remain authoritative. Nonconstant real
products belong to [polynomial real arithmetic](19-nonlinear-arithmetic.md#polynomial-real-arithmetic).
Real difference rows use the same certified LP owner as general linear rows.
Exact linear encodings can also enforce Boolean relations with no arithmetic columns.
Eligibility recognizes clauses and pseudo-Boolean factors directly, so their linear
views are only needed by consumers of the rows.
The composed search gives plain clauses selected for watched propagation to the shared
Boolean component. A standalone exact component receives its full selected fragment.

### Solving and composition

The linear component sits on two lifecycles at once: the
[search session](09-search.md) owns Boolean decisions and retraction, and the
[LP engine](20-linear-programming.md) owns numerical state and scoped bound
assertions. The component turns assigned source rows into LP bounds, and LP
verdicts into conflicts, branches and witnesses.

#### Rows as bounds

The component follows the slack-variable design of Dutertre and de Moura: every
normalized multi-column term gets one slack column defined by an equality row, so
every asserted atom becomes a bound on a single column, and asserting or retracting
an atom only moves a bound.

Pure-real feasibility retains a private margin column `e` in `[0, 1]` and minimizes
`-e`. Each strict side `t < b` also asserts the closed side `t + e <= b`; the
original strict bound stays available to explained interval deductions. A finite
strict system has an interior point exactly when a common positive margin exists.
A certified point with positive margin supplies a source candidate. With a
complete assignment of source guards and disjunctions, a certified point at
zero margin can supply a witness if its projection satisfies every original
source row in exact arithmetic. A certified lower bound of zero on `-e` refutes
strict feasibility and explains the conflict with the bound's current source
premises. The margin and its affine definitions share the primary LP's scopes
and basis and are omitted from source coordinates.

Bound intersection retains exact sides even when they have no finite binary64
projection. Crossed sides yield a conflict with both premises before numerical
preparation; a consistent unprojectable system can still decline its numerical check
with `RepresentationDeclined`.

A term is normalized before lookup: zero coefficients are dropped and the first
remaining coefficient is scaled to one, flipping the bound direction for a negative
scale. `2x + 4y <= 6` and `-x - 2y >= -3` therefore share one slack column.
Pure-real openings install prepared affine and strict-margin definitions without
their guarded bounds, preserving the matrix across source Boolean choices.
The automatic single-lane real route can use a triangular numerical basis for
violated logical rows during its opening query.
Source rows with the same coefficient vector share its prepared keys and
normalization; strict-margin definitions are prepared once per oriented term.
Appending the private margin to a prepared term keeps its normalized source
coefficients and applies the row's orientation to its fixed substitutions.
Thresholds and premises belong to each asserted source side.
Prepared source forms share identical exact coefficient maps and ordered arrays
within one preparation. Each row retains its own threshold, relation, strictness
and Boolean terms; a fresh source preparation owns a fresh pool.
Boolean-independent comparisons are retained by their immutable row form. Prepared
Boolean dependencies also serve source-row truth reads; assignments and disjunct
directions are read from the current search node.
Other terms first seen under a branch or disjunct get their definition row appended
on first use, and siblings reuse it. At the root, fixed columns are substituted as
constants, keeping the premises of both fixing bounds.

At positive search depth, compatible source sides share one premised bound batch.
The adapter synchronizes LP scopes when assembling source bounds or asserting a
theory atom; unrelated Boolean publications require no LP edit.
Each side retains its work debit and exact witness. Pending sides commit before a
new definition is appended and before disequality inference reads active bounds.
Only fully committed source comparisons receive assertion markers; a declined
batch publishes neither its staged witnesses nor its markers. Root batches commit
direct source-column bounds before the next comparison, so its normalization can
substitute earlier root fixings; affine-column bounds can share a root batch.
Each search-node snapshot retains the prefix of source branches fully asserted in
its matching LP scope. Later checks retry only the unfinished suffix; interrupted
assertions cannot advance the prefix, and retraction restores it with the node.

#### A check

A check proceeds in four steps:

1. **Assert.** The component collects declared bounds and every row whose Boolean
   activator is assigned; the row's truth selects the row or its exact complement.
   Each asserted bound carries the literals that justify it. Disjunction rows stay
   out until search selects a disjunct.
2. **Check.** The LP solves the asserted system with exact certification. Partial Boolean
   states are checked once at least one arithmetic row is determined.
   The default single-lane real feasibility portfolio can postpone one partial
   numerical query between solve attempts after a retained point fails rechecking.
   Direct bound conflicts remain eligible, and assigning the last Boolean requires
   an exact check even when its assignment changes no arithmetic row.
   Partial states retain a 128-row exact-continuation allowance. Boolean-complete
   checks in complete search use the [kernel's storage admission](21-lp-engine.md#certification-mechanisms)
   under the same cumulative work and allocation ceilings.
3. **Explain.** An infeasible system produces a conflict from the certified
   infeasibility support: each cited row or bound contributes its premise literals.
   If a cited row or bound has changed in the live LP state, no conflict is
   reported rather than one with stale premises.
4. **Complete.** Once every Boolean is assigned, the exact candidate point is
   checked against every selected source row before it becomes a witness.

In the default single-lane real feasibility portfolio, the complete worker starts
with source-order Boolean decisions. When the first numerical query supplies a
point at the partial root, the Boolean branching heuristic supplies polarity until
a later numerical query updates the retained point. The opening point makes the
hint provider available without computing per-row Boolean preferences. A traversal
that reaches 768 decisions can restart once and use conflict-activity order. The restart repropagates
retained learned clauses and spends the same solve-wide allowances.

Retraction pops the LP scope together with the Boolean decisions that justified its
rows and discards candidates, so a witness never outlives its premises.
The invocation can retain a certified point as a guess across edits and retraction.
Before reuse, the linear adapter checks all current LP bounds, including strict
sides, under the current operation allowance. Affine values are cached for one
owned point; a changed point clears those values. Definitions with no active bound
need no evaluation; bounded new definitions are evaluated before acceptance.
A completed bound check is reusable for the same point values and identical
immutable LP model or column metadata. Scope edits that preserve that model reuse
the completed check. A retained point can start from the exact bound check paid for
by its certificate, when the certificate identifies the live state and its scalar
envelope fits the point checker. Point admission and the source-row checks still
apply. Edits and retraction check every changed
column; newly appended bounded definitions require evaluation before acceptance.
Closing the component releases the point, checked state and activity caches.
An unchanged point rechecks only changed bound columns when the exact state
identifies its checked predecessor. A skipped state or structural edit requires
the full column check, and auxiliary values follow their indexed affine definitions.
A failed recheck requests another LP solve; reuse supplies no conflict, and a
complete point still passes the selected source-row check before publication.
Mixed components can reuse a continuous point after checking the asserted integer
bounds; source integrality, finite-domain membership and all selected rows remain
required before publishing a complete witness.
Pure-real complete traversal can recheck that point against the selected source comparisons
before materializing pending LP bounds. The checked LP bounds cover a committed
comparison while its assertion scope remains active. Pending comparisons and
disequality directions use the source activities cached for that owned point,
with current Boolean constants and strictness. Failed checks flush pending source
bounds before another LP query; successful reuse leaves them pending and supplies
no conflict authority.
An unresolved disequality requires ordinary source assertion and direction selection
before the point can be reused, so search cannot repeat an already assigned split.
For an unchanged point, the prepared Boolean-input index selects rows whose inputs
changed since the last completed check. Disjunctions and disequalities remain
eligible on every check; interruption retains the previous completed snapshot.

A partial-state probe can imply a uniquely represented comparison guard
from exact intervals over its terms. Coefficient signs select the bounding sides;
strict endpoints and every active bound premise enter the explanation. Missing
bounds or ambiguous guards decline. The probe publishes through the shared Boolean
trail, and retraction removes consequences whose premises leave that trail.
Its optional propagation mode caches eligible row metadata and publishes before
the pending LP query. The component applies its own pins locally, then yields to
the shared fixpoint before numerical checking, retaining the operation allowance.
An optional decline cache reuses only a failed numerical comparison with the same
right-hand side and exact bound values and strictness. It retains no consequence
or premise; changed bounds and every successful proof require fresh evaluation.
Unchanged inputs reuse their owned snapshot after comparing current exact sides.
Affine-side snapshots are shared only while both immutable bound assertions
retain their identities, including their witness and premises.
Rows with identical exact numeric terms share an input-side snapshot for one
immutable LP model. Changing the model clears that shared selection; thresholds
and Boolean contributions remain local to each comparison, and close releases it.

The incremental route also reads bounds on existing normalized affine slack
columns. The normalization's scale selects the bounding side, and its offset
reconstructs source activity under the same rational-size and operation limits.
Prepared term slots retain installed physical definition columns for the component
lifetime; direct source columns stay outside affine hints. Definitions survive bound
retraction, while each read uses the current state's sides and premises.
Each successful implication uses the current active bound premise and the
normalization's declared-fixing premises. Probing creates no LP definition and
retains no reason. Decline reuse includes both the individual-coordinate bounds
and the affine column's exact sides, so an unchanged coordinate interval cannot
hide a newly bounded affine expression.

The incremental route indexes prepared rows by their Boolean activators and
coefficient inputs. A literal change schedules only those source rows; retraction
also schedules every assertion whose LP scope was popped. A change in the exact
closed root-fixed source values schedules all rows for substitution. The component
compares one bounded snapshot of those values before assertion and publishes it
only after the selected work succeeds; fixings discovered during that pass remain
eligible for a later refresh. Disjunction and disequality rows remain eligible on
arithmetic changes, which need not assign a source Boolean. Source order is preserved when
the pending rows are asserted. Interrupted preparation or assertion leaves pending
work available for a later operation and publishes no assertion marker for an
uncommitted bound batch.

Ordinary complete traversal selects this combined route by default;
`open-linear-incremental=false` disables it. Positive-depth committed assertion
markers follow a source-index trail in scope order; retraction removes only the suffix belonging
to popped scopes. Root markers stay outside that trail. Interrupted batches append
only their committed markers, so retry and backtrack keep the same assertion
authority. Source-row visits, invalidations, interval visits, compatible declines
and deductions are included in the traversal's stage counters, with affine probes
and consumed affine consequences reported separately.

This route combines scoped assertion reuse with the exact-input decline cache and
the explained interval producer before the numerical query. A compatible decline
retains no reason or numerical authority. A successful implication rebuilds its
premises from the current trail, publishes through shared search and yields before
the LP solve. Dependency preparation, row selection and sorting charge the current
operation, including root-fixing inspection; the component owns the index and
pending set for its lifetime. Index storage is bounded by the prepared rows and
their Boolean incidences, and root snapshots by the source columns. Row
visits, literal touches and retracted assertions distinguish avoided scanning from
consumed consequences.

#### Disjunctions and disequalities

A source disjunction is registered with search as one atom per disjunct; a disjunct
that is a single comparison is named by its exact bound, so the same predicate
reached another way shares the atom. The component holds the disjunction itself
rather than handing search a clause, because a learned clause could be forgotten by
a database reduction. It propagates like a clause: when all but one disjunct has
failed, the last is implied.

A disequality `t != b` is satisfied by either strict side. If the current bounds
already exclude one side, the component asserts the other; otherwise, at a complete
Boolean state, it registers the split `t < b` against `t > b`.

#### Strict inequalities

The floating simplex solves the closure, where strict and non-strict bounds
coincide. Certification decides strictness with a margin auxiliary: it maximizes a
slack `t` added to every strict row and accepts only an exact witness with positive
`t`, or refutes only with an exact bound `t <= 0`.
[LP certification](21-lp-engine.md#refinement-and-strict-inequalities)
defines that check.

#### Coordinate agreement

When the component shares a model with other components, it publishes its selected
rows as exact source-bound atoms and can check a candidate assembled by others
against the rows selected by the current Boolean state. A missing coordinate
declines rather than failing the candidate.

#### Polarity guidance

While Booleans remain open, a completed partial point from the LP can
guide which polarity search tries first for a primitive comparison. Every row
sharing an activator must agree, or that activator receives no preference. These
guesses only order exhaustive Boolean splits. The `openHintFlips` allowance
controls them: null enables direct preferences, a positive value also enables
compound clause preferences, and zero disables steering.
For rows without Boolean terms, completed preferences are reusable for the same
owned point values. Rows with Boolean terms require fresh evaluation, and closing
the component releases the retained point and preferences.
When the point changes, a row without Boolean terms can retain its preference if
all its numeric coordinates are equal to the preceding completed point's values.
Rows sharing an activator still need agreeing preferences. Interrupted evaluation
publishes no hint snapshot.

The incremental route shares bounded cancellation checkpoints across source and
point-hint scans, independently of accounting. Every debit is recorded directly.
Entry, result allocation and hint publication poll the current
tokens directly, so an interrupted scan publishes no preferences. Source-bound
proofs and numerical claims keep their own cancellation boundaries.

### Results and proof authority

`ExactLraAssignment` captures Boolean values and rational real coordinates.
Completed source checks admit witnesses. Exact conflicts, bounds and rays follow
[LP certification](21-lp-engine.md#lp-certification); a floating status alone is
insufficient. Strict infeasibility requires a completed strict-feasibility check.
An encoder-owned relation needs no finite propagator for witness publication.
If the original point checker is unavailable, the captured linear components check
the same fully fixed source point, retaining private helpers and source conditions
inside their query. This point check supplies no source-wide refutation.

Complete affine source capture uses `LinearAuthorityInvocation` through
`RationalTheoryDescent`: attained witnesses, checked strict approach paths and
improving rays determine the result. `OpenTheoryOptimum.linearResult` separates
incumbents from bounds and unattained limits. If numerical authority declines,
exact strict-improvement rounds continue under the same allowance; a checked
incumbent survives incomplete optimization. These fallback rounds retain private
source conditions and incumbent cutoffs. Their refutations exclude only the
conditioned query, so an authority decline still withholds source-wide infeasibility
and optimality; a checked witness remains available without a terminal claim.

CLI reporting derives the verdict from the accepted claim or gap completion;
budget exhaustion and termination reasons remain separate diagnostic metadata.
Unfinished search retains the checked incumbent and bound. A caller ceiling can
stop a worker with `BudgetExhausted`; a coverage allocation refusal returns
`RepresentationDeclined`. A cooperative slice pause leaves the traversal live.

A declared positive optimality gap can complete the traversal once a checked source
incumbent and a checked global bound satisfy it in original objective units.
`LinearOptimizationResult.gapClosed` distinguishes that completion from an exact
terminal claim; its evidence retains the witness and bound separately. A bound equal
to the incumbent retains exact terminal acceptance. Branch-only
bounds cannot close the invocation. Numerical companions use the portfolio's objective
scale and offset when comparing the gap. Lowered linear sources carry the absolute
gap in working objective units separately from their original source semantics.
Exact feasibility keeps exact termination.

### State and resources

Source LP slices use the cumulative [invocation ledger](06-sessions.md#native-arithmetic-allowances).
Sparse preparation reserves modeled allocation within its per-query safety envelope
and any remaining caller allocation ceiling. The traversal reserves modeled storage
for both children and their condition maps before opening a branch. Its retained
coverage has a 512 MiB safety envelope independent of cumulative allocation for
temporary LP preparation and proof work.
An allocation refusal in optional guidance or candidate completion leaves the
caller ledger available to admit other queries.

Immutable row addresses, forms and Boolean dependencies can be shared by fresh
components over one canonical fragment. `prepareExactLiraSource` returns an opaque
factory only after complete, uncancelled preparation; each opening binds fresh
callbacks, cancellation and mutable arithmetic owners. Scoped assertions, LP bases and candidates remain invocation-owned. Optional hint storage
admits at most 65,536 entries and 4,096-bit normalized rationals.

### Implementation

[QfLraSystem](../klause/src/commonMain/kotlin/com/eignex/klause/theory/qflra/QfLraSystem.kt)
builds the asserted source system, slack columns and premise literals.
[ExactLinearFragment](../klause/src/commonMain/kotlin/com/eignex/klause/theory/qflra/ExactLinearFragment.kt)
defines `supportsExactLra`.
[ExactLiraSearchComponent](../klause/src/commonMain/kotlin/com/eignex/klause/theory/qflra/QfLiraSolver.kt)
shares the linear checking machinery with the integer and mixed theories.
[LpPropagator](../klause/src/commonMain/kotlin/com/eignex/klause/lp/bounding/LpPropagator.kt)
owns scoped bounds, their premises and conflict explanation. The pipeline names
this route `EXACT_LRA`.

## Linear integer arithmetic

The linear integer theory adds integrality to the [real component](#linear-real-arithmetic)
through exact reductions and exhaustive splits. Open declarations remain open;
the [mixed theory](#linear-mixed-arithmetic) reuses this machinery.

### Scope and boundaries

The admitted surface consists of exactly representable linear conjunctions or
disjunctions and their Boolean structure. Nonconstant products belong to
[nonlinear integer arithmetic](19-nonlinear-arithmetic.md). Finite globals remain in
their finite projection, and an open integer used by a CP-only factor requires a
valid owner or the route declines. Finite declarations keep their
domain state and choices; the theory waits for authoritative finite assignments
before publishing a completed point.

### Solving and composition

Assertion, partial checks and conflict explanations work as in the
[linear real component](#solving-and-composition). Integer
coordinates enter the LP as columns with their exact source bounds, including
values beyond `Long`. Once every Boolean is assigned, the complete check decides
the remaining integer alternatives in a fixed order:

1. **Finite integers.** An unfixed finite integer is decided first, trying its
   value in a completed point as an equality, then the lower and upper remainders.
2. **Disjunctions and disequalities.** A disjunction is decided through its
   disjunct atoms. An integer disequality `t != b` splits into `t <= b - 1` and
   `t >= b + 1`.
3. **Tableau cut.** With `source-cuts` enabled, the component can try a checked
   Gomory mixed-integer cut at a fractional LP point.
4. **Reduction.** The component applies the bounded phase of Bromberger's
   double-bounded reduction to the selected rows. An infeasible reduced system
   refutes the leaf; a bounded one is branched inside.
5. **Plain branching.** When the reduction declines, a fractional open integer
   `x = v` splits at `x <= floor(v)` and `x >= floor(v) + 1`.

For a tableau cut, the basis proposes a row in the current LP layout. Exact
arithmetic checks its combination of active equations and nonbasic bounds. A
retained basis can supply the proposal when the layout is shared across scope or
bound edits. Inside separation, an exact degenerate pivot can exchange a free
direction with a tight basic column. Only an integral basic source coordinate
permits rounding. A deviation has integer steps when its coordinate and its
seating endpoint are integral. Strict bounds can supply their
closed sides to the derivation and remain strict in the feasibility check.
Integral multiples of free integer coordinates can join the integral pivot
expression. Other nonzero free directions make the row ineligible.

The cut's equation and bound premises must still be active. When the opposite
bounds rule out enough deviation to satisfy the cut, their premises join the
conflict. Otherwise, the component can enter a separating cut into a temporary
LP scope once the reduction or source point proposes an integer split. An
inconclusive trial puts later trials on deterministic exponential
backoff. Exact separation and direct conflicts remain available. Separation,
LP construction and certification share the probe allowance. The scope is
retired before returning to search. A checked LP conflict cites the cut's
premises and the source sides used in the refutation.
A point must pass the ordinary source witness check. The reduction and exhaustive
split stay available when the trial declines or makes no decision. Every split is
a named source-bound atom that conflict learning can cite like any Boolean.

#### Integer difference rows

For a pure integer source with complete difference coverage, the linear component
can derive integer-tight edges from each active inequality. An edge bound is exact
over the integer lattice after division by the common coefficient. Reified
inequalities carry both signed meanings. Simplex remains available for source
shapes or exact checks the difference representation cannot complete.

Scoped graph potentials support partial propagation. A checked negative cycle
refutes its active signed premises. A path that closes a negative cycle with an
unassigned guard explains the guard's complement. Published implications enter
both the shared trail and the component's active source rows. Retraction clears
path coverage and removes every scoped implication.

Opposite unconditional edges can define a bounded difference between two open
coordinates. Arithmetic search can split this interval using complementary
integer source-bound atoms. At a complete Boolean assignment, a potential is a
candidate exact point. The shared source check validates its declared domain,
asserted bounds, source rows and integrality before publication. A declined
candidate enters the ordinary LP check.

When finite peers participate, unconditional source paths can publish narrower
root bounds to the finite component. Temporary finite bounds are enforced by the
shared LP assertion scope. Edge indexing, branching and root path queries spend
the containing allowance. A wider interval or a declined path index leaves exact
linear reasoning available.

#### The double-bounded reduction

Branch and bound alone need not terminate on an unbounded integer problem: the
relaxation can keep producing fractional points further out along an unbounded
direction. Bromberger's double-bounded reduction separates bounded lattice directions
from free ones, allowing finite branching where its admission conditions hold.

1. **Split.** A selected row `a x <= b` is double-bounded when `a x` also has a
   finite lower bound, supplied by a paired opposite row or by an exact LP minimum
   after a homogeneous cone LP proves the activity cannot decrease without limit.
   Other rows go to the unbounded set.
2. **Transform.** The split's nonzero ordered coefficients initialize private
   mutable rows for the transform. The rows are rewritten into mixed echelon form
   with a Hermite integer tail, using unimodular column operations from
   [`lp.lattice`](20-linear-programming.md) that preserve the integer lattice.
3. **Bound.** Forward substitution derives a range for every transformed
   coordinate. Integer pivots use inward-rounded division, so an empty integer
   interval is an exact refutation.
4. **Search.** The component branches only on bounded transformed integer columns.
   A fractional coordinate `v` splits as `sum(c_i * x_i) <= floor(v)` against
   `sum(c_i * x_i) >= floor(v) + 1`, a lattice direction over source integers.
5. **Extend.** The columns left free are completed against the unbounded rows. Each
   row is tightened by half the absolute sum of its free integer coefficients, so
   rounding an LP point of the tightened system to the nearest integers still
   satisfies the original rows. The point is mapped back and checked against every
   selected row.

The reduction result is cached per Boolean and disjunction leaf across branch nodes.
It is admitted only for small leaves: at most 512 Booleans, 128 factors, 128 rows
and 512 terms, with at most 128 active branches and 4,096-bit coefficients. Larger
leaves use plain branching, though their equality rows alone may still be reduced.

[Open portfolios](14-portfolio.md) can pair this proof-producing route with
source-checked local-search workers.

### Results and proof authority

`ExactLiraAssignment` carries arbitrary-precision integer coordinates. Publication
checks every selected source row and integrality. A rational relaxation point
establishes neither feasibility nor infeasibility. A leaf is refuted only by a
certified LP conflict, an infeasible reduction or exhaustion of its integer
branches.

#### Objectives

Complete affine source capture uses the same
[linear authority](#results-and-proof-authority) for integer, Boolean and real costs.
When no such context is available, an integer objective without Boolean or continuous
cost can use integral descent. Each round asks for a point with objective at most
`incumbent - 1`; a completed refutation proves that incumbent optimal. The opening
round has no cutoff and can refute the model. An external cutoff instead yields only
a conditional bound. Improving integer rays require a feasible integral base and
an integrality-preserving direction.

Other objectives without affine authority use exact strict-improvement rounds.
That fallback supplies no recession certificate or termination guarantee for an
unbounded objective.

Under a positive optimality policy, improvement rounds refute values below the
incumbent's gap floor. Integral descent rounds that floor up to the next attainable
integer. A completed refutation retains the proved floor in
`OpenTheoryOptimum.Optimal.gapBound`; interrupted rounds prove no closure.

### State and resources

Source rows and forms are prepared read-only. The invocation owns asserted scopes,
integer branches, reduction caches and LP state. Integer publications invalidate the
retained reduction; retraction restores the shared facts and component scope before
evidence can be reused.
[TheoryParams](../klause/src/commonMain/kotlin/com/eignex/klause/solver/pipeline/TheoryParams.kt)
separates theory checks, open work, decisions and cancellation; native LP work
follows the [LP certification](21-lp-engine.md#lp-certification) resource contract.

### Implementation

[ExactLinearFragment](../klause/src/commonMain/kotlin/com/eignex/klause/theory/qflra/ExactLinearFragment.kt)
defines linear factor admission.
[ExactLiraSearchComponent](../klause/src/commonMain/kotlin/com/eignex/klause/theory/qflra/QfLiraSolver.kt)
implements integer and mixed checks and the branch order.
[ExactLiraReduction](../klause/src/commonMain/kotlin/com/eignex/klause/theory/qflra/ExactLiraReduction.kt)
owns the reduction cache and bounded search, using the echelon/Hermite and
double-bounded split helpers in `lp` and `simplex.exact`.
[OpenTheoryMinimizer](../klause/src/commonMain/kotlin/com/eignex/klause/solver/pipeline/OpenTheoryMinimize.kt)
implements the integral descent. The pipeline names the integer-containing route
`EXACT_LIRA`.

## Linear mixed arithmetic

Mixed arithmetic combines exact real feasibility and integer branching in one coupled
system. Its additional mechanism recovers an exact integral/real point from numerical
proposals.

### Scope and boundaries

Every theory-owned factor must have an admitted complete selected linear encoding.
Integer and real source namespaces stay distinct through lowering, reductions and
witness reconstruction. Open integer ranges remain theory-owned; finite
declarations keep their domain state and choices, including holes.

A finite integer × real product becomes linear once its integer operand is fixed.
That leaf-completion case does not admit an unfixed bilinear factor; shared
nonlinear products use [polynomial completion](19-nonlinear-arithmetic.md#polynomial-real-arithmetic).

### Solving and composition

Shared Boolean choices select active rows in one LP containing integer and real
columns. The [integer branch order](#solving-and-composition-1) applies unchanged.
The double-bounded transform preserves integer/real sorts and branches only on
integer coordinates. Both inequalities of a bounded row share the sorted
transformed column sequence. When the default point hints are installed, automatic
branching orders Boolean decisions by conflict activity.

Finite integers count as decided only when their finite owner fixes them. A completed
point can guide an equality-first split followed by lower and upper remainders;
finite propagation enforces holes and unrelated factors on each branch. Optional
LP hints order exhaustive disjuncts and disequality sides without supplying
witness or proof authority.

#### Witness recovery

The LP can finish with a float optimum but no exact primal package. Once every
Boolean and disjunction is chosen and every finite integer is fixed, the component
tries to turn that float point into an exact witness:

1. Round the integer coordinates of the float point as private guesses and
   substitute them into all selected source rows and branch bounds.
2. Check the exact IEEE real prefix, then rationally reconstructed reals, against
   those rows.
3. If neither passes, repair the real prefix through paired opposite source
   equations using bounded sparse elimination.
4. Complete the free real coordinates per connected component, grouped by shared
   rows, through an exact point from the [source LP owner](20-linear-programming.md).
   Residuals use sparse preparation and the same certification policy and caller allowance.
   Strict residuals maximize a private common margin bounded between zero and one;
   only a positive exact margin supplies a point, and source publication omits it.
   Recovery retains the input bounds of 10,000 real columns and 100,000 rows;
   sparse preparation applies the shared work, allocation and scalar guards.

The full rows, strictness, integrality and source reconstruction still gate
acceptance. A failed guess supplies no conflict or bound; the component returns to
ordinary branching.

Complete workers and open local search can share checked incumbents under the same
source and objective through [portfolios](14-portfolio.md). Candidate integer
windows guide heuristic search; they do not bound the source for a refutation.

### Results and proof authority

`ExactLiraAssignment` keeps arbitrary-precision integers and exact rational reals.
Acceptance checks integrality, declared bounds, source rows, strictness and Boolean
structure. Mixed unboundedness requires an integer-feasible point and an
integrality-preserving improving ray.

Complete affine source capture uses the retained linear authority invocation for
integer, Boolean and real costs; `OpenTheoryOptimum.linearResult` separates the
incumbent from checked bounds and limiting values. The
[integral descent](#objectives) rejects any objective with a
continuous term: a real objective has no next value below the incumbent and need
not attain its infimum. Unsupported or interrupted checks withhold global
optimization claims.

### State and resources

The invocation owns LP assertions, reduction caches, integer branches and candidate
assignments. The shared preparation factory keeps only immutable row forms, source
addresses and Boolean dependencies. A source rewrite or objective change needs
matching reconstruction and proof scope; a retained basis alone cannot transfer
result authority. Every recovery stage charges the current operation allowance.

### Implementation

[ExactLiraSearchComponent](../klause/src/commonMain/kotlin/com/eignex/klause/theory/qflra/QfLiraSolver.kt)
implements exact mixed checks and complementary integer decisions.
[MixedPointCompletion](../klause/src/commonMain/kotlin/com/eignex/klause/theory/qflra/MixedPointCompletion.kt),
[MixedEqualityRepair](../klause/src/commonMain/kotlin/com/eignex/klause/theory/qflra/MixedEqualityRepair.kt)
and [MixedRealCompletion](../klause/src/commonMain/kotlin/com/eignex/klause/theory/qflra/MixedRealCompletion.kt)
implement witness recovery.
[ComponentPlan](../klause/src/commonMain/kotlin/com/eignex/klause/solver/pipeline/ComponentPlan.kt)
owns finite/theory decomposition; the open route is `EXACT_LIRA`.

## Numerical open linear search

MPS and FlatZinc with positive feasibility tolerance run on
[BnbEngine](../klause/src/commonMain/kotlin/com/eignex/klause/bnb/BnbEngine.kt)
through [LinearAuthorityInvocation](../klause/src/commonMain/kotlin/com/eignex/klause/solver/pipeline/LinearAuthorityInvocation.kt)
and its node adapter [LinearAuthorityTraversal](../klause/src/commonMain/kotlin/com/eignex/klause/solver/pipeline/LinearAuthorityTraversal.kt).
An LP at a selected Boolean branch contains the active affine rows and original
column bounds; missing sides stay infinite. Disequalities select one of their two
sides, and implied rows enter the relaxation when their Boolean activators hold.
Fractional integer points drive reliability pseudocost branching with float-only
warm-started probes (zero exact certification), and bounded root cuts run through
the shared `lp/cut` separator stack. A retained sparse LP reuses its matrix,
factors and parent basis across integer branches. For a model projected into source
bands, a rejected point can be proposed again with out-of-band declarations moved
to an inward binary64 endpoint, and the original source rechecks that point.

The float engine's completed infeasible and optimal results decide node
infeasibility and objective bounds under its scaled tolerances. An optimum needs
a source-checked point and coverage of the remaining branches. A second float
query can maximize a common slack to find a point inside strict rows. A failed
witness check, an unresolved strict boundary or an exhausted allowance can leave
an incomplete result, with any accepted incumbent retained.

[LinearAuthorityTraversal](../klause/src/commonMain/kotlin/com/eignex/klause/solver/pipeline/LinearAuthorityTraversal.kt)
adapts linear authority state for the branch-and-bound engine and
[NumericalLinearLp](../klause/src/commonMain/kotlin/com/eignex/klause/lp/optimization/NumericalLinearLp.kt)
owns the scoped float LPs.

---

Previous: [17. Theory services and difference logic](17-theories.md) · [Contents](README.md) · Next: [19. Nonlinear arithmetic](19-nonlinear-arithmetic.md)
