# 9. Search and propagation

Complete search explores alternatives, restores failed branches and checks leaves.
Its shared loop establishes a fixpoint, checks or chooses a decision, applies it and
retracts after conflict. Finite propagation narrows Boolean/integer domains;
arithmetic components enforce their owned relations. Exhaustion proves a result
only when every required check completed. [Learning](10-learning.md) reuses the
reasons those mechanisms supply.

## Boolean task coverage

`BooleanProofTasks` owns a bounded partition of distinct source Boolean
variables. Every assignment selects exactly one cube; the complete caller condition
stays in `BooleanProofContext` with the original source revision, semantics, objective
direction, exact strict cutoff and prepared mapping identity. Cubes use original source
Boolean IDs; the caller validates their translation into private coordinates. This
protocol runs no workers and supplies no solver
verdict. Its serialized caller owns execution, scoped result checking and loss detection.

Only one attempt owns a region. Loss, release and cancellation return unclosed regions;
duplicate, foreign and stale completions cannot close coverage. Checking runs before
closure and rechecks ownership afterward. Witnesses, stops and unavailable checks leave
the region pending. Native refutations and independently checked refutations remain
distinct. Complete native coverage alone supplies no independent UNSAT or optimality
verification. Replacing any context invalidates every lease and closure, including after
an incumbent tightens the cutoff. Accepted closures survive ordinary cancellation.

An internal `BooleanProofScheduler` drives a fixed pool of retained repair workers
through that board. Each worker keeps its lease and traversal across slices and
reuses its prepared session across sibling cubes. Only exhausted
queries close native coverage; witnesses leave their region open. Loss
retires private state and returns unresolved coverage while retaining work and
statistics. Caller-condition replacement retires every worker and invalidates
closures. Changed source or mapping identities require a fresh scheduler. The
executor admits identity-mapped pure Boolean clause satisfaction only; objectives,
numeric restrictions, symmetry reductions, unmarked cross-worker exchanges and additional
components decline. A witness remains terminal until the caller condition
changes; it cannot become a later refutation.
The executor can use either constant-objective repair or a retained pure Boolean
satisfaction traversal. Both retain conditioned state across siblings; satisfaction
reseeding clears the preceding query verdict and trail without renewing its
containing quota. Pooled task exchanges use a conditioned adapter: permanent
scope clauses and direct global nogoods stay private, while the same session keeps
its import filter across sibling queries. Source and mapping admission remain
separate from that export promise. Native clause queries retain the original solver's
immutable projection; sibling restarts stay above their conditioned root and keep
the containing quota.
An optional probe-first coordinator advances the whole source before creating a
partition. It can transfer the paused traversal into the matching cube of a split
derived from a live source decision. Learning, root work and containing quota
survive transfer. Restarts and backjumps respect the conditioned root, and sibling
reseeding may replay work. A completed source query needs no partition.
Lost probes and attempts retain their charges.
Source pipeline admission is described in
[Boolean task sharing](15-portfolio-scheduling.md#boolean-task-sharing).

`SearchBranchAttemptObserver` observes
a tightening alternative before assertion, including immediate conflicts. Finite
backtrack exposes it through `BacktrackParams.branchObserver`. Commit callbacks follow
a consistent push and successful decision accounting; refuted or indeterminate
assertions supply no commit callback. Observers run inline and
must not mutate the context.

## Shared component search

[solver.search](../klause/src/commonMain/kotlin/com/eignex/klause/solver/search)
owns decisions, levels, branching, retraction, complete checks, restarts and model
assembly. CP and theory components contribute residual state and reasons through the
same `SearchComponent` lifecycle. Batch `Theory` services participate through
`TheorySearchComponent`; directly incremental arithmetic components use the lifecycle
without a batch service. Participation supplies no completeness guarantee:
indeterminate required checks prevent exhaustion from becoming a source refutation.
Execution stop causes are diagnostics: a completed feasible check or fully covered
traversal retains its verdict when a stop is observed at that completion boundary.
See [theory roles](17-theories.md#extension-roles-and-completeness). The session
exchanges Boolean literals, semantic integer bounds and opaque theory decisions
rather than native CP domains.

Paused checks retain their current leaf. Abandoned undecided required checks can
be retried by replaying their shared decision prefixes after traversal exhausts.
Replay spends the containing allowances, and unresolved coverage after retry or
declined retention prevents a completeness claim. Query reset discards the prefixes.
Optimization can retain a leaf whose real completion or optimality proof is
undecided while publishing a checked incumbent. Such a leaf is retried without
blocking its discrete assignment or sharing a nogood from its unfinished proof.
Real-choice optimization also retains unfinished rounds within a worker slice:
the round owns its cutoff and component search, including the shared trail, branch
stack and work already charged. Rounds of one optimization share the immutable
linear preparation for its encoded source and fixed discrete coordinates. A new
round prepares only its appended cutoff row and opens a fresh component and trail.
A different source, tolerance or discrete candidate requires a new preparation.
Safe search boundaries suspend the round while retaining its proof state,
candidate cells, incumbents and unattained infima.
[Exact cell certification](21-lp-engine.md#refinement-and-strict-inequalities)
retains its in-progress query and spends the remaining leaf allowance. An explicit
resource stop retains the checked point, leaves the leaf unresolved and lets the
traversal visit other alternatives. Run-end cancellation retires the unfinished
round without a verdict, and worker close or reseeding releases its component
owners.
Resolved retry models follow the containing traversal's model-blocking policy at
the shared root. The selected prefix then replays against that blocker, so overlapping
retained prefixes cannot repeat an enumerated model.

A learned consequence covers abandoned branch alternatives only if it can assert
at the corresponding retraction level. Failed assertions can yield further
consequences. A nonasserting conflict keeps chronological fallback. If native
registration and publication completed, a paused shared propagation can resume
delivery without repeating ownership or accounting. Missing required checks or
interrupted registration withhold coverage.

When cancellation pauses before root-model blocking, the completed model and trail
remain for the next slice. Resuming blocks that model before exploring another.
After the block the traversal resumes at the root with conflict resolution
unchanged: an asserting learned consequence backjumps to its level and any other
failure steps back one level, for optimization, satisfaction and enumeration alike.

Five owners divide the work:

- [SearchSession](../klause/src/commonMain/kotlin/com/eignex/klause/solver/search/SearchSession.kt)
  coordinates component callbacks, conflicts and complete checks.
- [SearchTrail](../klause/src/commonMain/kotlin/com/eignex/klause/solver/search/SearchTrail.kt)
  owns decisions, Boolean values, reasons and publishers, integer facts, undo levels
  and pending assertion delivery.
- [SearchLearning](../klause/src/commonMain/kotlin/com/eignex/klause/solver/search/SearchLearning.kt)
  owns shared clauses, attachment and propagation cursors, unit reawakening and
  reduction. Clause identifiers and watch-list order remain stable across index
  growth and rebuilds.
- [SearchRun](../klause/src/commonMain/kotlin/com/eignex/klause/solver/search/SearchRun.kt)
  owns depth-first frames, decisions, restarts,
  cancellation cadence and resumable/terminal state.
- [SearchFrontierRun](../klause/src/commonMain/kotlin/com/eignex/klause/solver/search/SearchFrontierRun.kt)
  retains ordered alternatives and replays their shared decision prefixes through
  the session. Pauses retain the selected alternative and its replay position.

Each component owns the facts it publishes during initialization and subsequent
fixpoints. The trail delivers them to peers, retaining the incomplete recipient
across a pause and discarding abandoned deliveries on retraction.

Components participating in a session with a `SearchAtomRegistry` can allocate fresh
auxiliary Boolean variables (`SearchContext.allocateBoolean`) and inject permanent,
root-valid clause lemmas (`SearchContext.addLemma`) during initialization, propagation
or leaf checks. Dynamic Boolean and atom registration has no fixed 4096 ceiling; new
allocations charge the session's execution control so growth is bounded by the caller's
resource allowance. Permanent lemmas survive clause-database reductions and repair-binding
cleanup, attach watches immediately (rechecking on backtracking whenever a watch was
placed above a false literal at a lower level) and force branching on any unassigned
literal of an unsatisfied lemma before a candidate leaf is accepted. A dynamic lemma requiring propagation or branching, a publication, or a
`SearchContext.requestPropagation` call during `check` re-enters propagation and
branching before the leaf can produce a model.

`SearchSession.solveWithAssumptions` evaluates temporary Boolean assumption
literals at conditioned decision levels and retracts cleanly back to root before
returning while keeping learned clauses and permanent theory lemmas. When the
assumptions are unsatisfiable, conflict resolution walks backwards through the
assumption trail to return a sound subset of assumption literals as an unsat
core and retains the resulting assumption-blocking clause at root.

### Finite LP directional guidance

Minimization retains its first-run position while a private LP root layout prepares
across slices. Paid construction stays in the worker's cumulative work, and a pause
starts neither numerical consultation nor tree traversal. A pooled or previous incumbent is
an engine result; before that work it is checked only against this run's own pins.
LP rounding and the feasibility pump pin every variable through the arm's own propagation, so a
pinned point that the leaf checks accept is a search leaf; after this run's pins and real completion
it becomes an incumbent. A clause-walk point never passes that propagation, so it only guides: the brancher
puts its values first under any value selector until a decision it led conflicts or
a solution is found.
The search and its preparation wrapper report an unfinished root
layout as pending private preparation. Construction completion, cancellation and retirement follow the
[LP ownership contract](20-linear-programming.md#root-preparation).
Retained LP coordinates can guide finite decisions or first fund private
component rounding. A proposed point must pass ordinary leaf checking.
The guide can order components without dropping any constraints and can
restore or reacquire suggestions at restart under the remaining allowance.
Value preferences carry no bound, feasibility or proof authority.

Checked history reports a variable commitment only after the selected alternative
has been charged and cancellation checked. LP snapshots accumulate applied and
withheld choices separately for [portfolio scheduling](15-portfolio-scheduling.md).
Standalone exact point recovery also reports its own work for leaf completion
accounting, independently of diagnostic phase formatting.

### Numerical frontier traversal

Numerical frontier traversal orders alternatives by inherited checked bounds
and keeps both children of every split. Reliability estimates and funded
strong-branching probes can change the order or split. Any pruning bound must
be checked in the source scope where it applies. Checked incumbents can reawaken
unresolved leaves for dominance, and ancestor derivations can close descendants
only within compatible scopes. Prefix replay and retained alternatives spend
the containing allowances. Missing coverage prevents completion.

The numerical consumer keeps source conditions and derivations in a separate
coverage tree. Global bounds combine every remaining alternative, including
unvisited siblings and refuted regions; a region without a bound or refutation
withholds a global bound. Queue rank alone supplies no proof authority.
The invocation retains the source Boolean identifiers for checks of whether a
region can enter a complete numerical query.

Opt-in sparse source consultation checks active rows before Boolean completion,
with preparation, numerical work and source checking sharing the containing
source LP allowance. Only a source-checked contradiction closes the current
coverage leaf. A feasible partial point carries no model or bound.

Opt-in numerical refutation propagation names integer alternatives with source-bound
atoms. At a Boolean-complete prefix, one missing integral restriction in a retained
checked refutation can imply its adjacent complement. The shared trail retains a
clause reason over the established prefix facts; an unnamed premise declines the
deduction. The coverage tree retains the excluded sibling's checked refutation
alongside the surviving branch. Retraction removes the implication, and replay
restores it only after its named antecedents hold again.

A model policy can pause required completion with `SearchModelDisposition.Pause`.
The run retains the assembled model and its decision trail, and retries that policy
before node pruning, branching or complete checks. Pausing neither blocks the model
nor records an indeterminate region. Cancellation still bounds each retry; a root
reset discards pending completion with the old traversal.

Retraction removes trail facts and restores integer premises before notifying
components; a root rebuild keeps learned clauses. Components obtain their token,
accounting and stop diagnostics from `SearchContext.executionControls`; see
[resource allowances](06-sessions.md#component-execution-controls). Components with
retained root preparation implement `PreparingSearchComponent` and return no verdict
until it completes; see
[portfolio preparation](15-portfolio-scheduling.md#polynomial-root-preparation).

## Traversal and branching

A minimization holds its incumbent cutoff as a constraint with reasons whenever its
objective is discrete: a single integer variable through a bound unit clause, and every
other objective, Boolean, integer or mixed, through one objective cutoff row in its
propagation session, registered inactive before search. A non-rebindable search binds
`Σ terms ≤ T - 1`, where `T` is the working terms, without the constant, of the best
incumbent it knows: its own or a verified one from `BacktrackParams.sharedIncumbents`,
evaluated exactly from the assignment, never from the gap or the rounded external
cutoff. The bound only tightens, and only at the search root: after a model block, at
a restart or at any node at level 0, so no open level above the root holds a deduction
made under an older bound. The row filters term domains, pins heavy Boolean terms
through the shared linear interval kernel and explains every deduction lazily. A
Boolean deduction records how far its least activity passed the bound; its reason
leaves out terms set below its own level, lightest first, while their weight stays
within that overshoot, and keeps every term set at its level, so a conflict clause
still asserts. Node pruning skips the domain-sum objective bound for any cutoff the
row already enforces, and a fresher shared cutoff between root visits still prunes
there. A search given shared incumbents reports exhaustion as exhausted under a shared
bound.

On the native SAT lane, which a purely clausal problem such as WCNF takes, the
cutoff is the one constraint the engine holds besides clauses. It reads the bound as
`penalty ≤ T - 1 - floor`, where the floor sums the negative weights and the penalty,
the summed magnitude of the terms off their minimizing values, is the trail's
reversible objective counter. Each time unit propagation reaches a fixpoint the
cutoff checks it: a penalty past the limit is a conflict whose clause cites the off
terms, and every open term heavier than the slack is pinned to its cheaper value with
a lazy reason, after which unit propagation resumes. Terms are kept heaviest first, so
a check stops at the first term that fits, and a trailed prefix of assigned terms lets
it skip what an earlier check covered. A limit that does not fit in 64 bits beside the
term magnitudes sums the penalty exactly instead. `SearchRun` counts every node prune
and every conflict that no component resolves into a learned consequence as a failure
without a reason.

A rebindable neighborhood search binds its row to the caller's cutoff,
`Σ terms ≤ ⌈C - k⌉ - 1` for the exact cutoff `C` and objective constant `k`, at each
binding's conditioned root, the level above its assumption pins. The binder may pop
the level the row last ran at, so every rebind re-runs the row there. The caller keeps
its cutoff non-increasing and the search rejects one that would loosen the row, so
the row itself holds in every later binding. After that run the row becomes its
residual for the rest of the binding: the terms fixed at or below the binding top fold
into its bound once, and propagation and explanation visit the free terms only. The
fixed terms are binding facts the analysis drops, so a residual reason is the row's
less those facts. Reasons name terms by their index in the whole row, which integer row
learning keeps reading as its source, and ending the binding restores the whole row,
so the next binding folds its own fixed terms. What the search learns under a binding
holds only under it and retires when it ends; see
[binding scope](10-learning.md#learned-object-authority-and-lifetime). Fragment incumbents never
bind the row, since a later binding's cutoff may admit points no better than them. The
search exports no clause and no global nogood: its row rests on a cutoff no peer
shares, and its learning on a binding no peer holds.

Branch proposals determine the next exhaustive split. Component hints order its
alternatives; source-bound atoms give arithmetic decisions stable Boolean names.

### Optimality gap

`BacktrackParams.optimalityGap` ends minimization within a source
[optimality gap](02-model.md#typed-source-semantics). `OptimalityGap` maps a working
objective value `w` to `scale * w + offset` in source units and holds the one rule:
a proved bound `b` closes the gap of the incumbent `z` when `z - b <= max(absolute,
relative * abs(z))` there, and an integral working objective rounds `b` up first.
Node pruning then reads the gap cutoff, the least bound that closes the gap of the
lower of the incumbent and the external cutoff, instead of that value itself; a node
whose bound reaches it holds no point outside the gap. Reduced-cost fixing keeps
reading the incumbent's own cutoff, so retained root facts never depend on the gap.
With a relative component below one the cutoff rises with the incumbent, so a cutoff
read earlier proved at least as much. An integral objective whose gap admits no
integer below the incumbent keeps the incumbent as its cutoff.

`LpEngine` records the bound of each node it prunes: the node's proved objective
bound, positive infinity for an infeasibility prune, and the cutoff itself where an
arm records nothing tighter. Cut infeasibility, strict-source refutations and
conflicts from objective propagation or mixed-row deductions are independent of
the pruning cutoff. Strict-source and recovery objective prunes retain their
proved bound. Only a prune whose recorded bound stays below the
incumbent's cutoff relies on the gap. The least proved bound such a prune supplied is the
search's gap floor: every point it left unseen, every clause learned from such a
prune and every root floor it publishes holds only below it, so a published floor
is capped there. Exhaustion proves the lower of the gap floor and the cutoffs in
force, and reports `MinimizeResult.Optimal.gapBound`, raised by the root relaxation
bound, or null when the proved bound reaches the incumbent. A repairing search
ignores the gap, and a source whose tolerance is exact rejects one. The incumbent
stays a checked point; the gap changes only which bound closes the search. Bound
aggregation retains the engine's numerical or exact semantics and creates no
additional original-source proof authority.

### Caller-scored objectives

`BacktrackSolver.minimize` selects the search by the kind of objective it is given. A
`LinearObjective` takes the bounded search of the sections above. Any other `Objective`
takes the satisfaction traversal, which decides every column. `ScoredModelRules` scores
each completed model with the shared canonical scorer after assembly, and a strictly
lower admitted score becomes the incumbent. The linear cutoff row, LP objective bounds and leaf-completed columns take
no part; an LP plan refutes infeasible nodes only.

Every scored model is excluded at the root. A `ScopedObjective` that reads no real
excludes the model's values on its support instead, since every assignment agreeing
there scores equally. A model that `SelectiveObjective.admits` rejects excludes only its
exact assignment, so an admitted point with the same score stays reachable. A
`BoundedObjective` prunes a node whose bound over the propagated domains and declared
real bounds reaches the incumbent, the external cutoff or the gap cutoff. The prune
gives no reason, so the traversal steps back chronologically. All of these exclusions
hold only relative to the incumbent, so the session exports no clause.

Real columns take one feasible completion per discrete assignment. That leaf stays open
when the score may read a real, or when admission rejected the completion: another
completion could still improve or be admitted. An open leaf is excluded like any other
and withholds the optimality claim. Exhaustion without one proves the incumbent
optimal, or refutes the model when no feasible model was seen. Rejected models alone
end the search `Unknown` with `SolutionsRejected`, and a shared cutoff ends it as
exhausted below that cutoff; neither is an absolute verdict.

### Lazy branch selection

`SearchBranchProposal` supplies exhaustive, mutually exclusive alternatives without
requiring the deductive component lifecycle; `SearchBrancher` keeps its component
interface. Each proposal declares a category (Boolean, finite or arithmetic)
describing its supplying mechanism, and branchers without one count as finite.

`SearchBranchSelection.Default` consults the supplied Boolean heuristic first,
then installed components in installation order, then separate legacy branchers,
then independent proposals. `Priority` captures each of Boolean, finite and
arithmetic exactly once and consults them in that order, preserving the relative
proposal order within each category. Reading a category performs no probe. A
selected proposal prevents later probes; null falls through and an empty list
exhausts the residual node.

Selection changes neither component installation nor propagation order: every
returned alternative goes through the same trail, accounting, restart and backjump
machinery, and a required unknown check still prevents exhaustion from becoming a
refutation. A conditioned run keeps the decision level at which it opens; restarts
return there, learned backjumps below it clamp to and assert at that level, and
exhaustion is conditional (see [sessions](06-sessions.md)).

When the linear theory owns every integer in a difference fragment, source-proved
relative interval proposals precede Boolean choices through arithmetic category priority,
registering exact complementary difference predicates; see
[difference logic](17-theories.md#difference-logic).

### Polarity hints

Component-owned candidate hints reach ordinary Boolean traversal through
`SearchCandidateHints`, after caller and deferred hints. Completed arithmetic
points and compatible peer incumbents can supply preferences. They only reorder
the alternatives of a selected split and convey no incumbent, pruning or
publication authority.

Compatible pooled witnesses can seed non-restarting complete optimization workers
at their first root after the worker's pins and cutoff are checked.
Restarting workers retain their usual discovery and root-primal path, while
rebindable neighborhood searches keep strict improvement admission.
Exact cutoffs remain rational for admission and discrete dominance.

An exact repair can retain a primal point accepted by the original source checker
while its continuous completion still requires certification. The point's rational
source objective, mapped to the working scale and direction, must strictly improve
the cutoff. Source tolerance acceptance supplies no nominal exact coordinates or
optimality authority: missing certification keeps the fragment unresolved, including
when it publishes a witness. The pending point shares the completion's work and
cancellation scope, survives slices with that leaf and is discarded on reseeding or
close. A rejected point supplies no conflict.
This witness-only path publishes the point and continues chronologically through sibling
assignments; it cannot block an unresolved leaf as a proved nogood. The traversal
retains its decision prefix for the retry pass before reporting incomplete coverage.

### Modular branch-and-bound

Finite LP optimization arms (`lp-default`, `lp-aggressive`, `lp-lbtree`), open linear
authority search (`LinearAuthorityInvocation`), numerical nonlinear real search
([SpatialBnbAdapter](../klause/src/commonMain/kotlin/com/eignex/klause/bnb/SpatialBnbAdapter.kt))
and nonlinear integer satisfaction (`NonlinearIntegerBnbSearch`) share the modular
branch-and-bound engine in
[BnbEngine](../klause/src/commonMain/kotlin/com/eignex/klause/bnb/BnbEngine.kt). The engine
owns an explicit open-node best-bound tree ([BnbTree](../klause/src/commonMain/kotlin/com/eignex/klause/bnb/BnbTree.kt))
whose global dual bound persists monotonically across restarts, cut rounds and incumbent
updates; restarts return plunged subtrees to the open-node frontier without discarding
unexplored nodes. Each node carries Boolean, integer or real column `[l, u]` box updates
and scoped local linear rows applied before its warm-started node LP solve.

Branching estimates directional objective gains through
[PseudocostBranching](../klause/src/commonMain/kotlin/com/eignex/klause/bnb/PseudocostBranching.kt).
Where observations are insufficient, strong-branching probes spend LP work and
can establish checked bounds or fixings under the solve's arithmetic policy.
Finite LP workers plug [FiniteBnbAdapter](../klause/src/commonMain/kotlin/com/eignex/klause/bnb/FiniteBnbAdapter.kt)
into the engine on linear and Boolean-linear models (whose factors are exact linear
conjunctions) for incremental finite-domain propagation, bounded root cuts through `lp/cut`,
reduced-cost fixing and LP-guided rounding, while accounting node, LP and propagation work in
node-equivalents through `SliceBudget`. Models containing non-linear CP globals stay on
CDCL `BacktrackSolver` with LP bounding and clause sharing. Nonlinear real problems plug
[SpatialBnbAdapter](../klause/src/commonMain/kotlin/com/eignex/klause/bnb/SpatialBnbAdapter.kt)
for FBBT, unified function-table linear estimators, OBBT on open nonlinear arguments and
interleaved discrete/real spatial splits.

### Leaf-completed columns

Presolve keeps every column slot, so a column whose readers were all reduced away
(folded comparison indicators, eliminated or substituted columns) stays a free
column. A one-model CP search, satisfaction or optimization, leaves such columns
undecided: [LeafColumns](../klause/src/commonMain/kotlin/com/eignex/klause/propagation/LeafColumns.kt)
names the columns no factor declares, less every objective term, and the built-in
selectors pass over them. A leaf then reads `false` or the domain minimum for each
one still free. Because nothing reads these columns, that value extends every
assignment the leaf's checks accept, and refutation is unchanged.

The columns are skipped, never fixed: assumptions and neighborhood pins still
assign them, and a later search over the same model may need either value.
Enumeration, sampling and model counting tell solutions apart by these columns,
and a supplied search component may read any column through the shared trail, so
those searches decide every column.

### Source bound atoms

Fractional source integers split at exact floor/ceiling thresholds: Long values in
CP decisions, arbitrary precision in open theories. Learning needs stable
complementary atoms, so each split is named as a Boolean before first-UIP analysis;
names belong to one immutable source root, and unnameable conflicts stay
chronological.

[SourceBoundAtom](../klause/src/commonMain/kotlin/com/eignex/klause/solver/search/SourceBoundAtom.kt)
owns these neutral exact bounds. Integer splits keep adjacent thresholds, rational
splits keep complementary strictness, and terms are normalized before registration.
Coefficient growth, size limits or registry capacity decline without installing a
partial pair, and retraction preserves atom meanings. Only the linear adapter turns
the predicates into LP rows. The linear component names a source disjunction when
arithmetic branching reaches it; a group that cannot be fully named leaves the search
indeterminate.

### Assembly and registration

Source-bound registrations pair prepared execution descriptors with component
factories. The collection rejects duplicate factor and coordinate ownership before
invoking a factory, and the traversal never selects concrete arithmetic routes.
Repeated openings share read-only source data and projections while creating fresh
component instances. `SearchComponentSet` permits one session construction attempt;
push/pop and conditioned runs operate within that session, and cleanup follows
[invocation scopes](06-sessions.md#theory-invocation-scopes). Open linear arithmetic
prepares its source rows once through `prepareExactLiraSource` and opens a fresh
component per session.

Exact affine optimization records Boolean and integer coverage alongside checked
bounds; only a complete coverage tree proves a global optimum, while a checked
source ray can finish existentially. A checked node bound that excludes improvement
over the invocation's checked incumbent closes that unexpanded subtree. Its scoped
derivation remains in the coverage tree; global optimality rechecks the composed
bound with the original-source witness after every alternative is covered. See
[linear certification](21-lp-engine.md#refinement-and-strict-inequalities).

Complete assignments use typed source-keyed values from each owner, assembled only
after all required checks finish. Missing or multiply represented coordinates leave
publication unavailable. [Theory completion](11-search-policies.md#theory-completion) describes
how those values are contributed.

## Finite propagation

The finite-domain fixpoint runs watched propagators until no domain changes or a
conflict appears. [Explanation lifetime](10-learning.md#explanation-lifetime)
defines the reasons retained for its deductions.

[PropagationQueue](../klause/src/commonMain/kotlin/com/eignex/klause/propagation/PropagationQueue.kt)
owns the FIFO worklist and suppresses duplicate wakes. A compact Boolean
root can represent the initial source prefix with a cursor. Retained sessions
use generation stamps, with separate growth for appended factors in prepared
Boolean sessions. The state checks factor liveness and charges work. Staged
and synchronous propagation share watch registration and dirty-variable
traversal. Preparation can yield between postings without replaying a wake.

The finite worklist uses FIFO scheduling by default. Explicit cost-aware
scheduling ranks a bounded window by observed mechanism-family work, preserves
each factor's eventual opportunity, and charges selection to propagation work.
A finite optimization policy admits it for fixed-data mandatory cumulative
models excluding mixed placement. Both use the same fixpoint authority.

[PropagationSession](../klause/src/commonMain/kotlin/com/eignex/klause/propagation/PropagationSession.kt)
owns the finite-domain trail and fixpoint. Sessions over one immutable model share
stateless propagation projections and occurrence indexes; incremental payloads,
scratch, watchers and failure contexts belong to each state. Undo discards pending
failure context, and fresh presolve rebuilds keep the originating cancellation token;
see [presolve](07-presolve.md).
An attached `AffineXorSeed` (`GaussianXor`) runs joint parity propagation directly
inside the session fixpoint after unit propagation settles, sharing immutable compact
source rows while keeping its incremental trail-head basis cache per state and
invalidating it on Boolean undo; see [safe roots](11-search-policies.md#safe-roots).

Each state owns [BooleanAssignments](../klause/src/commonMain/kotlin/com/eignex/klause/propagation/BooleanAssignments.kt).
The assigned bit gates the value bit. Direct writes through `BoolView`, trailed
pins and undo update the same packed bits and, for native and mixed clause
watches, a byte mirror. Direct writes bypass the trail, so difference propagation
can no longer trust a cached pin prefix. Native promotion shares the state's copy
budget with reason metadata. Root export borrows only the settled packed bits.

Learned integer rows install dynamic bound-event subscriptions distinct from
static source indexes, so retirement and compaction preserve surviving
watchers and semantic source IDs. Each term watches only the event that raises its
minimizing bound: the conflict test and every tightening target read the least
activity and that bound, and the other bound decides only whether a target is new.
A subscription carries the row and the position of its term.

A compact signed-word row keeps its least activity, the sum of each term's
minimizing bound, in trailed state. Every watched event reaches the row with its
term before the row is queued, in the seed fixpoint too. The row is queued only when
the event moved the activity and the slack is below the widest root term span, and
a firing tightens from the maintained activity. Admission starts the activity from
root bounds; the first firing, and the first after an undo past it, sums the live
bounds. Arbitrary-precision rows sum on every firing.

Each clause watch posting keeps a blocking literal beside its factor, for Boolean and
integer bound-atom literals alike: the clause's other watch when installed, and that
watch again when a fire finds it true while the bound-literal posting is false. A
falsified literal wakes only postings whose blocker is not true. A true blocker was
established no later than the falsified watch, so undo clears the watch first. Watch
moves, retired-posting cleanup and compaction keep each blocker with its posting.

The undo log orders integer changes. [BoundHistory](../klause/src/commonMain/kotlin/com/eignex/klause/propagation/BoundHistory.kt)
indexes their trail positions, prior bounds, holes and reversible survivor sets.
Lazy explanations use the first move at or after their trail boundary. Order
atoms and integer conflict learning locate the first crossing of a bound,
charging each search probe during learning. Replay truncates the indexes to
the saved boundary, including partial batches. Unconditional root carves remain
available to late equality atoms across every pop.

Integer domain maintenance retains an interrupted history/atom-wakeup cursor. No
subsequent mutation may start until that cursor completes or retraction discards it.
LP primal pinning stops at an interrupted fixpoint. Incremental assumption reseeding
retracts an interrupted pin, including an equality stopped between its two bounds,
and retries from the completed prefix on the next reseed. An interrupted prefix
cannot certify the requested assumption set.

Search-time holes and survivor restrictions retain historical reasons and
membership tied to the undo boundary. Existing and late equality atoms
recover exclusions without enumerating numeric gaps, and lazy reasoning
reads the domain that held at deduction time. Root snapshots preserve sparse
survivor sets and their exact cardinality for exhaustive queries.

Layered MDD filtering watches interior removals as well as bounds. Forward and
backward reachability and weighted path bounds use full symbol membership. Shared
root reachability is admitted only when every position contains the whole diagram
alphabet; a hole inside that alphabet requires private reachability. Reversible
layers restore the filtering state across sibling branches.

Table and MDD scans poll and charge the containing token. Interrupted
filtering invalidates incomplete cached state and keeps the factor queued.
Root preparation can resume this work, while an incomplete search fixpoint
withholds publication. Domain-history and atom-wake cursors must finish
before the next mutation, or retract with their owning domain.

Pseudo-Boolean propagation borrows immutable source coefficients. Arithmetic
width and watches are chosen by the selected projection. Retained learned
weights keep their own live covering-watch state. Reified cardinality
reasons preserve multiplicities and the active selector.

Native and general Boolean mechanisms consume the same trail to a common
fixpoint. A staged general query can reuse a compatible immutable native
watch seed for source clauses. Private watches, learned rows, queues and
undo metadata remain with the session. Source factor IDs survive this
preparation, allowing native conflicts to enter general analysis.
Disposable root and point checks can omit search-only state.

Global cardinality can enforce support through direct count propagation or a
residual-flow network, with current domains, repeated cover entries and
outside-cover choices represented in its explanations.

Shared CP assertions also poll the search context's containing allowance. A cancelled
assertion retracts to its completed parent and retains the same alternative for a
pausing traversal to retry. Retraction clears native incompleteness only after it
has removed the interrupted native level. Publication stops before visiting another
deduction or constructing its premise; a partial publication cannot certify a leaf.
A conflict or indeterminate publication result ends the callback immediately.
Slice polls charge completed native propagation visits before deciding whether the
slice has expired.

A private satisfaction driver can supply a live containing-slice stop independently
of its run-end token. Slice stops retain preparation, traversal and learning;
containing-run cancellation and cumulative exhaustion retire the query. Rounded delegate
deadlines therefore pause the paid query without becoming lifetime cancellation.

#### Arithmetic kernels

Propagators guard signed-word arithmetic explicitly and fall back to sound
bounds or wider arithmetic where required. Complete assignment checks
enforce the full relation, including integer division, products and powers.

### Selected propagation projections

`PropagationProjectionProvider` selects a source-bound factory and its filtering and
pinned-check capabilities during preparation. A factory whose `NoPropagator` result
disagrees with its declared inert role is rejected. Alternative deductions must stay
sound for the original factor, including watchers and explanations.
`SOUND_FILTERING`, `BOUNDS_FILTERING` and `DOMAIN_FILTERING` describe deduction
mechanisms, not full consistency at every size.

Exact integer rows select compact signed-word propagation where their
arithmetic fits, keeping arbitrary precision for wider rows. Packed SAT
requires built-in clause descriptors. Custom projections retain general CP
ownership. Assignment-dependent payloads such as matching seeds, extensional
tuple support and diagram reachability stay state-owned.

Inverse channels and unguarded affine integer `AllDifferent` can project support
onto a bipartite graph. Mirrored and translated deductions use original-coordinate
explanations and retain sound bounds filtering when complete matching is unavailable.
Incremental matching rebuilds the affected components in bounded state-owned
scratch. Undo restores the matching and component labels. Each pass rebuilds
the compact graph from the current domains. Full and partial component
traversals borrow the same state-local Tarjan arrays. Only the current
graph's labels are valid, and the next traversal overwrites them.
Incremental and affine matchings reuse bounded rows within a search state.
Each pass refills the rows from current domains and owns its Hall witnesses.
The forward Hall traversal borrows the reverse reachability queue and marks
only nodes without a path to a free value. It clears those marks before the
next traversal and copies the witness in breadth-first order. Hall explanations
borrow state-local sets for values and literals, releasing them during nested
reason construction. Only buffers with at most 4,096 distinct values and
4,096 literals are retained. Historical translations check root endpoints
because bound lifting can cross values outside the current domain.
Affine matchings also reuse adjacency and traversal buffers. A translation
uses signed words when both endpoints of every operand fit after shifting.
Wider translations use exact arithmetic.

Extensional support ordering (`val-selector=max-sd`) derives candidate priorities
from current table or diagram support. The `propagation-guided` recipe can instead
order alternatives by bounded hypothetical propagation. Neither estimate supplies
deduction authority, and interrupted or unfunded ordering retains the untested
alternatives.

Bitset table sweeps borrow column buffers from the propagation state. Each
sweep resets the active columns and uses the current domain spans. Interrupted
sweeps discard their scratch. The state retains at most 4,096 columns and
65,536 support words across tables. Only the live tuple state follows the trail.

Sparse automata keep the forward frontier and two distinct backward layers in
state-owned scratch storage. A fully supported position needs no survivor
snapshot. The first edit captures its premises before changing the sequence.
The solver retains buffers only for bounded frontiers, sequences, state sets
and transition sets. Larger automata use temporary storage.

`DivMod` skips endpoint arithmetic when it can enumerate the full operand product.
It collects premises before the first tuple edit and skips fully supported domains
by comparing cardinalities. It can retain state-owned tuples to filter operand and output
domains jointly, including holes and repeated roles. Retention and enumeration
are bounded independently. Larger domains retain sound bounds and the original
relation stays enforced.

An inert descriptor requires an explicit reason and cannot claim an exact check, so
its absent mechanism needs an enforcing peer or separate source certification.
Objective-bound overlays omit CP propagation, and a sound LP family may decline
emission; omitted rows only weaken the relaxation. A factor rewrite reselects
providers before the compact CP view is built, and a selected finite relaxation is
never source-completion authority.

### Branching and global deductions

Branching receives each conflict's full variable and factor attribution.
Activity, failure weights and saved phases belong to the solve, survive
restarts and stay private between workers. A fresh selector receives its
native-session attachment before branching and LP proposals.

The SAT-optimized backtrack arm biases its random fallback split in finite
optimization toward the lower half of an affine end variable when it bounds a
variable-size Diffn box with positive live minimum dimensions. Propagation
preparation indexes the linked boxes once. Saved phases, LP proposals and
incumbent replay keep their priority. Both sides of the split remain available.

Global propagators use structure-specific deductions: Sort filters matching
components, Circuit excludes competing incoming edges and premature closure,
and rooted-tree filtering reasons about possible connectivity and mandatory
forest cycles. Conditional exclusions retain their graph premises at the
deduction trail position.

General CP optimization builds its private state in retained batches before
traversal, and assumption installation commits each fixpoint before the next;
closing releases the cursor without exposing partial state. See
[private CP preparation](15-portfolio-scheduling.md#private-cp-preparation).

Scheduling projections combine time-window and energy reasoning in Cumulative,
unary resource overload checks and Diffn separation. Redundant unary processing
can be enabled by worker policy for fixed-data mandatory cumulative tasks when
LP is disabled. The original cumulative remains enforcing. Reasons retain
the original task indices, duration minima, presences and historical bounds.
Optional tasks sharing a signed presence literal can be considered jointly.

Cumulative and variable-array Element borrow one state-local list for active
task or cell indices. Element consumes rejected positions before reusing the
list for active cells. Its bounded domain walks borrow a separate list for
result exclusions and then selected-cell exclusions. Each pass clears its
list before use. Explanations retain their own data, and large index scans
use temporary lists.

Each propagation state lends its sort buffers to one scheduling sweep at a time.
Cumulative and unary sweeps reuse exact-length time and energy arrays.
The state clears a cached theta tree before reuse and replaces it when the
task count or capacity changes. Fixed durations and demands come directly
from the factor. Variable snapshots stay separate from the sweep arrays
until both directions and time-tabling finish. Large sweeps use temporary
storage for these buffers. The mandatory profile borrows its own event and
segment buffers from the state. Each pass clears the profile before collecting
tasks and checks capacity only after applying every event at the same time.
Failure explanations capture the overload before the next pass reuses the profile.
The tree consumes the start order before the buffers hold the completion order.
Only the active task prefix is valid. Explanations keep separate orders because
they can run during a sweep. Cumulative edge finding orders completion ranks by
descending start on first use and filters that order for each completion window,
preserving completion order among equal starts.

Diffn filters origin and size domains through compulsory parts and pairwise
separation. Shared origins and linked ends can supply further order deductions.
Strict zero-dimensional boxes still require separation, while non-strict
zero-area boxes are exempt.

Unconditional affine rows can link rectangle ends to origins and sizes.
The propagation projection uses those ends in its separation checks, wakeups
and historical explanations while retaining the defining source rows as
premises.

For a makespan objective, root strip-energy reasoning can combine scheduling
globals with verified affine links from task finishes to the objective.
Cumulative uses its capacity, while a Diffn projection uses a perpendicular
extent. Discrete lane counting can strengthen the area floor for equal-size
jobs. The source definitions and live bounds justify the floor, and the
containing search slice pays for its computation.

### Complete finite checks

A leaf is complete when propagation reaches a fixpoint with every coordinate fixed. A
relation with partial or inert deduction needs its complete original checker or an
enforcing arithmetic peer at that leaf; an unavailable check leaves the leaf
indeterminate.

#### Custom factor publication checks

Custom factors keep the `Propagator` and `Invariant` extension paths. A custom
`Propagator` without an `Invariant` maps to `NoInvariant`, which contributes no local
violation, so before publishing a zero-score candidate, local search and ALNS pin
every Boolean and integer coordinate in a private propagation state over the
uncovered constraints. A completed full-assignment fixpoint checks the candidate;
root consistency alone does not. Custom propagators must therefore reject invalid
complete assignments.

Rejection applies only to the candidate, and interrupted checking withholds
publication without refuting the source. A custom `Invariant` supplies local checking
and scoring but no CP propagator. Structural-only custom factors refuse CP and
local-search execution, and constraints needing continuous coordinates without an
exact local checker decline finite local search. Custom implied linear rows stay
available to the LP relaxation.

---

Previous: [8. Presolve reductions and validation](08-presolve-reductions.md) · [Contents](README.md) · Next: [10. Learning](10-learning.md)
