# 9. Search and propagation

Complete search explores alternatives, restores failed branches and checks leaves.
Its shared loop establishes a fixpoint, checks or chooses a decision, applies it and
retracts after conflict. Finite propagation narrows Boolean/integer domains;
arithmetic components enforce their owned relations. Exhaustion proves a result
only when every required check completed. [Learning](10-learning.md) reuses the
reasons those mechanisms supply.

## Boolean task coverage

`BooleanProofTasks` owns a bounded partition over at most twelve distinct Boolean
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
An optional probe-first coordinator advances the whole source under the ordinary
scheduler grant before creating a partition. A paused query supplies its first live
Boolean decision after caller pins; root-fixed and unread columns supply no pivot.
The same engine transfers into the matching cube of a two-region partition, retaining
its learning, root work, statistics and containing quota. Sibling reseeding can replay
search, and that replay remains charged. The adopted probe promotes its live Boolean
decision to a conditioned root and drops only its complementary outer frame.
Descendant frames, decision charges and restart state remain. Restarts preserve the
condition and learned backjumps below it fall back to chronological traversal.
Unsupported paused states reseed the task; a sibling query resets the original root.
A completed source probe needs neither a
partition nor a peer root. Lost probes and task attempts retain charges.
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

A cancellation pause retains the current leaf for a complete retry. An interrupted
check on that retained leaf adds no unresolved coverage. A leaf abandoned with an
undecided required check retains its shared decision prefix. After traversal exhausts,
one retry pass replays those prefixes and repeats their required checks. Replayed
decisions and checks spend the containing allowances; cancellation pauses retain
the replay position. A second undecided check prevents a completeness claim.
Retention is bounded to 4,096 leaves and 65,536 decisions; a declined retention
also withholds completeness. Query reset and retirement discard retained prefixes.
An explicitly paused component check keeps the same leaf and resumes before
lifecycle maintenance, node pruning or branch selection. It records no decline or
unresolved coverage; retraction and query reset discard the retained check.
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

A learned consequence retracts the traversal only when it asserts at its level:
retraction discards the frames at and above that level, and only the assertion
covers their untried alternatives. Applying it either resumes there or refutes that
level, and a refutation can yield the next consequence of a bounded cascade. A
consequence that cannot assert, first or cascaded, leaves the traversal at the
level its conflict refuted, which steps back chronologically. An empty consequence
rests on no decision, so retracting to it exhausts the run.

A node-owned learned consequence can retain unfinished shared propagation only
after its native registration and consequence publication have completed. A
cancellation pause preserves the recipient cursor and resumes delivery before
lifecycle boundary work or another branch. It registers no duplicate constraint
and charges no duplicate conflict. Interrupted native registration/publication
and genuine undecidable propagation still leave the run incomplete. Automatic
reseeding declines while that delivery is pending. Explicit query replacement
discards it through root reset; engine retirement releases it during cleanup.

When cancellation pauses before root-model blocking, the completed model and trail
remain for the next slice. Resuming blocks that model before exploring another.
After the block the traversal resumes at the root with conflict resolution
unchanged: an asserting learned consequence backjumps to its level and any other
failure steps back one level, for optimization, satisfaction and enumeration alike.

Optional component-terminal observations retain the first terminal boundary,
its visible stop and cancellation state, unresolved coverage and decision level. A
cached-terminal marker distinguishes later consumption after a slice is rearmed.
These observations grant no completeness or retry authority.

Five owners divide the work:

- [SearchSession](../klause/src/commonMain/kotlin/com/eignex/klause/solver/search/SearchSession.kt)
  coordinates component callbacks, conflicts and complete checks.
  When a clause is shorter than the assignments at its highest decision level,
  first-UIP analysis uses a conflict-local index to locate the last clause
  literal on that trail. It checks reasons in reverse trail order from that position.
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

Incremental initialization advances each component's iterator with that component
as the active publisher. Synchronous initializers run inside the iterator too.
Root refresh retains the same ownership: facts already established by CP reach
peers without returning to CP as extra private decisions.
The trail retains each queued assertion and its next unfinished recipient until
delivery completes. An indeterminate recipient resumes before later recipients;
accepted peers receive no duplicate delivery. Retraction discards queued deliveries
with their abandoned trail state, and pending recipient cursors remain protected
modeled ownership.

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
Eligible retained LP root coordinates can pass directly to the ordinary finite
traversal as value preferences. Integer guides with known fractional coordinates
can first fund a private component-rounding trial; its progress survives a slice
boundary within the existing allowance. Known-column masks gate admission and LP
preferences; unknown variables keep their ordinary fallback values. Guides without
known fractional targets keep their direct handoff. The private probe prepares its
partition against its own root domains. After greedy directions decline, its bounded
repair can revisit an earlier pin within that component while retaining completed
earlier components and pending alternatives across slices. A completed proposal is a pinned
leaf and is admitted like any other rounding. This transfer carries no LP point, bound or proof
authority into a leaf. Before its first incumbent, a retained
integer guide can keep decisions within one declared factor component of the
undetermined columns at a time. Its preparation precedes additional node LP queries
under the same funded allowance. A ready guide lets CP seek its first incumbent
before those queries resume; inherited checked bounds remain available.
The same frame stack handles conflicts and retraction; all source constraints stay
active and every component still belongs to complete source checking. A restart
expires the guide's reader handle. At its restored root, a traversal that consumed
component ordering first requests fresh preferences from the current LP owner.
The request rechecks the root model and state, charges its transport and renews no
allowance. If that lookup declines, the same engine can replay its already-owned
coordinate buffers through a fresh reader handle as value preferences. Replay
spends the remaining allowance and carries no numerical authority. Explicit guide
retirement and engine closure release the pending buffers.

Numerical frontier traversal orders alternatives by inherited checked objective
bounds, visiting unbounded alternatives first. It keeps both children of every
split, including unresolved leaves. When integer coordinates outnumber real
coordinates, reliability branching estimates gain from checked parent and child
objective bounds in their respective scopes. Each side needs two recent,
consistent observations. The traversal charges history and
ranking to source LP funding. It changes the split only when the candidate's
conservative score exceeds the source-order choice's range. The first advised
child can inherit the parent's scheduling rank. Its complementary child receives
the ordinary rank. For an objective with real coordinates, a relaxation split with a
checked incumbent can spend a bounded share of LP funding on an unreliable challenger.
It consults the retained basis when the ordinary history supplies no change. Both
strict gains must verify against the original source in their respective split
scopes, and at least one bound must meet the incumbent cutoff. The traversal
stops purchasing probes after a qualified pair. Each child receives its own
checked bound, which can close the child before an LP query. When a matching
receiver's numerical guide agrees, it can reuse the checked bound and avoid a
second reconstruction.
Improved checked incumbents reawaken unresolved
leaves for dominance closure. An ancestor bound can close a queued child without
another LP query. The traversal can reuse the checked ancestor proof for siblings
whose scopes imply its assumptions. An import keeps the ancestor scope for final
verification. A derivation can also check directly in the child's source scope.
Replayed decisions charge the ordinary work and
decision allowances; the retained queue is capped at 4,096 alternatives. A failed
required check or exhausted queue allowance withholds completion.

The numerical consumer keeps source conditions and derivations in a separate
coverage tree. Global bounds combine every remaining alternative, including
unvisited siblings and refuted regions; a region without a bound or refutation
withholds a global bound. Queue rank alone supplies no proof authority.
The invocation retains the source Boolean identifiers for checks of whether a
region can enter a complete numerical query.

An opt-in sparse source consultation checks fully established active rows before
Boolean completion, using a zero objective. A source-checked contradiction closes
the current coverage leaf through ordinary traversal. Unchanged active rows and
numeric restrictions skip repeated numerical work; changed or retracted states
invalidate pending queries. Completed no-conflict consultation keys can survive
retraction and numerical-owner release; they retain no point or proof. Feasible
partial points supply no model or bound, so complete queries remain required.
Preparation, numerical work and source checking
share the containing cumulative source LP allowances.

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

An exact Boolean objective can install a permanent pseudo-Boolean strict-improvement
cutoff at a root even when other integer coordinates remain. Signed normalization
uses exact arithmetic; a cutoff outside the learned word-sized kernel declines
without changing ordinary objective bounds.

A minimization whose discrete objective has more than one term with at least one
integer term holds one objective cutoff row in its propagation session. The session
registers the row before search, inactive, and binds it only at the search root. A
non-rebindable search binds `Σ terms ≤ T - 1`, where `T` is the working terms,
without the constant, of the best incumbent the search knows, evaluated exactly from
its assignment. That incumbent is its own or one of the verified shared incumbents
`BacktrackParams.sharedIncumbents` carries. The row reads neither the gap nor the
rounded external cutoff, and each later bound only tightens it. It follows an
improvement after the model block and a better shared incumbent at the next visit to
the search root: a restart, a model block or any node at decision level 0. No level
above the root is open when the bound moves, so every deduction above the root was
made under the bound in force since that level opened. Until then the shared
incumbent prunes only through the external cutoff. The row filters term domains and
pins heavy Boolean terms through the shared linear interval kernel, explains every
deduction lazily, and feeds conflict analysis like any CP factor. Node pruning then
skips the domain-sum objective bound for any cutoff at or above the row's refuted
value, which the row already enforces, and keeps it for a tighter gap or external
cutoff. A search given shared incumbents reports exhaustion as exhausted under a
shared bound. `SearchRun` counts every node prune and every conflict that no component
resolves into a learned consequence as a failure without a reason.

A rebindable neighborhood search binds its row at the first root of each binding to
the caller's cutoff: `Σ terms ≤ ⌈C - k⌉ - 1`, where `C` is the exact cutoff, or the
exact value of a floating one, and `k` the objective constant, so the row admits
exactly the points incumbent admission accepts. The caller keeps its cutoff
non-increasing over the search's life and the search rejects a cutoff that would
loosen the row, so everything derived from the row (learned objects, root facts on
retained pins, relaxation reasons) holds in every later binding. Fragment incumbents
never bind the row, since a later binding's cutoff may admit points no better than
them; within a binding they prune through the dominance bound and strict-improvement
admission, without a reason. The search exports no clause and no global nogood:
its row rests on a cutoff no peer shares.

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
return there, backjumps below it fall back to chronological traversal, and
exhaustion is conditional (see [sessions](06-sessions.md)).

When the linear theory owns every integer in a difference fragment, source-proved
relative interval proposals precede Boolean choices through arithmetic category priority,
registering exact complementary difference predicates; see
[difference logic](17-theories.md#difference-logic).

### Polarity hints

Once a Boolean variable is selected, a component can suggest which side to try
first. Component-owned candidate hints reach ordinary Boolean traversal through the
`SearchCandidateHints` surface; caller and deferred hints keep precedence. A
preference only reorders the two sides of an already selected split, preserving the
complementary alternative. Propagation and complete component checks keep their
authority, and a hypothetical value supplies no arithmetic fact or feasibility claim.

Built-in providers derive preferences from a completed arithmetic point: a single
linear completion owner reuses the point of its last numerical check, and the opt-in
`openHintFlips` provider indexes source clauses and prefers the polarity that breaks
fewer of them. Index construction is bounded and charged to the opening token; see
[native arithmetic allowances](06-sessions.md#native-arithmetic-allowances).
Solution-guided LP bounding may also replay a peer incumbent at resume, and an arm
without a local incumbent replays a pooled incumbent after each restart, until a
decision it led conflicts or the arm finds its own witness. The LP-tree arm imports
pooled values on resume and restart as selector or phase preferences, preserving
ordinary alternative ordering for those imports.
Hints supply no incumbent, pruning or publication authority.

A non-restarting retained complete optimization worker with an external cutoff reads
the current pooled assignment at its first root and adopts it as a local incumbent
once it satisfies the worker's own pins. A witness equal to the containing portfolio's cutoff
can seed that worker's incumbent and objective propagation at its first root; it
need not improve the containing portfolio again. Assignments violating those pins or
above the cutoff do not seed it. This starting witness supplies bounds without
priming solution guidance or earning incumbent progress. Restarting workers retain
their discovery and root-primal startup path. Rebindable neighborhood searches retain strict
improvement admission, and exhaustion under an external cutoff keeps its conditional
result scope. Exact repair cutoffs remain rational through admission and discrete
dominance. LP pruning may use their rounded-up floating enclosure; equality in the
displayed objective cannot reject an exact improvement.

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

### Finite LP directional guidance

Finite optimization records passive immediate parent/child floating LP optimum gains
from the final returned node relaxations in minimized working objective units.
The point and optimum share the same cut-solved relaxation. Each gain is divided
by the fractional movement to the actual lower or upper branch. A missing or
interrupted optimum, infeasibility, negative or nonfinite gain, integral point or
mismatched split supplies no numeric
sample. These advisory observations supply no certified bound or pruning authority.
The common objective constant stays in the scope key and is excluded from gain
subtraction, preserving small gains when the constant exceeds floating precision.

The finite consumer is opt-in through `BacktrackParams.lpDirectionalGains` or
`lp-directional-gains=true`, with LP bounding and branching enabled. Two recent samples
in each direction permit the geometric mean of the predicted child gains; a zero
gain in either direction keeps the fallback. Otherwise reduced-cost/fractionality
scoring and the configured selector keep their precedence. Directional scores compete
with each other before fallback, so objective units are not mixed with reduced costs.
Geometric scoring scales square roots before multiplication and charges the additional work.
An underflowed positive score supplies no measured-zero reference.
Each direction uses the lower of its latest two in-age normalized gains, so one
large observation cannot raise its estimate alone. The two gains must agree within
a factor of two; disagreement withholds advice until passive observations stabilize.
A zero estimate is stable only when both recent observations are zero.
Each observation ages separately.
Replacing the ordinary LP variable requires reliable history for that reference
as well, including measured zero gains, and a strictly greater predicted gain.
The scope retains the most recent oldest-sample stamp of any variable with reliable positive gains
and skips history lookups until such a variable has been observed, or after all
such observations have aged out. Samples from different variables cannot open that
gate. Passing it still requires the variable's own recent samples; it grants no
score or authority. History reset clears the prerequisite.
Selection rechecks that the fractional point and optimum belong to the same current
relaxation and exact state, and declines on cancellation or stale information. A
nomination retains only its variable, point and solve stamp. Proposal and
baseline roles share one immutable candidate when they name the same variable.
Clearing an already-empty nomination leaves its state untouched; transient selection
flags still clear. Comparison and changed-proposal observations remain separate from
the actual variable and matching
adjacent split committed by search; replacement, retraction and retirement discard
an unconsumed nomination. Variable commitment rechecks cancellation and current
LP state after charging its work and before attributing advice, using the existing LP allowance.
The optional directional policy collects history and charges its bookkeeping only
when enabled. Ordinary LP value preferences and reduced-cost scores remain available.
The bounded selector reads reduced-cost scores by primitive variable ID and kind.
The ordinary variable is selected before directional candidates are visited. Missing
reliable reference measurements skip that visit. A bounded source-scoped index reuses
references for variables that have held reliable positive gains in both directions;
each visit still checks the variable's own current observations and fractional point.
Index growth, visits and reclamation charge the LP allowance. Reset invalidates an
active visit, and equal scores retain Boolean-before-integer, ascending-ID precedence.

The same recent directional estimates can order the selected variable's two
existing adjacent alternatives. It visits the lower predicted gain first to seek
an incumbent, unless a predicted child gain reaches the current objective gap;
then it visits the higher predicted gain first to seek early pruning.
Predicted gains carry no pruning authority.
Both directions need two in-age observations; equal or unavailable
estimates keep ordinary order. Pooled point replay keeps precedence. This consumer
creates no LP query, charges constant comparison and commitment work to the LP
allowance, and checks the current point, scope, solve stamp and cancellation.
Value nominations and matching committed changes have separate counters from
variable advice and missing-direction collection. Withheld advice retains ordinary
value order while paying the same comparison work.

With a finite incumbent cutoff, the same opt-in path can visit an under-observed
child first to collect missing passive information. It uses a recent positive
directional estimate for the selected variable and only reorders the two adjacent alternatives
around its fresh fractional LP point. Each direction needs an in-age observation
before collection can complete a nearly reliable pair, and the more observed side
must have a stable positive estimate. A scope-wide availability
stamp skips collection lookups until such observations exist. Equal sample counts or two reliable directions
keep ordinary order. Pooled point replay keeps precedence. Collection checks at most
128 eligible branches and nominates at most 32 splits per invocation; restarts and
history resets do not renew those limits. It creates no LP query and charges the
existing LP allowance. Collection comparisons and changed committed splits have
separate counters from reliable variable advice. Withholding reliable advice keeps
this collection policy and its costs enabled. `lp-directional-advice=false` keeps
the ordinary variable and value choices while retaining enabled directional observation,
nomination and comparison work; the corresponding backtrack setting is
`BacktrackParams.lpDirectionalAdvice`.

Samples share one retained exact base model, active-row identity, objective mapping
and incumbent cutoff. Read-only column maps shared by bound views compare by identity;
replacement arrays are checked element by element. Scope capture borrows those arrays,
and comparison work charges the visited elements. Changed rows or cuts, layout or objective rescaling invalidate
history and pending comparisons. Restart and assumption reseeding clear history.
Invalidations report the first differing scope facet: base model, active rows,
objective constant, incumbent cutoff, variable mapping or variable kind, in that order.
Initial scope capture reports no invalidation. The additional reason observation
charges the existing LP work allowance.
Ordinary sibling retraction preserves compatible observations and the immediate
parent split; a skipped child cannot borrow a deeper descendant's objective.
Passive commitment checks inline the freshness callback at the matching decision.
Directions expire after 256 node visits without a sample. At most 8,192 variable
histories and 128 ancestor splits are retained. Ancestor records use depth-indexed
slots allocated on the first usable split; allocation is charged once and trimming
charges the visited slots rather than unused ancestor capacity. Trimming clears removed references and
counts only live records. Bookkeeping charges the existing LP work allowance and
creates no extra LP query. Invocation close releases the scope.

### Numerical reliability branching

Ordinary finite optimization with real and discrete columns can learn directional
gains from checked numerical LP bounds at the parent and its immediate children.
The history is scoped to the retained model, active rows, objective, cutoff and
column mapping. Each directional estimate draws its two observations from
separate parent snapshots.
When consecutive paid side-initialization pairs with equal or adjacent
floating bounds would reverse the ordinary side, the remaining LP allowance
can verify their effective parent bounds and origins. Identical parents
contribute only the earlier observation and keep the ordinary order.

The ordinary variable supplies the reference score when both directions are
reliable. An open candidate can replace it when its checked directional history
predicts a strictly higher score at the retained LP point. An earned allowance
can fund a floating query for missing directions of an observed challenger. Its
latest compatible gains bound the score any additional check can support, and
the highest eligible prospect receives the query.
The same allowance funds initialization of the ordinary variable's missing
directions until the first candidate would reverse the ordinary order.
Discarding duplicate evidence at that decision also retires side initialization.
The lower predicted gain leads the adjacent pair around the LP point. The search runner
keeps both alternatives and records a changed choice with the first charged
decision. Pooled point replay keeps precedence. `lp-directional-advice=false`
pays for the same advice while keeping ordinary choices.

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

A cost-aware worklist retains FIFO order when the oldest factor's measured
mechanism-family work is at most the fifteen-visit inspection-and-shift budget. Otherwise it selects
the least measured work within the oldest eight pending factors, retaining FIFO
order for ties. Each family
starts unobserved and receives a sampling opportunity; completed and interrupted
fires update a smoothed containing-work estimate. Learned provenance credits do not
rank execution: a learned clause has its clause mechanism's cost. No new timer runs.
Stable removal leaves the oldest factor in place, and after eight bypasses it must
fire. New wakes append, so every pending factor has a bounded number of earlier
dispatches. Selection and queue shifts charge the containing propagation work.
Family estimates survive retraction without retaining factor identities; queue
replacement resets the bypass count. The fixed family array belongs to the state
and participates in its retained memory observation. The fixed finite optimization
route enables it for integer models with mandatory cumulative tasks and constant
durations, demands and capacities, excluding mixed placement models. Explicit
execution options override that policy. Other routes and direct backtrack parameters
retain FIFO unless requested.
Exact dispatch, bypass, forced-opportunity and charged selection-work counters
survive queue replacement and state retirement; selection work is a subset of the
containing propagation work.

[PropagationSession](../klause/src/commonMain/kotlin/com/eignex/klause/propagation/PropagationSession.kt)
owns the finite-domain trail and fixpoint. Sessions over one immutable model share
stateless propagation projections and occurrence indexes; incremental payloads,
scratch, watchers and failure contexts belong to each state. Undo discards pending
failure context, and fresh presolve rebuilds keep the originating cancellation token;
see [presolve](07-presolve.md).
An owned affine seed lets joint parity propagation share immutable source rows
while keeping its assigned-fact basis and observations per state. The
[private worker contract](07-presolve.md#private-worker-qualification) defines
its grants, cache reset and bounded reasons.

Learned integer rows subscribe to lower/upper bound events in the dynamic watch
index. A compressed binary index owns one posting per event; its branch masks
strictly decrease, bounding lookups by the integer key width. A funded removal
unlinks its leaf and parent without a whole-table copy. Retired subscriptions are
swap-removed across bounded cleanup slices; surviving subscription order can change.
Empty event entries release their primitive and reference ownership while other
integer rows remain live. Learned-store compaction remaps surviving factor identities;
static event and delta-consumer indexes retain their source ids. Index admission,
lookup, traversal and remapping retain their work charges.

A clause watches two literals, and each posting keeps a blocking literal of its clause
beside its factor, for Boolean and integer bound-atom literals alike. A posting is
installed with the clause's other watch as its blocker; a clause that fires and finds
its other watch true makes that watch the blocker of its false bound-literal posting.
A literal that becomes false wakes only the postings whose blocker is not true. A
true blocker satisfies the clause and was established no later than the falsified
watch, so undo clears the watch first; a watch rests on a false literal only while a
blocker satisfies its clause. Watch moves, retired-posting cleanup and compaction keep
each blocker with its posting.

Boolean-only models journal each pin without integer-state padding. Integer undo
replays saved domains and interior carves. Unconditional root carves are kept in
state-owned interval runs, so late equality atoms and historical queries still see
them. Exact integer pins retain their owning decision level separately from bound
decisions on the same column.

Integer domain maintenance retains an interrupted history/atom-wakeup cursor. No
subsequent mutation may start until that cursor completes or retraction discards it.
LP primal pinning stops at an interrupted fixpoint. Incremental assumption reseeding
retracts an interrupted pin, including an equality stopped between its two bounds,
and retries from the completed prefix on the next reseed. An interrupted prefix
cannot certify the requested assumption set.

Search-time holes keep their reason, level and undo position in trail order, with
a per-variable value index for lookup. Retraction removes index entries with the
discarded witness tail. Unconditional root runs remain separate from that index.
Scoped survivor restrictions retain reversible before/after domains with their
premises, level and undo position. Existing and late equality atoms recover
conditional exclusions without enumerating the gaps. A tightened bound also cites
earlier exclusions of allowed values on that side. A conditional membership premise
retains its full allowed set so another reason can cite earlier exclusions from it.

Root snapshot capture compares enumerable survivors with the saturated hole count,
independently of numeric span. Sparse sets are captured as ascending survivor
restrictions and reconstructed without materializing their gaps. Enumerable
domains retain exact cardinalities for exhaustive-search admission and radices,
including sets spanning both signed-word endpoints.

Layered MDD filtering watches interior removals as well as bounds. Forward and
backward reachability and weighted path bounds use full symbol membership. Shared
root reachability is admitted only when every position contains the whole diagram
alphabet; a hole inside that alphabet requires private reachability. Reversible
layers restore the filtering state across sibling branches.

Table and MDD scans poll the containing invocation token every 64 primitive visits,
or every visit for a metered token. Visits contribute to propagation work. An
interrupted factor stays queued: Table clears its completed-sweep marker, and MDD
invalidates private reachability before another delta can read it. Completed domain
deductions remain sound. Root preparation can retry the queued work; interruption
in an ordinary search fixpoint latches incompleteness and withholds model and fact
publication. Batched Table/MDD exclusions retain a cursor through their hole
history and atom maintenance. Root preparation finishes that cursor before firing
another factor; undo discards it with the domain and atom trail. Atom wakes retain
their first establishment while a resumed cursor repeats completed wakes. Fresh
decision atom cascades use the same pending completion and retract with their pin.
Bulk allocations, immutable domain construction and non-interruptible propagator
internals remain atomic.

XOR propagation scans distinct coordinates with their occurrence parity and retains
the constant contributed by negative literals. Scans and premise construction poll
the containing finite token and charge visits. Interrupted local scratch is
discarded before a pin can use it. Completed conflict premises belong to the
propagation state, so shared projections retain no mutable failure context. Each
state can retain an immutable pair of unassigned odd-coefficient coordinates. A
wake checks their current values before scanning the row: two unassigned terms
preclude a deduction. The pair can survive retraction because every reuse checks
both current assignments.

Cumulative propagation polls the same token during task, edge-window and start-bound
scans. Its window scratch belongs to one fire, so interruption discards that scratch
and leaves the factor queued to rebuild it. Completed deductions and their historical
reasons survive; an incomplete fixpoint supplies no LP rounding witness or refutation.

Signed-word pseudo-Boolean propagators borrow the source row's compact coefficient
storage. The internal compiled dispatch for an unreified row resolves its payload
by factor ID. The public projection exposes source-bound pseudo-Boolean propagators. Each
fire retains the total activity interval and tests a free literal by
subtracting its contribution to that interval. Signed activity checks select the
arithmetic width before propagation. Learned weighted watches keep their own ordered
cover and update its live membership in the propagation state.
One-shot root preparation allocates literal watch pages on demand. A page
stores each literal's first factor and blocker together, growing a posting
only when more watches share that literal. It uses the same append, blocker
filtering and swap-removal rules as the retained search index.
With built-in propagators and no assumptions, assigned Booleans have
implicit decision level zero. Conditioned roots record their Boolean levels.
Built-in one-shot roots keep forcing factor IDs in pages allocated on demand
for conflict reporting. Undo positions and Boolean antecedents belong to
trailed analysis. Custom propagators retain access to dense pin metadata.
Pseudo-Boolean pins build antecedents only when pin metadata or factor
attribution consumes them. One-shot conflict reporting follows the forcing
factor IDs.
Boolean deduction export counts and fills its result arrays from the packed
assignments in variable order, omitting matching seed pins.
The one-shot fixpoint releases its state before allocating the Boolean
result arrays.
Built-in one-shot Boolean fixpoints in the general propagator keep the first
FIFO pass as a range of pending factors. Later wakes enter the queue in their
usual order with packed membership. The dirty-variable queue preserves pin
order. A separate history is needed only for consumers such as guarded
difference systems.
On the first Boolean wake, the one-shot fixpoint builds its own
occurrence index for propagators without literal watches. Each variable owns
its first factor ID. Pages allocate the last ID and repeat count only when a
variable on that page occurs again. Interior storage is also allocated on
demand, with one interior ID or a bit mask of occupied ranges. Wakeup charges
the variable's occurrence count and visits factors in order, skipping pending
factors. Checking source membership in a
marked range spends the containing scan allowance. An interrupted scan stops
the one-shot fixpoint. Search sessions use the shared projection's occurrence
tables.

An open global cardinality with one cover entry and mandatory inputs tracks
definite and possible occurrences directly. Each distinct input contributes its
multiplicity when pinned to the value or when its domain still contains the
value. The count bounds exclude an input when its multiplicity exceeds the
remaining upper slack and require it when removing that multiplicity would
violate the lower bound. Integer events update trailed membership and count
totals. Reasons cite the contributing pins or exclusions and the relevant
variable-count bound. A suspended fire retains its membership, premise and
filtering cursors for the next grant. Each integer publication completes its atom
wakes atomically. Retraction invalidates the suspended cursors.

Flow-based global cardinality stores its graph in paired forward and reverse edges.
Their residual capacities sum to the current edge capacity, and the reverse
capacity records the assigned flow. Rebuilt graphs reuse their edge storage.
Without presence or outside-cover choices, the root graph keeps choice and count
arcs on a fixed topology. It trails each pair's residual capacities, including
zero capacity for an excluded choice. Variable count bounds change the capacity
for each value's minimum and surplus and the total capacity for surplus flow.
A higher minimum can first take flow from that value's surplus. A single excluded
assignment can reroute along a residual cycle. Multiple excluded assignments release
their supply and drain flow together, leaving a partial flow for one blocking-flow
solve on the same graph. Path searches poll the containing stop and apply each
completed path atomically. An interrupted fire revisits the current domains and
completes the flow before filtering supports. Backtracking restores both capacities
and flow.

For dense variable-count graphs, the residual support check computes components
on the cover values and the sink. Every variable has one incoming residual choice,
from its assigned value. A two-edge path through a variable becomes an arc from
the assigned value to an alternative. Value reachability is unchanged, so an
alternative is supported when it can return to the assigned value. The full
residual graph supplies the cut explanations. With saturated supplies, single-unit
repairs enumerate residual neighbors from packed domain choices and inverse assignment
sets. The repair keeps the minimum and surplus arcs so it can traverse residual
capacity at the drains during count changes. The choices and both assignment
directions are trailed with the flow.

Global cardinality retains a previous variable-to-value flow assignment. When the
network needs a new flow, a surviving assignment seeds one unit along its recorded
residual edges if the value minimum or the remaining total capacity can receive it.
Maximum flow completes or reroutes these seeds before residual filtering or conflict
explanation. For an open cover, a residual cut cites the domain restrictions that
remove outside-cover choices from reached variables, even when the network omits
the outside-value node. A cut uses bounds and recorded carves or a survivor
membership premise with any remaining outside choices excluded individually.
For a wide scoped set without a membership premise, the network can keep a
conservative outside edge to bound the cost of explaining its absence.

Global cardinality counts occurrences and builds flow capacity once per distinct
cover value. Fixed intervals on repeated entries intersect, and variable entries
share their bounds because each denotes the same count.

Without presence literals, global cardinality trails definite and possible counts.
Integer-domain events select the positions to update against their trailed domain
references. Initialization, repeated positions, aliased count variables and an
interrupted fire require a full position scan. A changed position walks its values
when both domain versions fit the walk limit and tests cover membership otherwise.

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

A completed fixpoint can share Boolean- and root-grounded native subproofs with search
peers through a bounded memo of at most 4,096 entries. No memo survives a callback,
suspension or retraction.

#### Arithmetic kernels

Propagators guard signed-word arithmetic explicitly rather than wrapping. Increasing
chains reject endpoints whose successor would overflow; product bounds clamp corner
products and use exact square-root inverses for repeated operands; integer `Power`
uses exact comparisons and filters at most 256 values per fire, falling back to bounds
on wider domains. Mixed-sign inputs keep their interior values, and complete
assignment checks still enforce the full relation.

`DivMod` collects supports from at most 4,096 operand pairs before narrowing any
role. Repeated roles must agree within each tuple. Support application follows the
distinct coordinate order, tightens the lower bound before the upper bound and
then removes unsupported interior values.

#### Difference systems

The finite difference system is posted after presolve only when its fragment has a
guarded edge and an edge between two unfixed root integer columns; edges to fixed
columns act as unary bounds. Finite preparation can also append a redundant
difference system over exact real rows and real table selections, whose vertices
are private arithmetic coordinates rather than finite real domains. Source guards
and table index atoms enter the graph directly, so a contradictory selection is
excluded before all discrete columns are fixed. A consistent graph supplies no
model; all original factors and source checks remain.

For Boolean guards, a trailed cursor selects newly pinned literals. Their edges
enter the graph in edge order. Retraction checks the held edges when the cursor
rewinds. Selector atoms and direct writes to the Boolean assignment view require
the full guard scan.

Retracting an edge preserves feasibility of the potential used to reweight paths.
Repeated retractions can leave disconnected vertices at different offsets. When a
successful repair starts from a sufficiently low potential, the graph rebases all
vertices to shortest distances from a virtual source with a zero edge to every
vertex. Only active edges participate, which bounds the potential and reduced path
arithmetic independently of the retraction history.

At a finite sweep head, a path from a rectangle's linked finish to its origin
bounds their difference before either endpoint is fixed. The defining affine row
turns that bound into a live minimum dimension. Other columns with an exact affine
definition from the same endpoints share the path. Path guards explain each
tightening, and the corresponding defining rows remain premises of conflict cores.
Extents share the guarded edge queries. Only heads with open guards consume the
guard-head allowance.
A reversible sweep stamp lets a linked bound be derived after rollback when its
separation guard is asserted again before the graph sees the retraction.

### Selected propagation projections

`PropagationProjectionProvider` selects a source-bound factory and its filtering and
pinned-check capabilities during preparation. A factory whose `NoPropagator` result
disagrees with its declared inert role is rejected. Alternative deductions must stay
sound for the original factor, including watchers and explanations.
`SOUND_FILTERING`, `BOUNDS_FILTERING` and `DOMAIN_FILTERING` describe deduction
mechanisms, not full consistency at every size.

Exact integer rows select compact signed-word propagation when their constants fit
and the sum of coefficient magnitudes is at most `Long.MAX_VALUE`, keeping residual
checks within 128 bits; wider rows keep arbitrary-precision propagation. Packed SAT
propagation requires built-in clause descriptors, so a clause assigned to a custom
projection uses the general CP lane. AllDifferent tries its cached incremental path
before full matching. Both matching paths collect Hall-set variables with the same
forward traversal; matching state and SCC memoization belong to each path.
Assignment-dependent payloads such as live tuples and diagram reachability stay
state-owned.

Inverse channels between disjoint arrays of distinct variables represent one
bipartite graph. A perfect matching supports both directions of each edge, so
matching filters one side when every domain can be enumerated and mirrors
deletions with the same Hall explanation. Untrailed root mirrors use compact
hole history. Value events complete the channel fixpoint. Aliased arrays and
domains requiring bounds filtering keep both filters.

Unguarded affine integer Distinct projects unit operands onto a shared value graph
without adding finite coordinates. Exact offsets identify values; a compact
translated universe uses signed words when its width fits, otherwise value keys
remain arbitrary precision. Matching and SCC filtering remove source values directly.
Large domains use translated Hall bounds when representable, with exact fixed-value
filtering otherwise. Reasons retain source positions and reconstruct bounds and
holes at the deduction trail position. Domain snapshots and matching seeds belong
to each propagation state; changed or restored domains invalidate the snapshot.

Ground Tables with at least 128 rows and an admitted support index keep a reversible
tuple bitmap beside the STR2 prefix. Immutable domain baselines identify changed
columns; sparse postings and dense masks union the newly excluded values' rows
before the prefix is compacted. A completed cold sweep builds the bitmap. The
started marker and baselines follow undo, including restoration above a payload's
construction branch. Interval Tables and storage declines keep the full STR2 scan.

`val-selector=max-sd` ranks small integer domains by completed extensional support
fractions, with at most 65,536 factor, position, row and word visits for one ordering.
Provider discovery and diagram admission share that allowance and cancellation
polling. Tables count live
tuples through the bitmap or the small STR2 prefix. Deterministic, unweighted MDDs
with distinct sequence variables cache prefix and suffix path counts, multiplying
them at each live edge to count accepted assignments for a value. Admission allows
at most 8,192 states and edges per diagram and 1,048,576 retained cells per state.
Domain identity checks invalidate counts after narrowing or undo; interrupted
rebuilds publish nothing. Counts exceeding signed 32-bit capacity, ambiguous or
aliased diagrams, cost diagrams and storage declines retain live-edge counts
joining forward and backward reachable states, including shared-root reachability. These
counts describe relation structure and have no deduction authority. Unavailable
or incomplete counters and larger domains retain residual-domain probing. The
ordering keeps every candidate, including zero-count alternatives.

The `propagation-guided` recipe bounds a residual-domain ordering to 32 candidate
probes and 262,144 work units, including each variable visited by residual scoring.
Work cancellation is cooperative inside propagation; restoration and indivisible
propagator operations can exceed the
allowance. A cut probe restores the completed parent and retains its candidate.
Completed probes retain their order or refutation, and every untested alternative
remains available. Exhausting this local allowance does not cancel the search.
Completed support orderings, probe orderings, completed probes, hypothetical
refutations, native probe work and local cap hits have separate counters.

DivMod retains complete signed tuples for at most 4096 live operand pairs in each
state's factor payload. Each fire recomputes live supports in reusable primitive
sets against all operand and output domains, including holes and aliased roles.
Dividend-indexed tuple buckets skip rows whose dividend is absent.
Output narrowing does not remove stored tuples. The payload survives retraction;
restored operand values outside its construction domains require rebuilding it.
Larger products keep bounds filtering without tuple enumeration, and a later small
branch can construct its own bounded relation. Deductions cite the current bound
and hole premises rather than retained branch assumptions.
Retention reserves the operand product times arity plus 64 cells per payload from
a 1,048,576-cell state allowance. Replacements reuse their reservation; tombstoning
can leave unused reservation. Exhaustion keeps complete small-product filtering
with temporary supports, bounding retained storage without weakening deductions.
Temporary supports use full scanning and omit dividend-index construction.

An inert descriptor requires an explicit reason and cannot claim an exact check, so
its absent mechanism needs an enforcing peer or separate source certification.
Objective-bound overlays omit CP propagation, and a sound LP family may decline
emission; omitted rows only weaken the relaxation. A factor rewrite reselects
providers before the compact CP view is built, and a selected finite relaxation is
never source-completion authority.

### Branching and global deductions

Branching receives each conflict's full variable and factor attribution, including
implication-graph variables of learned conflicts: VSIDS bumps each implicated
variable once, and CHB rewards each attributed variable. VSIDS represents the
initial zero-priority heap in variable ID order and allocates position and activity
pages as entries change. Successful fixpoints deliver
new deductions to propagation-aware selectors. Phase saving captures values before
retraction, so propagated as well as decided polarities survive backjumps and
restarts. Dom/wdeg failure weights belong to the solve and survive restarts; fresh
selectors isolate solves that share a projection.
Each fresh finite selector receives its native-session attachment before search
and LP branch proposals; the attachment can precede root initialization.

The SAT-optimized backtrack arm biases its random fallback split in finite
optimization toward the lower half of an affine end variable when it bounds a
variable-size Diffn box with positive live minimum dimensions. Propagation
preparation indexes the linked boxes once. Saved phases, LP proposals and
incumbent replay keep their priority. Both sides of the split remain available.

Sort computes strongly connected components of the matching intersection graph on
each fire. Component offsets delimit slices of one member array. The lower-bound
pass reads each slice in ascending position order and the upper-bound pass reads
it in reverse. The member and offset arrays use linear space per propagation state.
The separate intersection graph uses a quadratic adjacency matrix. A fire rebuilds
the slices from current bounds, including after retraction.

Circuit propagation removes targets claimed by fixed incoming edges and premature
chain closures throughout successor domains, including interior values. Full
circuits also exclude self-loops; optional cycles treat an absent self-loop as
mandatory participation even when it is an interior hole. Both variants enumerate
competing incoming edges through a shared traversal, with each propagator owning
its exclusion reasons and failure record. Conditional removals cite their fixed
edges and required participation premises and retract with them.
Reachability and full-circuit dominator filtering inspect the remaining arcs.

Rooted undirected trees traverse the possible graph from a selected vertex.
A cut separates impossible vertices or forces the only bridge or articulation
between two selected vertices. Cut reasons are reconstructed at the deduction
trail position and cite the excluded edges and vertices on the boundary.
A component without a possible root can also be excluded before
any vertex is selected. The mandatory forest forbids cycle closures and cites
the selected path between the endpoints.

General CP optimization builds its private state in retained batches before
traversal, and assumption installation commits each fixpoint before the next;
closing releases the cursor without exposing partial state. See
[private CP preparation](15-portfolio-scheduling.md#private-cp-preparation).

Cumulative edge-finding runs in both time directions over fixed durations, demands
and capacity, declining the reversed pass when its arithmetic is not safely
representable.

Range-aware cumulative prefix energy also declines unrepresentable completions,
window widths, areas and energy sums. Capacity ceilings use quotient and remainder
so their rounding cannot overflow a representable surface.

Finite backtrack workers with the LP family disabled enable a redundant unary
projection inside fixed-data mandatory cumulatives over positive-duration tasks
whose demands exceed half capacity. The original factor
enforces every task. Selection keeps source task indices and admits 3–32 tasks
from at most 128, capacities through `2^20`, durations through 4,096, and live
windows through 4,096 with time magnitudes through `2^40`. Other shapes decline.
The unary passes share the containing propagation allowance; their historical
start reasons dispatch through the original cumulative. Retraction and interrupted
fixpoints discard pending subset failure context with the containing factor.
Shared preparation and workers using LP leave this projection disabled. Its policy
belongs to the worker; propagators read only their state-owned admission flag.

Unary resources also check overload over minimum durations while a duration is
unfixed or a presence unknown. Present tasks whose minima cannot fit between their
earliest start and latest completion conflict, and an unknown task whose minimum
would overload them is ruled absent; any channel over that presence then consumes
the exclusion. Its reason cites the overloaded set's start bounds, minimum
durations and member presences, never the excluded presence. Zero minima add no
load, and unrepresentable completion times decline the check.

Tasks sharing one exact signed presence literal run together or not at all. When
an unknown literal's tasks would together overload the present tasks, the literal
is ruled out, citing the same windows, minimum durations and present members, never
the shared literal. Only identical literals are grouped: complementary and distinct
literals are checked separately. Groups are fixed when the propagator is built, so
a factor without a repeated literal does no extra work.

Diffn sweeps both origin axes against positive-area compulsory parts at the live
minimum dimensions. The variable-size sweep also uses origin ranges that force
overlap for every placement of an obstacle. This expansion requires fixed values
for origins with shared roles within a factor. When a forced strict order would
tighten a shared origin using a bound established by Diffn, the sweep checks
for a cycle of forced orders. Such a conflict cites the bounds and minimum sizes
that exclude the other separations. Bound reasons reconstruct the blocked ranges at the
deduction's trail position and cite the origin bounds and size minima of the moving
box and its obstacles. The variable-size pairwise check detects forced overlap
even when neither box has a compulsory part. Strict boxes with a zero dimension
still require pairwise separation. A zero dimension exempts a non-strict box from
overlap.

An unconditional unit-coefficient row can express an axis end as an affine
view of a variable or bound the sum of its origin and size directly. The stable
propagation projection follows either form through a constant offset on the
dimension. The sweep uses the strongest end bound available. For the moving
rectangle, an end bound can rule out finishing before an obstacle. The
shared-order check also uses end bounds to exclude other separations. End
variables participate in wakeups, deduction levels and historical explanations.
Conflict cores retain the defining rows for both linked ends and constant
floors.

Minimizing a single integer variable over scheduling globals raises its root lower
bound by a strip-energy floor. Chains of two-variable unit-coefficient rows and
maximum results prove which tasks end by the objective. Their energy from the
strongest left edge, divided by the capacity, bounds it: a Cumulative uses its
declared capacity, and a constant-size Diffn projects onto either axis with the
counted rectangles' perpendicular extent. In a unit-height projection, integer
perpendicular coordinates are lanes. A verified offset from a start to the
objective, less the job's duration, bounds the time between its end and the
objective. Among jobs with the same duration `p`, count the `n` jobs that
start at or after a given release `r` and end at least `q` units before the
objective. Some lane must fit `ceil(n/k)` of those whole jobs, where
`k` is the live lane count. The objective is at least
`r + q + p * ceil(n/k)`. The scan charges distinct release and tail windows to
the search slice and keeps the strongest completed floor alongside the area floor.
The raise cites the live start and perpendicular bounds it reads. Starts or
coordinates the model leaves open are skipped.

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
