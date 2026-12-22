# 14. Portfolios

A portfolio schedules retained workers over one source and objective. Workers share
incumbents and certified deductions. The coordinator owns publication admission,
lane assignment and cleanup. Prepared capabilities decide which arms can run,
while proof scope decides which claims they may make.

Each invocation has one `Schedule` coordinator. It serializes calls to the
[scheduler](15-portfolio-scheduling.md#scheduling) and publishes per-arm preparation,
resumption and core funding snapshots. Only the claiming lane advances a handle.
The coordinator closes a retiring handle under the lock before releasing its lane
claim. After all lanes join, it releases shared index ownership and closes the
remaining handles, folding each final snapshot once.

When every arm retires undecided, satisfaction and optimization retain the same
stop reason: `Unsupported` takes precedence over `RepresentationDeclined`, followed
by the other recorded worker reasons. An unfinished optimization keeps its verified
incumbent with that reason; an arm decline alone does not imply budget exhaustion.
An admitted terminal or clean exhaustion takes precedence over those stop reasons,
including cancellation observed while the final retained handle closes.

## Invocations and recipes

The catalogs resolve public labels at selection. A catalog backtrack recipe
carries its arm identity through parameter edits, LP caps, budget binding and
session observation. Custom recipes and model annotations have no catalog arm.
Weighted-clause projection retains the worker's scheduling identity and family.

Finite satisfaction enumeration uses one retained backtrack traversal rather than
independent first-solution workers. The first selected backtrack recipe and its
parameter edits supply the traversal; a pool without backtrack recipes uses the
leading satisfaction recipe. Additional lanes and heuristic workers do not duplicate
the listing. A solution cap or interruption retains the listed witnesses without
an exhausted-search claim.

Finite, linear open, polynomial, nonlinear-integer, quadratic and transcendental
source execution supply retained recipe factories to `PortfolioInvocation` with the
routing plan and current executable projection. The invocation owns worker slots,
seed offsets, parallel quotas, scheduler controls, result verification and cleanup;
mutable services registered with a slot close when the slot is released, and each
replica gets private state. Staged optimization workers over the same non-native
finite source can share built-in occurrence indexes. Each worker opens its own
propagators and propagation state and establishes its own root fixpoint. ALNS
operator choices and inner repair seeds derive from its worker seed. Native
reservations divide the complete family's allowance across its slots. In the
polynomial, quadratic, nonlinear-integer and transcendental portfolios, a slot
binds the backtrack seed, decision share and node
quota, and the local-search seed, flip and instruction shares and node quota; other
limits keep their own work currencies, and finite and linear open factories bind
their slots directly. Heuristic-only factories carry witness authority, and the
`fixed` engine rejects multiple cores.

`SourceExecutionPolicy` sets finite arm defaults and LP ceilings before worker
construction; explicit `arms`, `ls` or `bt` settings take precedence. Native
arithmetic routes reject finite-only explicit policy instead of ignoring it. Recipe
defaults carry no witness or proof authority.

Named recipe pools retain the selected worker count and repeat their recipes across
the slots. `bt-arm=X` selects the backtrack recipe; `arms=1` with the `cp` engine
selects one worker. An explicit pool with one recipe can therefore have several
private replicas with separate seed offsets.

`objective-guidance=canonical|functional` selects local-search objective
guidance inside an explicitly selected recipe pool (`arm`, a named `strategy`, or LS
axis edits); it cannot construct an automatic pool. A comma-separated list expands
each selected recipe into fresh slots in that order. Functional guidance is the
default. Canonical guidance keeps linear grading and proposals. Reseeding opens a
fresh search that revalidates its live objective, invariant network and conditions.
Every variant uses the same baked model, source identity and solution exchange, and
grants no bound, terminal, pool or warm-start authority beyond the worker's source
contract.

### Protected-coordinate view

Default single-core mixed placement optimization over `Diffn` models without
`Element` alternatives can give the curated full local-search slot a private view in
which an eliminated affine objective coordinate is protected. The slot runs the full
plateau recipe while the primary keeps the rewritten model; protected aliases guide
infeasible repairs and the canonical objective orders feasible incumbents. The view
retires at the next scheduling boundary after the first global witness, so canonical
workers handle improvement. It adds no arms or allowances. Custom local-search
recipes, named backtrack pools, explicit arm counts and explicit presolve keep the
selected representation.

The view's source mapping must retain the same original model and an equal discrete
column namespace. It shares no pools, warm starts or scalar cutoffs. Each proposal
is reconstructed, stripped of private certificates, checked against the canonical
prepared model and evaluated with its objective before publication; private
terminal proofs have no source authority. Resumable preparation, instruction
accounting, cancellation and closure follow the private handle.

## Prepared strategy admission

Source adapters consume the [prepared plan](02-model.md#engine-projections-and-factor-capabilities)
for strategy and operation admission. A component contract records the direct
projection and required completion actually selected by preparation. Semantic
identifiers and worker labels do not establish support. The direct factor inventory
cannot replace whole-source completion, including continuous products.

Admission is separate from procedure completeness and claim verification: integer
traversal can run without a termination guarantee, heuristic workers have witness
authority only, and unsupported components decline with explicit causes.

Portfolios bind `EngineInvocation` to the retained plan, actual execution model and
objective, and captured pins. Terminal admission consumes `CompletedEngineResult`
with the actual result, so a conditioned or foreign completion cannot finish a weaker
invocation. Original-source derivation capture is the subject of
[original-source derivations](16-evidence.md).

Finite recipes, and the [numerical companions](15-portfolio-scheduling.md#numerical-companions) seated beside
them on linear sources, are admitted through `WorkerRequirements`: supported
fragment, objective view, proof authority (checked terminals, conditioned proofs
or witnesses only), publication mapping, private resumable state, and structural
construction dimensions. Dimensions estimate setup size, not elapsed time or
retained bytes. Numerical requirements also carry the per-owner LP work and
allocation ceilings, active-time limit and segment limits; construction and
retained queries share those ceilings. Candidate checks and typed terminal
verification remain the authority boundary.

`SearchEvent.WorkerAdmission` reports these requirements and explicit decline
causes, distinguishing eligible catalog candidates from composition-selected
workers. Curated backtrack filtering reports unmet model needs; selected finite
recipes report their actual worker authority. Explicit named recipes bypass
automatic filtering.

## Witnesses and proof scope

Finite workers' points are engine results and enter the pool as published. A
private [protected-coordinate view](#protected-coordinate-view) solves a differently
presolved model, so its lifted point is checked against the canonical model.
Arithmetic points pass [source validation](08-presolve-reductions.md#source-witness-validation)
where their engine does not enforce the source exactly. Claims need the authority
below.

### Publication identity

Portfolio evidence names its source model and objective. These are opaque in-memory
identities: a fresh or transformed model is another identity, even if structurally
equivalent. Source arm materialization installs one immutable `SourceWorkerBinding`
before scheduler admission, capturing model and objective identity, source scope,
the producer invocation, a separate containing sharing invocation and proof
authority. Producer conditions cannot justify unconditional imports into siblings,
and a completed binding cannot promote witness-only authority.

Every worker publishes its prepared invocation, execution assumptions, owned point and
objective value. A native arithmetic publication from a private invocation is checked
against the containing invocation's pins, which its producer did not enforce. A shared
point keeps its producing publication instead of acquiring another worker's identity.

Weighted-clause workers share native clauses, objective floors and guarded
witnesses within their common relaxation coordinates. The portfolio verifies the
private completion in those coordinates and checks the projected witness against
the hard source. Exact source costs order the canonical exchange and supply the
cutoff for the private complete workers. Local search and ALNS neighborhood
selection stay in source coordinates. ALNS sends the fixed source variables to
its native repair, which can choose the relaxation literals for that fragment.

### Owned assignments

Incumbents carry immutable source coordinates in `Sample`, including exact integers
and reals. The source objective orders them independently of native minimized cutoff
units. Changing coordinates makes a new sample;
[model ownership](02-model.md#published-assignments-and-objectives) defines buffer
lifetimes.

### Verification outcomes

An arithmetic witness check has three outcomes. Accepted witnesses may become
incumbents; rejected ones quarantine their producer without proving the model
infeasible; indeterminate checks publish nothing. Uncertified real coordinates need a
complete source-row check or the configured source tolerance check.

Checks run outside the schedule lock; installation runs under it, so concurrent lanes
report improvements in installation order and never report one a peer already beat.
Candidate checks are budgeted per arm and deferred candidates are checked at
segment end. The work diagnostic schedule checks every candidate as it arrives.

Open theory execution publishes `SourceIncumbentPublication` after
installation, carrying the source sample, exact original-direction `SourceValue` and
invocation version. Callbacks run under the schedule lock.

### Bounds and certificates

Bounds, infeasibility and unboundedness require a matching completed-proof
certificate in addition to identity. Native adapters issue these certificates only
for their engines' completed proof results; open local search has witness authority
only. A missing certificate cannot justify pruning or a terminal proof, although a
separately accepted point can remain the best incumbent. The certificate is an
in-memory attestation, not a serialized proof; see
[proof export](01-introduction.md#independently-checkable-proof-files). A point alone
never certifies a recession direction.

Objective changes cannot reuse objective bounds. A conditional root floor or integer
window cannot prune siblings with weaker conditions. Execution cutoffs stay in native
minimized units, separate from exact original-source claims checked by the
[derivation verifier](16-evidence.md). Private branch bounds and terminals the
scheduler did not admit cannot finish the source.

### Shared channels

Built-in shared channels belong to the same model and objective. Workers reject
foreign pools; objective and variable bound imports require matching certificates.
The incumbent exchange installs only a finite, strictly improving objective. The
low-level portfolio API also supports caller-trusted unbound workers with an explicit
witness checker. A pure local-search pool has no shared pools; learned clauses are
exchanged only when at least two backtrack workers exist, and cuts only when the
scenario opts in.

#### Clause pool

The clause pool is an append-only store of session-portable learned nogoods,
deduplicated by content key, which each worker drains through its own cursor. On one
lane it is the memory that survives a worker's handle being rebuilt. Capacity pressure
compacts the pool and starts a new generation. A worker whose cursor belongs to an
older generation re-drains the pool. Its private duplicate
filter prevents repeated imports. Evicted keys can re-enter through later derivation.
Sources with no integer variables use a Boolean-only layout that declines atom
payloads.

Each worker's duplicate filter spans its native session, not a pool generation, and
records imported and exported keys, including evicted ones. Reseeding a retained
session keeps the filter with its learned database; resuming the same session keeps
cursor and filter; a fresh session releases both and reimports the current pool.
Export, import and retirement follow the retained session's cancellation and work accounting.
Unfinished exchanges admit no keys or clauses and leave their cursors valid.

With `sharing-memory-bytes`, the limit covers each pool's payload and private index
capacity, and each worker's filter has a separate allowance of the same size. Eviction
removes only optional shares, preserving imported reasons and drained references. Replacement stores are prepared under work, scratch and cancellation
limits and installed atomically. Too-small allowances decline publication or
a particular import or export. Retained key capacity stays protected with its
native session, including through reseeding. Declined exchanges preserve cursors
and do not add duplicate keys. Cooperative boundaries do not promise hard pause
latency.

`importWork` covers drain visits, translation and native attachment; later fixpoint
work is ordinary propagation work. `uses` drains the origin-use counter once,
sharing that observation with contribution rewards, so it counts consumption once
per reduction window rather than exports or checks.

#### Memory observation

Bounded retained-memory samples charge every store, reference and deduplication visit
to one allowance with a scratch-entry cap,
poll cancellation, and never change deductive state, invoke retirement or
materialize a reason. `PropagationSession.sharingMemory` returns a
`SharingMemorySnapshot` that is `COMPLETE`, `PARTIAL` or `STALE`; only
`completeValues` may be used as a complete sample, and only finished categories
appear in a partial one. Complete describes traversal coverage of the modeled
fields, not a deduplicated total across owners or physical bytes. Each observation
replaces the current fields, so a partial sample never inherits an earlier complete
one. Close records pool and filter counters and marks the sample stale without a
scan. Retained `peak*` values are per-field historical maxima and must never be used
as a total or added across workers; repeated worker observations must not be summed.

Learned-store observations cover native arena or general payload, policy columns,
watch and queue capacity, pending attachments, antecedent arrays and their indexes,
the undo journal and bound/hole histories. Pool payload belongs to the pool and is
counted once by identity; reason arrays are deduplicated by identity within one
observation and can alias learned payload. Native workers borrow the problem's
immutable source clauses and their initial watch index. After the lanes join, the
portfolio releases the cached index before closing its remaining handles. Each open
native handle retains its borrow through retirement. Session watch capacity includes
the shared source posting ranges, private replacement pages and the overflow pages
that grow and release with each literal's postings. Modeled bytes exclude object headers, spare collection
capacity and allocator overhead; resident memory needs an external measurement. A
pool cap bounds entries, not cumulative seen keys, learned stores or pinned reasons.
ALNS repair pools are worker-private, skip search-conditioned permanent clauses and
decline direct global nogoods. The finite adapter observes its shared-search learned
store through a read-only callback that its lifecycle owner clears on close.

`PortfolioBuilder` takes any `Objective` and seats the arms that can minimize it. A
portfolio over a [caller's score](09-search.md#caller-scored-objectives) shares
incumbents alone. The score has no row to bound or cut, and each clause a scored search
learns rests on its own incumbent, so there are no clause, cut, objective-bound or
variable-bound channels. Every arm holds the same scorer, which alone supplies the
values offered to the exchange. No coefficients can re-derive such a value, so the
scheduler asks the scorer for the claimed point's score again and quarantines an arm
whose claim differs or whose point is not admitted. A bound certificate binds the
identity of the objective that was minimized.

### Exhaustion and metadata

Optimization exhaustion without an incumbent is an original-source refutation only
when the installed complete worker routes objective cutoffs through the scheduler and
used no finite shared cutoff. A backtrack worker reads the pooled incumbent both as
that cutoff and as its verified assignment, which bounds its
[objective cutoff row](09-search.md#traversal-and-branching); either read records the
cutoff, so a worker whose row followed the pool never earns unrestricted exhaustion.
The scheduler retains observed cutoffs for proof
admission: a finite cutoff supports only its conditional bound, while unrestricted
exhaustion with a checked incumbent establishes attainment. Heuristic arms gain no
completion authority from exhaustion. Improvement-only and auxiliary proof arms never
refute the source or establish attainment by exhaustion alone, but their exhaustion
under a retained finite cutoff is a checked conditional bound, and that bound closes
the run with the pooled incumbent as the optimum.

A complete arm that covered a caller-scored space, read no finite cutoff and saw only
points the objective refused retires with `SolutionsRejected`. With an empty pool the
run ends `Unknown` with that reason, since no peer has a point left to find. It refutes
nothing, and beside a pooled incumbent it proves nothing.

Under an [optimality gap](09-search.md#optimality-gap), backtrack arms on the pooled
model prune against the gap cutoff of the lower of the shared and their own
incumbent. The scheduler credits an exhausted arm with the bound its search reports
having proved, never a cutoff recomputed from what the arm last read from the pool,
which a pending local incumbent may undercut. Shared clauses, cuts, floors and
variable bounds carry what an arm learned after a gap prune, so the scheduler keeps
the least gap floor of any arm in the run and reads every proved bound, the shared
objective bound included, below it. A run also ends when that shared bound closes the
gap of the pooled incumbent. The resulting optimum carries the gap bound: the cutoff
of the final incumbent raised by the proved bounds, or none when they reach the
incumbent. Incomplete arms and unpublished estimates never close the gap.

Finite metadata reports complete search only when a backtrack-family worker permits
source proofs and is neither auxiliary nor improvement-only; this metadata never
establishes a verdict.

### Theory-backed workers

Workers that need arithmetic completion share the same source scope and require that
check before publishing a witness. A neighborhood refutation or failed candidate
check cannot establish global infeasibility. Complete workers retain proof authority;
heuristic workers retain witness authority. [Theory contracts](17-theories.md) define
the completion routes and their invocation lifetimes.

Numerical finite invocations complete continuous columns through floating residual LP
completion, and the configured source tolerance callback reaches every worker kind. Every
worker uses the invocation's [LP deduction mode](21-lp-engine.md#numerical-and-exact-deductions),
including when an automatic MPS tolerance envelope gives the working model zero tolerance.
Exact MPS invocations check completed points against the original source and withhold
float-optimum acceptance.

---

Previous: [13. Neighborhoods and restarts](13-neighborhoods.md) · [Contents](README.md) · Next: [15. Portfolio scheduling and workers](15-portfolio-scheduling.md)
