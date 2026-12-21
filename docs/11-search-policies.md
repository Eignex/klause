# 11. Search policies and completion

Search policies govern restarts, safe-root inprocessing and completion of finite assignments.
They retain the scoped deductions and explanation lifetimes established by [learning](10-learning.md).

## Restarts, phases and inprocessing

A `RestartSchedule` decides when a run pops back to its root; the restart action
itself (popping the trail, forgetting, inprocessing) stays with the traversal. Each
driver owns its schedule instance. A single unbounded run is the default. The
configurable schedules, in precedence order, are:

- **EMA adaptive** and **LBD adaptive** restart when recent learned LBD is worse than
  the long-run average, using moving averages or bounded windows respectively.
- **Luby** restarts after a Luby multiple of a strictly positive decision base.
  `BacktrackParams.lubyRestartBase = null` disables this schedule; zero and negative
  bases are rejected when parameters are constructed, including copies.

Both adaptive schedules block a restart while the trail is well above its average,
since the search is then driving deep toward a model. Learned constraints, activities
and saved phases survive every restart.

Finite-domain restart exchange settles newly imported clauses at the current
search root and publishes the resulting facts before branching. The fixpoint can
pause under the worker's existing work allowance and resume from its pending queue.

Open-theory traversals give the shared engine a `SearchRestartPolicy` directly: no
restarts by default, or a fixed decision interval set by `shared-restart`. Complete
pure-real search can instead restart once into conflict-activity order; see
[linear arithmetic](18-linear-arithmetic.md).

When enabled, `PhaseSaving` keeps the saved value of each variable, an optional
target phase (the deepest conflict-free Boolean prefix) with a rephase rotation through
target, solution, saved, all-true, all-false and random polarities every 1000 conflicts
by default, and an optional solution phase holding the latest incumbent's values. A
source without a value falls back to the saved phase.

Inprocessing runs at safe complete roots in bounded round-robin slices over the
learned database. Vivification strengthens a clause by asserting the negations of its
literals under propagation; subsumption drops subsumed learned clauses and applies
self-subsuming resolution. Every pass must preserve the variable set, because
portfolio workers share learned clauses under stable variable ids and share the
native arena read-only; variable elimination runs once in [presolve](07-presolve.md)
instead. Seeded searches skip inprocessing, since derivations under assumption pins
would not hold globally.

### Safe roots

Root simplification and failed-literal probing require an unconditional complete
decision-level-zero root. Assumptions, seed restrictions, permanent objective
cutoffs, model blockers and externally implied root restrictions withhold both, so
root premises can be discharged without turning a conditional fact into an
unconditional clause; the structural source replacements themselves add no scope.
Both are disabled by default, and their batch and per-probe limits are explicit
execution settings.

Root simplification examines bounded slices of source and learned Boolean clauses
against permanent root facts. It reuses the source-occurrence index when available
and retains progress across slices, invalidating candidates as relevant facts or
learned generations change.

Parity recovery (`ParityInprocessingPass`) runs at the first unconditional complete
root and again only after new permanent Boolean pins arrive, subject to
`inprocessingWork` and `inprocessingRootWork`. It scans source clauses and learned
binaries under a bounded scratch budget for binary and ternary parity encodings,
decomposes connected components, and performs compact GF(2) elimination per component.
Derived root contradictions close the root directly; derived unit pins enter the
shared clause database as permanent root facts; and surviving coupled components
attach compact `AffineXorSeed` (`GaussianXor`) propagators to the active
[PropagationSession](../klause/src/commonMain/kotlin/com/eignex/klause/propagation/PropagationSession.kt)
while leaving source clauses and variable IDs intact.

A shortened source clause enters as a permanent session-local replacement before
its watches retire. The immutable source stays available for reasons. A shortened
learned clause keeps its imported origin and a stable
[retirement handle](10-learning.md#native-sat-lane) is captured before replacement.
Retirement must wait for replacement propagation and required peer publication.
Source column IDs remain stable.

Failed-literal probing uses bounded source and learned Boolean candidates and
integer endpoints. A completed root conflict proves the complementary unit. A
proved bound enters as a session-local clause over its semantic atom. Both
propagate through ordinary search and publish through the original coordinates.
Probes retract to the complete root, and interrupted probes supply no deduction.

`rootProbeImplications` permits retaining bounded binary implications from
consistent pure-Boolean probes. `rootProbeBinaryGate` limits native probing to
newly examined learned binaries while a root has no facts or known binary clauses.
`rootProbeGeneralGate` applies a related candidate-order heuristic to general
Boolean constraints, which can still propagate without binaries.

Completed root facts are published to shared components before traversal resumes,
through the CP publisher, so a consequence reaches peers without another private
decision level in its producer. Attachment and root publication are required cleanup
once a consequence is admitted: an interrupted root attachment keeps its queued
fixpoint and completes under the next invocation before root facts are published or a
decision is made. A pass is marked complete only after consistent publication, or a
slice that needed none; cancellation, an indeterminate peer and unfinished attachment
withhold the marker.

### Inprocessing work

The containing invocation and worker allowance pay for scans, occurrence-index
preparation, probing, attachment propagation and protected retirement, all in
the propagation-work ledger. Each pass receives a bounded class grant and
shares the scheduled total. Atomic work and required attachment or publication
can overspend. Later grants repay debt, including after reseeding.

Restart cadence remains a trigger. Optional propagation-work intervals and learned
clause growth request work at natural roots. Cooldown, warmup and
`inprocessingProbeInterval` space optional work according to the containing
search's non-inprocessing progress. Required attachment and publication, and
funded continuations, take precedence over optional gates. Triggers, cooldown and
warmup are off by default, and additional ceilings are unlimited unless configured.

Suspension retains cursors and candidate buffers. Learned compaction invalidates
snapshots whose identities it remaps, and scope replacement releases obsolete
pass buffers. Memory-pressure release preserves pending required attachment and
publication. Per-class work, outcome and latency observations diagnose
applicability within the containing propagation ledger.

## Theory completion

Arithmetic owners complete or refute the coordinates left by finite search.
[Theory services](17-theories.md) define their fragment-specific checks.

A component's partial consistency check or relaxation witness does not accept a
complete source assignment: every participating owner must finish its required check
before publication. [Theory contracts](17-theories.md) define the fragment-specific
checks and evidence. Exact linear systems and polynomial completion keep their own
state while sharing the traversal's source facts and decision lifetime.
Integer integrality and finite factors cannot be dropped to obtain an arithmetic
witness.

Exact linear components wait for finite-owned coordinates before proposing splits
or accepting completion. Finite publications supply scoped bounds and fixed values
while the finite owner keeps hole membership, so an arithmetic point outside a source
value set is withheld rather than accepted on its bound hull. Retraction invalidates
both peers' scoped outcomes.

The linear integer component can imply comparison guards from checked active difference
paths. These carry clause-form reasons and enter the shared Boolean fixpoint. See
[difference proofs](17-theories.md#difference-logic). Open quadratic integer optimization branches
on exact wide predicates and prunes against certified bounds and checked incumbents,
without turning objective cutoffs into infeasibility conflicts. See
[nonlinear integer quadratic objectives](19-nonlinear-arithmetic.md#quadratic-objectives).

### Selected theory encoders

Prepared factor encoders supply the full relations used by shared arithmetic
components; admission and component construction consume the same selected capture.
Variable ownership is independent of factor participation: finite declarations retain
finite state and choices, while a propagator and encoder can consume one factor
together. Component descriptors distinguish primary `factorIndices` from overlapping
`participatingFactorIndices`, retaining one authoritative coordinate owner.

Linear relations keep their conjunction and disjunction structure, row activators,
strictness and original factor attribution. Private real coordinates stay in the
combined exact model and are stripped before publication. Polynomial installation
conjoins factor relations with all private auxiliary definitions, and finite integers
embedded there are private reals fixed from finite state. Relaxation selection cannot
omit an encoder's enforcing relation, and the original source checker stays required.
A finite registration skips duplicate original point checks only for factors whose
mandatory arithmetic peer installs a complete enforcing encoding.

### Arithmetic coordinate agreement

Prepared registration collections with several arithmetic completion groups install
`SourceCoordinateAgreementComponent` after their ordinary participants. Each group
must implement `SourceCoordinateAgreement`; unsupported groups leave the combined
result indeterminate. Standard preparation retains one combined arithmetic owner and
installs no agreement participant.

The exact-linear adapter exchanges normalized source bounds through the neutral atom
registry, and peers enforce the same predicates at the shared decision level. Each
source coordinate has one declared owner. After fragment checks, agreement validates
the immutable typed snapshot against each peer's current rows and conditions; it
never combines private fragment points, and a rejected point does not refute other
completions. Exact integers and rational reals are admitted; unsupported
contributions stay indeterminate rather than rounded. Agreement supplies no general
theory combination or bound authority and opens no fresh allowance.

### Contributed model ownership

Components contribute immutable values through typed keys, one owner per key, and
the assembled model reads them without copying. Exact source integer and real keys
preserve arbitrary-precision and rational coordinates; extensions can add open keys
whose payloads must be immutable. See
[Typed contributions and mappings](23-api.md#typed-contributions).

## Primal heuristics and statistics

Primal heuristics propose incumbents inside complete search and supply no proof
authority.

### Root primal proposals

When the LP plan enables its root probe, rounding, pooled assignments and the
feasibility pump can propose discrete targets. Each candidate passes the arm's
own propagation and required leaf checks, including the caller's assumptions
and arithmetic completion. Only a completed improving leaf becomes an
incumbent.

The opt-in `lbTreeSearch` probe extends this to a private finite trail with exhaustive
fractional and value alternatives, trying the nearer side of the LP value first. It
returns its own propagated leaves only and exports no optimum, refutation, bound or recession
claim. The `lp-lbtree` portfolio recipe can enable it.

Root primal work charges the containing root ledger and solve-wide `NodeBudget`, and
a fallback solve receives only the remaining allowance.

### Monotone clausal primal probe

Pure Boolean clausal optimization can guide search through bounded greedy
feasibility repairs when positive-cost variables occur only positively in hard
clauses. The probe runs before ordinary optimization and is skipped behind a
shared incumbent or within repair fragments. Private projected repairs lift
their candidates through reconstruction. A private refutation supplies no
outer proof, and a proposal supplies value preferences rather than an incumbent.
Its work spends the arm and containing allowance.

### Statistics

Counters describe observed work, never proof coverage.

Local-search candidate refutations distinguish required checks before completion,
the completion or neighborhood provider, and required checks after its witness.
Their sum belongs to the existing candidate-refutation total. A rejected candidate
does not refute the unrestricted source. Missing historical stage counts do not
identify a rejection stage; the CLI emits the split only when it accounts for the
whole refutation total.

`propagations` counts deductions from completed finite fixpoints, excluding decision
and root pins; `propagationWork` also counts dispatch, watcher, scheduling and reason
visits across undo. Root figures are subsets of totals, and fixpoint time excludes
some counted reason scans. Native CP and shared first-UIP outcomes are reported
separately: a nonzero non-asserting count points at a reason that did not support
first-UIP learning and identifies chronological fallback, while zero does not
establish explanation coverage. Native learned-constraint counts include integer
rows, whose terms do not count as Boolean learned literals; `learningIntegerSessions`
counts sessions with integer-row learning enabled, independently of learned objects.
Missing metrics stay absent, including root theory results that never enter
traversal. Live solve snapshots include presolve LP work once. Complete open-theory search adds
`smtCompleteSearch*` observations of assignment depth, LP checks and stages; they stay
absent until observed and overlap, so they are not a work total. The CLI also exports
native CP work and time, with root figures as subsets of the totals.
[SearchStats](../klause/src/commonMain/kotlin/com/eignex/klause/solver/result/SearchStats.kt)
and [CLI statistics](24-cli.md#statistics) define the exported fields.

| Field | Meaning |
|---|---|
| `propagations` | Finite Boolean, singleton, bound, hole and survivor-set deductions reported by completed search fixpoints; excludes decision and root pins |
| `learned` | Learned consequences observed by the traversal, including native CP learning |
| `caNotApplicable`, `caNonAsserting` | Native CP analyses declining a usable or asserting consequence; exported by every CLI format |
| `propagationWork` | Monotonic dispatch, literal, watcher, level, scheduling and linear-term/reason visits, including work across undo |
| `rootPropagationWork`, `rootPropagationMs` | Initialization root-fixpoint work and time, including private preparation |
| `propagationMs` | Fixpoint elapsed time; some counted reason scans are outside it |
| `openAssertingConflicts` | Shared first-UIP analyses yielding an asserting backjump |
| `openNonAssertingConflicts` | Sound shared conflicts retaining chronological fallback |
| `openReductionNs` | Total time restarts spend on shared reduction: releasing pending retirements and, under a cap, selecting and retiring rows |

---

Previous: [10. Learning](10-learning.md) · [Contents](README.md) · Next: [12. Local search](12-local-search.md)
