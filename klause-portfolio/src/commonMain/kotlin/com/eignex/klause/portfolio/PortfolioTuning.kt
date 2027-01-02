package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.TuningBounds

// Every tuning constant of the portfolio that its options do not hold, in one place so that each can be read
// against the others.

// The share of the time a run has left that its arms' next segments may take together; arms pause at the segment
// boundary and resume on later turns (see `Portfolio.segmentToken`).
internal const val SEGMENT_REMAINING_SHARE: Double = 0.5

// Share of the search since the last improvement owed to the complete searches that never restart, so that a proof
// making no visible progress still advances. The other half stays with the arms that find solutions.
internal const val IMPROVEMENT_PROOF_SHARE: Double = 0.5

// Consecutive non-improving incomplete-arm (local search and ALNS) segments before tapering their combined share
// when a free complete proof peer is available. Matches the family evidence half-life (FAMILY_HALF_LIFE = 4) so
// incomplete arms get full chances before yielding; heuristic improvement or lower violation resets the count, and
// exceeding it halves the incomplete-arm cap from (1 - IMPROVEMENT_PROOF_SHARE) per additional stale segment down
// to INCOMPLETE_TAPER_MIN_SHARE so complete proof arms receive the bulk of remaining optimality and UNSAT proof
// budget without permanently starving heuristics.
internal const val INCOMPLETE_TAPER_STALE_SEGMENTS: Int = 4
internal const val INCOMPLETE_TAPER_MIN_SHARE: Double = 0.05

// Minimum elapsed-time share owed during pre-incumbent feasibility to actively descending observable arms (having
// removed at least FAST_START_VIOLATION_PROGRESS of their initial violation and stayed within
// PRE_INCUMBENT_ACTIVE_OBSERVABLE_MAX_STALE non-reducing segments) alongside complete peers. Keeps active walks
// from being starved by complete-search internal rewards while preserving complete search's 50% feasibility
// coverage; exceeding the stale limit disables this floor so stalled walks taper cleanly during UNSAT proofs.
internal const val PRE_INCUMBENT_ACTIVE_OBSERVABLE_SHARE: Double = 0.25
internal const val PRE_INCUMBENT_ACTIVE_OBSERVABLE_MAX_STALE: Int = 1

// What a search the source brings itself gets of a run while another worker can use the lane, its opening turn
// included. It is owed this much until there is a solution and never gets more, unless the best solution is its own.
// Of 1005 SMT scripts over numbers and words, 20 s each, this share settled 20 and 15 on two seeds that a ceiling of
// 0.02 left open and lost 7 and 9. On the first seed 0.5 settled 22 and lost 13. Integer products lose by it, since
// another engine settles those and needs the time.
internal const val CONTINUED_SEARCH_SHARE: Double = 0.3

// Least work of a segment under a node budget.
internal const val MIN_TURN_WORK: Long = 512L

// Default portfolio scheduling and companion defaults shared by PortfolioScenario, Portfolio, PortfolioInvocation,
// and option resolution.
@InternalKlauseApi
const val DEFAULT_RESEED_STALE_THRESHOLD: Int = 3

@InternalKlauseApi
const val DEFAULT_MAX_SLICE_WORK: Long = 150_000L

@InternalKlauseApi
const val DEFAULT_SLICE_GROWTH: Double = 1.5

@InternalKlauseApi
const val DEFAULT_COMPANION_ACTIVE_MILLIS: Long = 4_000L

// Minimum completed non-preparing segments a timed backtrack arm must finish (once the shared work ladder reaches
// `maxWork`) before scaling work past `maxWork` to cover its offered time slice. Keeps early-phase complete arms on
// the geometric ladder so fast sibling proofs wake and finish promptly; below it, segments use the ladder's ordinary
// work allowance.
internal const val TIMED_BACKTRACK_SCALE_MIN_SEGMENTS: Int = 3

// Ceiling on work scaled from measured `nanosPerWork` for mature timed backtrack resumptions without an explicit
// `maxSliceWork` cap. Ten times DEFAULT_MAX_SLICE_WORK lets fast proof workers run multi-hundred-millisecond slices
// without fragmenting while bounding single-segment overshoots from a fast pace sample; exceeding it caps only that
// segment's work allowance, pausing cleanly at the segment boundary to resume on a later turn.
internal const val MAX_TIMED_BACKTRACK_WORK: Long = DEFAULT_MAX_SLICE_WORK * 10L

// Consecutive zero-work non-improving completed segments on a promoted standby complete arm before retiring it to
// prevent near-deadline zero-work spin loops; exceeding it retires the standby arm while primary peers keep the
// remaining budget.
internal const val STANDBY_ZERO_WORK_RETIRE_SEGMENTS: Int = 2

// Consecutive non-improving, zero-reward, non-violation-reducing completed segments on a multi-core lane with no
// extra waiting arms (activeArms <= lanes) before retiring a stalled incomplete arm alongside an active complete
// proof peer. Twice DEFAULT_RESEED_STALE_THRESHOLD so the heuristic receives two full reseed cycles before
// releasing its core to reduce contention on surviving proof search.
internal const val DEDICATED_INCOMPLETE_RETIRE_SEGMENTS: Int = DEFAULT_RESEED_STALE_THRESHOLD * 2

// Initial wall-clock probe slice bound for sequential portfolio warm-up: short enough to trim multi-second
// initial probes on cold arms while letting fast closures finish cleanly.
internal const val DEFAULT_PROBE_SLICE_MILLIS: Long = 300L

// Single-core fast-start multipliers for the opening arm (seat 0), expressed relative to its initial probe
// allowance: silent complete arms receive two post-preparation probe windows before waking cold peers, rapid
// progress extends that grace up to four probe windows so near-complete proofs and improving descents finish
// without paying cold-arm preparation, and one-time preparation is excluded up to four probe windows so a stuck
// setup cannot starve the roster. Exceeding any bound ends fast start and admits cold peers.
internal const val FAST_START_COMPLETE_PROBES: Int = 2
internal const val FAST_START_GRACE_PROBES: Int = 4
internal const val FAST_START_PREPARATION_PROBES: Int = 4

// Minimum fraction of remaining constraint violation an observable opening arm must remove in one fast-start
// segment to count as rapid progress and extend its grace window; below it, fast start ends at the current cap.
internal const val FAST_START_VIOLATION_PROGRESS: Double = 0.25

// Warm-arm segments run between waking successive cold arms on a single core after fast start ends. Staggering
// lazy wakeups lets warm arms finish near-complete solves before paying upfront preparation and probe costs for
// the rest of the roster; once the stride elapses, the next cold arm wakes.
internal const val COLD_ARM_WAKEUP_STRIDE: Int = 1

// Share of an arm's time that checking its candidates may take; deferred candidates are checked at segment end.
internal const val CANDIDATE_CHECK_SHARE: Double = 0.2

// Slices one auxiliary incumbent trial may spend (search work, search time, and preparation time); exceeding any
// allowance retires the auxiliary arm while primary arms continue.
internal const val AUXILIARY_SEARCH_WORK_ALLOWANCES: Int = 12
internal const val AUXILIARY_SEARCH_TIME_ALLOWANCES: Int = 4
internal const val AUXILIARY_PREPARATION_ALLOWANCES: Int = 12

// Probe allowances past startup before an unfinished opening LP solve lends its pre-feasibility reservation to a
// non-LP complete peer (matching the one-probe-per-solve threshold once solves complete). Exceeding it lends the
// reservation while still giving the LP arm ordinary turns; any pruning, fixing, shared use, or reward restores it.
internal const val SLOW_LP_OPENING_PROBES: Int = 1

// Completed post-root search segments with node LP passes but zero node LP solves, pivots, cuts, fixes, or prunes
// before retiring bt/lp-default when a non-LP complete peer is active; exceeding it retires the duplicate arm so
// surviving peers keep the lane budget while giving multi-segment node LP startup time to prepare.
internal const val LP_DECLINED_POST_ROOT_SEGMENTS: Int = 3

// Consecutive non-improving completed segments in which an unreserved LP-bounding or native B&B arm produces no
// pruning, domain fixing, backjumps, bound progress, or peer-used cuts or bounds before retiring alongside an
// active non-LP complete peer; exceeding it retires the unproductive arm so surviving peers keep the lane budget
// while giving LP startup and post-root search multiple segments to prove value.
internal const val LP_UNPRODUCTIVE_SEGMENTS: Int = 3

// Tighter consecutive unproductive segment threshold for an unreserved post-root LP arm with zero LP evidence
// whose root bound is vacuous (0.0) or whose node LP template preparation declined without preparing a template;
// exceeding it retires the unproductive arm one segment earlier than LP_UNPRODUCTIVE_SEGMENTS while preserving its
// opening probe and one full post-probe segment to produce pruning or bound progress.
internal const val LP_VACUOUS_UNPRODUCTIVE_SEGMENTS: Int = LP_UNPRODUCTIVE_SEGMENTS - 1

// Consecutive non-improving, zero-reward completed segments before retiring a reserved LP-bounding arm
// (minShares > 0.0, without real columns) alongside an active non-LP complete peer, and consecutive
// completed segments without fresh LP deductions before expiring a reserved LP arm's pre-incumbent
// preferential selection (including on real-column profiles where retirement is disabled). Twice
// LP_UNPRODUCTIVE_SEGMENTS so linear MIP LP startup and branch-and-bound dives receive extra patience
// before releasing preference or retiring.
internal const val LP_RESERVED_UNPRODUCTIVE_SEGMENTS: Int = LP_UNPRODUCTIVE_SEGMENTS * 2

// Beta(1, 1): uniform, so an arm with no evidence is as likely as any to be the best.
internal const val ARM_PRIOR: Double = 1.0

// Odds of success to failure of a family's prior: neutral is Beta(1, 1), lean Beta(2, 1), favoured Beta(3, 1).
internal const val FAMILY_NEUTRAL_ODDS: Double = 1.0
internal const val FAMILY_LEAN_ODDS: Double = 2.0
internal const val FAMILY_FAVOURED_ODDS: Double = 3.0

// Segments after which a family's evidence counts half as much.
internal const val FAMILY_HALF_LIFE: Double = 4.0

// Shared clause pool: reaching the cap triggers compaction keeping the best half; exceeding reclamation work or
// scratch defers remaining cleanup to a later call; clauses above the LBD or length filter stay local to their arm.
internal const val SHARED_CLAUSE_POOL_CAP: Int = 50_000
internal const val CLAUSE_RECLAMATION_WORK: Long = 4_000_000L
internal const val CLAUSE_RECLAMATION_SCRATCH: Int = 2_000_000
internal const val CLAUSE_SHARE_MAX_LBD: Int = 6
internal const val CLAUSE_SHARE_MAX_LEN: Int = 12

// Direct bucket table dimensions for O(N) shared-clause-pool compaction: covers LBD 0..15 and exact lengths 0..14
// (comfortably above CLAUSE_SHARE_MAX_LBD and CLAUSE_SHARE_MAX_LEN) without sorting. Clauses exceeding either range
// fall into the overflow bucket and are sorted with heapSort only when that bucket straddles the compaction cutoff,
// preserving identical eviction order.
internal const val CLAUSE_COMPACT_FAST_LBD_BUCKETS: Int = 16
internal const val CLAUSE_COMPACT_FAST_LEN_BUCKETS: Int = 16

// Cap on peer unit clauses imported per short-lived ALNS repair session. Unit clauses fix literals or tighten domains
// at root with zero watch overhead, whereas draining multi-literal glue clauses into throwaway repair sessions
// (rebuilt on each stale reseed) wastes import work without improving short bounded repairs. Exceeding the cap stops
// importing further units for that repair session while retaining already-imported units and keeping the repair sound.
@InternalKlauseApi
const val ALNS_REPAIR_MAX_IMPORT_CLAUSES: Int = 512

// Buffered learned clauses before a search-session bridge flushes early to the shared pool, avoiding a pool lock per
// conflict while bounding memory between restarts and pauses; reaching it triggers an export flush (or drops further
// buffering while cancelled).
internal const val SEARCH_CLAUSE_EXPORT_FLUSH_BATCH: Int = 64

// Shared cut pool: once full, further cuts are not added to the shared pool and remain local to their arm.
@InternalKlauseApi
const val SHARED_CUT_POOL_CAP: Int = 4096

// Pure-clausal CDCL arm defaults: a larger learned-clause ceiling lets conflict-scheduled reductions scale the
// store with sqrt(conflicts) instead of capping early; bounded inprocessing simplifies learned clauses once
// warmup work is reached while capping each slice and spacing attempts by cooldown so small instances pay no
// overhead and restarts never stall. Exceeding a slice cap defers remaining work to the next scheduled restart.
@InternalKlauseApi
const val CLAUSAL_MAX_LEARNED_CLAUSES: Int = 20_000

@InternalKlauseApi
const val CLAUSAL_INPROCESSING_CADENCE: Int = 8

@InternalKlauseApi
const val CLAUSAL_INPROCESSING_WORK: Long = 100_000L

@InternalKlauseApi
const val CLAUSAL_INPROCESSING_WARMUP_WORK: Long = 1_000_000L

@InternalKlauseApi
const val CLAUSAL_INPROCESSING_COOLDOWN: Long = 500_000L

// Learned-clause cap for model-supplied search-annotation arms when the caller did not specify one, matching
// the curated CDCL presets so conflict-scheduled reductions prune idle clauses without disturbing traversal.
@InternalKlauseApi
const val ANNOTATION_MAX_LEARNED_CLAUSES: Int = CLAUSAL_MAX_LEARNED_CLAUSES

// Single-core mixed default pool sizes: pure clausal satisfaction uses one heuristic and one CDCL arm;
// pseudo-Boolean satisfaction keeps its four distinct roles without rank-fill arms; clausal optimization
// keeps core-guided, CDCL learning, Boolean local search, and ALNS without rank-fill duplicates; linear
// MIP optimization keeps LP branch-and-bound, one CDCL arm, two local-search heuristics, and ALNS without a
// redundant second non-LP CDCL arm.
@InternalKlauseApi
const val CLAUSAL_CSP_DEFAULT_ARMS: Int = 2

@InternalKlauseApi
const val PB_CSP_DEFAULT_ARMS: Int = 4

@InternalKlauseApi
const val CLAUSAL_COP_DEFAULT_ARMS: Int = 4

@InternalKlauseApi
const val LINEAR_MIP_COP_DEFAULT_ARMS: Int = 5

// Reserve half for the primary proof worker and leave half for finding and improving solutions.
// Before feasibility a slow, unproductive LP can lend its reservation to another complete search.
@InternalKlauseApi
const val MAXSAT_CORE_SHARE: Double = 0.5

@InternalKlauseApi
const val LINEAR_MIP_LP_SHARE: Double = 0.5

// Minimum pre-incumbent share of covered effort owed to non-LP complete peers while a single-lane reserved LP arm
// has proved LP productivity (pruning, fixing, backjumps, bound/floor improvement, or peer-used cuts/bounds) and is
// responsive. Keeps backup complete search alive for combinatorial witnesses without forcing an even complete-family
// split that caps a productive LP B&B search at LINEAR_MIP_LP_SHARE before it reaches a first witness.
internal const val PRODUCTIVE_LP_PEER_COMPLETE_SHARE: Double = 0.1

// Pre-incumbent share owed to an actively productive, responsive single-lane reserved LP arm before the first
// witness. Computed as the complement of PRE_INCUMBENT_ACTIVE_OBSERVABLE_SHARE and PRODUCTIVE_LP_PEER_COMPLETE_SHARE
// so the three pre-incumbent floors partition one core without oversubscription, preventing stalled heuristics from
// taking discretionary turns while LP is still advancing toward a first witness. If LP lacks evidence, slows down,
// or stalls without fresh deductions or B&B node/LP progress, its reservation falls back to LINEAR_MIP_LP_SHARE
// (or lends to a complete peer when slow) and peers regain full equal complete-family coverage.
internal const val PRODUCTIVE_LP_PRE_INCUMBENT_SHARE: Double =
    1.0 - PRE_INCUMBENT_ACTIVE_OBSERVABLE_SHARE - PRODUCTIVE_LP_PEER_COMPLETE_SHARE

// Minimum complete-search schedule floor on open, polynomial, quadratic, and transcendental mixed portfolios:
// complete search retains 75% of the schedule for proofs and refutations while heuristics share the remaining 25%.
// When a strongly reserved complete arm has zero post-incumbent reward while an active observable peer is finding
// improvements, it lends its reservation down to ROUTE_COMPLETE_LENT_SHARE (inverting the 75/25 split) until it
// earns post-incumbent reward or the heuristic stalls.
internal const val ROUTE_COMPLETE_SHARE: Double = 0.75
internal const val ROUTE_COMPLETE_LENT_SHARE: Double = 1.0 - ROUTE_COMPLETE_SHARE

// WCNF Boolean-cost sweep: models above this Boolean count skip the sweep and use ordinary local search.
@InternalKlauseApi
const val WCNF_SWEEP_MAX_BOOLS: Int = 1_000_000

// Default deterministic work in an arm's first segment; later segments grow.
@InternalKlauseApi
const val DEFAULT_PORTFOLIO_SLICE_WORK: Long = 5_000L

// Fraction of the ordinary work ladder granted to `satOptimized` and `clausal-balanced` when both are active in the
// roster (2,000 work at the default 5,000 base). Shorter alternating slices flush and import learned glue clauses more
// frequently between peer clausal CDCL arms while leaving LP startup probes, MIP rosters, and lone learning-proof arms
// on the full ladder; mature timed segments still scale to cover their time slice once the ladder reaches `maxWork`.
internal const val CLAUSAL_PEER_SLICE_WORK_SHARE: Double = 0.4

// Internal portfolio scheduling and companion tuning overrides parsed from `--tune portfolio.<key>=<value>`.
@InternalKlauseApi
data class PortfolioTuning(
    val sliceWork: Long = DEFAULT_PORTFOLIO_SLICE_WORK,
    val maxSliceWork: Long = DEFAULT_MAX_SLICE_WORK,
    val sliceGrowth: Double = DEFAULT_SLICE_GROWTH,
    val phaseRetention: Double = Portfolio.DEFAULT_PHASE_RETENTION,
    val reseedStaleThreshold: Int = DEFAULT_RESEED_STALE_THRESHOLD,
    val companionActiveMillis: Long = DEFAULT_COMPANION_ACTIVE_MILLIS,
    val explicitMaxSliceWork: Boolean = maxSliceWork != DEFAULT_MAX_SLICE_WORK,
) {
    init {
        TuningBounds.positive(sliceWork, "sliceWork")
        TuningBounds.positive(maxSliceWork, "maxSliceWork")
        require(sliceGrowth.isFinite() && sliceGrowth >= 1.0) { "sliceGrowth must be finite and >= 1" }
        TuningBounds.fraction(phaseRetention, "phaseRetention")
        TuningBounds.nonNegative(reseedStaleThreshold, "reseedStaleThreshold")
        require(companionActiveMillis in 1L..60_000L) { "companionActiveMillis must be in [1, 60000]" }
    }

    @InternalKlauseApi
    companion object {
        val DEFAULT: PortfolioTuning = PortfolioTuning()
    }
}
