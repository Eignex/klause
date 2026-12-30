package com.eignex.klause.stats

import com.eignex.kumulant.stat.summary.MaxResult
import com.eignex.kumulant.stat.summary.SumResult
import com.eignex.kumulant.stat.summary.WeightedMeanResult
import kotlin.time.Duration
import kotlin.time.TimeMark
import kotlin.time.TimeSource.Monotonic

internal val ZERO_COUNT: SumResult = SumResult(sum = 0.0)

internal val NO_MAX: MaxResult = MaxResult(Double.NEGATIVE_INFINITY)

internal operator fun SumResult.plus(other: SumResult): SumResult = SumResult(sum + other.sum)

internal fun mergeCounts(first: Map<String, Long>, second: Map<String, Long>): Map<String, Long> =
    (first.keys + second.keys).associateWith { (first[it] ?: 0L) + (second[it] ?: 0L) }

// NaN means unpopulated and defers to the other reading.
internal inline fun naNDeferring(a: Double, b: Double, reduce: (Double, Double) -> Double): Double = when {
    a.isNaN() -> b
    b.isNaN() -> a
    else -> reduce(a, b)
}

// Picks the objective with the lower violation; a NaN violation defers and ties keep the left objective.
internal fun pickByViolation(violA: Double, objA: Double, violB: Double, objB: Double): Double = when {
    violA.isNaN() -> objB
    violB.isNaN() -> objA
    violB < violA -> objB
    else -> objA
}

internal fun mergeDepthMean(a: WeightedMeanResult, b: WeightedMeanResult): WeightedMeanResult {
    val weights = a.totalWeights + b.totalWeights
    val mean = when {
        a.totalWeights == 0.0 -> b.mean
        b.totalWeights == 0.0 -> a.mean
        else -> (a.mean * a.totalWeights + b.mean * b.totalWeights) / weights
    }
    return WeightedMeanResult(totalWeights = weights, mean = mean)
}

/**
 * Snapshot of solver-side counters and distributions from a single solve. Carried as a sidecar on
 * [com.eignex.klause.result.SolveResult] and the `MinimizeResult` variants; backends that don't
 * populate it leave the empty defaults.
 *
 * Each per-concern record owns its fields and merge, so snapshots from portfolio workers or parallel
 * restarts merge additively.
 */
data class SolveStats(
    /** Run envelope: backend tag, wall time, timed-out flag. See [RunStats]. */
    val run: RunStats = RunStats(),
    /** Core tree-search counters (nodes, fails, restarts, propagations, learned clauses, depth). See [SearchStats]. */
    val search: SearchStats = SearchStats(),
    /** Conflict-analysis gate breakdown. See [ConflictAnalysisStats]. */
    val ca: ConflictAnalysisStats = ConflictAnalysisStats(),
    /** LP-relaxation bounding counters. See [LpStats]. */
    val lp: LpStats = LpStats(),
    /** Scheduling bound prunes (Lagrangian / energetic). See [SchedulingStats]. */
    val scheduling: SchedulingStats = SchedulingStats(),
    /** Local-search telemetry (moves, stalls, incumbent). See [LocalSearchStats]. */
    val ls: LocalSearchStats = LocalSearchStats(),
    /** Deterministic complete open-theory work accounting. */
    val openTheory: OpenTheoryWorkStats = OpenTheoryWorkStats(),
    /** Exact SMT-theory lane counters and timings. */
    val smt: SmtStats = SmtStats(),
    /** Shared learned-clause telemetry for an open-theory solve. */
    val openTheoryClauses: OpenTheoryClauseStats = OpenTheoryClauseStats(),
    /** Unverified open-model branch-order hint accounting. */
    val openHints: OpenHintUsageStats = OpenHintUsageStats(),
    /** Presolve outcome; null when presolve did not run or finite preparation was a no-op. */
    val presolve: PresolveStats? = null,
    /** What a sequential portfolio scheduled, arm by arm; empty for any other solve. */
    val portfolio: PortfolioStats = PortfolioStats(),
    /** Measured ALNS bootstrap and repair work, separate from its outer allowance. */
    val alns: AlnsStats = AlnsStats(),
    /** Exact retained Boolean objective-core observations. */
    val coreGuided: CoreGuidedStats = CoreGuidedStats(),
) {
    /**
     * Combine two run snapshots by delegating to each record's own merge — counters add, maxes max,
     * depth means weight-combine, wall time takes the max, backend degrades to `"mixed"` on mismatch,
     * and `presolve` keeps the first non-null. [EMPTY] is the identity.
     */
    fun mergedWith(other: SolveStats): SolveStats {
        if (this == EMPTY) return other
        if (other == EMPTY) return this
        return SolveStats(
            run = run.mergedWith(other.run),
            search = search.mergedWith(other.search),
            ca = ca.mergedWith(other.ca),
            lp = lp.mergedWith(other.lp),
            scheduling = scheduling.mergedWith(other.scheduling),
            ls = ls.mergedWith(other.ls),
            openTheory = OpenTheoryWorkStats(
                openTheory.openBoolDecisions + other.openTheory.openBoolDecisions,
                openTheory.openIntDecisions + other.openTheory.openIntDecisions,
                openTheory.openTheoryDecisions + other.openTheory.openTheoryDecisions,
                openTheory.openTheoryChecks + other.openTheory.openTheoryChecks,
                openTheory.openWork + other.openTheory.openWork,
            ),
            smt = smt.mergedWith(other.smt),
            openTheoryClauses = openTheoryClauses.mergedWith(other.openTheoryClauses),
            openHints = openHints.mergedWith(other.openHints),
            presolve = presolve ?: other.presolve,
            portfolio = portfolio.mergedWith(other.portfolio),
            alns = alns.mergedWith(other.alns),
            coreGuided = coreGuided.mergedWith(other.coreGuided),
        )
    }

    /** Shared default [SolveStats]. */
    companion object {
        /** Empty stats — the default for backends that don't populate. */
        val EMPTY: SolveStats = SolveStats()
    }
}

// Merges the preparation's LP work exactly once.
internal fun SolveStats.withPresolve(presolve: PresolveStats?): SolveStats {
    if (presolve == null || this.presolve == presolve) return this
    return copy(lp = lp.mergedWith(presolve.lpStats), presolve = presolve)
}

// Implemented by the LP module so SolveStatsSink can merge LP telemetry without depending on lp.engine.
internal interface LpStatsCollector {
    fun snapshot(): LpStats
}

// Single-threaded: a backend fanning out across threads keeps one sink per worker and merges the snapshots.
internal class SolveStatsSink(var backend: String, val lpProbeRoute: LpRoute = LpRoute.NODE) {
    val search: SearchStatsSink = SearchStatsSink()
    val ca: ConflictAnalysisStatsSink = ConflictAnalysisStatsSink()
    internal var lpCollector: LpStatsCollector? = null
    val scheduling: SchedulingStatsSink = SchedulingStatsSink()
    val ls: LocalSearchStatsSink = LocalSearchStatsSink()
    var openTheory: OpenTheoryWorkStats = OpenTheoryWorkStats()
    var smt: SmtStats = SmtStats()
    var openTheoryClauses: OpenTheoryClauseStats = OpenTheoryClauseStats()
    var openHints: OpenHintUsageStats = OpenHintUsageStats()

    var presolve: PresolveStats? = null

    private var startMark: TimeMark? = null
    private var endElapsedMs: Long? = null

    var timedOut: Boolean = false

    fun start() {
        startMark = Monotonic.markNow()
    }
    fun stop() {
        val mark = startMark ?: return
        endElapsedMs = mark.elapsedNow().inWholeMilliseconds
    }

    fun elapsedMs(): Long = startMark?.elapsedNow()?.inWholeMilliseconds ?: 0L

    fun snapshot(): SolveStats {
        val elapsedMs = endElapsedMs
            ?: startMark?.elapsedNow()?.inWholeMilliseconds
            ?: 0L
        // LS never touches the search restart counter, so its own count stands in for it.
        val searchStats = search.snapshot().let {
            if (ls.restarts > 0L) it.copy(restarts = SumResult(ls.restarts.toDouble())) else it
        }
        return SolveStats(
            run = RunStats(backend = backend, wallMs = elapsedMs, timedOut = timedOut),
            search = searchStats,
            ca = ca.snapshot(),
            lp = (lpCollector?.snapshot() ?: LpStats()).let { live ->
                val prepared = presolve?.lpStats
                if (prepared == null) live else live.mergedWith(prepared)
            },
            scheduling = scheduling.snapshot(),
            ls = ls.snapshot(),
            openTheory = openTheory,
            smt = smt,
            openTheoryClauses = openTheoryClauses,
            openHints = openHints,
            presolve = presolve,
        )
    }
}

/**
 * What the LP-relaxation harvest contributed during presolve, summed over the presolve↔harvest fixpoint
 * rounds. [rootInfeasible] flags that the root relaxation was certified
 * infeasible (the whole problem is UNSAT); [boundsShaved] counts integer variables whose bounds the LP
 * tightened; [objectiveLbRaised] flags an objective lower-bound harvest; [constraintsRemoved] counts rows
 * the LP proved redundant (max/min over the others); [equalitiesAdded] counts differences the LP proved
 * pinned to a constant and emitted as `=` for affine elimination.
 */
data class LpHarvestReport(
    val rootInfeasible: Boolean = false,
    val boundsShaved: Int = 0,
    val objectiveLbRaised: Boolean = false,
    val constraintsRemoved: Int = 0,
    val equalitiesAdded: Int = 0,
    /** Built root relaxation columns; 0 when none was built. */
    val relaxationCols: Int = 0,
    /** Built root relaxation rows. */
    val relaxationRows: Int = 0,
    /** Built root relaxation nonzeros. */
    val relaxationNnz: Int = 0,
    /** The harvest was enabled but the relaxation size exceeded the budget, so it ran no probe work. */
    val skipped: Boolean = false,
) {
    /** True when the harvest neither acted nor was size-skipped. */
    val isEmpty: Boolean
        get() = !rootInfeasible && boundsShaved == 0 && !objectiveLbRaised &&
            constraintsRemoved == 0 && equalitiesAdded == 0 && !skipped

    /** Accumulate two rounds' reports: counts add, flags or together, the relaxation size takes the larger. */
    operator fun plus(o: LpHarvestReport): LpHarvestReport = LpHarvestReport(
        rootInfeasible || o.rootInfeasible,
        boundsShaved + o.boundsShaved,
        objectiveLbRaised || o.objectiveLbRaised,
        constraintsRemoved + o.constraintsRemoved,
        equalitiesAdded + o.equalitiesAdded,
        maxOf(relaxationCols, o.relaxationCols),
        maxOf(relaxationRows, o.relaxationRows),
        maxOf(relaxationNnz, o.relaxationNnz),
        skipped || o.skipped,
    )
}

/**
 * Terse presolve outcome. [passes] are the ids of the presolve passes that changed the problem;
 * [constraintsRemoved] is the net drop in factor count; [infeasible] flags presolve-proven UNSAT;
 * [lpHarvest] breaks out the LP harvest's own contribution when it fired; [componentProofRefuted] flags a
 * refutation by an independent LP block before integer probing, which the harvest does not report.
 */
data class PresolveStats(
    val passes: List<String> = emptyList(),
    val constraintsRemoved: Int = 0,
    val infeasible: Boolean = false,
    val lpHarvest: LpHarvestReport? = null,
    /** LP work performed before search; merged into [SolveStats.lp] at snapshot time. */
    val lpStats: LpStats = LpStats(),
    /** Wall time the base bake (presolve step 0, `Problem.bake`) took. */
    val bakeElapsed: Duration = Duration.ZERO,
    /** Finite preparation settings and observed effort, when supplied by the caller. */
    val effort: PresolveEffortStats? = null,
    /** An independent LP block refuted the model before integer probing. */
    val componentProofRefuted: Boolean = false,
    /** Canonical SHA-256 digest of the prepared model, objective and root deductions, when captured. */
    val modelSignature: String? = null,
    /** Factor connectivity on the prepared view, absent if preparation stopped before detection. */
    val components: IndependentComponentStats? = null,
) {
    /** Deterministic SHA-256 signatures for the presolved model, pass outcomes, charges and observed passes/stages. */
    fun componentSignatures(): Map<String, String> = presolveComponentSignatures(this)
}

/** Independent factor blocks in stable first-factor order and the work spent finding them. */
data class IndependentComponentStats(
    /** Number of connected factor groups, or null if the scan was interrupted. */
    val blocks: Int?,
    /** Charged coordinate and incidence visits, including incomplete scans. */
    val detectionWork: Long,
    /** Terminal outcomes of the attempted block solves in traversal order. */
    val outcomes: List<String> = emptyList(),
)

/** Request-local preparation observation; probe caps apply per bake tier, not to this aggregate. */
data class PresolveEffortStats(
    /** Effective effort preset. */
    val emphasis: String,
    /** Effective round effectiveness threshold. */
    val abortFraction: Double,
    /** Maximum rounds per pass schedule. */
    val maxRounds: Int,
    /** Integer probe cap per variable and tier on each bake. */
    val probeBudgetPerVar: Int,
    /** Integer probe cap per tier on each bake. */
    val probeTotalBudget: Int,
    /** Preparation time, excluding frontend routing and theory search. */
    val elapsed: Duration,
    /** Metered work across source and finite preparation; null without a meter. */
    val work: Long?,
    /** Shared phase work allowance; null without a meter. */
    val allowance: Long?,
    /** Round entries, including final empty scans; null without a meter. */
    val rounds: Int?,
    /** Scheduled pass calls, including unchanged outcomes. */
    val passCalls: Map<String, Int>,
    /** Root propagation probe and repair calls across tiers and reseeds; null without a meter. */
    val probeCalls: Long?,
    /** Native model entries used for root and probe construction; null without a meter. */
    val rootConstructionEntries: Long? = null,
    /** Native propagation work across root bakes, probes and repairs; null without a meter. */
    val rootPropagationWork: Long? = null,
    /** Attempted analyses, including eligibility skips, empty results and interrupted calls. */
    val invocations: List<PresolveInvocationStats> = emptyList(),
    /** Factors visited to compute aggregate entry size; null without a meter. */
    val entrySizeVisits: Long? = null,
    /** Non-catalogue preparation costs, including work outside the phase allowance. */
    val preparationStages: List<PresolvePreparationStats> = emptyList(),
) {
    /** Phase work outside observed passes and preparation stages; reconciles with [work]. */
    val unattributedWork: Long? get() = work?.let {
        it - invocations.sumOf { invocation -> invocation.work } - preparationStages.sumOf { stage -> stage.work }
    }
}

internal fun SolveStats.withComponents(components: IndependentComponentStats): SolveStats =
    copy(presolve = (presolve ?: PresolveStats()).copy(components = components))
