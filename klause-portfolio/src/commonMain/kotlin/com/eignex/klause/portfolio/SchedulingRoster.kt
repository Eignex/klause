package com.eignex.klause.portfolio

import com.eignex.klause.engine.SearchAdvance
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.stats.ProblemProfile
import kotlin.time.TimeSource

internal class SchedulingArm(
    val family: ArmFamily,
    val signals: Set<Signal>,
    val backtrackArm: BacktrackArm? = null,
    val auxiliaryProof: Boolean = false,
    val leads: Boolean = false,
    val continuedShare: Boolean = leads,
    val advance: SearchAdvance? = null,
    val earlyCoreTrial: Boolean = false,
    val retainInitialProofCoverage: Boolean = false,
    val firstWitnessOnly: Boolean = false,
    val startAfterIncumbent: Boolean = false,
    val improvementOnly: Boolean = false,
    val standbyForLp: Boolean = false,
    restartingSearch: Boolean = false,
    val permitsSourceProofs: Boolean = true,
    val acceptsInstructionBudget: Boolean = false,
    constructionNanos: Long = 0L,
    private val restartingSearchProvider: (() -> Boolean)? = null,
    private val constructionNanosProvider: (() -> Long)? = null,
    private val lpTreeProvider: () -> Boolean = { false },
) {
    private val fixedRestartingSearch = restartingSearch
    private val fixedConstructionNanos = constructionNanos
    val restartingSearch: Boolean get() = restartingSearchProvider?.invoke() ?: fixedRestartingSearch
    val lpTree: Boolean get() = lpTreeProvider()
    val constructionNanos: Long get() = constructionNanosProvider?.invoke() ?: fixedConstructionNanos
}

internal class ArmSnapshot(
    val canContinuePreparation: Boolean = false,
    val preparationPending: Boolean = true,
    val bootstrapPending: Boolean = false,
    val hasResumableSearch: Boolean = false,
    val canResumeDecisions: Boolean = false,
    val coreContinuationGrants: Long = 0L,
    val hasResumableHandle: Boolean = hasResumableSearch,
)

// The coordinator owns all three arrays. Policies only see the last published handle state.
internal class SchedulingRoster(
    val workers: List<SchedulingArm>,
    private val snapshots: Array<ArmSnapshot>,
    private val busy: BooleanArray,
    private val retired: BooleanArray,
) {
    operator fun get(arm: Int): ArmSnapshot = snapshots[arm]
    fun busy(arm: Int): Boolean = busy[arm]
    fun retired(arm: Int): Boolean = retired[arm]
    fun free(arm: Int): Boolean = !busy[arm] && !retired[arm]
}

internal class SchedulerSettings(
    val slices: SliceLimits,
    val timeSource: TimeSource.WithComparableMarks,
    val lanes: Int,
    val workScheduled: Boolean,
    val diagnostics: PortfolioDiagnostics? = null,
    val profile: ProblemProfile? = null,
    val phaseRetention: Double = Portfolio.DEFAULT_PHASE_RETENTION,
    val minShares: DoubleArray = doubleArrayOf(),
    val preIncumbentShares: DoubleArray = doubleArrayOf(),
    val reserveBeforeIncumbentOnly: Boolean = false,
    val reserveByNodeBudget: Boolean = false,
    val initialProbeWeights: IntArray = intArrayOf(),
    val incumbentProbeArms: Set<Int> = emptySet(),
    val nodeBudget: NodeBudget? = null,
) {
    val continuationBudget = nodeBudget.takeIf { lanes == 1 && diagnostics == null }
}
