package com.eignex.klause.portfolio

import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.stats.PortfolioPhase
import com.eignex.klause.util.Cancellation
import kotlin.time.Duration
import kotlin.time.TimeSource

// A whole segment is the arm's share of the entire solve, run on a lane of its own until the run ends.
internal class PortfolioClaim(
    private val runTimeSource: TimeSource.WithComparableMarks,
    val arm: Int,
    val probing: Boolean,
    val sliceMillis: Long,
    val sliceWork: Long,
    val whole: Boolean = false,
    val probeFraction: Double = 1.0,
    val preparationRevisit: Boolean = false,
    val segment: Long = 0L,
    val selectedPhase: PortfolioPhase,
    val decisionStart: Long,
    private val decisionReserve: Long? = null,
    val turnCapped: Boolean = false,
    val initialProbe: Boolean = false,
    val fullSliceWork: Long = sliceWork,
    val fullSliceMillis: Long = sliceMillis,
) {
    // A negative allowance leaves the bound to the run's token.
    val handleNodes: Long get() = if (whole) -1L else sliceWork

    fun decisionPause(nodeBudget: NodeBudget?): Cancellation? {
        val reserve = decisionReserve ?: return null
        val budget = checkNotNull(nodeBudget)
        return Cancellation { budget.decisionsLeft() <= reserve }
    }

    val started = runTimeSource.markNow()

    var indeterminate = false
    var verificationWork = 0L
        private set
    var checkingNanos = 0L
    var closedProof = false
    var acceptedIncumbents = 0L
    val incumbentProgress: Boolean get() = improved || acceptedIncumbents > 0L
    var materializationNanos = 0L
    var initializationNanos = 0L
    var initializationWork = 0L
    var preparationPendingAfter = false
    var includesWorkRepayment = false
    var repaidWork = 0L
    var continuationCeiling = 0L
    var decisionsBefore = 0L

    fun verified(verdict: Verification<*, *>?) {
        if (verdict != null && verificationWork < Long.MAX_VALUE) verificationWork++
        when (verdict) {
            is Verification.Rejected -> fault = "claimed evidence the problem refutes: ${verdict.reason}"
            is Verification.Indeterminate -> indeterminate = true
            else -> Unit
        }
    }

    var hadIncumbent = false
    var preparing = false
    var trialTime = Duration.ZERO
    var improved = false
    var foundFirst = false

    // Why the segment's claim was refuted, when it was; the arm is quarantined as the segment settles.
    var fault: String? = null

    private var nextCheck = runTimeSource.markNow()

    fun checkDue(): Boolean = nextCheck.hasPassedNow()

    // Defers the next check until checking has used no more than CANDIDATE_CHECK_SHARE of the time.
    fun checked(cost: Duration) {
        nextCheck = runTimeSource.markNow() + cost * ((1.0 - CANDIDATE_CHECK_SHARE) / CANDIDATE_CHECK_SHARE)
    }
}
