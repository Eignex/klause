package com.eignex.klause.portfolio

import com.eignex.klause.engine.ResumableHandle
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl

// What satisfaction and minimization do differently in one segment, made for the claim it runs. Portfolio.runSegment
// owns the order: it opens or resumes the arm's handle, or runs an arm without one to its end, then calls conclude,
// settling, settled and retiring. The last three run under the run's lock.
internal abstract class PortfolioSegment<H : ResumableHandle, R : Any> {
    // The last result the engine returned, null while its search is only paused. An engine that throws leaves the
    // result it had returned before.
    var result: R? = null
        protected set

    // Handle detached during `settled` for stale-arm reseeding, closed outside `Schedule.lock`.
    var pendingReseedHandle: H? = null
        protected set

    fun takePendingReseedHandle(): H? = pendingReseedHandle.also { pendingReseedHandle = null }

    abstract val resultStats: SolveStats?

    // Whether the result claims to settle the run's question. An arm whose claim cannot be verified is retired.
    abstract val claimsVerdict: Boolean

    // Null when the engine cannot pause.
    abstract fun open(token: ExecutionControl): H?

    // The arm holds its handle, has none because the engine cannot pause, or failed to open one.
    abstract fun opened(handle: H?, failure: Throwable?)

    abstract fun resume(handle: H, millis: Long, opening: Boolean)

    abstract fun runToEnd(token: ExecutionControl)

    // Verifies what the engine returned. Runs outside the lock, since a check can be costly and peers need not wait.
    abstract fun conclude(outcome: SegmentOutcome<H>)

    // The last changes to the claim before its work and credit are recorded.
    abstract fun settling(outcome: SegmentOutcome<H>)

    // Publishes what the segment established. Skipped for a refuted claim.
    abstract fun settled(outcome: SegmentOutcome<H>, stats: SolveStats?)

    abstract fun retiring()
}

internal class SegmentOutcome<H : ResumableHandle>(
    val claim: PortfolioClaim,
    val opening: Boolean,
    val work: Long,
    val handle: H?,
    val failure: Throwable? = null,
    var turnInterrupted: Boolean = false,
) {
    // An engine stopped while it was still opening has spent work without failing.
    val initializationCancelled: Boolean get() = failure is SearchInitializationCancelled
    val failed: Boolean get() = failure != null && !initializationCancelled
    val completed: Boolean get() = failure == null && !turnInterrupted && claim.fault == null
    val stalled: Boolean get() = completed && !claim.improved && claim.acceptedIncumbents == 0L
}
