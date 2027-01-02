package com.eignex.klause.solver.resources

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.earlierDeadline
import com.eignex.klause.util.withBoundedPolling
import com.eignex.util.numbers.saturatedAdd
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

// Where a pausable search's current slice ends: after a number of work units or at a wall-clock deadline,
// whichever comes first. A work budget makes the pause point a property of the search rather than of machine load.
// A unit is one search node; LP work costs LP_WORK_PER_NODE, propagation work PROPAGATION_WORK_PER_NODE, and component
// theory work THEORY_WORK_PER_NODE per unit.
@InternalKlauseApi
class SliceBudget(
    private val nodeCount: () -> Long,
    private val lpWork: () -> Long,
    private val propagationWork: () -> Long = { 0L },
    // A containing budget already charges cumulative work and repays overspend for private searches.
    private val ownsWorkDebt: Boolean = true,
    private val lpWorkPerNode: Long = LP_WORK_PER_NODE,
    private val theoryWork: (() -> Long)? = null,
) {
    var deadline: TimeSource.Monotonic.ValueTimeMark? = null
        private set

    private var timeExpired: Cancellation = Cancellation.Never

    var workBounded: Boolean = false
        private set

    var clockHeld = false

    // Relative counters avoid overflowing an absolute node end for a large offered allowance.
    private var nodeStart = 0L
    private var nodeAllowance = 0L
    private var auxiliaryNodes = 0L
    private var settledOverspend = 0L

    // LP work already turned into slice nodes. It runs across slices, so work done between two slices, the root LP
    // included, is charged to the next one.
    private var lpWorkMark: Long = 0L
    private var propagationWorkMark: Long = 0L
    private var theoryWorkMark: Long = 0L

    // Atomic LP setup, factorization and certification can overrun a slice even when numerical iterations yield.
    // Untimed and work-scheduled slices repay the excess from the slices that follow; wall-clock slices pay it on the
    // clock instead of stalling later turns on zero-work repayment.
    private var nodeDebt: Long = 0L
    private var carriesWorkDebt = false

    var repaidWork: Long = 0L
        private set

    // False when debt from earlier slices consumes the whole allowance, so the caller pauses without searching.
    fun begin(
        sliceMillis: Long,
        sliceNodes: Long,
        carryDebt: Boolean = sliceMillis == Long.MAX_VALUE,
    ): Boolean {
        repaidWork = 0L
        if (sliceMillis == Long.MAX_VALUE) {
            deadline = null
            timeExpired = Cancellation.Never
        } else {
            val end = TimeSource.Monotonic.markNow() + sliceMillis.milliseconds
            deadline = end
            timeExpired = Cancellation.until(end)
        }
        workBounded = sliceNodes >= 0L
        carriesWorkDebt = ownsWorkDebt && carryDebt
        nodeStart = nodeCount()
        nodeAllowance = sliceNodes.coerceAtLeast(0L)
        auxiliaryNodes = 0L
        settledOverspend = 0L
        if (!carriesWorkDebt) {
            lpWorkMark = lpWork()
            propagationWorkMark = propagationWork()
            theoryWorkMark = theoryWork?.invoke() ?: 0L
        }
        charge()
        if (!workBounded) return true
        if (!carriesWorkDebt) return remainingNodes() > 0L
        val repaid = minOf(nodeDebt, sliceNodes)
        repaidWork = repaid
        nodeDebt -= repaid
        nodeAllowance -= repaid
        if (remainingNodes() > 0L) return true
        noteOverspend()
        return false
    }

    fun remainingNodes(): Long {
        charge()
        return if (workBounded) (nodeAllowance - sliceSpent()).coerceAtLeast(0L) else -1L
    }

    fun remainingLpWork(reserveNodes: Long = 0L): Long? {
        val nodes = remainingNodes()
        if (nodes < 0L) return null
        val fractional = (lpWork() - lpWorkMark).coerceAtLeast(0L)
        val allowance = (nodes - reserveNodes).coerceIn(0L, Long.MAX_VALUE / lpWorkPerNode) * lpWorkPerNode
        return (allowance - fractional).coerceAtLeast(0L)
    }

    // Nodes plus LP, propagation and theory work, charged or not.
    fun spent(): Long {
        val base = saturatedAdd(
            saturatedAdd(nodeCount(), lpWork() / lpWorkPerNode),
            propagationWork() / PROPAGATION_WORK_PER_NODE,
        )
        val theory = theoryWork ?: return base
        return saturatedAdd(base, theory() / THEORY_WORK_PER_NODE)
    }

    fun expired(): Boolean {
        charge()
        return workExpired() || (!(clockHeld && workBounded) && timeExpired())
    }

    // A preparation step can yield only at its boundary. Let the component finish under global cancellation,
    // then charge everything it did before another step can start.
    fun advancePreparation(step: () -> Boolean): Boolean {
        val bounded = workBounded
        val clock = timeExpired
        workBounded = false
        timeExpired = Cancellation.Never
        val ready = try {
            step()
        } finally {
            workBounded = bounded
            timeExpired = clock
        }
        charge()
        return ready
    }

    // Runs work that no later slice repeats. In a counted slice only work ends it, since a clock would leave a slow
    // machine with a smaller result for the rest of the search. A slice with no work budget keeps its deadline.
    inline fun <T> untilWorkExpires(block: () -> T): T {
        clockHeld = true
        try {
            return block()
        } finally {
            clockHeld = false
        }
    }

    fun workExpired(): Boolean = workBounded && sliceSpent() >= nodeAllowance

    private fun sliceSpent(): Long = saturatedAdd((nodeCount() - nodeStart).coerceAtLeast(0L), auxiliaryNodes)

    // Charges LP and propagation work done since the last charge at a poll or node boundary, so the slice pauses as
    // if it had explored that many nodes and runs stay reproducible.
    fun charge() {
        if (!workBounded) return
        val nodes = (lpWork() - lpWorkMark) / lpWorkPerNode
        auxiliaryNodes = saturatedAdd(auxiliaryNodes, nodes)
        lpWorkMark += nodes * lpWorkPerNode
        val propagationNodes = (propagationWork() - propagationWorkMark) / PROPAGATION_WORK_PER_NODE
        auxiliaryNodes = saturatedAdd(auxiliaryNodes, propagationNodes)
        propagationWorkMark += propagationNodes * PROPAGATION_WORK_PER_NODE
        val theory = theoryWork ?: return
        val theoryNodes = (theory() - theoryWorkMark) / THEORY_WORK_PER_NODE
        auxiliaryNodes = saturatedAdd(auxiliaryNodes, theoryNodes)
        theoryWorkMark += theoryNodes * THEORY_WORK_PER_NODE
    }

    // Carries what the slice spent past its budget, uncharged work included, into the next.
    fun noteOverspend() {
        if (!workBounded) return
        charge()
        if (carriesWorkDebt) {
            val overspend = (sliceSpent() - nodeAllowance).coerceAtLeast(0L)
            nodeDebt = saturatedAdd(nodeDebt, (overspend - settledOverspend).coerceAtLeast(0L))
            settledOverspend = overspend
        }
    }
}

// Dual-token stop control for a slice-pausable search: separates the run-ending global token from the per-slice
// budget and pause boundary, keeping deadlines, work-scheduling, stop-polling and optional accounting coherent.
@Suppress("LongParameterList")
@InternalKlauseApi
class SliceControl(
    private val base: ExecutionControl,
    val budget: SliceBudget,
    val lifetime: ExecutionControl = base.lifetimeCancellation(),
    private val pausable: Boolean = true,
    private val forwardAccounting: Boolean = false,
    private val includeSliceDeadline: Boolean = true,
    private val containingSlice: ExecutionControl = ExecutionControl.Never,
    private val bindGlobal: Boolean = true,
) {
    private var global: ExecutionControl = base
    private var slicePause: ExecutionControl = ExecutionControl.Never
    private var decided = false

    var repaidWork: Long = 0L
        private set

    // Stops the whole run rather than a slice boundary; used by root propagation, cuts and completion handoffs.
    val runEnd: ExecutionControl = control(includeSlice = false)

    // Stops at either run end or slice expiry/pause; handed to the search traversal.
    val sliceEnd: ExecutionControl = control(includeSlice = true)

    fun solveCancelled(): Boolean = if (pausable) global() else base()

    fun pauseReached(): Boolean = slicePause() || containingSlice()

    fun sliceExpired(): Boolean = budget.expired() || pauseReached()

    fun workOrPauseExpired(): Boolean {
        budget.charge()
        return budget.workExpired() || pauseReached()
    }

    fun sliceCancelled(): Boolean = solveCancelled() || (pausable && sliceExpired())

    fun resetRepaidWork() {
        repaidWork = 0L
    }

    fun setGlobal(token: ExecutionControl) {
        global = token
    }

    // Begins an unbounded operation outside slice pacing (rebind, incremental clause addition).
    fun beginUnbounded(token: ExecutionControl) {
        bindGlobal(token)
        budget.begin(Long.MAX_VALUE, -1L)
    }

    // Arms global, pause and budget for one slice. Returns false when pre-paused or debt consumes the grant.
    fun beginSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        pause: Cancellation = Cancellation.Never,
        skipBudget: Boolean = false,
    ): Boolean {
        repaidWork = 0L
        decided = false
        if (pause.isCancelled()) return false
        val pauseControl = if (pause === Cancellation.Never) ExecutionControl.Never else ExecutionControl(pause)
        return arm(global, sliceMillis, sliceNodes, pauseControl, skipBudget)
    }

    // Arms global, turn stop and budget for one turn whose turn stop may carry a deadline.
    fun beginTurn(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        turn: ExecutionControl = ExecutionControl.Never,
        skipBudget: Boolean = false,
    ): Boolean {
        repaidWork = 0L
        decided = false
        return arm(global, sliceMillis, sliceNodes, turn, skipBudget)
    }

    fun clearPause() {
        slicePause = ExecutionControl.Never
    }

    // Decision-boundary pacing: never cuts propagation or theory checks, and always takes at least one decision.
    fun pausesBeforeDecision(): Boolean {
        if (decided && !solveCancelled() && budget.expired()) return true
        decided = true
        return false
    }

    private fun arm(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        pauseControl: ExecutionControl,
        skipBudget: Boolean,
    ): Boolean {
        bindGlobal(global)
        if (!skipBudget) {
            val admitted = budget.begin(
                sliceMillis,
                sliceNodes,
                carryDebt = sliceMillis == Long.MAX_VALUE || sliceEnd.workScheduled,
            )
            repaidWork = budget.repaidWork
            if (!admitted) return false
        }
        slicePause = pauseControl
        return true
    }

    private fun bindGlobal(token: ExecutionControl) {
        val joined = lifetime or token
        global = if (bindGlobal) joined.withBoundedPolling() else joined
    }

    private fun control(includeSlice: Boolean): ExecutionControl = object : ExecutionControl() {
        override fun isCancelled(): Boolean = if (includeSlice) sliceCancelled() else solveCancelled()
        override fun deadline(): ComparableTimeMark? {
            val baseEnd = (if (pausable) global else base).deadline()
            if (!includeSlice || !includeSliceDeadline) return baseEnd
            return earlierDeadline(
                earlierDeadline(baseEnd, budget.deadline),
                earlierDeadline(slicePause.deadline(), containingSlice.deadline()),
            )
        }
        override val accounting get() = if (forwardAccounting) global.accounting else null
        override val admission get() = if (forwardAccounting) admissionFrom(global) else null
        override val workScheduled get() =
            (if (pausable) global.workScheduled || base.workScheduled else base.workScheduled) ||
                (includeSlice && containingSlice.workScheduled)
        override val stopPolling get() =
            (if (pausable) global else base).stopPolling ?: if (includeSlice) containingSlice.stopPolling else null
    }
}
