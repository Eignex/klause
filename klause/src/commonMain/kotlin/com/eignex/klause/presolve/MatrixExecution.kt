package com.eignex.klause.presolve

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.concurrent.ExecutionScope
import com.eignex.util.concurrent.executionScope
import kotlin.time.ComparableTimeMark
import kotlin.time.TimeSource

// Preparation precedes search. A caller already inside a solve scope lends it for the duration of this pass.
internal class MatrixExecution(private val cores: Int, private val parent: ExecutionScope? = null) {
    fun <T> run(
        control: ExecutionControl,
        tuning: PresolveTuning,
        size: Int,
        body: (MatrixWorkers?) -> T,
    ): T {
        val capacity = minOf(cores, parent?.parallelism ?: cores, tuning.matrixBatchSize, size)
        if (capacity < 2 || control.workScheduled || size < tuning.matrixMinCandidates ||
            control.admission?.quotaOwner !is PresolveBudget ||
            !control.fitsPresolveEntry(tuning.matrixMinCandidates.toLong())
        ) return body(null)
        // A lab cap of one runs the same admitted batches inline on a multi-core allocation.
        val width = minOf(capacity, tuning.matrixWorkers)
        fun dispatch(scope: ExecutionScope): T {
            val workers = MatrixWorkers(scope, width, control, tuning, size)
            return try {
                body(workers)
            } finally {
                control.presolveBudget()?.activeInvocation?.matrixAnalysis = workers.measurements()
            }
        }
        return if (parent == null) executionScope(width, ::dispatch) else dispatch(parent)
    }
}

// A child owns its meter. It never follows the coordinator's stop chain or modifies its polling countdown.
internal class MatrixMeter(
    private val scope: ExecutionScope,
    private val deadline: ComparableTimeMark?,
) : ExecutionControl() {
    var elapsed = 0L
    var units = 0L
    var rows = 0L
    var stopped = false
    override val accounting = WorkMeter { units += it }

    override fun isCancelled(): Boolean {
        stopped = stopped || scope.isCancelled || deadline?.hasPassedNow() == true
        return stopped
    }
}

internal class MatrixWorkers(
    private val scope: ExecutionScope,
    val width: Int,
    private val control: ExecutionControl,
    tuning: PresolveTuning,
    size: Int,
) {
    private var batches = 0L
    private var candidates = 0L
    private var elapsed = 0L
    private var laneTime = 0L
    private var analysisWork = 0L
    var lastWork = 0L
        private set
    private var publication = 0L
    private var publicationStart = TimeSource.Monotonic.markNow()
    private var deferred = 0L

    fun published(serial: Int = 0) {
        deferred += serial
        publication += publicationStart.elapsedNow().inWholeNanoseconds
    }

    fun measurements(): Map<String, Long> = mapOf(
        "Batches" to batches, "Candidates" to candidates - deferred, "Deferred" to deferred,
        "ForkJoinNs" to elapsed, "LaneNs" to laneTime, "Work" to analysisWork, "PublishNs" to publication,
    )

    private val minimum = tuning.matrixMinCandidates
    private val costs = LongArray(minOf(size, tuning.matrixBatchSize))
    private val cuts = IntArray(width + 1)
    private val meters = Array(width) { MatrixMeter(scope, control.deadline()) }
    var interrupted = false
        private set

    // Only the coordinator admits work. No other spender runs until join. Keep one unit for the
    // publication checkpoint, including in an enclosing slice. A short or unfunded tail stays serial.
    fun prefix(start: Int, end: Int, bound: (Int) -> Long): Int {
        if (end - start < minimum) return start
        val available = control.admission?.quotaAvailable ?: return start
        var total = 0L
        var count = 0
        while (count < minOf(end - start, costs.size)) {
            val cost = bound(start + count)
            if (cost >= available - total) break
            total += cost
            costs[count++] = total
        }
        if (count < minimum) return start
        return start + count
    }

    // Split the prefix by cumulative work. Stable ordinals address private scratch and result ranges.
    fun analyze(start: Int, end: Int, action: (Int, Int, Int, MatrixMeter) -> Unit): Boolean {
        val count = end - start
        val lanes = minOf(width, count)
        val total = costs[count - 1]
        var next = 0
        for (i in 1 until lanes) {
            val target = (total / lanes) * i
            next++
            while (next < count - (lanes - i) && costs[next - 1] < target) next++
            cuts[i] = next
        }
        cuts[lanes] = count
        if (control.presolveStoppedImmediately()) {
            interrupted = true
            return false
        }
        val startTime = TimeSource.Monotonic.markNow()
        try {
            scope.forkJoin(lanes) { lane ->
                val meter = meters[lane]
                val mark = TimeSource.Monotonic.markNow()
                if (!meter()) action(lane, start + cuts[lane], start + cuts[lane + 1], meter)
                meter.elapsed = mark.elapsedNow().inWholeNanoseconds
            }
        } finally {
            elapsed += startTime.elapsedNow().inWholeNanoseconds
            batches++
            candidates += count
            var charged = 0L
            for (i in 0 until lanes) {
                val meter = meters[i]
                laneTime += meter.elapsed
                charged += meter.units
                PresolveMatrix.recordRowVisit(control, meter.rows)
                interrupted = interrupted || meter.stopped
                meter.units = 0L
                meter.rows = 0L
            }
            lastWork = charged
            analysisWork += charged
            control.charge(charged)
            check(charged <= total)
        }
        interrupted = control.presolveStoppedImmediately() || interrupted
        publicationStart = TimeSource.Monotonic.markNow()
        return !interrupted
    }
}
