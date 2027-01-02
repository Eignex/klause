package com.eignex.klause.localsearch

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.engine.InstructionSliced
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.resources.LS_INSTRUCTIONS_PER_WORK
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.resources.PROPAGATION_WORK_PER_NODE
import com.eignex.klause.solver.resources.RootWorkMeter
import com.eignex.klause.solver.resources.SliceBudget
import com.eignex.klause.solver.resources.instructionAllowance
import com.eignex.klause.solver.resources.pricedInstructions
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.followStopControl
import com.eignex.klause.util.withBoundedPolling
import com.eignex.util.numbers.saturatedAdd
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

@InternalKlauseApi
fun interface LocalSearchCheckpoint : WorkMeter {
    fun shouldPause(moves: Long): Boolean

    override fun charge(units: Long) = Unit
    fun settleMoves(moves: Long) = Unit
    fun settleWork() = Unit
    fun finishPreparation() = Unit

    val inspectionVisits: Long get() = 0L
    val inspectionBudgetExhausted: Boolean get() = false
    val auxiliaryWork: Long get() = 0L
    val repairVisits: Long get() = 0L
    val repairWork: WorkMeter get() = this
}

internal class LocalSearchRunControl(
    private val lifetime: ExecutionControl,
    private val budget: NodeBudget? = null,
) : LocalSearchCheckpoint {
    var preparing = true
        private set
    private var settled = 0L
    private var settledMoves = 0L
    private var completing = false
    var token: ExecutionControl = ExecutionControl.Never
        private set
    var instructions: Long = 0L
        private set
    var limit: Long = Long.MAX_VALUE
        private set
    var finished: Boolean = false
        private set
    private var scoringVisits = 0L
    override var repairVisits: Long = 0L
        private set
    override val inspectionVisits: Long get() = scoringVisits + minOf(repairVisits, Long.MAX_VALUE - scoringVisits)
    override val repairWork = WorkMeter { units ->
        if (units > 0L) repairVisits += minOf(units, Long.MAX_VALUE - repairVisits)
    }
    private val pricedInspections: Long get() = scoringVisits + minOf(
        repairVisits / (BOOLEAN_REPAIR_VISITS_PER_WORK / PROPAGATION_WORK_PER_NODE),
        Long.MAX_VALUE - scoringVisits,
    )
    private var pricedInstructions = 0.0
    private var instructionsPerWork = LS_INSTRUCTIONS_PER_WORK
    private val slice = SliceBudget(
        nodeCount = { pricedInstructions.toLong() },
        lpWork = { 0L },
        propagationWork = { pricedInspections },
    )
    private var sliceGlobal: ExecutionControl = ExecutionControl.Never
    var hasSliceAllowance: Boolean = true
        private set
    private var runEnd = ExecutionControl.Never
    private var slicePause = Cancellation.Never
    val completionStop = followStopControl { runEnd }
    var pendingCompletion: AutoCloseable? = null
    val cancellation: ExecutionControl = followStopControl { token }

    fun pauseCompletion(): Boolean = token() || slicePause()

    fun outOfMoves(): Boolean = budget?.allowance?.movesLeft() == 0L

    val pinsControl: ExecutionControl = object : ExecutionControl() {
        private val meter = object : RootWorkMeter {
            override fun admitsNativeConstruction(problem: Problem, token: ExecutionControl): Boolean {
                val outer = outerAccounting() as? RootWorkMeter ?: return true
                return outer.admitsNativeConstruction(problem, token)
            }

            override fun construction(entries: Long) = forward(entries) { it.construction(entries) }
            override fun propagation(units: Long) = forward(units) { it.propagation(units) }
            override fun charge(units: Long) = forward(units) { it.charge(units) }
        }

        private inline fun forward(units: Long, toRootMeter: (RootWorkMeter) -> Unit) {
            this@LocalSearchRunControl.charge(units)
            when (val outer = outerAccounting()) {
                is RootWorkMeter -> toRootMeter(outer)
                null, this@LocalSearchRunControl -> Unit
                else -> outer.charge(units)
            }
        }

        private fun outerAccounting(): WorkMeter? = sliceGlobal.accounting ?: lifetime.accounting

        override fun isCancelled(): Boolean = token()
        override fun deadline() = token.deadline()
        override val accounting: WorkMeter get() = meter
        override val workScheduled: Boolean get() = token.workScheduled
        override val stopPolling get() = token.stopPolling
    }
    val work: Long get() = slice.spent()
    override val auxiliaryWork: Long get() = pricedInspections / PROPAGATION_WORK_PER_NODE
    override val inspectionBudgetExhausted: Boolean get() = slice.remainingNodes() == 0L
    private val budgetWorkExhausted: Boolean
        get() {
            if (completing) return false
            val left = budget?.decisionsLeft() ?: return false
            val unsettledMoves = pricedInstructions((instructions - settledMoves).coerceAtLeast(0L))
            val unsettledAux = (auxiliaryWork - settled).coerceAtLeast(0L)
            return saturatedAdd(unsettledMoves, unsettledAux) >= left
        }

    override fun charge(units: Long) {
        if (units > 0L) scoringVisits += minOf(units, Long.MAX_VALUE - scoringVisits)
    }

    override fun settleMoves(moves: Long) {
        if (moves > settledMoves) settledMoves = moves
    }

    // Preparation can suspend before the walk has a progress recorder, or be abandoned at that pause.
    override fun settleWork() {
        val total = auxiliaryWork
        if (token.workScheduled) budget?.allowance?.spendWork(total - settled)
        settled = total
    }

    override fun finishPreparation() {
        settleWork()
        preparing = false
    }

    override fun shouldPause(moves: Long): Boolean {
        pricedInstructions += (moves - instructions).coerceAtLeast(0L) / instructionsPerWork
        instructions = moves
        return moves >= limit || inspectionBudgetExhausted || (token.workScheduled && budgetWorkExhausted)
    }

    // Returns the instructions offered.
    fun offer(allowance: SliceAllowance, available: Long): Long {
        completing = false
        val global = allowance.global
        val millis = allowance.millis
        val offered = allowance.instructions ?: instructionAllowance(allowance.nodes)
        slice.noteOverspend()
        instructionsPerWork = allowance.instructionsPerWork ?: LS_INSTRUCTIONS_PER_WORK
        hasSliceAllowance = slice.begin(millis, allowance.nodes)
        sliceGlobal = global
        val base = lifetime.lifetimeCancellation() or global
        runEnd = base
        slicePause = allowance.pause
        val timed = if (millis == Long.MAX_VALUE) base else {
            base or ExecutionControl.until(TimeSource.Monotonic.markNow() + millis.milliseconds)
        }
        val workScheduled = base.workScheduled
        val scheduled = workScheduled && millis == Long.MAX_VALUE
        token = (if (available > 0L && (slice.workBounded || (workScheduled && budget != null))) {
            timed or ExecutionControl {
                ((preparing || scheduled) && inspectionBudgetExhausted) ||
                    (workScheduled && budgetWorkExhausted)
            }
        } else timed).withBoundedPolling()
        limit = instructions + minOf(offered, available, Long.MAX_VALUE - instructions)
        return offered
    }

    fun finishStream() {
        finished = true
    }

    fun allowCompletion() {
        completing = true
        limit = Long.MAX_VALUE
        slice.noteOverspend()
        slice.begin(Long.MAX_VALUE, -1L)
    }
}

internal abstract class LocalSearchRun<V>(
    protected val sink: SolveStatsSink,
    protected val control: LocalSearchRunControl,
    private val release: () -> Unit,
) : InstructionSliced {
    protected var verdict: V? = null
        private set
    protected var closed: Boolean = false
        private set
    override val isDone: Boolean get() = verdict != null
    override val preparationPending: Boolean get() = !isDone && !closed && control.preparing
    override val stats: SolveStats get() = sink.snapshot()
    override val work: Long get() = control.work
    override val auxiliaryWork: Long get() = control.auxiliaryWork

    protected fun finish(result: V): V {
        verdict = result
        discardCursor()
        releaseRun()
        return result
    }

    protected fun checkOpen() {
        check(!closed) { "the local-search handle is closed" }
    }

    protected inline fun closingOnFailure(slice: () -> V?): V? = try {
        runCatching(slice).getOrElse {
            close()
            throw it
        }
    } finally {
        control.settleWork()
    }

    protected abstract fun discardCursor()

    override fun close() {
        if (closed) return
        closed = true
        discardCursor()
        releaseRun()
    }

    private fun releaseRun() {
        try {
            control.pendingCompletion?.close()
        } finally {
            control.pendingCompletion = null
            if (verdict == null) sink.stop()
            release()
        }
    }
}
