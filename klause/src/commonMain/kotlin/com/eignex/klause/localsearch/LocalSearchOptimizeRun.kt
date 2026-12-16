package com.eignex.klause.localsearch

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.solver.InstructionSlicedSearch
import com.eignex.klause.solver.resources.LS_INSTRUCTIONS_PER_WORK
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.withSourceSemantics
import com.eignex.klause.util.ExecutionControl

internal class LocalSearchOptimizeRun(
    private val params: LocalSearchParams,
    private var cursor: Iterator<MinimizeResult?>?,
    sink: SolveStatsSink,
    control: LocalSearchRunControl,
    release: () -> Unit,
    private val semantics: EffectiveSourceSemantics,
) : LocalSearchRun<MinimizeResult>(sink, control, release), InstructionSlicedSearch {
    private var started = false
    private var slices = 0

    override val work: Long get() = control.work
    override val auxiliaryWork: Long get() = control.auxiliaryWork

    override fun runScheduledSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceInstructions: Long,
        sliceWork: Long,
        instructionsPerWork: Double,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = executeSlice(
        global, sliceMillis, sliceInstructions, sliceWork, onIncumbent, instructionsPerWork,
    )

    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = executeSlice(
        global, sliceMillis, LocalSearchRunControl.instructionAllowance(sliceNodes), sliceNodes, onIncumbent,
    )

    override fun runInstructionSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceInstructions: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = executeSlice(global, sliceMillis, sliceInstructions, -1L, onIncumbent)

    private fun executeSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceInstructions: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
        instructionsPerWork: Double = LS_INSTRUCTIONS_PER_WORK,
    ): MinimizeResult? = runCatching {
        advance(global, sliceMillis, sliceInstructions, sliceNodes, onIncumbent, instructionsPerWork)
    }.getOrElse {
        println("% 5378 run=${hashCode()} failure=$it")
        close()
        throw it
    }

    private fun advance(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceInstructions: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
        instructionsPerWork: Double,
    ): MinimizeResult? {
        verdict?.let { return it }
        checkOpen()
        val available = params.nodeBudget?.allowance?.movesLeft() ?: Long.MAX_VALUE
        slices++
        if (slices == 1) println("% 5378 run=${hashCode()} first slice millis=$sliceMillis instructions=$sliceInstructions available=$available")
        control.offer(global, sliceMillis, sliceInstructions, available, sliceNodes, instructionsPerWork)
        if (control.token() || sliceInstructions == 0L) return null
        if (available == 0L) {
            if (!started) {
                sink.timedOut = true
                sink.stop()
                return finish(MinimizeResult.Unknown(TerminationReason.BudgetExhausted, stats)
                    .withSourceSemantics(semantics))
            }
            // The suspended loop checks its containing allowance before making another move.
            control.allowCompletion()
        } else if (!control.hasSliceAllowance) return null
        started = true
        val live = checkNotNull(cursor)
        while (live.hasNext()) {
            val result = live.next()?.withSourceSemantics(semantics) ?: return null
            if (control.finished) return finish(result)
            if (result is MinimizeResult.WithSample) onIncumbent(result)
        }
        check(control.finished) { "the local-search stream ended without a verdict" }
        return verdict
    }

    override fun close() {
        if (!closed) println("% 5378 run=${hashCode()} close slices=$slices moves=${control.instructions} finished=${control.finished} available=${params.nodeBudget?.allowance?.movesLeft()}")
        super<LocalSearchRun>.close()
    }

    override fun discardCursor() {
        cursor = null
    }
}
