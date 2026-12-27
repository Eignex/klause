package com.eignex.klause.localsearch

import com.eignex.klause.engine.InstructionSlicedSolve
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.withSourceSemantics
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.resources.LS_INSTRUCTIONS_PER_WORK
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl

@Suppress("LongParameterList")
internal class LocalSearchSolveRun(
    private val params: LocalSearchParams,
    private val supported: Boolean,
    private val refutesModel: Boolean,
    private val maxInstructions: Long,
    private var resolvePins: (() -> Assumptions?)?,
    private var openCursor: ((Assumptions) -> Iterator<Sample?>)?,
    sink: SolveStatsSink,
    control: LocalSearchRunControl,
    release: () -> Unit,
    private val semantics: EffectiveSourceSemantics,
) : LocalSearchRun<SolveResult>(sink, control, release), InstructionSlicedSolve {
    private var cursor: Iterator<Sample?>? = null
    private var pinsResolved: Boolean = false
    override fun runScheduledSlice(
        global: ExecutionControl, sliceMillis: Long, sliceInstructions: Long, sliceWork: Long,
        instructionsPerWork: Double,
    ): SolveResult? = executeSlice(global, sliceMillis, sliceInstructions, sliceWork, instructionsPerWork)

    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
        executeSlice(global, sliceMillis, LocalSearchRunControl.instructionAllowance(sliceNodes), sliceNodes)

    override fun runInstructionSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceInstructions: Long,
    ): SolveResult? = executeSlice(global, sliceMillis, sliceInstructions, -1L)

    private fun executeSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceInstructions: Long,
        sliceNodes: Long,
        instructionsPerWork: Double = LS_INSTRUCTIONS_PER_WORK,
    ): SolveResult? = runCatching {
        advance(global, sliceMillis, sliceInstructions, sliceNodes, instructionsPerWork)
    }.getOrElse {
        close()
        throw it
    }

    private fun advance(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceInstructions: Long,
        sliceNodes: Long,
        instructionsPerWork: Double,
    ): SolveResult? {
        verdict?.let { return it }
        checkOpen()
        if (!supported) return unknown(TerminationReason.Unsupported)
        val available = params.nodeBudget?.allowance?.movesLeft() ?: Long.MAX_VALUE
        if (available == 0L) return unknown(TerminationReason.BudgetExhausted)
        control.offer(global, sliceMillis, sliceInstructions, available, sliceNodes, instructionsPerWork)
        if (control.instructions >= control.limit || control.token() || !control.hasSliceAllowance) return null
        if (!pinsResolved) {
            resolvePinsOnce()?.let { return it }
            if (control.token()) return null
        }
        val live = checkNotNull(cursor)
        if (!live.hasNext()) return unknown(TerminationReason.BudgetExhausted)
        val sample = live.next() ?: return if (control.instructions >= maxInstructions) {
            unknown(TerminationReason.BudgetExhausted)
        } else {
            null
        }
        sink.stop()
        return finish(SolveResult.Sat(sample, stats).withSourceSemantics(semantics))
    }

    private fun resolvePinsOnce(): SolveResult? {
        val effective = checkNotNull(resolvePins)()
        pinsResolved = true
        resolvePins = null
        if (effective == null) {
            openCursor = null
            return if (refutesModel) {
                sink.stop()
                finish(SolveResult.Unsat(stats = stats).withSourceSemantics(semantics))
            } else {
                unknown(TerminationReason.Unsupported)
            }
        }
        cursor = checkNotNull(openCursor)(effective)
        openCursor = null
        return null
    }

    private fun unknown(reason: TerminationReason): SolveResult {
        sink.timedOut = reason == TerminationReason.BudgetExhausted
        sink.stop()
        return finish(SolveResult.Unknown(reason, stats).withSourceSemantics(semantics))
    }

    override fun discardCursor() {
        cursor = null
        resolvePins = null
        openCursor = null
    }
}
