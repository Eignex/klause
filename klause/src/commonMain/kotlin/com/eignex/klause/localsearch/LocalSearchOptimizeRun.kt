package com.eignex.klause.localsearch

import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.withSourceSemantics
import com.eignex.klause.stats.SolveStatsSink

internal class LocalSearchOptimizeRun(
    private val params: LocalSearchParams,
    private var cursor: Iterator<MinimizeResult?>?,
    sink: SolveStatsSink,
    control: LocalSearchRunControl,
    release: () -> Unit,
    private val semantics: EffectiveSourceSemantics,
) : LocalSearchRun<MinimizeResult>(sink, control, release), InstructionSlicedSearch {
    private var started = false

    override fun runSlice(
        allowance: SliceAllowance,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = closingOnFailure { advance(allowance, onIncumbent) }

    private fun advance(
        allowance: SliceAllowance,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        verdict?.let { return it }
        checkOpen()
        val available = params.nodeBudget?.allowance?.movesLeft() ?: Long.MAX_VALUE
        val instructions = control.offer(allowance, available)
        if (control.token() || instructions == 0L) return null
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

    override fun discardCursor() {
        cursor = null
    }
}
