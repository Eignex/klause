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
    private var best: MinimizeResult.WithSample? = null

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
        if (control.token() || instructions == 0L) return pauseOrStop()
        if (available == 0L) {
            if (control.preparing) {
                sink.timedOut = true
                sink.stop()
                return finish(MinimizeResult.Unknown(TerminationReason.BudgetExhausted, stats)
                    .withSourceSemantics(semantics))
            }
            // The suspended loop checks its containing allowance before making another move.
            control.allowCompletion()
        } else if (!control.hasSliceAllowance) return null
        val live = checkNotNull(cursor)
        while (live.hasNext()) {
            val result = live.next()?.withSourceSemantics(semantics) ?: return pauseOrStop()
            if (control.finished) return finish(result)
            if (result is MinimizeResult.WithSample) {
                best = result
                onIncumbent(result)
            }
        }
        check(control.finished) { "the local-search stream ended without a verdict" }
        return verdict
    }

    private fun pauseOrStop(): MinimizeResult? =
        if (control.lifetimeStopped) stopOnLifetime() else null

    private fun stopOnLifetime(): MinimizeResult {
        val reason = control.lifetimeReason
        sink.timedOut = reason == TerminationReason.Timeout
        sink.stop()
        val incumbent = best
        val stopped = if (incumbent != null) {
            MinimizeResult.BestFound(incumbent.sample, incumbent.objective, reason, stats)
        } else {
            MinimizeResult.Unknown(reason, stats)
        }
        return finish(stopped.withSourceSemantics(semantics))
    }

    override fun discardCursor() {
        cursor = null
    }
}
