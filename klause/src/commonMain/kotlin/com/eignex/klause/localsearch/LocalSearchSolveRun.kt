package com.eignex.klause.localsearch

import com.eignex.klause.engine.InstructionSlicedSolve
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.withSourceSemantics
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.stats.SolveStatsSink

@Suppress("LongParameterList")
internal class LocalSearchSolveRun(
    private val params: LocalSearchParams,
    private var support: Iterator<Boolean?>?,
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

    override fun runSlice(allowance: SliceAllowance): SolveResult? = closingOnFailure { advance(allowance) }

    private fun advance(allowance: SliceAllowance): SolveResult? {
        verdict?.let { return it }
        checkOpen()
        val available = params.nodeBudget?.allowance?.movesLeft() ?: Long.MAX_VALUE
        if (available == 0L) return unknown(TerminationReason.BudgetExhausted)
        control.offer(allowance, available)
        if (control.instructions >= control.limit || control.token() || !control.hasSliceAllowance) {
            return pauseOrStop()
        }
        support?.let { steps ->
            while (true) {
                val supported = steps.next()
                if (supported != null) {
                    support = null
                    if (!supported) return unknown(TerminationReason.Unsupported)
                    break
                }
                if (control.token()) return pauseOrStop()
            }
            if (control.token()) return pauseOrStop()
        }
        if (!pinsResolved) {
            resolvePinsOnce()?.let { return it }
            if (control.token()) return pauseOrStop()
        }
        val live = checkNotNull(cursor)
        if (!live.hasNext()) return unknown(TerminationReason.BudgetExhausted)
        val sample = live.next() ?: return pauseOrStop() ?: if (control.instructions >= maxInstructions) {
            unknown(TerminationReason.BudgetExhausted)
        } else {
            null
        }
        sink.stop()
        return finish(SolveResult.Sat(sample, stats).withSourceSemantics(semantics))
    }

    private fun pauseOrStop(): SolveResult? =
        if (control.lifetimeStopped) unknown(control.lifetimeReason) else null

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
        sink.timedOut = reason == TerminationReason.BudgetExhausted || reason == TerminationReason.Timeout
        sink.stop()
        return finish(SolveResult.Unknown(reason, stats).withSourceSemantics(semantics))
    }

    override fun discardCursor() {
        cursor = null
        support = null
        resolvePins = null
        openCursor = null
    }
}
