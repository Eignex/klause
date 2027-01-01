package com.eignex.klause.formats.smtlib

import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.source.SourceCompletion
import com.eignex.klause.solver.source.SourcePoint
import com.eignex.klause.solver.source.SourcePointCompletion
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import kotlin.coroutines.cancellation.CancellationException

// Decides whether the script of [arm] has a model. Any model of a script with an objective answers that too.
internal class SmtSessionSearch(
    private val arm: SmtSessionArm,
    private val live: SmtLiveSession,
    params: TheoryParams,
    completion: SourcePointCompletion,
) : ResumableSolve {
    private val host = SmtSessionHost(live, params, completion)
    private var point: SourcePoint? = null
    private var verdict: SolveResult? = null
    private var closed = false

    override val isDone: Boolean get() = verdict != null

    override val work: Long get() = host.work

    override val stats: SolveStats get() = host.stats

    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
        verdict?.let { return it }
        check(!closed) { "SMT session arm is closed" }
        host.beginSlice(global, sliceMillis, sliceNodes)
        val result = try {
            advance()
        } catch (_: CancellationException) {
            unknown(TerminationReason.Cancelled)
        } catch (_: PolynomialSourceInterrupted) {
            unknown(TerminationReason.Cancelled)
        }
        if (result != null) {
            verdict = result
            close()
        }
        return result
    }

    private fun advance(): SolveResult? {
        point?.let { return complete(it) }
        val state = host.advance()
        live.model?.let { model ->
            val found = arm.pointOf(checkNotNull(live.backend), model)
            point = found
            return complete(found)
        }
        return when (state) {
            SmtLiveState.Paused -> if (host.outOfDecisions) unknown(TerminationReason.BudgetExhausted) else null
            SmtLiveState.Declined -> unknown(TerminationReason.RepresentationDeclined)
            SmtLiveState.Over -> if (live.isRefuted) SolveResult.Unsat(stats = stats)
            else unknown(if (host.stop()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted)
        }
    }

    private fun complete(point: SourcePoint): SolveResult? = when (val extended = host.complete(point)) {
        is SourceCompletion.Completed -> SolveResult.Sat(extended.sample, stats)
        SourceCompletion.Withheld -> unknown(TerminationReason.RepresentationDeclined)
        SourceCompletion.Stopped -> if (host.stop()) unknown(TerminationReason.Cancelled) else null
    }

    private fun unknown(reason: TerminationReason): SolveResult = SolveResult.Unknown(reason, stats)

    override fun close() {
        if (closed) return
        closed = true
        host.close()
    }
}
