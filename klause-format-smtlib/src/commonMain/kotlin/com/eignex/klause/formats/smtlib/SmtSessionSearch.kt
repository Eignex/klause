package com.eignex.klause.formats.smtlib

import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.source.SourceCompletion
import com.eignex.klause.solver.source.SourcePointCompletion
import com.eignex.klause.util.ExecutionControl

// Decides whether the script of [arm] has a model. Any model of a script with an objective answers that too.
internal class SmtSessionSearch(
    arm: SmtSessionArm,
    live: SmtLiveSession,
    params: TheoryParams,
    completion: SourcePointCompletion,
) : SmtSessionWorker<SolveResult>(arm, live, params, completion), ResumableSolve {
    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
        turn(global, sliceMillis, sliceNodes) {
            val state = advance()
            val found = live.model
            if (found != null) {
                when (val extended = complete(found)) {
                    is SourceCompletion.Completed -> SolveResult.Sat(extended.sample, stats)
                    SourceCompletion.Withheld -> unfinished(TerminationReason.RepresentationDeclined)
                    SourceCompletion.Stopped -> if (stop()) unfinished(TerminationReason.Cancelled) else null
                }
            } else {
                when (state) {
                    SmtLiveState.Paused -> paused()
                    SmtLiveState.Declined -> unfinished(TerminationReason.RepresentationDeclined)
                    SmtLiveState.Over -> if (live.isRefuted) SolveResult.Unsat(stats = stats) else stopped()
                }
            }
        }

    override fun unfinished(reason: TerminationReason): SolveResult = SolveResult.Unknown(reason, stats)
}
