package com.eignex.klause.portfolio

import com.eignex.klause.solver.ResumableSearch
import com.eignex.klause.solver.SliceWorkAccounting
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl

// Replay can publish the first witness after normal native source verification.
internal fun runSatReplay(
    worker: PortfolioWorker,
    evidence: PortfolioEvidence,
    replay: SatClauseReplay,
    global: ExecutionControl,
): MinimizeResult {
    var handle: ResumableSearch? = null
    var best: MinimizeResult.BestFound? = null
    var stop = false
    val token = global or ExecutionControl { stop }
    try {
        replay.begin(0, 0)
        val search = checkNotNull(worker.newResumableSearch({ Double.POSITIVE_INFINITY }, global))
        handle = search
        for ((index, slice) in replay.slices.withIndex()) {
            if (index != 0) replay.begin(index, search.work)
            val terminal = worker.withPublicationBatch(global) {
                search.runSlice(token, slice.millis, slice.grant) { proposal ->
                    if (!stop) {
                        replay.offered(search.work)
                        val verdict = evidence.witness(worker, proposal.sample, proposal.objective)
                        when (verdict) {
                            is Verification.Accepted -> {
                                replay.checked(1)
                                best = MinimizeResult.BestFound(proposal.sample, proposal.objective,
                                    TerminationReason.BudgetExhausted, semantics = proposal.semantics)
                            }

                            is Verification.Rejected -> replay.checked(2)
                            is Verification.Indeterminate -> replay.checked(3)
                        }
                        stop = true
                    }
                }
            }
            // The preparation wrapper settles repayment after the search callback returns.
            val repaid = (search as? SliceWorkAccounting)?.repaidWork ?: -1L
            if (stop) {
                replay.finishOfferSlice(repaid)
                break
            }
            if (terminal != null || global()) break
            replay.finish(search.work, repaid)
        }
    } catch (_: SatReplayMismatch) {
        best = null
    } finally {
        handle?.close()
    }
    val raw = handle?.stats ?: SolveStats.EMPTY
    val stats = raw.copy(search = raw.search.copy(learning = raw.search.learning + replay.stats()))
    return best?.copy(stats = stats) ?: MinimizeResult.Unknown(TerminationReason.BudgetExhausted, stats)
}
