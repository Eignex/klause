package com.eignex.klause.localsearch

import com.eignex.klause.stats.SolveStatsSink

internal class LocalSearchProgress(
    private val state: LocalSearchState,
    private val params: LocalSearchParams,
    private val warm: WarmState?,
    private val sink: SolveStatsSink?,
    private val checkpoint: LocalSearchCheckpoint? = null,
) {
    private val residuals = if (params.reportResiduals) LocalSearchResidualRecorder() else null
    private var charged = 0L
    private var chargedAux = 0L

    fun observeResidual() {
        residuals?.observe(state)
    }

    fun publishResidual() {
        if (sink != null) sink.ls.bestResidual = residuals?.best
    }

    fun charge(moves: Long) {
        params.nodeBudget?.allowance?.spendMoves(moves - charged)
        charged = moves
        if (params.cancellation.workScheduled && checkpoint != null) {
            val aux = checkpoint.auxiliaryWork
            if (aux > chargedAux) {
                params.nodeBudget?.allowance?.spendWork(aux - chargedAux)
                chargedAux = aux
            }
        }
    }

    fun captureWarm() {
        warm?.captureFrom(state)
    }

    fun satisfaction(moves: Long, restarts: Long, stalls: Long, bestCost: Long, everFeasible: Boolean) {
        observeResidual()
        publishResidual()
        charge(moves)
        if (!everFeasible) {
            sink?.ls?.recordWork(moves = moves, restarts = restarts, stalls = stalls)
            sink?.ls?.recordIncumbent(objective = Double.NaN, violation = bestCost.toDouble(), foundAtMs = -1L)
        }
        captureWarm()
    }

    @Suppress("LongParameterList")
    fun optimization(
        moves: Long,
        restarts: Long,
        stalls: Long,
        bestObjective: Double,
        hasIncumbent: Boolean,
        bestCost: Long,
        foundAtMs: Long,
        checkpoint: LocalSearchCheckpoint?,
    ) {
        val live = checkNotNull(sink)
        observeResidual()
        publishResidual()
        checkpoint?.shouldPause(moves)
        live.ls.recordWork(moves = moves, restarts = restarts, stalls = stalls)
        charge(moves)
        captureWarm()
        live.ls.recordIncumbent(
            objective = bestObjective.takeIf { hasIncumbent } ?: Double.NaN,
            violation = if (hasIncumbent) 0.0 else minOf(bestCost, state.cost).toDouble(),
            foundAtMs = foundAtMs,
        )
    }
}

// Spaces a walk's cancellation polls over its moves.
internal class CancellationWindow(private val sink: SolveStatsSink?) {
    private var countdown = 0
    private var openedMs = 0L

    // Counts one step. The window is tuned on the previous window's cost, so steps that turn expensive would grind out
    // a full window before the next poll; a clock glance every LS_CANCEL_CLOCK_STRIDE steps ends it at the next one.
    fun isDue(): Boolean {
        if (countdown-- <= 0) return true
        if ((countdown and (LS_CANCEL_CLOCK_STRIDE - 1)) == 0 && sink != null &&
            sink.elapsedMs() - openedMs >= LS_CANCEL_CHECK_TARGET_MS * LS_CANCEL_OVERRUN_FACTOR
        ) {
            countdown = 0
        }
        return false
    }

    // The window shrinks toward LS_CANCEL_CHECK_TARGET_MS, so expensive move sources cannot overrun the deadline by
    // more than that.
    fun open() {
        val nowMs = sink?.elapsedMs() ?: 0L
        countdown = (LS_CANCEL_CHECK_INTERVAL * LS_CANCEL_CHECK_TARGET_MS / maxOf(nowMs - openedMs, 1L))
            .coerceIn(1L, LS_CANCEL_CHECK_INTERVAL.toLong()).toInt()
        openedMs = nowMs
    }

    fun expire() {
        countdown = 0
    }
}
