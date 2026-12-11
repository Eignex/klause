package com.eignex.klause.lp.engine

import com.eignex.klause.util.PrimaryWorkerStage
import com.eignex.klause.util.measurePrimaryWorkerCost
import kotlin.time.TimeSource

internal abstract class SimplexPhaseMonitor {
    abstract val trace: SimplexProgressTrace?

    abstract fun sample(phase: SimplexPhase, beta: DoubleArray)

    abstract suspend fun checkpoint(progress: SolveProgress)

    inline fun <T> profiled(phase: SimplexProfilePhase, block: () -> T): T {
        val stage = when (phase) {
            SimplexProfilePhase.SOLVE, SimplexProfilePhase.REFACTOR -> return profileTrace(phase, block)
            SimplexProfilePhase.PRICING -> PrimaryWorkerStage.LP_PRICING
            SimplexProfilePhase.FTRAN -> PrimaryWorkerStage.LP_BASIS_FTRAN
            SimplexProfilePhase.BTRAN -> PrimaryWorkerStage.LP_BASIS_BTRAN
            SimplexProfilePhase.UPDATE -> PrimaryWorkerStage.LP_BASIS_UPDATE
            SimplexProfilePhase.FEASIBILITY_REPAIR -> PrimaryWorkerStage.LP_FEASIBILITY_REPAIR
            SimplexProfilePhase.FEASIBILITY_SCAN -> PrimaryWorkerStage.LP_FEASIBILITY_SCAN
            SimplexProfilePhase.OUTPUT -> PrimaryWorkerStage.LP_OUTPUT
        }
        return profiled(phase, stage, block)
    }

    inline fun <T> profiled(phase: SimplexProfilePhase, stage: PrimaryWorkerStage, block: () -> T): T =
        measurePrimaryWorkerCost(stage) { profileTrace(phase, block) }

    private inline fun <T> profileTrace(phase: SimplexProfilePhase, block: () -> T): T {
        val trace = trace?.takeIf { it.profile } ?: return block()
        val started = TimeSource.Monotonic.markNow()
        val checkpoints = trace.checkpointNanos
        try {
            return block()
        } finally {
            val elapsed = started.elapsedNow().inWholeNanoseconds - (trace.checkpointNanos - checkpoints)
            trace.recordPhase(phase, maxOf(0L, elapsed))
        }
    }
}
