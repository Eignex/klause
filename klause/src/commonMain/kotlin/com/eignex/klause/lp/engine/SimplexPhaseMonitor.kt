package com.eignex.klause.lp.engine

import com.eignex.klause.util.PrimaryWorkerStage
import com.eignex.klause.util.activePrimaryWorkerClock
import kotlin.time.TimeSource

internal abstract class SimplexPhaseMonitor {
    abstract val trace: SimplexProgressTrace?

    abstract fun sample(phase: SimplexPhase, beta: DoubleArray)

    abstract suspend fun checkpoint(progress: SolveProgress)

    inline fun <T> profiled(phase: SimplexProfilePhase, block: () -> T): T {
        val clock = activePrimaryWorkerClock
        if (clock == null || !clock.inFloatingSolve) return profileTrace(phase, block)
        val stage = when (phase) {
            SimplexProfilePhase.SOLVE -> return profileTrace(phase, block)
            SimplexProfilePhase.PRICING -> PrimaryWorkerStage.LP_FLOAT_PRICING
            SimplexProfilePhase.FTRAN -> PrimaryWorkerStage.LP_FLOAT_FTRAN
            SimplexProfilePhase.BTRAN -> PrimaryWorkerStage.LP_FLOAT_BTRAN
            SimplexProfilePhase.UPDATE -> PrimaryWorkerStage.LP_FLOAT_UPDATE
            SimplexProfilePhase.REFACTOR -> PrimaryWorkerStage.LP_FLOAT_REFACTOR
            SimplexProfilePhase.FEASIBILITY_REPAIR -> PrimaryWorkerStage.LP_FLOAT_REPAIR
            SimplexProfilePhase.FEASIBILITY_SCAN -> PrimaryWorkerStage.LP_FLOAT_FEASIBILITY_SCAN
            SimplexProfilePhase.OUTPUT -> PrimaryWorkerStage.LP_FLOAT_OUTPUT
        }
        val parent = clock.enter(stage)
        try {
            return profileTrace(phase, block)
        } finally {
            clock.leave(parent)
        }
    }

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
