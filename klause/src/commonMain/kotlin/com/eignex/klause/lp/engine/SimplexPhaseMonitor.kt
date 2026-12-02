package com.eignex.klause.lp.engine

import kotlin.time.TimeSource

internal abstract class SimplexPhaseMonitor {
    abstract val trace: SimplexProgressTrace?
    open val firstPivotBlock: FirstDualPivotBlock? get() = null

    abstract fun sample(phase: SimplexPhase, beta: DoubleArray)

    abstract suspend fun checkpoint(progress: SolveProgress)

    inline fun <T> profiled(phase: SimplexProfilePhase, block: () -> T): T {
        val trace = trace?.takeIf { it.profile }
        val firstPivots = firstPivotBlock?.takeIf { it.active && phase != SimplexProfilePhase.REFACTOR }
        if (trace == null && firstPivots == null) return block()
        val previous = firstPivots?.enter(phase)
        val started = if (trace == null) null else TimeSource.Monotonic.markNow()
        val checkpoints = trace?.checkpointNanos ?: 0L
        try {
            return block()
        } finally {
            if (trace != null && started != null) {
                val elapsed = started.elapsedNow().inWholeNanoseconds - (trace.checkpointNanos - checkpoints)
                trace.recordPhase(phase, maxOf(0L, elapsed))
            }
            if (previous != null) firstPivots?.leave(previous)
        }
    }
}
