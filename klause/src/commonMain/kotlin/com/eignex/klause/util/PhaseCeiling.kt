package com.eignex.klause.util

import kotlin.time.ComparableTimeMark
import kotlin.time.Duration

// Stops one phase of a run at end. Time the run spends outside the phase moves the end, so that a phase which
// returns between other work keeps all of its time.
internal class PhaseCeiling(private var end: ComparableTimeMark) : ExecutionControl() {
    override val phaseCeiling get() = this

    // Negative once the end has passed.
    val left: Duration get() = -end.elapsedNow()

    override fun isCancelled(): Boolean = end.hasPassedNow()
    override fun deadline(): ComparableTimeMark = end

    fun exclude(elapsed: Duration) {
        if (elapsed > Duration.ZERO) end += elapsed
    }
}
