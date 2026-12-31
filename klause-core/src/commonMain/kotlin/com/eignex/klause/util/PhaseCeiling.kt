package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi
import kotlin.concurrent.Volatile
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration

// Stops one phase of a run at end. Time the run spends outside the phase moves the end, so that a phase which
// returns between other work keeps all of its time.
@InternalKlauseApi
class PhaseCeiling(@Volatile private var end: ComparableTimeMark) : ExecutionControl() {
    override val phaseCeiling get() = this

    // Negative once the end has passed.
    val left: Duration get() = -end.elapsedNow()

    override fun isCancelled(): Boolean = end.hasPassedNow()
    override fun deadline(): ComparableTimeMark = end

    fun exclude(elapsed: Duration) {
        if (elapsed > Duration.ZERO) end += elapsed
    }

    // Runs work that belongs to another phase.
    inline fun <T> outside(work: () -> T): T {
        val before = left
        try {
            return work()
        } finally {
            exclude(before - left)
        }
    }
}
