package com.eignex.klause.lp.engine

import com.eignex.klause.util.currentWitnessAllocationCounter
import com.eignex.klause.util.monotonicNanos

internal enum class WitnessStage {
    ADMISSION, VECTOR, FIXED_INPUT, RHS, ACTIVITIES, BOUNDS, EXPORT, BASIS, WIDE_POINT, OTHER,
}

internal class WitnessAllocationClock {
    private val counter = currentWitnessAllocationCounter()
    private val times = LongArray(WitnessStage.entries.size)
    private val bytes = LongArray(times.size)
    private var active = WitnessStage.ADMISSION
    private var lastTime = monotonicNanos()
    private var lastBytes = counter?.invoke() ?: -1L
    private var allocationAvailable = lastBytes >= 0L

    fun enter(next: WitnessStage) {
        val now = monotonicNanos()
        val allocated = counter?.invoke() ?: -1L
        times[active.ordinal] += now - lastTime
        if (allocated < lastBytes || allocated < 0L) allocationAvailable = false
        if (allocationAvailable) bytes[active.ordinal] += allocated - lastBytes
        lastTime = now
        lastBytes = allocated
        active = next
    }

    fun report(meter: ReconstructionMeter, decline: ReconstructionDecline?) {
        enter(WitnessStage.OTHER)
        val buckets = WitnessStage.entries.joinToString(",") {
            "${it.name}:${times[it.ordinal]}:${bytes[it.ordinal]}"
        }
        println("WITNESS_ALLOCATION checks=${meter.pointChecks} successes=${meter.pointSuccesses} " +
            "wide=${meter.verificationRestarts} work=${meter.spentWork} decline=${decline ?: "NONE"} " +
            "allocated=$allocationAvailable stages=$buckets")
    }
}
