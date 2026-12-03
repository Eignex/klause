package com.eignex.klause.lp

internal class LpDirectionalSamples {
    private var count = 0
    private var latest = 0.0
    private var previous = 0.0
    private var stamp = 0L
    private var previousStamp = 0L

    val gain: Double get() = if (count == REQUIRED) minOf(latest, previous) else latest
    val ceiling: Double get() = if (count == REQUIRED) maxOf(latest, previous) else latest
    val stable: Boolean get() = count == REQUIRED && ceiling <= gain * 2.0
    val observed: Boolean get() = count > 0

    fun add(normalizedGain: Double, stamp: Long) {
        previous = latest
        previousStamp = this.stamp
        latest = normalizedGain
        count = minOf(count + 1, REQUIRED)
        this.stamp = stamp
    }

    fun expire(stamp: Long, maxAge: Long) {
        if (count > 0 && stamp - this.stamp > maxAge) {
            count = 0
            latest = 0.0
            previous = 0.0
        } else if (count == REQUIRED && stamp - previousStamp > maxAge) {
            count = 1
            previous = 0.0
        }
    }

    private companion object {
        const val REQUIRED = 2
    }
}
