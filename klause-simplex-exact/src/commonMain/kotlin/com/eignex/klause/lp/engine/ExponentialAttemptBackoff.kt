package com.eignex.klause.lp.engine

// Exponential backoff for optional certification shortcuts that can enter 100%-decline streaks.
// Allows `threshold` consecutive declines before skipping `initialDelay` calls, doubling up to
// `maxDelay` on each declined re-probe, and resets immediately on any accepted result.
import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
class ExponentialAttemptBackoff(
    private val threshold: Int,
    private val initialDelay: Int,
    private val maxDelay: Int,
) {
    init {
        require(threshold >= 1 && initialDelay >= 1 && maxDelay >= initialDelay)
    }

    private var consecutiveDeclines: Int = 0
    private var skipDelay: Int = 0
    private var skipped: Int = 0

    fun shouldAttempt(): Boolean = skipDelay == 0 || skipped >= skipDelay

    fun recordSkipped() {
        if (skipDelay > 0 && skipped < Int.MAX_VALUE) skipped++
    }

    fun recordAccepted() {
        consecutiveDeclines = 0
        skipDelay = 0
        skipped = 0
    }

    fun recordDeclined() {
        if (skipDelay > 0) {
            skipDelay = if (skipDelay >= maxDelay / 2) maxDelay else skipDelay * 2
            skipped = 0
        } else {
            consecutiveDeclines++
            if (consecutiveDeclines >= threshold) {
                skipDelay = initialDelay
                skipped = 0
            }
        }
    }

    fun reset() = recordAccepted()
}
