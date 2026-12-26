package com.eignex.klause.solver.open

import com.eignex.klause.util.ExecutionControl
import kotlin.time.Duration

internal fun TheoryParams.independentShare(parts: Int): TheoryParams {
    require(parts > 0)
    fun Long.share(): Long = if (this == Long.MAX_VALUE || this <= 0L) this else maxOf(1L, this / parts)
    fun Int.share(): Int = if (this == Int.MAX_VALUE || this <= 0) this else maxOf(1, this / parts)
    return copy(
        maxLeaves = maxLeaves.share(),
        openWorkLimit = openWorkLimit.share(),
        maxDecisions = maxDecisions.share(),
        maxFlips = maxFlips.share(),
        alnsIterations = alnsIterations.share(),
        maxInstructions = maxInstructions?.share(),
        sourceLpWorkLimit = sourceLpWorkLimit.share(),
        sourceLpAllocationLimit = sourceLpAllocationLimit.share(),
        sourceLpOperations = sourceLpOperations.share(),
    )
}

internal fun TheoryParams.shortenDeadline(fraction: Double, minSlice: Duration = Duration.ZERO): TheoryParams =
    if (fraction >= 1.0) this else copy(
        cancellation = cancellation.shortenAtLeast(fraction, minSlice),
        timeout = timeout.shortenAtLeast(fraction, minSlice),
    )

private fun ExecutionControl.shortenAtLeast(fraction: Double, minSlice: Duration): ExecutionControl {
    if (minSlice <= Duration.ZERO) return shorten(fraction)
    val end = deadline() ?: return this
    val remaining = -end.elapsedNow()
    if (remaining <= Duration.ZERO || remaining.isInfinite() || remaining <= minSlice) return this
    val slice = maxOf(remaining * fraction, minSlice)
    if (slice >= remaining) return this
    return this or ExecutionControl.until(end - (remaining - slice))
}
