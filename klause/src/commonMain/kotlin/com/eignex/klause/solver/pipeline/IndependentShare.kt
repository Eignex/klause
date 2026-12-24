package com.eignex.klause.solver.pipeline

internal fun TheoryParams.independentShare(parts: Int): TheoryParams {
    require(parts > 0)
    fun Long.share(): Long = if (this == Long.MAX_VALUE) this else this / parts
    return copy(
        maxLeaves = maxLeaves.share(),
        openWorkLimit = openWorkLimit.share(),
        maxDecisions = maxDecisions.share(),
        maxFlips = maxFlips.share(),
        alnsIterations = if (alnsIterations == Int.MAX_VALUE) Int.MAX_VALUE else alnsIterations / parts,
        maxInstructions = maxInstructions?.share(),
        sourceLpWorkLimit = sourceLpWorkLimit.share(),
        sourceLpAllocationLimit = sourceLpAllocationLimit.share(),
        sourceLpOperations = if (sourceLpOperations == Int.MAX_VALUE) Int.MAX_VALUE else sourceLpOperations / parts,
    )
}

internal fun TheoryParams.shortenDeadline(fraction: Double): TheoryParams =
    if (fraction >= 1.0) this else copy(
        cancellation = cancellation.shorten(fraction),
        timeout = timeout.shorten(fraction),
    )
