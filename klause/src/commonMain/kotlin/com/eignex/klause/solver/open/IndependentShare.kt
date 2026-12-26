package com.eignex.klause.solver.open

import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import kotlin.time.Duration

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

// Tracks remaining finite allowances across sequential independent blocks so positive limits smaller than the
// component count do not truncate to zero while preserving every solve-wide ceiling.
internal class SharedTheoryBudget(private val base: TheoryParams) {
    private var maxLeaves: Long = base.maxLeaves
    private var openWorkLimit: Long = base.openWorkLimit
    private var maxDecisions: Long = base.maxDecisions
    private var maxFlips: Long = base.maxFlips
    private var alnsIterations: Int = base.alnsIterations
    private var maxInstructions: Long? = base.maxInstructions
    private var sourceLpWorkLimit: Long = base.sourceLpWorkLimit
    private var sourceLpAllocationLimit: Long = base.sourceLpAllocationLimit
    private var sourceLpOperations: Int = base.sourceLpOperations

    fun nextShare(remainingParts: Int): TheoryParams {
        require(remainingParts > 0)
        fun Long.slice(): Long = when {
            this == Long.MAX_VALUE -> Long.MAX_VALUE
            this <= 0L -> 0L
            else -> maxOf(1L, this / remainingParts)
        }
        fun Int.slice(): Int = when {
            this == Int.MAX_VALUE -> Int.MAX_VALUE
            this <= 0 -> 0
            else -> maxOf(1, this / remainingParts)
        }
        return base.copy(
            maxLeaves = maxLeaves.slice(),
            openWorkLimit = openWorkLimit.slice(),
            maxDecisions = maxDecisions.slice(),
            maxFlips = maxFlips.slice(),
            alnsIterations = alnsIterations.slice(),
            maxInstructions = maxInstructions?.slice(),
            sourceLpWorkLimit = sourceLpWorkLimit.slice(),
            sourceLpAllocationLimit = sourceLpAllocationLimit.slice(),
            sourceLpOperations = sourceLpOperations.slice(),
        )
    }

    fun debit(granted: TheoryParams, stats: SolveStats) {
        val open = stats.openTheory
        val lp = stats.smt.sourceLp
        val openDecisions = open.openBoolDecisions + open.openIntDecisions + open.openTheoryDecisions
        val finiteDecisions = stats.search.nodes.sum.toLong().coerceAtLeast(0L)
        maxLeaves = debitLong(maxLeaves, open.openTheoryChecks)
        openWorkLimit = debitLong(openWorkLimit, open.openWork)
        maxDecisions = debitLong(maxDecisions, openDecisions + finiteDecisions)
        maxFlips = debitLong(maxFlips, granted.maxFlips)
        alnsIterations = debitInt(alnsIterations, granted.alnsIterations)
        maxInstructions = maxInstructions?.let { rem -> debitLong(rem, granted.maxInstructions ?: 0L) }
        sourceLpWorkLimit = debitLong(sourceLpWorkLimit, maxOf(lp.modeledWork, granted.sourceLpWorkLimit))
        sourceLpAllocationLimit = debitLong(
            sourceLpAllocationLimit,
            maxOf(lp.modeledAllocation, granted.sourceLpAllocationLimit),
        )
        sourceLpOperations = debitInt(
            sourceLpOperations,
            maxOf(lp.operations.coerceAtMost(Int.MAX_VALUE.toLong()).toInt(), granted.sourceLpOperations),
        )
    }

    private fun debitLong(remaining: Long, spent: Long): Long =
        if (remaining == Long.MAX_VALUE) Long.MAX_VALUE else (remaining - spent.coerceAtLeast(0L)).coerceAtLeast(0L)

    private fun debitInt(remaining: Int, spent: Int): Int =
        if (remaining == Int.MAX_VALUE) Int.MAX_VALUE else (remaining - spent.coerceAtLeast(0)).coerceAtLeast(0)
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
