package com.eignex.klause.solver.theory
import com.eignex.klause.solver.open.TheoryParams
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

// A solve-wide limit that independent blocks draw down in turn. A positive rest grants every block at least one unit,
// so a limit below the number of blocks does not truncate to zero. Long.MAX_VALUE stays unlimited.
internal class SharedAllowance(limit: Long) {
    var left: Long = limit
        private set

    fun share(parts: Int): Long = when {
        left == Long.MAX_VALUE -> Long.MAX_VALUE
        left <= 0L -> 0L
        else -> maxOf(1L, left / parts)
    }

    fun debit(spent: Long) {
        if (left != Long.MAX_VALUE) left = (left - spent.coerceAtLeast(0L)).coerceAtLeast(0L)
    }
}

// The finite limits of a solve, shared by independent blocks that run one after another.
internal class SharedTheoryBudget(private val base: TheoryParams) {
    private val maxLeaves = SharedAllowance(base.maxLeaves)
    private val openWorkLimit = SharedAllowance(base.openWorkLimit)
    private val maxDecisions = SharedAllowance(base.maxDecisions)
    private val maxFlips = SharedAllowance(base.maxFlips)
    private val alnsIterations = SharedAllowance(base.alnsIterations.widened())
    private val maxInstructions = base.maxInstructions?.let(::SharedAllowance)
    private val sourceLpWorkLimit = SharedAllowance(base.sourceLpWorkLimit)
    private val sourceLpAllocationLimit = SharedAllowance(base.sourceLpAllocationLimit)
    private val sourceLpOperations = SharedAllowance(base.sourceLpOperations.widened())

    fun nextShare(remainingParts: Int): TheoryParams {
        require(remainingParts > 0)
        return base.copy(
            maxLeaves = maxLeaves.share(remainingParts),
            openWorkLimit = openWorkLimit.share(remainingParts),
            maxDecisions = maxDecisions.share(remainingParts),
            maxFlips = maxFlips.share(remainingParts),
            alnsIterations = alnsIterations.share(remainingParts).narrowed(),
            maxInstructions = maxInstructions?.share(remainingParts),
            sourceLpWorkLimit = sourceLpWorkLimit.share(remainingParts),
            sourceLpAllocationLimit = sourceLpAllocationLimit.share(remainingParts),
            sourceLpOperations = sourceLpOperations.share(remainingParts).narrowed(),
        )
    }

    fun debit(granted: TheoryParams, stats: SolveStats) {
        val open = stats.openTheory
        val lp = stats.smt.sourceLp
        val openDecisions = open.openBoolDecisions + open.openIntDecisions + open.openTheoryDecisions
        val finiteDecisions = stats.search.nodes.sum.toLong().coerceAtLeast(0L)
        maxLeaves.debit(open.openTheoryChecks)
        openWorkLimit.debit(open.openWork)
        maxDecisions.debit(openDecisions + finiteDecisions)
        maxFlips.debit(granted.maxFlips)
        alnsIterations.debit(granted.alnsIterations.toLong())
        maxInstructions?.debit(granted.maxInstructions ?: 0L)
        sourceLpWorkLimit.debit(maxOf(lp.modeledWork, granted.sourceLpWorkLimit))
        sourceLpAllocationLimit.debit(maxOf(lp.modeledAllocation, granted.sourceLpAllocationLimit))
        sourceLpOperations.debit(maxOf(lp.operations, granted.sourceLpOperations.toLong()))
    }

    private fun Int.widened(): Long = if (this == Int.MAX_VALUE) Long.MAX_VALUE else toLong()

    private fun Long.narrowed(): Int = coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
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
