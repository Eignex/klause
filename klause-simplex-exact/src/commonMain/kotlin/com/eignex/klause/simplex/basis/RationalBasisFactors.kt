package com.eignex.klause.simplex.basis

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.PollStride
import com.eignex.util.numbers.BigFraction
import kotlin.time.Duration
import kotlin.time.TimeSource

// Orders map pivot positions to source rows/columns. Factory calls copy caller-owned arrays.
@InternalKlauseApi
class RationalBasisOrder(val rows: IntArray, val columns: IntArray)

@InternalKlauseApi
data class RationalBasisLimits(
    // Bounded by funded work, allocation, and cancellation rather than fixed dimension, fill, or bit caps.
    val dimension: Int = Int.MAX_VALUE,
    val work: Long = Long.MAX_VALUE,
    val allocationBytes: Long = Long.MAX_VALUE,
    val fill: Int = Int.MAX_VALUE,
    val bits: Int = Int.MAX_VALUE,
    // Unlimited by default: a clock limit makes whether a certificate stands depend on machine speed and load,
    // which changes the search tree. The deterministic limits bound the work; a caller can still set a time.
    val time: Duration = Duration.INFINITE,
) {
    init {
        require(dimension >= 0 && work >= 0 && allocationBytes >= 0 && fill >= 0 && bits >= 0)
        require(time >= Duration.ZERO)
    }
}

internal enum class RationalBasisDecline { DIMENSION, WORK, MEMORY, FILL, BITS, TIME, CANCELLED }

// Allocation is cumulative modeled reservation, not measured bytes or a process RSS guarantee.
// Work counts visits plus ceil(bitBound/64)^2 per arithmetic operation/conversion.
internal data class RationalBasisStats(
    val work: Long,
    val allocationBytes: Long,
    val peakFill: Int,
    val maxBits: Int,
    val maxIntermediateBits: Long,
    val builds: Int,
    val proposedAttempts: Int,
    val fallbacks: Int,
    val restarts: Int,
)

internal sealed interface RationalBasisBuild {
    val stats: RationalBasisStats
    data class Ready(val factors: RationalBasisFactors, override val stats: RationalBasisStats) : RationalBasisBuild
    data class Singular(val rank: Int, override val stats: RationalBasisStats) : RationalBasisBuild
    data class Declined(val reason: RationalBasisDecline, override val stats: RationalBasisStats) : RationalBasisBuild
}

internal sealed interface RationalBasisSolve {
    val stats: RationalBasisStats
    data class Solved(val values: List<BigFraction>, override val stats: RationalBasisStats) : RationalBasisSolve
    data class Declined(val reason: RationalBasisDecline, override val stats: RationalBasisStats) : RationalBasisSolve
}

internal abstract class RationalBasisFactors {
    abstract val dimension: Int

    abstract fun ordering(): RationalBasisOrder

    fun solve(
        rhs: List<BigFraction>,
        transpose: Boolean = false,
        limits: RationalBasisLimits = RationalBasisLimits(),
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): RationalBasisSolve {
        val meter = RationalMeter(limits, cancellation)
        return try {
            meter.dimension(dimension)
            require(rhs.size == dimension) { "RHS dimension mismatch" }
            val values = solve(rhs, transpose, meter)
            meter.poll()
            RationalBasisSolve.Solved(values, meter.snapshot())
        } catch (stop: RationalStop) {
            RationalBasisSolve.Declined(stop.reason, meter.snapshot())
        }
    }

    protected abstract fun solve(rhs: List<BigFraction>, transpose: Boolean, meter: RationalMeter): List<BigFraction>

    companion object {
        fun factor(
            matrix: List<List<BigFraction>>,
            proposed: RationalBasisOrder? = null,
            limits: RationalBasisLimits = RationalBasisLimits(),
            cancellation: ExecutionControl = ExecutionControl.Never,
        ): RationalBasisBuild = factorResult(limits, cancellation) { meter ->
            val n = matrix.size
            meter.denseDimension(n)
            for (row in matrix) {
                meter.step()
                require(row.size == n) { "basis must be square" }
            }
            val order = proposed?.let { copyOrder(it, n, meter) }
            meter.array(n * n)
            val original = Array(n * n) { i -> meter.visit(matrix[i / n][i % n]) }
            buildDenseRationalBasis(original, n, order, meter)
        }
    }
}

// The permutations move completed L/U portions along with the active Schur complement without copying rows.
private class DenseRationalBasisFactors(
    private val original: Array<BigFraction>,
    private val layout: RationalLayout,
    private val values: Array<BigFraction>,
) : RationalBasisFactors() {
    override val dimension: Int get() = layout.n

    override fun ordering(): RationalBasisOrder = RationalBasisOrder(layout.rows.copyOf(), layout.columns.copyOf())

    override fun solve(rhs: List<BigFraction>, transpose: Boolean, meter: RationalMeter): List<BigFraction> {
        meter.array(dimension)
        val source = Array(dimension) { i -> meter.visit(rhs[i]) }
        // Retained inputs and factors are subject to this solve's limits as well.
        for (value in original) meter.visit(value)
        var fill = 0
        for (value in values) {
            meter.visit(value)
            if (!value.isZero) meter.fill(++fill)
        }
        return solveBig(values, layout, source, transpose, meter)
    }
}

internal fun factorResult(
    limits: RationalBasisLimits,
    cancellation: ExecutionControl,
    build: (RationalMeter) -> RationalBasisFactors,
): RationalBasisBuild {
    val meter = RationalMeter(limits, cancellation)
    return try {
        val factors = build(meter)
        meter.poll()
        RationalBasisBuild.Ready(factors, meter.snapshot())
    } catch (singular: RationalRank) {
        meter.pollResult { RationalBasisBuild.Singular(singular.rank, meter.snapshot()) }
    } catch (stop: RationalStop) {
        RationalBasisBuild.Declined(stop.reason, meter.snapshot())
    }
}

internal fun buildDenseRationalBasis(
    original: Array<BigFraction>,
    n: Int,
    order: RationalBasisOrder?,
    meter: RationalMeter,
): RationalBasisFactors {
    val result = buildBig(original, n, order, meter)
    return DenseRationalBasisFactors(original, result.layout, result.values)
}

internal class RationalStop(val reason: RationalBasisDecline) : RuntimeException()
internal class RationalHintFailure : RuntimeException()
internal class RationalRank(val rank: Int) : RuntimeException()

internal class RationalMeter(val limits: RationalBasisLimits, private val cancellation: ExecutionControl) {
    private val start = if (limits.time.isFinite()) TimeSource.Monotonic.markNow() else null
    private var work = 0L
    private var allocation = 0L
    private var peakFill = 0
    private var maxBits = 0
    private var maxIntermediateBits = 0L
    var builds = 0
    var proposedAttempts = 0
    var fallbacks = 0
    var restarts = 0
    private val stride = PollStride()

    fun poll() {
        if (cancellation()) throw RationalStop(RationalBasisDecline.CANCELLED)
        if (start != null && start.elapsedNow() >= limits.time) throw RationalStop(RationalBasisDecline.TIME)
    }

    fun pollResult(result: () -> RationalBasisBuild): RationalBasisBuild = try {
        poll()
        result()
    } catch (stop: RationalStop) {
        RationalBasisBuild.Declined(stop.reason, snapshot())
    }

    fun dimension(n: Int) {
        poll()
        if (n > limits.dimension) throw RationalStop(RationalBasisDecline.DIMENSION)
    }

    fun denseDimension(n: Int) {
        dimension(n)
        if (n.toLong() * n > Int.MAX_VALUE) throw RationalStop(RationalBasisDecline.DIMENSION)
    }

    // Per-charge checks space out their clock reads; the explicit polls above stay immediate.
    private fun pollIfDue(units: Long = 1L) {
        if (stride.due(units)) poll()
    }

    fun step(units: Long = 1) {
        pollIfDue(units)
        if (units > limits.work - work) throw RationalStop(RationalBasisDecline.WORK)
        work += units
    }

    // The first visit still polls before checking its allowance. No later visit may cross either boundary.
    fun stepBatch(remaining: Int): Int {
        step()
        val extra = stride.takeBeforePoll(minOf(remaining - 1L, limits.work - work).toInt())
        work += extra
        return 1 + extra
    }

    fun allocate(bytes: Long) {
        pollIfDue()
        if (bytes > limits.allocationBytes - allocation) throw RationalStop(RationalBasisDecline.MEMORY)
        allocation += bytes
    }

    fun array(size: Int) {
        step(size.toLong())
        allocate(64L + size * 8L)
    }

    fun fill(count: Int) {
        pollIfDue()
        if (count > limits.fill) throw RationalStop(RationalBasisDecline.FILL)
        peakFill = maxOf(peakFill, count)
    }

    fun bits(bits: Int) {
        pollIfDue()
        if (bits > limits.bits) throw RationalStop(RationalBasisDecline.BITS)
        maxBits = maxOf(maxBits, bits)
    }

    fun arithmetic(bound: Long) {
        step()
        if (bound > limits.bits) throw RationalStop(RationalBasisDecline.BITS)
        maxIntermediateBits = maxOf(maxIntermediateBits, bound)
        val words = (bound + 63) / 64
        step(words * words)
        // Includes result, cross products, normalization/division scratch, and fixed-width scratch.
        // A conservative deterministic allowance; the bignum allocator is not instrumented here.
        allocate(1024L + 64L * bound)
    }

    fun visit(value: BigFraction): BigFraction {
        step()
        bits(value.bits())
        return value
    }

    fun snapshot() = RationalBasisStats(
        work, allocation, peakFill, maxBits, maxIntermediateBits, builds, proposedAttempts, fallbacks, restarts,
    )
}

private fun BigFraction.bits(): Int = maxBitLength()

internal fun copyOrder(order: RationalBasisOrder, n: Int, meter: RationalMeter): RationalBasisOrder {
    require(order.rows.size == n && order.columns.size == n) { "order dimension mismatch" }
    fun copy(source: IntArray): IntArray {
        meter.array(n)
        val seen = BooleanArray(n)
        meter.array(n)
        return IntArray(n) { i ->
            meter.step()
            val value = source[i]
            require(value in 0 until n && !seen[value]) { "order must be a permutation" }
            seen[value] = true
            value
        }
    }
    return RationalBasisOrder(copy(order.rows), copy(order.columns))
}

private class RationalLayout(val n: Int, order: RationalBasisOrder?, meter: RationalMeter) {
    val rows: IntArray
    val columns: IntArray
    private val rowCounts: IntArray
    private val columnCounts: IntArray

    init {
        repeat(4) { meter.array(n) }
        rows = IntArray(n) { order?.rows?.get(it) ?: it }
        columns = IntArray(n) { order?.columns?.get(it) ?: it }
        rowCounts = IntArray(n)
        columnCounts = IntArray(n)
    }

    fun order(): RationalBasisOrder = RationalBasisOrder(rows, columns)
    fun index(i: Int, j: Int): Int = rows[i] * n + columns[j]

    fun pivot(k: Int, proposed: Boolean, meter: RationalMeter, values: Array<BigFraction>) {
        meter.step()
        if (proposed) {
            if (values[index(k, k)].isZero) throw RationalHintFailure()
            return
        }
        for (i in k until n) {
            meter.step()
            rowCounts[i] = 0
            columnCounts[i] = 0
        }
        forEachNonzero(k, meter, values) { i, j ->
            rowCounts[i]++
            columnCounts[j]++
        }
        var bestRow = -1
        var bestColumn = -1
        var bestCost = Long.MAX_VALUE
        // Zero is minimal and ties keep the first pivot. Keep charging the scan at the same poll boundaries.
        forEachNonzero(k, meter, values, needsValues = { bestCost != 0L }) { i, j ->
            val cost = (rowCounts[i] - 1L) * (columnCounts[j] - 1L)
            if (cost < bestCost) {
                bestCost = cost
                bestRow = i
                bestColumn = j
            }
        }
        if (bestRow < 0) throw RationalRank(k)
        meter.step(2)
        val row = rows[k]
        rows[k] = rows[bestRow]
        rows[bestRow] = row
        val column = columns[k]
        columns[k] = columns[bestColumn]
        columns[bestColumn] = column
    }

    private inline fun forEachNonzero(
        k: Int,
        meter: RationalMeter,
        values: Array<BigFraction>,
        needsValues: () -> Boolean = { true },
        visit: (Int, Int) -> Unit,
    ) {
        for (i in k until n) {
            val row = rows[i] * n
            var first = k
            while (first < n) {
                val end = first + meter.stepBatch(n - first)
                if (needsValues()) {
                    for (j in first until end) {
                        if (!values[row + columns[j]].isZero) visit(i, j)
                    }
                }
                first = end
            }
        }
    }
}

internal class BigArithmetic(private val meter: RationalMeter) {
    fun times(a: BigFraction, b: BigFraction): BigFraction {
        meter.arithmetic(a.bits().toLong() + b.bits())
        return meter.visit(a * b)
    }

    fun minus(a: BigFraction, b: BigFraction): BigFraction {
        meter.arithmetic(a.bits().toLong() + b.bits() + 1)
        return meter.visit(a - b)
    }

    fun reciprocal(a: BigFraction): BigFraction {
        meter.arithmetic(a.bits().toLong())
        return meter.visit(a.reciprocal())
    }
}

private class BigRationalLu(val values: Array<BigFraction>, val layout: RationalLayout)

private fun buildBig(
    original: Array<BigFraction>,
    n: Int,
    proposed: RationalBasisOrder?,
    meter: RationalMeter,
): BigRationalLu {
    var order = proposed
    while (true) {
        meter.poll()
        meter.builds++
        if (order != null) meter.proposedAttempts++
        val layout = RationalLayout(n, order, meter)
        val arithmetic = BigArithmetic(meter)
        meter.array(original.size)
        var fill = 0
        val values = Array(original.size) { i ->
            val value = original[i]
            if (!value.isZero) meter.fill(++fill)
            meter.visit(value)
        }
        try {
            for (k in 0 until n) {
                layout.pivot(k, order != null, meter, values)
                val inverse = arithmetic.reciprocal(values[layout.index(k, k)])
                for (i in k + 1 until n) {
                    meter.step()
                    val lower = layout.index(i, k)
                    if (values[lower].isZero) continue
                    val multiplier = arithmetic.times(values[lower], inverse)
                    values[lower] = multiplier
                    for (j in k + 1 until n) {
                        meter.step()
                        val upper = values[layout.index(k, j)]
                        if (upper.isZero) continue
                        val cell = layout.index(i, j)
                        val old = values[cell]
                        val value = arithmetic.minus(old, arithmetic.times(multiplier, upper))
                        val nextFill = fill + (if (old.isZero) 0 else -1) + (if (value.isZero) 0 else 1)
                        meter.fill(nextFill)
                        fill = nextFill
                        values[cell] = value
                    }
                }
            }
            return BigRationalLu(values, layout)
        } catch (_: RationalHintFailure) {
            meter.fallbacks++
            order = null
        }
    }
}

private fun solveBig(
    values: Array<BigFraction>,
    layout: RationalLayout,
    rhs: Array<BigFraction>,
    transpose: Boolean,
    meter: RationalMeter,
): List<BigFraction> {
    val arithmetic = BigArithmetic(meter)
    val n = layout.n
    meter.array(n)
    val x = Array(n) { i ->
        val value = rhs[if (transpose) layout.columns[i] else layout.rows[i]]
        meter.visit(value)
    }
    fun eliminate(i: Int, j: Int) {
        meter.step()
        val entry = values[if (transpose) layout.index(j, i) else layout.index(i, j)]
        if (!entry.isZero && !x[j].isZero) x[i] = arithmetic.minus(x[i], arithmetic.times(entry, x[j]))
    }
    for (i in 0 until n) {
        meter.step()
        for (j in 0 until i) eliminate(i, j)
        if (transpose) x[i] = arithmetic.times(x[i], arithmetic.reciprocal(values[layout.index(i, i)]))
    }
    for (i in n - 1 downTo 0) {
        meter.step()
        for (j in i + 1 until n) eliminate(i, j)
        if (!transpose) x[i] = arithmetic.times(x[i], arithmetic.reciprocal(values[layout.index(i, i)]))
    }
    meter.array(n)
    val result = MutableList(n) { BigFraction.ZERO }
    for (i in 0 until n) {
        meter.step()
        result[if (transpose) layout.rows[i] else layout.columns[i]] = x[i]
    }
    return result
}
