package com.eignex.klause.simplex.basis

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.PollStride
import com.eignex.util.collections.IndexedMaxHeap
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.times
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
    val maxBits: Int,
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

// The factors use source arithmetic and indices. L and U have unit diagonals.
internal class RationalBasisFactors private constructor(
    private val rows: IntArray,
    private val columns: IntArray,
    private val lower: Array<BasisTriangle?>,
    private val upper: Array<BasisTriangle?>,
    private val inverseDiagonal: Array<BigFraction>,
    private val fill: Int,
    private val inputBits: Int,
) {
    val dimension: Int get() = rows.size

    fun ordering(): RationalBasisOrder = RationalBasisOrder(rows.copyOf(), columns.copyOf())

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

    private fun solve(rhs: List<BigFraction>, transpose: Boolean, meter: RationalMeter): List<BigFraction> {
        meter.fill(fill)
        meter.bits(inputBits)
        meter.array(dimension)
        meter.array(dimension)
        val arithmetic = BigArithmetic(meter)
        val active = Array(dimension) { i -> meter.visit(rhs[i]) }
        val first = if (transpose) columns else rows
        val second = if (transpose) rows else columns
        val forward = if (transpose) upper else lower
        val backward = if (transpose) lower else upper
        val solution = MutableList(dimension) { BigFraction.ZERO }
        for (k in first.indices) {
            val value = active[first[k]]
            val entries = checkNotNull(forward[k])
            for (i in entries.indices.indices) {
                val coefficient = meter.visit(entries.coefficients[i])
                if (!value.isZero) {
                    val j = entries.indices[i]
                    active[j] = arithmetic.minus(active[j], arithmetic.times(value, coefficient))
                }
            }
            val diagonal = meter.visit(inverseDiagonal[k])
            solution[second[k]] = if (value.isZero || diagonal == BigFraction.ONE) value
            else arithmetic.times(value, diagonal)
        }
        for (k in first.lastIndex downTo 0) {
            meter.step()
            val at = second[k]
            var value = solution[at]
            val entries = checkNotNull(backward[k])
            for (i in entries.indices.indices) {
                val coefficient = meter.visit(entries.coefficients[i])
                val other = solution[entries.indices[i]]
                if (!other.isZero) value = arithmetic.minus(value, arithmetic.times(other, coefficient))
            }
            solution[at] = value
        }
        return solution
    }

    companion object {
        fun factor(
            matrix: List<List<BigFraction>>,
            proposed: RationalBasisOrder? = null,
            limits: RationalBasisLimits = RationalBasisLimits(),
            cancellation: ExecutionControl = ExecutionControl.Never,
        ): RationalBasisBuild = factorResult(limits, cancellation) { meter ->
            val n = matrix.size
            meter.dimension(n)
            val columns = List(n) { ArrayList<Pair<Int, BigFraction>>() }
            for (rowIndex in matrix.indices) {
                val row = matrix[rowIndex]
                meter.step()
                require(row.size == n) { "basis must be square" }
                for (column in row.indices) {
                    val value = row[column]
                    if (!value.isZero) columns[column].add(rowIndex to value)
                }
            }
            val order = proposed?.let { copyOrder(it, n, meter) }
            buildRationalBasis(columns, order, meter)
        }

        internal fun create(
            rows: IntArray,
            columns: IntArray,
            lower: Array<BasisTriangle?>,
            upper: Array<BasisTriangle?>,
            inverseDiagonal: Array<BigFraction>,
            fill: Int,
            inputBits: Int,
        ): RationalBasisFactors = RationalBasisFactors(rows, columns, lower, upper, inverseDiagonal, fill, inputBits)
    }
}

// Columns contain distinct, nonzero entries indexed by source row.
internal fun factorRationalColumns(
    columns: List<List<Pair<Int, BigFraction>>>,
    proposed: RationalBasisOrder? = null,
    limits: RationalBasisLimits = RationalBasisLimits(),
    cancellation: ExecutionControl = ExecutionControl.Never,
): RationalBasisBuild = factorResult(limits, cancellation) { meter ->
    val n = columns.size
    meter.dimension(n)
    val order = proposed?.let { copyOrder(it, n, meter) }
    meter.step(n.toLong())
    buildRationalBasis(columns, order, meter)
}

private fun buildRationalBasis(
    source: List<List<Pair<Int, BigFraction>>>,
    order: RationalBasisOrder?,
    meter: RationalMeter,
): RationalBasisFactors {
    var proposal = order
    while (true) {
        meter.poll()
        meter.builds++
        if (proposal != null) meter.proposedAttempts++
        try {
            return FractionFreeElimination(source, proposal, meter).factor()
        } catch (_: RationalHintFailure) {
            meter.fallbacks++
            proposal = null
        } catch (stop: RationalStop) {
            if (proposal == null || (stop.reason != RationalBasisDecline.BITS &&
                    stop.reason != RationalBasisDecline.FILL)) throw stop
            meter.fallbacks++
            proposal = null
        }
    }
}

private fun factorResult(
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

private class RationalStop(val reason: RationalBasisDecline) : RuntimeException()
private class RationalHintFailure : RuntimeException()
private class RationalRank(val rank: Int) : RuntimeException()

private class RationalMeter(val limits: RationalBasisLimits, private val cancellation: ExecutionControl) {
    private val start = if (limits.time.isFinite()) TimeSource.Monotonic.markNow() else null
    private var work = 0L
    private var allocation = 0L
    private var maxBits = 0
    var builds = 0
    var proposedAttempts = 0
    var fallbacks = 0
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

    // Per-charge checks space out their clock reads; the explicit polls above stay immediate.
    private fun pollIfDue(units: Long = 1L) {
        if (stride.due(units)) poll()
    }

    fun step(units: Long = 1) {
        pollIfDue(units)
        if (units > limits.work - work) throw RationalStop(RationalBasisDecline.WORK)
        work += units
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
    }

    fun bits(bits: Int) {
        pollIfDue()
        if (bits > limits.bits) throw RationalStop(RationalBasisDecline.BITS)
        maxBits = maxOf(maxBits, bits)
    }

    fun arithmetic(bound: Long) {
        step()
        if (bound > limits.bits) throw RationalStop(RationalBasisDecline.BITS)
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
        work, allocation, maxBits, builds, proposedAttempts, fallbacks, restarts = 0,
    )
}

private fun BigFraction.bits(): Int = maxBitLength()

private fun copyOrder(order: RationalBasisOrder, n: Int, meter: RationalMeter): RationalBasisOrder {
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

private class BigArithmetic(private val meter: RationalMeter) {
    fun times(a: BigFraction, b: BigFraction): BigFraction {
        meter.arithmetic(a.bits().toLong() + b.bits())
        return meter.visit(a * b)
    }

    fun minus(a: BigFraction, b: BigFraction): BigFraction {
        meter.arithmetic(a.bits().toLong() + b.bits() + 1)
        return meter.visit(a - b)
    }
}

private class IntegerBasisArithmetic(private val meter: RationalMeter) {
    fun visit(value: BigInt): BigInt {
        meter.bits(value.magnitudeBitLength())
        return value
    }

    fun times(a: BigInt, b: BigInt): BigInt = when {
        a == BIG_ZERO || b == BIG_ZERO -> BIG_ZERO
        a == BIG_ONE -> b
        b == BIG_ONE -> a
        else -> {
            meter.arithmetic(a.magnitudeBitLength().toLong() + b.magnitudeBitLength())
            visit(a * b)
        }
    }

    fun minus(a: BigInt, b: BigInt): BigInt {
        if (b == BIG_ZERO) return a
        meter.arithmetic(maxOf(a.magnitudeBitLength(), b.magnitudeBitLength()).toLong() + 1L)
        return visit(a - b)
    }

    fun exactDivide(a: BigInt, b: BigInt): BigInt = when {
        a == BIG_ZERO || b == BIG_ONE -> a
        a == b -> BIG_ONE
        else -> {
            meter.arithmetic(maxOf(a.magnitudeBitLength(), b.magnitudeBitLength()).toLong())
            visit(a / b)
        }
    }

    fun lcm(a: BigInt, b: BigInt): BigInt {
        if (a == BIG_ONE || a == b) return b
        if (b == BIG_ONE) return a
        return times(exactDivide(a, gcd(a, b)), b)
    }

    fun ratio(a: BigInt, b: BigInt): BigFraction {
        if (a == b) return BigFraction.ONE
        meter.arithmetic(maxOf(a.magnitudeBitLength(), b.magnitudeBitLength()).toLong())
        return meter.visit(BigFraction.of(a, b))
    }

    fun scaledRatio(a: BigInt, b: BigInt, scale: BigFraction, unscale: BigFraction): BigFraction {
        if (scale == unscale) return ratio(a, b)
        val value = ratio(a, b)
        meter.allocate(128L)
        val numerator = arrayOf(value.num, scale.num, unscale.den)
        val denominator = arrayOf(value.den, scale.den, unscale.num)
        // Cancel across all three reduced fractions before multiplying any of their terms.
        for (i in numerator.indices) {
            for (j in denominator.indices) {
                if (i == j) continue
                val common = gcd(numerator[i], denominator[j])
                numerator[i] = exactDivide(numerator[i], common)
                denominator[j] = exactDivide(denominator[j], common)
            }
        }
        return ratio(times(times(numerator[0], numerator[1]), numerator[2]),
            times(times(denominator[0], denominator[1]), denominator[2]))
    }

    fun gcd(a: BigInt, b: BigInt): BigInt {
        if (a == BIG_ONE || b == BIG_ONE) return BIG_ONE
        meter.arithmetic(maxOf(a.magnitudeBitLength(), b.magnitudeBitLength()).toLong())
        return a.gcd(b)
    }
}

private class SchurEntry(val value: BigInt, val epoch: Int)
internal class BasisTriangle(val indices: IntArray, val coefficients: Array<BigFraction>)

// Right-looking Bareiss. A cell's epoch is the number of eliminated pivots when it was stored.
// Leaving untouched cells at that epoch avoids applying the multiplicative update to the whole Schur complement.
private class FractionFreeElimination(
    source: List<List<Pair<Int, BigFraction>>>,
    private val order: RationalBasisOrder?,
    private val meter: RationalMeter,
) {
    private val n = source.size
    private val integer = IntegerBasisArithmetic(meter)
    private val heapDepth = Int.SIZE_BITS - n.countLeadingZeroBits()
    private val rowScale: Array<BigFraction>
    private val rows: Array<MutableIntObjectMap<SchurEntry>?>
    private val columns: Array<IntHashSet?>
    private val rowHighWater: IntArray
    private val columnHighWater: IntArray
    private val activeColumns: IndexedMaxHeap?
    private val pivots: Array<BigInt>
    private var fill = 0
    private var inputBits = 0

    init {
        meter.step(n.toLong())
        meter.allocate(512L + n * 512L)
        rowScale = Array(n) { BigFraction.ONE }
        rows = Array(n) { MutableIntObjectMap(initialCapacity = 1) }
        columns = Array(n) { IntHashSet(initialCapacity = 1) }
        rowHighWater = IntArray(n)
        columnHighWater = IntArray(n)
        activeColumns = if (order == null && n > 0) IndexedMaxHeap(n) else null
        pivots = Array(n + 1) { BIG_ONE }
        clearDenominators(source)
        activeColumns?.let { heap ->
            for (j in columns.indices) {
                meter.step(heapDepth.toLong())
                heap.insert(j, columnKey(checkNotNull(columns[j]).size))
            }
        }
    }

    private fun clearDenominators(source: List<List<Pair<Int, BigFraction>>>) {
        meter.array(n)
        meter.array(n)
        val denominators = Array(n) { BIG_ONE }
        val contents = Array(n) { BIG_ZERO }
        for (column in source) {
            meter.step()
            for ((row, value) in column) {
                meter.visit(value)
                inputBits = maxOf(inputBits, value.maxBitLength())
                denominators[row] = integer.lcm(denominators[row], value.den)
                contents[row] = integer.gcd(contents[row], value.num)
            }
        }
        for (row in rowScale.indices) {
            meter.step()
            // A prime in the LCM cannot divide the cleared row's content: a coefficient with maximal
            // exponent in its denominator has a coprime numerator and no remaining factor of that prime.
            val content = contents[row]
            if (content != BIG_ZERO) rowScale[row] = integer.ratio(denominators[row], content)
        }
        for (column in source.indices) {
            meter.step()
            for ((row, value) in source[column]) {
                val scale = rowScale[row]
                val multiplier = integer.exactDivide(scale.num, value.den)
                val primitive = integer.exactDivide(value.num, scale.den)
                update(row, column, integer.times(primitive, multiplier), 0)
            }
        }
    }

    private fun columnKey(count: Int): Double = if (count == 0) Double.NEGATIVE_INFINITY else -count.toDouble()

    private fun update(row: Int, column: Int, value: BigInt, epoch: Int) {
        meter.step()
        val rowEntries = checkNotNull(rows[row])
        val columnRows = checkNotNull(columns[column])
        val old = rowEntries[column]
        if (value == BIG_ZERO) {
            if (old != null) {
                rowEntries.remove(column)
                columnRows.remove(row)
                fill--
                updateColumn(column, columnRows.size)
            }
        } else {
            meter.allocate(32L)
            if (old == null) {
                if (fill == Int.MAX_VALUE) throw RationalStop(RationalBasisDecline.FILL)
                meter.fill(++fill)
                // Reserve the map/set entries and cumulative table growth before insertion.
                meter.allocate(192L)
                columnRows.add(row)
                updateColumn(column, columnRows.size)
                rowHighWater[row] = maxOf(rowHighWater[row], rowEntries.size + 1)
                columnHighWater[column] = maxOf(columnHighWater[column], columnRows.size)
            }
            rowEntries.put(column, SchurEntry(value, epoch))
        }
    }

    private fun updateColumn(column: Int, size: Int) {
        val heap = activeColumns ?: return
        if (!heap.contains(column)) return
        meter.step(heapDepth.toLong())
        heap.updateKey(column, columnKey(size))
    }

    private fun chooseRow(column: Int, step: Int): Int {
        val columnRows = checkNotNull(columns[column])
        meter.step(1L + 4L * columnHighWater[column])
        var best = -1
        var bestSize = Int.MAX_VALUE
        var bestBits = Int.MAX_VALUE
        columnRows.forEach { row ->
            val entries = checkNotNull(rows[row])
            val bits = entries.getValue(column).value.magnitudeBitLength()
            if (entries.size < bestSize || (entries.size == bestSize &&
                    (bits < bestBits || (bits == bestBits && row < best)))) {
                best = row
                bestSize = entries.size
                bestBits = bits
            }
        }
        if (best < 0) throw RationalRank(step)
        return best
    }

    fun factor(): RationalBasisFactors {
        val rowOrder = IntArray(n)
        val columnOrder = IntArray(n)
        val upper = arrayOfNulls<BasisTriangle>(n)
        val lower = arrayOfNulls<BasisTriangle>(n)
        val inverseDiagonal = Array(n) { BigFraction.ONE }
        for (k in 0 until n) {
            meter.step()
            val column = order?.columns?.get(k) ?: checkNotNull(activeColumns).peekMax()
            val row = order?.rows?.get(k) ?: chooseRow(column, k)
            val rowEntries = checkNotNull(rows[row])
            val pivot = rowEntries[column] ?: throw RationalHintFailure()
            val value = atEpoch(pivot, k)
            rowOrder[k] = row
            columnOrder[k] = column
            activeColumns?.let {
                meter.step(heapDepth.toLong())
                it.remove(column)
            }
            val upperEntries = extractRow(row, column, k)
            val lowerEntries = eliminateColumn(column, upperEntries, value, k)
            // A singleton pivot makes no Schur update and need not scale any future minor.
            pivots[k + 1] = if (upperEntries.isEmpty() || lowerEntries.isEmpty()) pivots[k] else value
            upper[k] = triangle(upperEntries) { _, entry -> integer.ratio(entry, value) }
            // For row scaling S, the source matrix has unit lower factor S^-1 L S.
            lower[k] = triangle(lowerEntries) { i, entry ->
                integer.scaledRatio(entry, value, rowScale[row], rowScale[i])
            }
            inverseDiagonal[k] = integer.scaledRatio(pivots[k], value, rowScale[row], BigFraction.ONE)
        }
        return RationalBasisFactors.create(
            rowOrder, columnOrder, lower, upper, inverseDiagonal, fill, inputBits,
        )
    }

    private fun atEpoch(entry: SchurEntry, epoch: Int): BigInt =
        if (entry.epoch == epoch || pivots[entry.epoch] == pivots[epoch]) entry.value
        else integer.exactDivide(integer.times(entry.value, pivots[epoch]), pivots[entry.epoch])

    private fun extractRow(row: Int, column: Int, epoch: Int): List<Pair<Int, BigInt>> {
        val rowEntries = checkNotNull(rows[row])
        meter.step(1L + 4L * rowHighWater[row])
        meter.allocate(64L + 48L * rowEntries.size)
        val upper = ArrayList<Pair<Int, BigInt>>(rowEntries.size - 1)
        rowEntries.forEach { j, entry ->
            val columnRows = checkNotNull(columns[j])
            columnRows.remove(row)
            if (j != column) {
                upper += j to atEpoch(entry, epoch)
                updateColumn(j, columnRows.size)
            }
        }
        rows[row] = null
        return upper
    }

    private fun eliminateColumn(
        column: Int, upper: List<Pair<Int, BigInt>>, pivot: BigInt, epoch: Int,
    ): List<Pair<Int, BigInt>> {
        val columnRows = checkNotNull(columns[column])
        meter.step(1L + 4L * columnHighWater[column])
        meter.allocate(64L + 48L * columnRows.size)
        val lower = ArrayList<Pair<Int, BigInt>>(columnRows.size)
        columnRows.forEach { row ->
            val rowEntries = checkNotNull(rows[row])
            val below = atEpoch(rowEntries.getValue(column), epoch)
            rowEntries.remove(column)
            lower += row to below
            for ((j, right) in upper) {
                meter.step()
                val old = rowEntries[j]?.let { atEpoch(it, epoch) } ?: BIG_ZERO
                val numerator = integer.minus(integer.times(old, pivot), integer.times(below, right))
                update(row, j, integer.exactDivide(numerator, pivots[epoch]), epoch + 1)
            }
        }
        columns[column] = null
        return lower
    }

    private inline fun triangle(
        entries: List<Pair<Int, BigInt>>,
        coefficient: (Int, BigInt) -> BigFraction,
    ): BasisTriangle {
        meter.step(entries.size.toLong())
        meter.allocate(64L + 16L * entries.size)
        val indices = IntArray(entries.size) { entries[it].first }
        val values = Array(entries.size) { i ->
            val (index, value) = entries[i]
            coefficient(index, value)
        }
        return BasisTriangle(indices, values)
    }
}
