package com.eignex.klause.simplex.basis

import com.eignex.klause.util.ExecutionControl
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
    val cells = n.toLong() * n
    meter.step(n.toLong())
    val entries = columns.sumOf { it.size.toLong() }
    if (n < 4 || denseRationalBasis(n, entries)) {
        denseFromColumns(columns, order, meter)
    } else {
        try {
            buildSparseRationalBasis(columns, order, meter)
        } catch (stop: RationalStop) {
            // Determinant growth can exhaust the bit allowance even when small rational factors exist.
            if (stop.reason != RationalBasisDecline.BITS || cells > Int.MAX_VALUE) throw stop
            meter.restarts++
            denseFromColumns(columns, order, meter)
        }
    }
}

internal fun denseRationalBasis(dimension: Int, entries: Long): Boolean =
    2L * entries >= dimension.toLong() * dimension

private fun denseFromColumns(
    columns: List<List<Pair<Int, BigFraction>>>,
    order: RationalBasisOrder?,
    meter: RationalMeter,
): RationalBasisFactors {
    val n = columns.size
    meter.denseDimension(n)
    meter.array(n * n)
    val values = Array(n * n) { BigFraction.ZERO }
    for (column in columns.indices) {
        for ((row, value) in columns[column]) values[row * n + column] = meter.visit(value)
    }
    return buildDenseRationalBasis(values, n, order, meter)
}

private fun buildSparseRationalBasis(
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
private class BasisTriangle(val indices: IntArray, val coefficients: Array<BigFraction>)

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
        activeColumns = if (order == null) IndexedMaxHeap(n) else null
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
                inputBits = maxOf(inputBits, value.num.magnitudeBitLength(), value.den.magnitudeBitLength())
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
        return SparseRationalBasisFactors(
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

// The factors use source arithmetic and indices. L and U have unit diagonals.
private class SparseRationalBasisFactors(
    private val rows: IntArray,
    private val columns: IntArray,
    private val lower: Array<BasisTriangle?>,
    private val upper: Array<BasisTriangle?>,
    private val inverseDiagonal: Array<BigFraction>,
    private val fill: Int,
    private val inputBits: Int,
) : RationalBasisFactors() {
    override val dimension: Int get() = rows.size

    override fun ordering() = RationalBasisOrder(rows.copyOf(), columns.copyOf())

    override fun solve(rhs: List<BigFraction>, transpose: Boolean, meter: RationalMeter): List<BigFraction> {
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
}
