package com.eignex.klause.lp

import com.eignex.klause.lp.lattice.LATTICE_WORK_WEIGHT
import com.eignex.klause.lp.lattice.SparseIntRow
import com.eignex.klause.lp.lattice.UnimodularTransform
import com.eignex.klause.lp.lattice.hermiteNormalForm
import com.eignex.klause.lp.lattice.sparseIntRow
import com.eignex.klause.simplex.exact.ExactDoubleBoundedRow
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times

internal class ExactMixedBoundedRow(
    val coefficients: Map<Int, BigFraction>,
    val lower: BigFraction,
    val upper: BigFraction,
    val upperStrict: Boolean = false,
) {
    init {
        require(lower <= upper) { "exact mixed row has crossed bounds" }
    }
}

// The first `realColumns` transformed variables are rational, the rest integral. Integer columns change
// only by a unimodular transform, so the integer lattice is preserved exactly.
internal class ExactMixedEchelonHermite(
    val rows: List<ExactMixedBoundedRow>,
    val realColumns: Int,
    val integerColumns: Int,
    private val transform: ExactMixedTransform,
    private val integerTransform: UnimodularTransform,
) {
    private val bounded = BooleanArray(realColumns + integerColumns).also { bounded ->
        for (row in rows) for ((column, value) in row.coefficients) if (!value.isZero) bounded[column] = true
    }
    private val transformedBySource by lazy(transform::bySource)
    private val inverseRows by lazy {
        val entries = Array(integerColumns) { HashMap<Int, BigInt>() }
        integerTransform.inverse().forEachEntry { row, column, value -> entries[row][column] = value }
        entries.map(::sparseIntRow)
    }

    fun recover(values: List<BigFraction>): List<BigFraction> = transform.recover(values)

    fun transformedIntegerCoefficients(integer: Int): SparseIntRow {
        require(integer in 0 until integerColumns)
        return inverseRows[integer]
    }

    fun boundedColumn(column: Int): Boolean = bounded[column]

    fun transform(row: ExactRationalInequality): ExactRationalInequality {
        val coefficients = HashMap<Int, BigFraction>()
        for (entry in row.columns.indices) {
            val source = row.columns[entry]
            val coefficient = row.coefficients[entry]
            for ((transformed, value) in transformedBySource[source]) {
                val next = (coefficients[transformed] ?: BigFraction.ZERO) + coefficient * value
                if (next.isZero) coefficients.remove(transformed) else coefficients[transformed] = next
            }
        }
        return exactRow(coefficients, row.rhs, row.strict)
    }
}

internal class ExactMixedTriangularBounds(
    val realLower: Array<BigFraction?>,
    val realUpper: Array<BigFraction?>,
    val integerLower: Array<BigInt?>,
    val integerUpper: Array<BigInt?>,
) {
    val inconsistent: Boolean = integerLower.indices.any { index ->
        val lower = integerLower[index]
        val upper = integerUpper[index]
        lower != null && upper != null && lower > upper
    }
}

// Integer pivot columns use inward rounded division, so an empty integer interval is an exact refutation.
// A zero column stays open: it belongs to the extension lane, not the bounded phase.
internal fun exactMixedTriangularBounds(system: ExactMixedEchelonHermite): ExactMixedTriangularBounds {
    val realLower = arrayOfNulls<BigFraction>(system.realColumns)
    val realUpper = arrayOfNulls<BigFraction>(system.realColumns)
    val integerLower = arrayOfNulls<BigInt>(system.integerColumns)
    val integerUpper = arrayOfNulls<BigInt>(system.integerColumns)
    for (row in system.rows) {
        val pivot = row.coefficients.keys.maxOrNull() ?: continue
        var restLower: BigFraction? = BigFraction.ZERO
        var restUpper: BigFraction? = BigFraction.ZERO
        for ((column, coefficient) in row.coefficients) {
            if (column >= pivot) continue
            val (lower, upper) = if (column < system.realColumns) {
                realLower[column] to realUpper[column]
            } else {
                val integer = column - system.realColumns
                integerLower[integer]?.let { BigFraction.of(it, BIG_ONE) } to
                    integerUpper[integer]?.let { BigFraction.of(it, BIG_ONE) }
            }
            val termLower = if (coefficient > BigFraction.ZERO) lower?.times(coefficient) else upper?.times(coefficient)
            val termUpper = if (coefficient > BigFraction.ZERO) upper?.times(coefficient) else lower?.times(coefficient)
            restLower = if (restLower == null || termLower == null) null else restLower + termLower
            restUpper = if (restUpper == null || termUpper == null) null else restUpper + termUpper
        }
        val productLower = restUpper?.let { row.lower - it }
        val productUpper = restLower?.let { row.upper - it }
        val coefficient = checkNotNull(row.coefficients[pivot])
        if (pivot < system.realColumns) {
            val (lower, upper) = divideRange(productLower, productUpper, coefficient)
            realLower[pivot] = lower
            realUpper[pivot] = upper
        } else {
            val (lower, upper) = divideRange(productLower, productUpper, coefficient)
            val integer = pivot - system.realColumns
            integerLower[integer] = lower?.ceilInteger()
            integerUpper[integer] = upper?.floorInteger()
        }
    }
    return ExactMixedTriangularBounds(realLower, realUpper, integerLower, integerUpper)
}

private fun divideRange(
    lower: BigFraction?,
    upper: BigFraction?,
    coefficient: BigFraction,
): Pair<BigFraction?, BigFraction?> = if (coefficient > BigFraction.ZERO) {
    lower?.times(coefficient.reciprocal()) to upper?.times(coefficient.reciprocal())
} else {
    upper?.times(coefficient.reciprocal()) to lower?.times(coefficient.reciprocal())
}

// Rational column operations never mix an integer source column into a real transformed column; adding a
// rational source column to an integer transformed column preserves its integrality. The integer tail is
// row-scaled by positive denominators and reduced to Hermite form by the lattice layer.
internal fun exactMixedEchelonHermite(
    source: List<ExactDoubleBoundedRow>,
    realColumns: Int,
    integerColumns: Int,
    cancellation: ExecutionControl = ExecutionControl.Never,
): ExactMixedEchelonHermite? {
    val columns = realColumns + integerColumns
    val rows = source.mapIndexedTo(ArrayList(source.size)) { id, row ->
        val inequality = row.inequality
        require(row.lower <= inequality.rhs) { "exact mixed row has crossed bounds" }
        val coefficients = HashMap<Int, BigFraction>(inequality.columns.size)
        for (index in inequality.columns.indices) {
            val value = inequality.coefficients[index]
            if (!value.isZero) coefficients[inequality.columns[index]] = value
        }
        MutableMixedRow(id, coefficients, row.lower, inequality.rhs, inequality.strict)
    }
    val transform = ExactMixedTransform(columns)
    val matrix = MixedColumns(rows, columns, transform, cancellation)
    var pivot = 0
    while (pivot < realColumns) {
        if (cancellation()) return null
        var pivotRow = -1
        var pivotColumn = -1
        for (row in pivot until rows.size) {
            val candidate = rows[row].firstColumn(pivot, realColumns)
            if (candidate >= 0) {
                pivotRow = row
                pivotColumn = candidate
                break
            }
        }
        if (pivotRow < 0) break
        rows.swap(pivot, pivotRow)
        matrix.swap(pivot, pivotColumn)
        matrix.scale(pivot, rows[pivot][pivot].reciprocal())
        for (column in rows[pivot].coefficients.keys.sorted()) {
            if (column == pivot) continue
            if (cancellation()) return null
            matrix.addMultiple(column, pivot, rows[pivot][column].negated())
        }
        pivot++
    }

    for (row in rows) row.integerize(realColumns, integerColumns)
    val integerRows = rows.map { row -> row.integerRow(realColumns, integerColumns) }
    val hermite = hermiteNormalForm(integerRows, integerColumns, cancellation) ?: return null
    composeIntegerTransform(transform, hermite.v, realColumns, integerColumns)
    for (index in rows.indices) rows[index].replaceIntegerTail(hermite.h[index], realColumns)
    return ExactMixedEchelonHermite(
        rows.map { row -> ExactMixedBoundedRow(row.coefficients, row.lower, row.upper, row.upperStrict) },
        realColumns,
        integerColumns,
        transform,
        hermite.v,
    )
}

private class MutableMixedRow(
    val id: Int,
    val coefficients: MutableMap<Int, BigFraction>,
    var lower: BigFraction,
    var upper: BigFraction,
    val upperStrict: Boolean,
) {
    operator fun get(column: Int): BigFraction = coefficients[column] ?: BigFraction.ZERO

    operator fun set(column: Int, value: BigFraction) {
        if (value.isZero) coefficients.remove(column) else coefficients[column] = value
    }

    fun firstColumn(from: Int, until: Int): Int {
        var first = -1
        for (column in coefficients.keys) {
            if (column in from until until && (first < 0 || column < first)) first = column
        }
        return first
    }

    fun integerize(realColumns: Int, integerColumns: Int) {
        var denominator = BIG_ONE
        for ((column, value) in coefficients) {
            if (column !in realColumns until realColumns + integerColumns) continue
            denominator = (denominator * value.den) / denominator.gcd(value.den)
        }
        if (denominator == BIG_ONE) return
        val factor = BigFraction.of(denominator, BIG_ONE)
        for ((column, value) in coefficients.toMap()) this[column] = value * factor
        lower *= factor
        upper *= factor
    }

    fun integerRow(realColumns: Int, integerColumns: Int): SparseIntRow {
        val entries = HashMap<Int, BigInt>()
        for ((column, value) in coefficients) {
            if (column !in realColumns until realColumns + integerColumns) continue
            check(value.isInteger) { "integer Hermite tail still has a rational coefficient" }
            entries[column - realColumns] = value.num
        }
        return sparseIntRow(entries)
    }

    fun replaceIntegerTail(row: SparseIntRow, realColumns: Int) {
        coefficients.keys.filter { it >= realColumns }.forEach(coefficients::remove)
        for (index in row.index.indices) {
            coefficients[realColumns + row.index[index]] = BigFraction.of(row.value[index], BIG_ONE)
        }
    }
}

internal class ExactMixedTransform(columns: Int) {
    private var values = Array(columns) { column -> hashMapOf(column to BigFraction.ONE) }

    fun swap(x: Int, y: Int) {
        if (x == y) return
        val value = values[x]
        values[x] = values[y]
        values[y] = value
    }

    fun scale(column: Int, factor: BigFraction) {
        for ((row, value) in values[column].toMap()) values[column][row] = value * factor
    }

    fun addMultiple(target: Int, source: Int, factor: BigFraction) {
        if (target == source || factor.isZero) return
        for ((row, value) in values[source]) {
            val next = (values[target][row] ?: BigFraction.ZERO) + value * factor
            if (next.isZero) values[target].remove(row) else values[target][row] = next
        }
    }

    fun recover(point: List<BigFraction>): List<BigFraction> {
        require(point.size == values.size) { "mixed transform point has wrong width" }
        val result = MutableList(values.size) { BigFraction.ZERO }
        for (column in values.indices) for ((row, value) in values[column]) result[row] += value * point[column]
        return result
    }

    fun column(column: Int): Map<Int, BigFraction> = values[column]

    fun bySource(): List<Map<Int, BigFraction>> {
        val result = List(values.size) { HashMap<Int, BigFraction>() }
        for (column in values.indices) for ((source, value) in values[column]) result[source][column] = value
        return result
    }

    fun replaceColumn(column: Int, value: Map<Int, BigFraction>) {
        values[column] = HashMap(value)
    }
}

private fun <T> MutableList<T>.swap(x: Int, y: Int) {
    if (x == y) return
    val value = this[x]
    this[x] = this[y]
    this[y] = value
}

// A column operation visits only the rows its source column meets, so `support` follows every coefficient change.
private class MixedColumns(
    rows: List<MutableMixedRow>,
    columns: Int,
    private val transform: ExactMixedTransform,
    private val cancellation: ExecutionControl,
) {
    private val byId = rows.toList()
    private val support = Array(columns) { HashSet<Int>() }

    init {
        for (row in byId) for (column in row.coefficients.keys) support[column].add(row.id)
    }

    fun swap(x: Int, y: Int) {
        if (x == y) return
        for (id in support[x] union support[y]) {
            val row = byId[id]
            val left = row[x]
            row[x] = row[y]
            row[y] = left
        }
        val left = support[x]
        support[x] = support[y]
        support[y] = left
        transform.swap(x, y)
    }

    fun scale(column: Int, factor: BigFraction) {
        cancellation.charge(LATTICE_WORK_WEIGHT * support[column].size)
        for (id in support[column]) byId[id][column] *= factor
        transform.scale(column, factor)
    }

    fun addMultiple(target: Int, source: Int, factor: BigFraction) {
        cancellation.charge(LATTICE_WORK_WEIGHT * support[source].size)
        for (id in support[source]) {
            val row = byId[id]
            val next = row[target] + row[source] * factor
            row[target] = next
            if (next.isZero) support[target].remove(id) else support[target].add(id)
        }
        transform.addMultiple(target, source, factor)
    }
}

private fun composeIntegerTransform(
    transform: ExactMixedTransform,
    integer: UnimodularTransform,
    realColumns: Int,
    integerColumns: Int,
) {
    val old = List(integerColumns) { column -> transform.column(realColumns + column) }
    val combined = List(integerColumns) { HashMap<Int, BigFraction>() }
    integer.forEachEntry { source, column, factor ->
        val rational = BigFraction.of(factor, BIG_ONE)
        for ((row, value) in old[source]) {
            val next = (combined[column][row] ?: BigFraction.ZERO) + value * rational
            if (next.isZero) combined[column].remove(row) else combined[column][row] = next
        }
    }
    for (column in 0 until integerColumns) transform.replaceColumn(realColumns + column, combined[column])
}
