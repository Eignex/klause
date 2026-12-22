package com.eignex.klause.arithmetic.polynomial

import com.eignex.klause.util.ArithmeticExecution
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction

internal class PolynomialInterrupted : RuntimeException()

internal enum class PolynomialResource { DENSE_COEFFICIENTS, MATRIX_CELLS, DEGREE_OVERFLOW }

internal class PolynomialResourceLimit(val resource: PolynomialResource) : RuntimeException()

internal data class PolynomialLimits(
    val maxDenseCoefficients: Int? = 65536,
    private val maxMatrixCells: Long? = AUTOMATIC_MATRIX_CELLS,
) {
    init {
        require(maxDenseCoefficients == null || maxDenseCoefficients > 0)
        require(maxMatrixCells == null || maxMatrixCells == AUTOMATIC_MATRIX_CELLS || maxMatrixCells >= 0)
    }

    val exactMatrixCells: Long? get() = maxMatrixCells.takeUnless { it == AUTOMATIC_MATRIX_CELLS }
    val optionalMatrixCells: Long? get() =
        if (maxMatrixCells == AUTOMATIC_MATRIX_CELLS) OPTIONAL_MATRIX_CELLS else maxMatrixCells

    companion object {
        const val AUTOMATIC_MATRIX_CELLS = -1L
        private const val OPTIONAL_MATRIX_CELLS = 262_144L
    }
}

internal class PolynomialArithmetic(
    cancellation: ExecutionControl = ExecutionControl.Never,
    private val limits: PolynomialLimits = PolynomialLimits(),
) {
    val execution = ArithmeticExecution(cancellation) { throw PolynomialInterrupted() }
    var subresultantObserver: ((Polynomial, Polynomial, Int, Int?) -> Unit)? = null
    var divisionObserver: ((Polynomial, Polynomial) -> Unit)? = null

    fun withControl(control: ExecutionControl): PolynomialArithmetic = PolynomialArithmetic(control, limits)

    fun step() = execution.step()

    fun step(left: BigFraction, right: BigFraction = BigFraction.ZERO) {
        step()
        if (!execution.batching) return
        val leftBits = left.maxBitLength().toLong()
        val rightBits = right.maxBitLength().toLong()
        val bits = leftBits + rightBits
        if (bits > 4096) execution.boundary() else execution.pollingCost((bits / Long.SIZE_BITS).toInt())
    }

    fun checkpoint() = execution.checkpoint()

    fun add(left: Polynomial, right: Polynomial): Polynomial = execution.operation {
        step()
        return@operation Polynomial.of(buildList {
            for (term in left.terms + right.terms) {
                step()
                add(term)
            }
        })
    }

    fun negate(value: Polynomial): Polynomial = scale(value, BigFraction.MINUS_ONE)

    fun subtract(left: Polynomial, right: Polynomial): Polynomial = add(left, negate(right))

    fun scale(value: Polynomial, coefficient: BigFraction): Polynomial = execution.operation {
        step()
        return@operation Polynomial.of(value.terms.map {
            step(it.coefficient, coefficient)
            PolynomialTerm(it.monomial, it.coefficient * coefficient)
        })
    }

    fun multiply(left: Polynomial, right: Polynomial): Polynomial = execution.operation {
        step()
        if (left.isZero || right.isZero) return@operation Polynomial.ZERO
        val merged = HashMap<Monomial, BigFraction>()
        val rightTerms = right.terms
        for (a in left.terms) {
            for (b in rightTerms) accumulateProduct(merged, a, b)
        }
        return@operation productResult(merged)
    }

    private fun product(left: PolynomialTerm, right: PolynomialTerm): PolynomialTerm {
        step(left.coefficient, right.coefficient)
        for (variable in left.monomial.variables) {
            if (right.monomial.exponent(variable) > Int.MAX_VALUE - left.monomial.exponent(variable)) {
                throw PolynomialResourceLimit(PolynomialResource.DEGREE_OVERFLOW)
            }
        }
        return PolynomialTerm(left.monomial.times(right.monomial), left.coefficient * right.coefficient)
    }

    private fun accumulateProduct(
        merged: MutableMap<Monomial, BigFraction>,
        left: PolynomialTerm,
        right: PolynomialTerm,
    ) {
        val term = product(left, right)
        val total = (merged[term.monomial] ?: BigFraction.ZERO) + term.coefficient
        if (total.isZero) merged.remove(term.monomial) else merged[term.monomial] = total
    }

    private fun productResult(merged: Map<Monomial, BigFraction>): Polynomial =
        Polynomial.of(merged.map { (monomial, coefficient) -> PolynomialTerm(monomial, coefficient) })

    fun prepareMultiply(left: Polynomial, right: Polynomial): Iterator<Polynomial?> = execution.iterator(sequence {
        step()
        if (left.isZero || right.isZero) {
            yield(Polynomial.ZERO)
            return@sequence
        }
        val leftTerms = left.terms
        val rightTerms = right.terms
        val merged = mutableMapOf<Monomial, BigFraction>()
        var batch = 0
        for (a in leftTerms) {
            for (b in rightTerms) {
                accumulateProduct(merged, a, b)
                if (++batch == PREPARATION_BATCH) {
                    batch = 0
                    yield(null)
                }
            }
        }
        yield(productResult(merged))
    }.iterator())

    private fun prepareDivision(dividend: Polynomial, divisor: Polynomial): Iterator<Polynomial?> =
        execution.iterator(sequence {
            require(!divisor.isZero)
            divisionObserver?.let { observer -> execution.handoff { observer(dividend, divisor) } }
            val terms = divisor.terms
            scalarQuotient(dividend, terms.singleOrNull())?.let {
                yield(it)
                return@sequence
            }
            val lead = terms.last()
            var remainder = dividend
            var quotient = Polynomial.ZERO
            while (!remainder.isZero) {
                step()
                val term = remainder.terms.last()
                val monomial = requireNotNull(term.monomial.quotient(lead.monomial)) {
                    "nonexact polynomial division"
                }
                val coefficient = term.coefficient * lead.coefficient.reciprocal()
                val next = Polynomial.of(listOf(PolynomialTerm(monomial, coefficient)))
                quotient = add(quotient, next)
                val pending = prepareMultiply(next, divisor)
                var product: Polynomial? = null
                while (product == null) {
                    product = pending.next()
                    if (product == null) yield(null)
                }
                remainder = subtract(remainder, product)
                yield(null)
            }
            yield(quotient)
        }.iterator())

    private fun scalarQuotient(dividend: Polynomial, divisor: PolynomialTerm?): Polynomial? {
        if (divisor == null || divisor.monomial != Monomial.ONE) return null
        if (divisor.coefficient == BigFraction.ONE) {
            step()
            return dividend
        }
        return scale(dividend, divisor.coefficient.reciprocal())
    }

    fun power(value: Polynomial, exponent: Int): Polynomial = execution.operation {
        require(exponent >= 0)
        step()
        if (value.termCount == 1) admitRationalPower(value.terms.single().coefficient, exponent)
        var result = Polynomial.ONE
        var base = value
        var remaining = exponent
        while (remaining != 0) {
            step()
            if (remaining and 1 != 0) result = multiply(result, base)
            remaining = remaining ushr 1
            if (remaining != 0) base = multiply(base, base)
        }
        return@operation result
    }

    fun admitRationalPower(coefficient: BigFraction, exponent: Int) = execution.operation {
        val minimumBits = coefficient.maxBitLength() - 1L
        val resultBits = minimumBits * exponent + 1
        if (resultBits > Int.MAX_VALUE) throw PolynomialResourceLimit(PolynomialResource.DEGREE_OVERFLOW)
        if (resultBits > 4096) execution.advance((resultBits / Long.SIZE_BITS).toInt()) {}
    }

    fun derivative(value: Polynomial, variable: Int): Polynomial = execution.operation {
        step()
        return@operation Polynomial.of(buildList {
            for ((monomial, coefficient) in value.terms) {
                step(coefficient)
                val degree = monomial.exponent(variable)
                if (degree == 0) continue
                val quotient = checkNotNull(monomial.quotient(Monomial.of(mapOf(variable to 1))))
                add(PolynomialTerm(quotient, coefficient * BigFraction.ofLong(degree.toLong())))
            }
        })
    }

    fun coefficients(value: Polynomial, variable: Int): List<Polynomial> = execution.operation {
        step()
        val degree = value.degree(variable)
        if (degree >= DENSE_COEFFICIENT_SLOTS) {
            if (degree == Int.MAX_VALUE) throw PolynomialResourceLimit(PolynomialResource.DENSE_COEFFICIENTS)
            return@operation sparseCoefficients(value, variable, degree + 1)
        }
        val groups = List(denseSize(degree)) {
            step()
            mutableListOf<PolynomialTerm>()
        }
        for ((monomial, coefficient) in value.terms) {
            step()
            groups[monomial.exponent(variable)].add(PolynomialTerm(monomial.without(variable), coefficient))
        }
        return@operation groups.map { Polynomial.of(it) }
    }

    private fun sparseCoefficients(value: Polynomial, variable: Int, slots: Int): List<Polynomial> {
        val groups = MutableIntObjectMap<MutableList<PolynomialTerm>>()
        for ((monomial, coefficient) in value.terms) {
            step()
            val degree = monomial.exponent(variable)
            val terms = groups[degree] ?: ArrayList<PolynomialTerm>().also { groups.put(degree, it) }
            terms.add(PolynomialTerm(monomial.without(variable), coefficient))
        }
        val coefficients = MutableIntObjectMap<Polynomial>()
        groups.forEach { degree, terms ->
            step()
            coefficients.put(degree, Polynomial.of(terms))
        }
        return SparseCoefficients(slots, Polynomial.ZERO, coefficients)
    }

    fun substitute(value: Polynomial, variable: Int, replacement: Polynomial): Polynomial = execution.operation {
        val coefficients = coefficients(value, variable)
        if (coefficients is SparseCoefficients<*>) {
            if (replacement.isZero) return@operation coefficients[0]
            var degree = coefficients.lastIndex
            var result = coefficients[degree]
            for (index in coefficients.storedCount - 2 downTo 0) {
                val next = coefficients.degreeAt(index)
                result = add(multiply(result, power(replacement, degree - next)), coefficients[next])
                degree = next
            }
            return@operation if (degree == 0) result else multiply(result, power(replacement, degree))
        }
        var result = Polynomial.ZERO
        for (coefficient in coefficients.asReversed()) {
            result = add(multiply(result, replacement), coefficient)
        }
        return@operation result
    }

    fun divideExact(dividend: Polynomial, divisor: Polynomial): Polynomial = execution.operation {
        require(!divisor.isZero)
        divisionObserver?.let { observer -> execution.handoff { observer(dividend, divisor) } }
        val terms = divisor.terms
        scalarQuotient(dividend, terms.singleOrNull())?.let { return@operation it }
        val lead = terms.last()
        var remainder = dividend
        var quotient = Polynomial.ZERO
        while (!remainder.isZero) {
            step()
            val term = remainder.terms.last()
            val monomial = requireNotNull(term.monomial.quotient(lead.monomial)) { "nonexact polynomial division" }
            val next = Polynomial.of(listOf(PolynomialTerm(monomial, term.coefficient * lead.coefficient.reciprocal())))
            quotient = add(quotient, next)
            remainder = subtract(remainder, multiply(next, divisor))
        }
        return@operation quotient
    }

    // The first subresultant `leading * x + constant`, as (constant, leading): the common divisor up to a unit
    // wherever the operands share exactly one root and keep their degrees (G. E. Collins, "Subresultants and
    // reduced polynomial remainder sequences", J. ACM 14(1), 1967, https://doi.org/10.1145/321371.321381).
    fun firstSubresultant(left: Polynomial, right: Polynomial, variable: Int): Pair<Polynomial, Polynomial> =
        execution.operation {
            step()
            val a = coefficients(left, variable)
            val b = coefficients(right, variable)
            require(a.lastIndex > 0 && b.lastIndex > 0 && a.lastIndex.toLong() + b.lastIndex > 2)
            return@operation determinant(matrix(a, b, 1, trailing = 0)) to determinant(matrix(a, b, 1))
        }

    // Determinant of the Sylvester matrix.
    fun resultant(left: Polynomial, right: Polynomial, variable: Int): Polynomial = execution.operation {
        step()
        if (left.isZero || right.isZero) return@operation Polynomial.ZERO
        val a = coefficients(left, variable)
        val b = coefficients(right, variable)
        val m = a.lastIndex
        val n = b.lastIndex
        if (m == 0) return@operation power(a[0], n)
        if (n == 0) return@operation power(b[0], m)
        return@operation determinant(matrix(a, b, 0))
    }

    fun prepareResultant(left: Polynomial, right: Polynomial, variable: Int): Iterator<Polynomial?> =
        execution.iterator(sequence {
            step()
            if (left.isZero || right.isZero) {
                yield(Polynomial.ZERO)
                return@sequence
            }
            val a = coefficients(left, variable)
            val b = coefficients(right, variable)
            if (a.lastIndex == 0 || b.lastIndex == 0) {
                yield(if (a.lastIndex == 0) power(a[0], b.lastIndex) else power(b[0], a.lastIndex))
                return@sequence
            }
            val determinant = prepareDeterminant(matrix(a, b, 0))
            while (true) {
                val stage = determinant.next()
                yield(stage)
                if (stage != null) return@sequence
            }
        }.iterator())

    fun principalSubresultants(left: Polynomial, right: Polynomial, variable: Int): List<Polynomial> =
        execution.operation {
            subresultantObserver?.let { observer -> execution.handoff { observer(left, right, variable, null) } }
            step()
            val a = coefficients(left, variable)
            val b = coefficients(right, variable)
            val m = a.lastIndex
            val n = b.lastIndex
            if (m == 1 && n == 1) {
                subresultantObserver?.let { observer -> execution.handoff { observer(left, right, variable, 0) } }
                return@operation listOf(subtract(multiply(a[1], b[0]), multiply(a[0], b[1])))
            }
            val values = ArrayList<Polynomial>()
            for (index in 0 until minOf(m, n)) {
                subresultantObserver?.let { observer -> execution.handoff { observer(left, right, variable, index) } }
                values.add(determinant(matrix(a, b, index)))
            }
            return@operation values
        }

    fun preparePrincipalSubresultants(
        left: Polynomial,
        right: Polynomial,
        variable: Int,
    ): Iterator<List<Polynomial>?> = execution.iterator(sequence {
        subresultantObserver?.let { observer -> execution.handoff { observer(left, right, variable, null) } }
        step()
        val a = coefficients(left, variable)
        val b = coefficients(right, variable)
        val m = a.lastIndex
        val n = b.lastIndex
        if (m == 1 && n == 1) {
            subresultantObserver?.let { observer -> execution.handoff { observer(left, right, variable, 0) } }
            val first = prepareMultiply(a[1], b[0])
            var ad: Polynomial? = null
            while (ad == null) {
                ad = first.next()
                if (ad == null) yield(null)
            }
            val second = prepareMultiply(a[0], b[1])
            var bc: Polynomial? = null
            while (bc == null) {
                bc = second.next()
                if (bc == null) yield(null)
            }
            yield(listOf(subtract(ad, bc)))
            return@sequence
        }
        val result = ArrayList<Polynomial>()
        for (index in 0 until minOf(m, n)) {
            subresultantObserver?.let { observer -> execution.handoff { observer(left, right, variable, index) } }
            val matrix = matrix(a, b, index)
            val pending = prepareDeterminant(matrix)
            var determinant: Polynomial? = null
            while (determinant == null) {
                determinant = pending.next()
                if (determinant == null) yield(null)
            }
            result += determinant
        }
        yield(result.toList())
    }.iterator())

    private fun prepareDeterminant(matrix: PolynomialEliminationMatrix): Iterator<Polynomial?> =
        execution.iterator(sequence {
            var previous = Polynomial.ONE
            var negative = false
            for (column in 0 until matrix.lastIndex) {
                step()
                val pivotRow = pivotRow(matrix, column)
                if (pivotRow == null) {
                    yield(Polynomial.ZERO)
                    return@sequence
                }
                if (pivotRow != column) {
                    matrix.swap(column, pivotRow)
                    negative = !negative
                }
                val pivot = matrix[column, column]
                val unchanged = matrix.implicit && pivot == previous
                for (row in column + 1..matrix.lastIndex) {
                    val eliminated = matrix[row, column]
                    matrix.retireColumnEntry(row, column)
                    if (matrix.implicit) {
                        step()
                        if ((row - column) % PREPARATION_BATCH == 0) yield(null)
                        if (unchanged && eliminated.isZero) continue
                    }
                    for (entry in column + 1..matrix.lastIndex) {
                        val left = prepareMultiply(pivot, matrix[row, entry])
                        var a: Polynomial? = null
                        while (a == null) {
                            a = left.next()
                            if (a == null) yield(null)
                        }
                        val right = prepareMultiply(eliminated, matrix[column, entry])
                        var b: Polynomial? = null
                        while (b == null) {
                            b = right.next()
                            if (b == null) yield(null)
                        }
                        val division = prepareDivision(subtract(a, b), previous)
                        var value: Polynomial? = null
                        while (value == null) {
                            value = division.next()
                            if (value == null) yield(null)
                        }
                        matrix[row, entry] = value
                        yield(null)
                    }
                }
                matrix.retireRow(column)
                previous = pivot
            }
            val result = matrix[matrix.lastIndex, matrix.lastIndex]
            yield(if (negative) negate(result) else result)
        }.iterator())

    fun denseSize(degree: Int): Int = execution.operation {
        execution.boundary()
        step()
        val maximum = limits.maxDenseCoefficients ?: Int.MAX_VALUE
        if (degree >= maximum) throw PolynomialResourceLimit(PolynomialResource.DENSE_COEFFICIENTS)
        return@operation degree + 1
    }

    fun matrixCells(rows: Long, columns: Long) =
        checkMatrixCells(rows, columns, limits.optionalMatrixCells ?: Long.MAX_VALUE)

    private fun checkMatrixCells(rows: Long, columns: Long, maximum: Long) = execution.operation {
        execution.boundary()
        require(rows >= 0 && columns >= 0)
        step()
        if (rows > Int.MAX_VALUE || columns > Int.MAX_VALUE ||
            (columns != 0L && rows > maximum / columns)
        ) {
            throw PolynomialResourceLimit(PolynomialResource.MATRIX_CELLS)
        }
    }

    // `trailing` is the power whose coefficients fill the last column; `index` itself gives the principal one.
    private fun matrix(
        a: List<Polynomial>,
        b: List<Polynomial>,
        index: Int,
        trailing: Int = index,
    ): PolynomialEliminationMatrix {
        val size = a.lastIndex.toLong() + b.lastIndex - 2L * index
        checkMatrixCells(size, size, limits.exactMatrixCells ?: Long.MAX_VALUE)
        val initial = SylvesterEntries(a, b, index, trailing)
        val dimension = size.toInt()
        val dense = if (dimension > DENSE_MATRIX_SIDE) null else Array(dimension) { row ->
            step()
            Array(dimension) { Polynomial.ZERO }.also { initial.copyRow(row, it, ::step) }
        }
        return PolynomialEliminationMatrix(dimension, initial, dense)
    }

    private fun pivotRow(matrix: PolynomialEliminationMatrix, column: Int): Int? {
        for (row in column..matrix.lastIndex) {
            if (matrix.implicit) step()
            if (!matrix[row, column].isZero) return row
        }
        return null
    }

    // Fraction-free Bareiss elimination: each update divides exactly by the previous pivot
    // (E. H. Bareiss, "Sylvester's identity and multistep integer-preserving Gaussian elimination",
    // Math. Comp. 22(103), 1968, https://doi.org/10.1090/S0025-5718-1968-0226829-0).
    private fun determinant(matrix: PolynomialEliminationMatrix): Polynomial {
        var previous = Polynomial.ONE
        var negative = false
        for (column in 0 until matrix.lastIndex) {
            step()
            val pivotRow = pivotRow(matrix, column)
                ?: return Polynomial.ZERO
            if (pivotRow != column) {
                matrix.swap(column, pivotRow)
                negative = !negative
            }
            val pivot = matrix[column, column]
            val unchanged = matrix.implicit && pivot == previous
            for (row in column + 1..matrix.lastIndex) {
                val eliminated = matrix[row, column]
                matrix.retireColumnEntry(row, column)
                if (matrix.implicit) {
                    step()
                    if (unchanged && eliminated.isZero) continue
                }
                for (entry in column + 1..matrix.lastIndex) {
                    val numerator = subtract(
                        multiply(pivot, matrix[row, entry]),
                        multiply(eliminated, matrix[column, entry]),
                    )
                    matrix[row, entry] = divideExact(numerator, previous)
                }
            }
            matrix.retireRow(column)
            previous = pivot
        }
        val result = matrix[matrix.lastIndex, matrix.lastIndex]
        return if (negative) negate(result) else result
    }
}

private class SylvesterEntries(
    private val left: List<Polynomial>,
    private val right: List<Polynomial>,
    index: Int,
    trailing: Int,
) {
    private val leftRows = right.lastIndex - index
    private val lastColumn = left.lastIndex + right.lastIndex - 2 * index - 1
    private val lastColumnShift = index - trailing

    operator fun get(row: Int, column: Int): Polynomial {
        val coefficients = if (row < leftRows) left else right
        val shift = if (row < leftRows) row else row - leftRows
        val offset = column - shift + if (column == lastColumn) lastColumnShift else 0
        return if (offset in coefficients.indices) coefficients[coefficients.lastIndex - offset] else Polynomial.ZERO
    }

    fun copyRow(row: Int, target: Array<Polynomial>, step: () -> Unit) {
        copyShiftedRow(row, target, step)
        if (lastColumnShift != 0) target[lastColumn] = this[row, lastColumn]
    }

    private fun copyShiftedRow(row: Int, target: Array<Polynomial>, step: () -> Unit) {
        val coefficients = if (row < leftRows) left else right
        val shift = if (row < leftRows) row else row - leftRows
        if (coefficients is SparseCoefficients<*>) {
            for (column in 0 until minOf(coefficients.size, target.size - shift)) {
                step()
                target[shift + column] = coefficients[coefficients.lastIndex - column]
            }
            return
        }
        for (column in coefficients.indices) {
            step()
            if (column < target.size - shift) target[shift + column] = coefficients[coefficients.lastIndex - column]
        }
    }
}

// Large Sylvester layouts borrow their shifted coefficient rows. Only elimination changes need storage.
private class PolynomialEliminationMatrix(
    size: Int,
    private val initial: SylvesterEntries,
    private val dense: Array<Array<Polynomial>>?,
) {
    private val changes = MutableIntObjectMap<MutableIntObjectMap<Polynomial>>()
    private val permutation = MutableIntIntMap()
    val lastIndex = size - 1
    val implicit: Boolean get() = dense == null

    operator fun get(row: Int, column: Int): Polynomial {
        dense?.let { return it[row][column] }
        val sourceRow = permutation.getOrDefault(row, row)
        return changes[sourceRow]?.get(column) ?: initial[sourceRow, column]
    }

    operator fun set(row: Int, column: Int, value: Polynomial) {
        if (dense != null) {
            dense[row][column] = value
        } else {
            val sourceRow = permutation.getOrDefault(row, row)
            if (value == initial[sourceRow, column]) {
                forgetEntry(sourceRow, column)
            } else {
                val entries = changes[sourceRow] ?: MutableIntObjectMap<Polynomial>().also {
                    changes.put(sourceRow, it)
                }
                entries.put(column, value)
            }
        }
    }

    fun swap(first: Int, second: Int) {
        if (dense != null) {
            val row = dense[first]
            dense[first] = dense[second]
            dense[second] = row
        } else {
            val firstSource = permutation.getOrDefault(first, first)
            val secondSource = permutation.getOrDefault(second, second)
            permutation.put(first, secondSource)
            permutation.put(second, firstSource)
        }
    }

    fun retireColumnEntry(row: Int, column: Int) {
        if (dense == null) forgetEntry(permutation.getOrDefault(row, row), column)
    }

    fun retireRow(row: Int) {
        if (dense == null) {
            changes.remove(permutation.getOrDefault(row, row))
            permutation.remove(row)
        }
    }

    private fun forgetEntry(source: Int, column: Int) {
        val entries = changes[source] ?: return
        entries.remove(column)
        if (entries.size == 0) changes.remove(source)
    }
}

internal const val DENSE_COEFFICIENT_SLOTS = 65_536
private const val DENSE_MATRIX_SIDE = 128
private const val PREPARATION_BATCH = 256
