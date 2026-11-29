package com.eignex.klause.arithmetic.polynomial

import com.eignex.klause.util.ArithmeticExecution
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.magnitudeBitLength

internal class PolynomialInterrupted : RuntimeException()

internal enum class PolynomialResource { DENSE_COEFFICIENTS, MATRIX_CELLS, DEGREE_OVERFLOW }

internal class PolynomialResourceLimit(val resource: PolynomialResource) : RuntimeException()

internal data class PolynomialLimits(val maxDenseCoefficients: Int? = null, val maxMatrixCells: Long? = null) {
    init {
        require(maxDenseCoefficients == null || maxDenseCoefficients > 0)
        require(maxMatrixCells == null || maxMatrixCells >= 0)
    }
}

internal class PolynomialArithmetic(
    cancellation: ExecutionControl = ExecutionControl.Never,
    private val limits: PolynomialLimits = PolynomialLimits(),
) {
    val execution = ArithmeticExecution(cancellation) { throw PolynomialInterrupted() }
    var subresultantObserver: ((Polynomial, Polynomial, Int, Int?) -> Unit)? = null
    var divisionObserver: ((Polynomial, Polynomial) -> Unit)? = null

    fun step() = execution.step()

    fun step(left: BigFraction, right: BigFraction = BigFraction.ZERO) {
        step()
        if (!execution.batching) return
        val leftBits = maxOf(left.num.magnitudeBitLength(), left.den.magnitudeBitLength()).toLong()
        val rightBits = maxOf(right.num.magnitudeBitLength(), right.den.magnitudeBitLength()).toLong()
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
        if (value.variables.isEmpty()) {
            admitRationalPower(value.coefficient(Monomial.ONE), exponent)
        }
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

    fun admitRationalPower(coefficient: BigFraction, exponent: Int) {
        val minimumBits = maxOf(coefficient.num.magnitudeBitLength(), coefficient.den.magnitudeBitLength()) - 1L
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
        val groups = HashMap<Int, MutableList<PolynomialTerm>>()
        for ((monomial, coefficient) in value.terms) {
            step()
            groups.getOrPut(monomial.exponent(variable)) { ArrayList() }
                .add(PolynomialTerm(monomial.without(variable), coefficient))
        }
        return@operation denseList(degree) { groups[it]?.let(Polynomial::of) ?: Polynomial.ZERO }
    }

    fun substitute(value: Polynomial, variable: Int, replacement: Polynomial): Polynomial = execution.operation {
        if (limits.maxDenseCoefficients != null) denseSize(value.degree(variable))
        val groups = HashMap<Int, MutableList<PolynomialTerm>>()
        for ((monomial, coefficient) in value.terms) {
            step()
            val degree = monomial.exponent(variable)
            if (replacement.isZero && degree != 0) continue
            groups.getOrPut(degree) { ArrayList() }.add(PolynomialTerm(monomial.without(variable), coefficient))
        }
        val degrees = groups.keys.sortedWith { left, right ->
            step()
            right.compareTo(left)
        }
        if (degrees.isEmpty()) return@operation Polynomial.ZERO
        var previous = degrees.first()
        var result = Polynomial.of(groups.getValue(previous))
        for (index in 1 until degrees.size) {
            val degree = degrees[index]
            val gap = previous - degree
            val powered = if (gap == 1) replacement else power(replacement, gap)
            result = add(multiply(result, powered), Polynomial.of(groups.getValue(degree)))
            previous = degree
        }
        if (previous == 0) return@operation result
        val powered = if (previous == 1) replacement else power(replacement, previous)
        return@operation multiply(result, powered)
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
        val matrix = matrix(m.toLong() + n)
        for (row in 0 until n) {
            for (column in a.indices) {
                step()
                matrix[row, row + column] = a[m - column]
            }
        }
        for (row in 0 until m) {
            for (column in b.indices) {
                step()
                matrix[n + row, row + column] = b[n - column]
            }
        }
        return@operation determinant(matrix)
    }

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
            return@operation (0 until minOf(m, n)).map { index ->
                subresultantObserver?.let { observer -> execution.handoff { observer(left, right, variable, index) } }
                val matrix = matrix(m.toLong() + n - 2L * index)
                val size = matrix.size
                for (row in 0 until n - index) {
                    for (column in a.indices) {
                        step()
                        if (column < size - row) matrix[row, row + column] = a[m - column]
                    }
                }
                for (row in 0 until m - index) {
                    for (column in b.indices) {
                        step()
                        if (column < size - row) matrix[n - index + row, row + column] = b[n - column]
                    }
                }
                determinant(matrix)
            }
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
            val matrix = matrix(m.toLong() + n - 2L * index)
            val size = matrix.size
            for (row in 0 until n - index) {
                for (column in a.indices) {
                    step()
                    if (column < size - row) matrix[row, row + column] = a[m - column]
                }
                yield(null)
            }
            for (row in 0 until m - index) {
                for (column in b.indices) {
                    step()
                    if (column < size - row) matrix[n - index + row, row + column] = b[n - column]
                }
                yield(null)
            }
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
                    matrix.swapRows(column, pivotRow)
                    negative = !negative
                }
                val pivot = matrix[column, column]
                for (row in column + 1..matrix.lastIndex) {
                    val eliminated = matrix[row, column]
                    if (matrix.isSparse) {
                        step()
                        if (eliminated.isZero && pivot == previous) continue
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
                    matrix[row, column] = Polynomial.ZERO
                }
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

    fun <T> denseList(degree: Int, initialize: (Int) -> T): MutableList<T> = execution.operation {
        val size = denseSize(degree)
        val result = ArrayList<T>(minOf(size, PREPARATION_BATCH))
        for (index in 0 until size) {
            step()
            result.add(initialize(index))
        }
        return@operation result
    }

    fun matrixCells(rows: Long, columns: Long) = execution.operation {
        execution.boundary()
        require(rows >= 0 && columns >= 0)
        step()
        if (rows > Int.MAX_VALUE || columns > Int.MAX_VALUE ||
            (columns != 0L && rows > (limits.maxMatrixCells ?: Long.MAX_VALUE) / columns)
        ) {
            throw PolynomialResourceLimit(PolynomialResource.MATRIX_CELLS)
        }
    }

    private fun matrix(size: Long): PolynomialEliminationMatrix {
        matrixCells(size, size)
        val dimension = size.toInt()
        val rows = if (dimension > DENSE_MATRIX_SIDE) null else Array(dimension) {
            step()
            Array(dimension) { Polynomial.ZERO }
        }
        return PolynomialEliminationMatrix(dimension, rows)
    }

    private fun pivotRow(matrix: PolynomialEliminationMatrix, column: Int): Int? {
        for (row in column..matrix.lastIndex) {
            if (matrix.isSparse) step()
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
                matrix.swapRows(column, pivotRow)
                negative = !negative
            }
            val pivot = matrix[column, column]
            for (row in column + 1..matrix.lastIndex) {
                val eliminated = matrix[row, column]
                if (matrix.isSparse) {
                    step()
                    if (eliminated.isZero && pivot == previous) continue
                }
                for (entry in column + 1..matrix.lastIndex) {
                    val numerator = subtract(
                        multiply(pivot, matrix[row, entry]),
                        multiply(eliminated, matrix[column, entry]),
                    )
                    matrix[row, entry] = divideExact(numerator, previous)
                }
                matrix[row, column] = Polynomial.ZERO
            }
            previous = pivot
        }
        val result = matrix[matrix.lastIndex, matrix.lastIndex]
        return if (negative) negate(result) else result
    }
}

// A large Sylvester matrix starts empty and grows only as elimination writes funded entries.
private class PolynomialEliminationMatrix(val size: Int, private val dense: Array<Array<Polynomial>>?) {
    private val sparse = if (dense == null) HashMap<Int, MutableMap<Int, Polynomial>>() else null
    val lastIndex: Int get() = size - 1
    val isSparse: Boolean get() = dense == null

    operator fun get(row: Int, column: Int): Polynomial =
        dense?.get(row)?.get(column) ?: sparse?.get(row)?.get(column) ?: Polynomial.ZERO

    operator fun set(row: Int, column: Int, value: Polynomial) {
        if (dense != null) {
            dense[row][column] = value
        } else {
            val rows = checkNotNull(sparse)
            if (value.isZero) rows[row]?.remove(column)
            else rows.getOrPut(row) { HashMap() }[column] = value
        }
    }

    fun swapRows(first: Int, second: Int) {
        if (dense != null) {
            val row = dense[first]
            dense[first] = dense[second]
            dense[second] = row
        } else {
            val rows = checkNotNull(sparse)
            val left = rows.remove(first)
            val right = rows.remove(second)
            if (left != null) rows[second] = left
            if (right != null) rows[first] = right
        }
    }
}

private const val DENSE_MATRIX_SIDE = 128
private const val PREPARATION_BATCH = 256
