package com.eignex.klause.arithmetic.polynomial

import com.eignex.klause.arithmetic.ArithmeticInterrupted
import com.eignex.klause.arithmetic.ArithmeticResourceLimit
import com.eignex.klause.util.ArithmeticExecution
import com.eignex.klause.util.DENSE_COEFFICIENT_SLOTS
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SparseCoefficients
import com.eignex.klause.util.awaitResult
import com.eignex.klause.util.powerBySquaring
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction

internal class PolynomialInterrupted : ArithmeticInterrupted()

internal enum class PolynomialResource { DENSE_COEFFICIENTS, MATRIX_CELLS, DEGREE_OVERFLOW }

internal class PolynomialResourceLimit(val resource: PolynomialResource) : ArithmeticResourceLimit()

internal data class PolynomialLimits(
    // Uncapped by default; caller work budget bounds dense buffers while explicit callers may still cap them.
    val maxDenseCoefficients: Int? = null,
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
        if (bits > POLYNOMIAL_CHECKPOINT_BITS) execution.boundary()
        else execution.pollingCost((bits / Long.SIZE_BITS).toInt())
    }

    fun checkpoint() = execution.checkpoint()

    fun sum(operands: List<Polynomial>): Polynomial = execution.operation {
        step()
        when (operands.size) {
            0 -> return@operation Polynomial.ZERO
            1 -> return@operation operands[0]
            2 -> return@operation add(operands[0], operands[1])
        }
        var estimatedTerms = 0
        for (index in operands.indices) {
            val next = operands[index].termCount
            estimatedTerms = if (estimatedTerms > Int.MAX_VALUE - next) Int.MAX_VALUE else estimatedTerms + next
        }
        if (estimatedTerms == 0) return@operation Polynomial.ZERO
        val merged = LinkedHashMap<Monomial, BigFraction>(estimatedTerms)
        var sawWideTerm = false
        for (index in operands.indices) {
            val operand = operands[index]
            if (operand.isZero) {
                step()
                continue
            }
            for ((monomial, coefficient) in operand.rawCoefficients) {
                step()
                if (mergeCoefficient(merged, monomial, coefficient)) sawWideTerm = true
            }
        }
        return@operation Polynomial.fromNonZero(merged, sawWideTerm)
    }

    fun add(left: Polynomial, right: Polynomial): Polynomial = execution.operation {
        step()
        if (left.isZero) return@operation right
        if (right.isZero) return@operation left
        val leftMap = left.rawCoefficients
        val rightMap = right.rawCoefficients
        val merged = LinkedHashMap<Monomial, BigFraction>(leftMap.size + rightMap.size)
        var sawWideTerm = left.wideUnivariateVariable != null || right.wideUnivariateVariable != null
        for ((monomial, coefficient) in leftMap) {
            step()
            merged[monomial] = coefficient
            if (!sawWideTerm && monomial.univariateDegree >= DENSE_COEFFICIENT_SLOTS) sawWideTerm = true
        }
        for ((monomial, coefficient) in rightMap) {
            step()
            if (mergeCoefficient(merged, monomial, coefficient)) sawWideTerm = true
        }
        return@operation Polynomial.fromNonZero(merged, sawWideTerm)
    }

    fun negate(value: Polynomial): Polynomial = scale(value, BigFraction.MINUS_ONE)

    fun subtract(left: Polynomial, right: Polynomial): Polynomial = execution.operation {
        step()
        if (right.isZero) return@operation left
        if (left.isZero) return@operation negate(right)
        val leftMap = left.rawCoefficients
        val rightMap = right.rawCoefficients
        val merged = LinkedHashMap<Monomial, BigFraction>(leftMap.size + rightMap.size)
        var sawWideTerm = left.wideUnivariateVariable != null || right.wideUnivariateVariable != null
        for ((monomial, coefficient) in leftMap) {
            step()
            merged[monomial] = coefficient
            if (!sawWideTerm && monomial.univariateDegree >= DENSE_COEFFICIENT_SLOTS) sawWideTerm = true
        }
        for ((monomial, coefficient) in rightMap) {
            step()
            if (mergeCoefficient(merged, monomial, coefficient.negated())) sawWideTerm = true
        }
        return@operation Polynomial.fromNonZero(merged, sawWideTerm)
    }

    fun scale(value: Polynomial, coefficient: BigFraction): Polynomial = execution.operation {
        step()
        if (value.isZero || coefficient.isZero) return@operation Polynomial.ZERO
        if (coefficient == BigFraction.ONE) return@operation value
        val map = value.rawCoefficients
        val scaled = LinkedHashMap<Monomial, BigFraction>(map.size)
        for ((monomial, termCoeff) in map) {
            step(termCoeff, coefficient)
            scaled[monomial] = termCoeff * coefficient
        }
        return@operation Polynomial.withWideVariable(scaled, value.wideUnivariateVariable)
    }

    fun multiply(left: Polynomial, right: Polynomial): Polynomial = execution.operation {
        step()
        if (left.isZero || right.isZero) return@operation Polynomial.ZERO
        if (left.isOne) {
            repeat(right.termCount) { step() }
            return@operation right
        }
        if (right.isOne) {
            repeat(left.termCount) { step() }
            return@operation left
        }
        val leftMap = left.rawCoefficients
        val rightMap = right.rawCoefficients
        val merged = LinkedHashMap<Monomial, BigFraction>()
        var sawWideTerm = false
        for ((leftMonomial, leftCoeff) in leftMap) {
            for ((rightMonomial, rightCoeff) in rightMap) {
                if (accumulateProduct(merged, leftMonomial, leftCoeff, rightMonomial, rightCoeff)) sawWideTerm = true
            }
        }
        return@operation Polynomial.fromNonZero(merged, sawWideTerm)
    }

    private fun accumulateProduct(
        merged: MutableMap<Monomial, BigFraction>,
        leftMonomial: Monomial,
        leftCoeff: BigFraction,
        rightMonomial: Monomial,
        rightCoeff: BigFraction,
    ): Boolean {
        step(leftCoeff, rightCoeff)
        for (index in 0 until leftMonomial.variableCount) {
            val variable = leftMonomial.variableAt(index)
            if (rightMonomial.exponent(variable) > Int.MAX_VALUE - leftMonomial.degreeAt(index)) {
                throw PolynomialResourceLimit(PolynomialResource.DEGREE_OVERFLOW)
            }
        }
        val productMonomial = leftMonomial.times(rightMonomial)
        val productCoeff = leftCoeff * rightCoeff
        return mergeCoefficient(merged, productMonomial, productCoeff)
    }

    private fun mergeCoefficient(
        merged: MutableMap<Monomial, BigFraction>,
        monomial: Monomial,
        delta: BigFraction,
    ): Boolean {
        val previous = merged[monomial]
        if (previous == null) {
            merged[monomial] = delta
            return monomial.univariateDegree >= DENSE_COEFFICIENT_SLOTS
        }
        val total = previous + delta
        if (total.isZero) {
            merged.remove(monomial)
            return false
        }
        merged[monomial] = total
        return monomial.univariateDegree >= DENSE_COEFFICIENT_SLOTS
    }

    fun prepareMultiply(left: Polynomial, right: Polynomial): Iterator<Polynomial?> = execution.iterator(sequence {
        step()
        if (left.isZero || right.isZero) {
            yield(Polynomial.ZERO)
            return@sequence
        }
        if (left.isOne) {
            repeat(right.termCount) { step() }
            yield(right)
            return@sequence
        }
        if (right.isOne) {
            repeat(left.termCount) { step() }
            yield(left)
            return@sequence
        }
        val leftMap = left.rawCoefficients
        val rightMap = right.rawCoefficients
        val merged = LinkedHashMap<Monomial, BigFraction>()
        var sawWideTerm = false
        var batch = 0
        for ((leftMonomial, leftCoeff) in leftMap) {
            for ((rightMonomial, rightCoeff) in rightMap) {
                if (accumulateProduct(merged, leftMonomial, leftCoeff, rightMonomial, rightCoeff)) sawWideTerm = true
                if (++batch == POLYNOMIAL_PREPARATION_BATCH) {
                    batch = 0
                    yield(null)
                }
            }
        }
        yield(Polynomial.fromNonZero(merged, sawWideTerm))
    }.iterator())

    private fun prepareDivision(dividend: Polynomial, divisor: Polynomial): Iterator<Polynomial?> =
        execution.iterator(sequence<Polynomial?> {
            val quotient = exactQuotient(
                dividend, divisor, { a, b -> awaitResult(prepareMultiply(a, b)) },
            ) { yield(null) }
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
        if (value.termCount == 1) admitRationalPower(value.rawCoefficients.values.first(), exponent)
        return@operation powerBySquaring(value, Polynomial.ONE, exponent, ::step) { a, b -> multiply(a, b) }
    }

    fun admitRationalPower(coefficient: BigFraction, exponent: Int) = execution.operation {
        val minimumBits = coefficient.maxBitLength() - 1L
        val resultBits = minimumBits * exponent + 1
        if (resultBits > Int.MAX_VALUE) throw PolynomialResourceLimit(PolynomialResource.DEGREE_OVERFLOW)
        if (resultBits > POLYNOMIAL_CHECKPOINT_BITS) {
            execution.advance((resultBits / Long.SIZE_BITS).toInt()) {}
        }
    }

    fun derivative(value: Polynomial, variable: Int): Polynomial = execution.operation {
        step()
        val unit = Monomial.variable(variable)
        val merged = LinkedHashMap<Monomial, BigFraction>()
        var sawWideTerm = false
        for ((monomial, coefficient) in value.rawCoefficients) {
            step(coefficient)
            val degree = monomial.exponent(variable)
            if (degree == 0) continue
            val quotient = checkNotNull(monomial.quotient(unit))
            if (mergeCoefficient(merged, quotient, coefficient * BigFraction.ofLong(degree.toLong()))) {
                sawWideTerm = true
            }
        }
        return@operation Polynomial.fromNonZero(merged, sawWideTerm)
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
        for ((monomial, coefficient) in value.rawCoefficients) {
            step()
            groups[monomial.exponent(variable)].add(PolynomialTerm(monomial.without(variable), coefficient))
        }
        return@operation groups.map { Polynomial.of(it) }
    }

    private fun sparseCoefficients(value: Polynomial, variable: Int, slots: Int): List<Polynomial> {
        val groups = MutableIntObjectMap<MutableList<PolynomialTerm>>()
        for ((monomial, coefficient) in value.rawCoefficients) {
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
        return@operation exactQuotient(dividend, divisor, ::multiply) {}
    }

    private inline fun exactQuotient(
        dividend: Polynomial,
        divisor: Polynomial,
        productOf: (Polynomial, Polynomial) -> Polynomial,
        afterStep: () -> Unit,
    ): Polynomial {
        require(!divisor.isZero)
        divisionObserver?.let { observer -> execution.handoff { observer(dividend, divisor) } }
        val terms = divisor.terms
        scalarQuotient(dividend, terms.singleOrNull())?.let { return it }
        val lead = terms.last()
        var remainder = dividend
        var quotient = Polynomial.ZERO
        while (!remainder.isZero) {
            step()
            val term = remainder.terms.last()
            val monomial = requireNotNull(term.monomial.quotient(lead.monomial)) { "nonexact polynomial division" }
            val next = Polynomial.of(listOf(PolynomialTerm(monomial, term.coefficient * lead.coefficient.reciprocal())))
            quotient = add(quotient, next)
            remainder = subtract(remainder, productOf(next, divisor))
            afterStep()
        }
        return quotient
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
        return@operation resultant(left, right, variable) { determinant(it) }
    }

    fun prepareResultant(left: Polynomial, right: Polynomial, variable: Int): Iterator<Polynomial?> =
        execution.iterator(sequence<Polynomial?> {
            yield(resultant(left, right, variable) { awaitResult(prepareDeterminant(it)) })
        }.iterator())

    private inline fun resultant(
        left: Polynomial,
        right: Polynomial,
        variable: Int,
        determinantOf: (PolynomialEliminationMatrix) -> Polynomial,
    ): Polynomial {
        step()
        if (left.isZero || right.isZero) return Polynomial.ZERO
        val a = coefficients(left, variable)
        val b = coefficients(right, variable)
        if (a.lastIndex == 0) return power(a[0], b.lastIndex)
        if (b.lastIndex == 0) return power(b[0], a.lastIndex)
        return determinantOf(matrix(a, b, 0))
    }

    fun principalSubresultants(left: Polynomial, right: Polynomial, variable: Int): List<Polynomial> =
        execution.operation {
            principalSubresultants(left, right, variable, { a, b -> multiply(a, b) }, { determinant(it) })
        }

    fun preparePrincipalSubresultants(
        left: Polynomial,
        right: Polynomial,
        variable: Int,
    ): Iterator<List<Polynomial>?> = execution.iterator(sequence<List<Polynomial>?> {
        yield(principalSubresultants(
            left, right, variable,
            { a, b -> awaitResult(prepareMultiply(a, b)) }, { awaitResult(prepareDeterminant(it)) },
        ))
    }.iterator())

    private inline fun principalSubresultants(
        left: Polynomial,
        right: Polynomial,
        variable: Int,
        productOf: (Polynomial, Polynomial) -> Polynomial,
        determinantOf: (PolynomialEliminationMatrix) -> Polynomial,
    ): List<Polynomial> {
        observeSubresultant(left, right, variable, null)
        step()
        val a = coefficients(left, variable)
        val b = coefficients(right, variable)
        if (a.lastIndex == 1 && b.lastIndex == 1) {
            observeSubresultant(left, right, variable, 0)
            return listOf(subtract(productOf(a[1], b[0]), productOf(a[0], b[1])))
        }
        val values = ArrayList<Polynomial>()
        for (index in 0 until minOf(a.lastIndex, b.lastIndex)) {
            observeSubresultant(left, right, variable, index)
            values.add(determinantOf(matrix(a, b, index)))
        }
        return values
    }

    private fun observeSubresultant(left: Polynomial, right: Polynomial, variable: Int, index: Int?) {
        subresultantObserver?.let { observer -> execution.handoff { observer(left, right, variable, index) } }
    }

    private fun prepareDeterminant(matrix: PolynomialEliminationMatrix): Iterator<Polynomial?> =
        execution.iterator(sequence<Polynomial?> {
            val determinant = determinant(
                matrix,
                { a, b -> awaitResult(prepareMultiply(a, b)) },
                { a, b -> awaitResult(prepareDivision(a, b)) },
            ) { yield(null) }
            yield(determinant)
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

    private fun determinant(matrix: PolynomialEliminationMatrix): Polynomial =
        determinant(matrix, ::multiply, ::divideExact) {}

    // Fraction-free Bareiss elimination: each update divides exactly by the previous pivot
    // (E. H. Bareiss, "Sylvester's identity and multistep integer-preserving Gaussian elimination",
    // Math. Comp. 22(103), 1968, https://doi.org/10.1090/S0025-5718-1968-0226829-0).
    private inline fun determinant(
        matrix: PolynomialEliminationMatrix,
        productOf: (Polynomial, Polynomial) -> Polynomial,
        quotientOf: (Polynomial, Polynomial) -> Polynomial,
        pause: () -> Unit,
    ): Polynomial {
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
                    if ((row - column) % POLYNOMIAL_PREPARATION_BATCH == 0) pause()
                    if (unchanged && eliminated.isZero) continue
                }
                for (entry in column + 1..matrix.lastIndex) {
                    val a = productOf(pivot, matrix[row, entry])
                    val b = productOf(eliminated, matrix[column, entry])
                    val value = quotientOf(subtract(a, b), previous)
                    matrix[row, entry] = value
                    pause()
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
