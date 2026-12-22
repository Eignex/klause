package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.LinearPropagator
import com.eignex.klause.factor.arithmetic.internals.ceilDivLong
import com.eignex.klause.factor.arithmetic.internals.floorDivLong
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.ExactIntSum
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.ceilDiv
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.floorDiv
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.gcdMagnitude
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.subExactOrNull
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal class IntegerConflictRow private constructor(
    val variables: IntArray,
    val coefficients: Array<BigInt>,
    val bound: BigInt,
    val guard: Int = Lit.NONE,
) {
    var quality: IntArray? = null
    val directionHash: Int = 31 * variables.contentHashCode() + coefficients.contentHashCode()

    fun sharingMemory(sample: SharingMemoryObservation, protected: Boolean) {
        sample.owned(this, 2L * Int.SIZE_BYTES, protected)
        sample.ownedReferences(coefficients, coefficients.size.toLong(), protected)
        for (value in coefficients) {
            sample.owned(value, 32L + (value.magnitudeBitLength().toLong() + 7) / 8, protected)
        }
        sample.owned(bound, 32L + (bound.magnitudeBitLength().toLong() + 7) / 8, protected)
    }

    // Signed-word coefficients whose magnitudes sum within a word, with a word bound, or null.
    fun compactCoefficients(): LongArray? {
        if (!bound.fitsLong() || coefficients.any { !it.fitsLong() }) return null
        val compact = LongArray(variables.size)
        var remaining = Long.MAX_VALUE
        for (index in compact.indices) {
            val value = coefficients[index].toLongExact()
            if (value == Long.MIN_VALUE) return null
            val magnitude = if (value < 0L) -value else value
            if (magnitude > remaining) return null
            remaining -= magnitude
            compact[index] = value
        }
        return compact
    }

    // Whether word arithmetic covers [compact] over the root domains: every term width and every partial sum of term
    // magnitudes fits, for all siblings of the current trail. The word kernel of learned rows requires it.
    fun wordActivityFits(compact: LongArray, state: PropagationState,
        budget: ArithmeticLearningBudget? = null): Boolean {
        var remaining = Long.MAX_VALUE
        for (index in variables.indices) {
            if (budget == null) state.work++ else budget.spend()
            val domain = state.rootDomains[variables[index]]
            val coefficient = compact[index]
            val first = mulExactOrNull(coefficient, domain.min) ?: return false
            val second = mulExactOrNull(coefficient, domain.max) ?: return false
            if (first == Long.MIN_VALUE || second == Long.MIN_VALUE ||
                subExactOrNull(maxOf(first, second), minOf(first, second)) == null
            ) return false
            val magnitude = maxOf(kotlin.math.abs(first), kotlin.math.abs(second))
            if (magnitude > remaining) return false
            remaining -= magnitude
        }
        return true
    }

    fun fitsWordKernel(state: PropagationState, budget: ArithmeticLearningBudget? = null): Boolean =
        compactCoefficients()?.let { wordActivityFits(it, state, budget) } == true

    fun coefficient(variable: Int): BigInt {
        val index = variables.binarySearchInt(variable)
        return if (index < 0) BIG_ZERO else coefficients[index]
    }

    fun subsumes(other: IntegerConflictRow): Boolean =
        directionHash == other.directionHash &&
            (guard == Lit.NONE || guard == other.guard) && bound <= other.bound &&
            variables.contentEquals(other.variables) && coefficients.contentEquals(other.coefficients)

    fun minimum(state: PropagationState, trail: Int? = null, budget: ArithmeticLearningBudget? = null): BigInt =
        activity(state, trail, maximum = false, budget)

    fun maximum(state: PropagationState): BigInt = activity(state, null, maximum = true, null)

    private fun activity(state: PropagationState, trail: Int?, maximum: Boolean,
        budget: ArithmeticLearningBudget?, excluded: Int = -1): BigInt =
        activity(variables, coefficients, variables.size, state, trail, maximum, budget, excluded, box = null)

    fun boundFor(state: PropagationState, variable: Int, trail: Int, budget: ArithmeticLearningBudget? = null): Long? {
        val pivot = variables.binarySearchInt(variable)
        if (pivot < 0) return null
        val other = activity(state, trail, maximum = false, budget, excluded = pivot)
        scalar(state, budget, bound, other)
        val next = endpoint(bound - other, coefficients[pivot])
        return if (next.fitsLong()) next.toLongExact() else null
    }

    fun assertsAt(state: PropagationState, trail: Int, budget: ArithmeticLearningBudget? = null): Boolean {
        if (!state.integerGuardTrueAt(guard, trail)) return false
        budget?.spend(bytes = variables.size.toLong() * 48)
        val domains = Array(variables.size) {
            visit(state, budget)
            domain(state, variables[it], trail)
        }
        narrowAssertion(state, trail, domains, budget)?.let { return it }
        val contributions = Array(variables.size) { BIG_ZERO }
        var minimum = BIG_ZERO
        for (index in variables.indices) {
            visit(state, budget)
            val value = if (coefficients[index] > BIG_ZERO) domains[index].min else domains[index].max
            scalar(state, budget, coefficients[index], bigIntOf(value))
            val contribution = coefficients[index] * bigIntOf(value)
            contributions[index] = contribution
            scalar(state, budget, minimum, contribution)
            minimum += contribution
        }
        if (minimum > bound) return false
        for (index in variables.indices) {
            visit(state, budget)
            val coefficient = coefficients[index]
            scalar(state, budget, bound, minimum)
            val next = endpoint(bound - (minimum - contributions[index]), coefficient)
            val domain = domains[index]
            val tightens = if (coefficient > BIG_ZERO) next < bigIntOf(domain.max) else next > bigIntOf(domain.min)
            // Admission certifies a raw bound assertion, without relying on sparse snapping.
            if (tightens && next.fitsLong() &&
                state.inDomainAt(variables[index], next.toLongExact(), trail, domain)) return true
        }
        return false
    }

    private fun narrowAssertion(state: PropagationState, trail: Int, domains: Array<IntDomain>,
        budget: ArithmeticLearningBudget?): Boolean? {
        if (!bound.fitsLong()) return null
        budget?.spend(bytes = variables.size.toLong() * Long.SIZE_BYTES)
        val contributions = LongArray(variables.size)
        var minimum = 0L
        for (index in variables.indices) {
            visit(state, budget)
            val coefficient = coefficients[index]
            if (!coefficient.fitsLong()) return null
            val value = if (coefficient > BIG_ZERO) domains[index].min else domains[index].max
            state.checkIntegerWordWork(budget)
            val contribution = mulExactOrNull(coefficient.toLongExact(), value) ?: return null
            minimum = addExactOrNull(minimum, contribution) ?: return null
            contributions[index] = contribution
        }
        val upper = bound.toLongExact()
        if (minimum > upper) return false
        for (index in variables.indices) {
            visit(state, budget)
            state.checkIntegerWordWork(budget)
            val other = subExactOrNull(minimum, contributions[index]) ?: return null
            val residual = subExactOrNull(upper, other) ?: return null
            val coefficient = coefficients[index].toLongExact()
            if (residual == Long.MIN_VALUE && coefficient == -1L) return null
            visit(state, budget)
            val next = if (coefficient > 0) floorDivLong(residual, coefficient) else ceilDivLong(residual, coefficient)
            val domain = domains[index]
            val tightens = if (coefficient > 0) next < domain.max else next > domain.min
            if (tightens && state.inDomainAt(variables[index], next, trail, domain)) return true
        }
        return false
    }

    fun resolve(other: IntegerConflictRow, variable: Int,
        budget: ArithmeticLearningBudget? = null): IntegerConflictRow? =
        withPivotScales(other, variable, budget) { left, right -> combine(other, left, right, budget) }

    fun liveExcess(state: PropagationState, budget: ArithmeticLearningBudget?): BigInt {
        val minimum = minimum(state, budget = budget)
        scalar(state, budget, minimum, bound)
        return minimum - bound
    }

    // The minimum activity over [box] less the bound: positive exactly when the row is violated on the box.
    fun excess(state: PropagationState, budget: ArithmeticLearningBudget?, box: IntegerConflictBox): BigInt {
        val minimum = activity(variables, coefficients, variables.size, state, null, maximum = false, budget,
            box = box)
        scalar(state, budget, minimum, bound)
        return minimum - bound
    }

    // Combination and violation are read on [box], the live domains when null; [excess] overrides both rows' excess.
    fun resolveConflict(other: IntegerConflictRow, variable: Int, state: PropagationState,
        budget: ArithmeticLearningBudget? = null, box: IntegerConflictBox? = null,
        excess: ((IntegerConflictRow) -> BigInt)? = null): ConflictCombination? =
        withPivotScales(other, variable, budget) { left, right ->
            val leftExcess = excess?.invoke(this) ?: box?.excess(this) ?: liveExcess(state, budget)
            val rightExcess = excess?.invoke(other) ?: box?.excess(other) ?: other.liveExcess(state, budget)
            val words = wordConflict(other, left, right, leftExcess, rightExcess, state, budget, box)
            if (words !== WORD_OVERFLOW) return@withPivotScales words as ConflictCombination?
            val minimum = combinationMinimum(other, left, right, leftExcess, rightExcess, state, budget, box)
            when (minimum) {
                CombinationMinimum.Empty -> null
                CombinationMinimum.Consistent -> {
                    state.integerRowMinimumRejections++
                    ConflictCombination.Nonconflicting
                }
                // The normalized bound is floored and every combined activity is a multiple of the divisor.
                CombinationMinimum.Violated -> combine(other, left, right, budget)?.let {
                    ConflictCombination.Violated(it)
                }
            }
        }

    sealed interface ConflictCombination {
        data object Nonconflicting : ConflictCombination
        class Violated(val row: IntegerConflictRow) : ConflictCombination
    }

    private enum class CombinationMinimum { Empty, Consistent, Violated }

    private fun combinationMinimum(other: IntegerConflictRow, left: BigInt, right: BigInt, leftExcess: BigInt,
        rightExcess: BigInt, state: PropagationState, budget: ArithmeticLearningBudget?,
        box: IntegerConflictBox?): CombinationMinimum {
        val firstExcess = scaled(leftExcess, left, state, budget)
        val secondExcess = scaled(rightExcess, right, state, budget)
        scalar(state, budget, firstExcess, secondExcess)
        var residual = firstExcess + secondExcess
        var first = 0
        var second = 0
        var hasTerm = variables.size != other.variables.size
        while (first < variables.size && second < other.variables.size) {
            if (residual > BIG_ZERO) return CombinationMinimum.Violated
            visit(state, budget)
            val v = variables[first]
            val w = other.variables[second]
            when {
                v < w -> {
                    first++
                    hasTerm = true
                }
                v > w -> {
                    second++
                    hasTerm = true
                }
                else -> {
                    val a = coefficients[first++]
                    val b = other.coefficients[second++]
                    if ((a > BIG_ZERO) == (b > BIG_ZERO)) {
                        hasTerm = true
                        continue
                    }
                    val low = lowerBound(state, v, box)
                    val high = upperBound(state, v, box)
                    if (hasTerm && low == high) continue
                    val aMagnitude = scaled(a.abs(), left, state, budget)
                    val bMagnitude = scaled(b.abs(), right, state, budget)
                    state.checkIntegerComparisonWork(aMagnitude, bMagnitude, budget)
                    val order = aMagnitude.compareTo(bMagnitude)
                    hasTerm = hasTerm || order != 0
                    if (low == high) continue
                    // Opposite signs choose opposite endpoints. The smaller scaled magnitude must move across
                    // the interval to use the minimizing endpoint of their combined coefficient.
                    val lower = bigIntOf(low)
                    val upper = bigIntOf(high)
                    scalar(state, budget, upper, lower)
                    val width = upper - lower
                    val cancelled = if (order <= 0) aMagnitude else bMagnitude
                    scalar(state, budget, cancelled, width)
                    val correction = cancelled * width
                    scalar(state, budget, residual, correction)
                    residual += correction
                }
            }
        }
        if (residual > BIG_ZERO) return CombinationMinimum.Violated
        return if (hasTerm || first < variables.size || second < other.variables.size) {
            CombinationMinimum.Consistent
        } else {
            CombinationMinimum.Empty
        }
    }

    // The word tier of [resolveConflict]: the same combination in word arithmetic. A first pass charges nothing,
    // allocates nothing and finds whether every intermediate value fits a word; only then does a second pass charge,
    // issuing the exact path's charges in its order, each for word operands. Otherwise the exact path runs as if this
    // had not. The first pass runs only when the remaining allowance covers its work, and it polls cancellation.
    private fun wordConflict(other: IntegerConflictRow, left: BigInt, right: BigInt, leftExcess: BigInt,
        rightExcess: BigInt, state: PropagationState, budget: ArithmeticLearningBudget?,
        box: IntegerConflictBox?): Any? {
        if (!affords(state, budget, variables.size.toLong() + other.variables.size)) return WORD_OVERFLOW
        if (!coefficientsFitWords() || !other.coefficientsFitWords() ||
            !left.fitsLong() || !right.fitsLong() || !leftExcess.fitsLong() || !rightExcess.fitsLong() ||
            !bound.fitsLong() || !other.bound.fitsLong()
        ) return WORD_OVERFLOW
        val scales = WordScales(left.toLongExact(), right.toLongExact(), leftExcess.toLongExact(),
            rightExcess.toLongExact())
        val minimum = wordMinimum(other, scales, state, budget, box, charging = false) ?: return WORD_OVERFLOW
        if (minimum == CombinationMinimum.Violated &&
            wordCombine(other, scales, budget, build = false) === WORD_OVERFLOW
        ) return WORD_OVERFLOW
        wordMinimum(other, scales, state, budget, box, charging = true)
        return when (minimum) {
            CombinationMinimum.Empty -> null
            CombinationMinimum.Consistent -> {
                state.integerRowMinimumRejections++
                ConflictCombination.Nonconflicting
            }
            CombinationMinimum.Violated ->
                (wordCombine(other, scales, budget, build = true) as IntegerConflictRow?)?.let {
                    ConflictCombination.Violated(it)
                }
        }
    }

    private class WordScales(val left: Long, val right: Long, val leftExcess: Long, val rightExcess: Long)

    // [combinationMinimum] in words; null when a value leaves a word.
    private fun wordMinimum(other: IntegerConflictRow, scales: WordScales, state: PropagationState,
        budget: ArithmeticLearningBudget?, box: IntegerConflictBox?, charging: Boolean): CombinationMinimum? {
        val left = scales.left
        val right = scales.right
        if (charging && left != 1L) wordScalar(state, budget)
        val firstExcess = mulExactOrNull(scales.leftExcess, left) ?: return null
        if (charging && right != 1L) wordScalar(state, budget)
        val secondExcess = mulExactOrNull(scales.rightExcess, right) ?: return null
        if (charging) wordScalar(state, budget)
        var residual = addExactOrNull(firstExcess, secondExcess) ?: return null
        var i = 0
        var j = 0
        var hasTerm = variables.size != other.variables.size
        while (i < variables.size && j < other.variables.size) {
            if (residual > 0L) return CombinationMinimum.Violated
            if (charging) visit(state, budget) else poll(state, budget)
            val v = variables[i]
            val w = other.variables[j]
            when {
                v < w -> {
                    i++
                    hasTerm = true
                }
                v > w -> {
                    j++
                    hasTerm = true
                }
                else -> {
                    val a = coefficients[i++].toLongExact()
                    val b = other.coefficients[j++].toLongExact()
                    if ((a > 0L) == (b > 0L)) {
                        hasTerm = true
                        continue
                    }
                    val low = lowerBound(state, v, box)
                    val high = upperBound(state, v, box)
                    if (hasTerm && low == high) continue
                    if (a == Long.MIN_VALUE || b == Long.MIN_VALUE) return null
                    if (charging && left != 1L) wordScalar(state, budget)
                    val aMagnitude = mulExactOrNull(kotlin.math.abs(a), left) ?: return null
                    if (charging && right != 1L) wordScalar(state, budget)
                    val bMagnitude = mulExactOrNull(kotlin.math.abs(b), right) ?: return null
                    if (charging) {
                        if (budget == null) state.checkIntegerWordScalarWork() else budget.spend(work = 1)
                    }
                    val order = aMagnitude.compareTo(bMagnitude)
                    hasTerm = hasTerm || order != 0
                    if (low == high) continue
                    if (charging) wordScalar(state, budget)
                    val width = subExactOrNull(high, low) ?: return null
                    val cancelled = if (order <= 0) aMagnitude else bMagnitude
                    if (charging) wordScalar(state, budget)
                    val correction = mulExactOrNull(cancelled, width) ?: return null
                    if (charging) wordScalar(state, budget)
                    residual = addExactOrNull(residual, correction) ?: return null
                }
            }
        }
        if (residual > 0L) return CombinationMinimum.Violated
        return if (hasTerm || i < variables.size || j < other.variables.size) {
            CombinationMinimum.Consistent
        } else {
            CombinationMinimum.Empty
        }
    }

    // [combine] in words: [WORD_OVERFLOW] when a value leaves a word, otherwise the row, or a marker when not [build].
    private fun wordCombine(other: IntegerConflictRow, scales: WordScales, budget: ArithmeticLearningBudget?,
        build: Boolean): Any? {
        val left = scales.left
        val right = scales.right
        val required = variables.size.toLong() + other.variables.size
        if (build) budget?.spend(bytes = required * 16)
        val capacity = if (build) required.toInt() else 0
        val mergedVariables = IntArray(capacity)
        val mergedCoefficients = LongArray(capacity)
        var i = 0
        var j = 0
        var size = 0
        var divisor = 0L
        while (i < variables.size || j < other.variables.size) {
            if (build) budget?.spend() else budget?.poll()
            val firstVariable = variables.getOrElse(i) { Int.MAX_VALUE }
            val secondVariable = other.variables.getOrElse(j) { Int.MAX_VALUE }
            val nextVariable = minOf(firstVariable, secondVariable)
            var coefficient = 0L
            if (i < variables.size && firstVariable == nextVariable) {
                if (build) budget?.scalarWords()
                val word = coefficients[i].toLongExact()
                coefficient = if (left == 1L) word else mulExactOrNull(word, left) ?: return WORD_OVERFLOW
                i++
            }
            if (j < other.variables.size && secondVariable == nextVariable) {
                if (build) budget?.scalarWords()
                val word = other.coefficients[j].toLongExact()
                val contribution = if (right == 1L) word else mulExactOrNull(word, right) ?: return WORD_OVERFLOW
                if (build) budget?.scalarWords()
                coefficient = addExactOrNull(coefficient, contribution) ?: return WORD_OVERFLOW
                j++
            }
            if (coefficient == 0L) continue
            if (build) {
                mergedVariables[size] = nextVariable
                mergedCoefficients[size] = coefficient
            } else if (divisor != 1L) {
                // The normalization's gcd fold, which reads coefficients until the divisor reaches one.
                if (coefficient == Long.MIN_VALUE) return WORD_OVERFLOW
                divisor = gcdMagnitude(divisor, coefficient).toLong()
            }
            size++
        }
        if (build) {
            budget?.scalarWords()
            budget?.scalarWords()
        }
        val firstBound = mulExactOrNull(bound.toLongExact(), left) ?: return WORD_OVERFLOW
        val secondBound = mulExactOrNull(other.bound.toLongExact(), right) ?: return WORD_OVERFLOW
        if (size == 0) return null
        val total = addExactOrNull(firstBound, secondBound) ?: return WORD_OVERFLOW
        if (!build) return WORD_FITS
        return normalizedSortedWords(mergedVariables, mergedCoefficients, size, total,
            if (guard != Lit.NONE) guard else other.guard, budget, build = true)
    }

    private fun coefficientsFitWords(): Boolean = coefficients.all { it.fitsLong() }

    // Coefficients as words, or null when one leaves a word.
    internal fun coefficientWords(): LongArray? {
        val words = LongArray(coefficients.size)
        for (index in coefficients.indices) {
            val coefficient = coefficients[index]
            if (!coefficient.fitsLong()) return null
            words[index] = coefficient.toLongExact()
        }
        return words
    }

    private fun scaled(value: BigInt, scale: BigInt, state: PropagationState,
        budget: ArithmeticLearningBudget?): BigInt {
        if (scale == BIG_ONE) return value
        scalar(state, budget, value, scale)
        return value * scale
    }

    private inline fun <T> withPivotScales(other: IntegerConflictRow, variable: Int, budget: ArithmeticLearningBudget?,
        action: (BigInt, BigInt) -> T?): T? {
        if (guard != Lit.NONE && other.guard != Lit.NONE && guard != other.guard) return null
        if (variables.size.toLong() + other.variables.size > Int.MAX_VALUE) return null
        val a = coefficient(variable)
        val b = other.coefficient(variable)
        if (a == BIG_ZERO || b == BIG_ZERO || (a > BIG_ZERO) == (b > BIG_ZERO)) return null
        budget?.scalar(a, b)
        val aMagnitude = a.abs()
        val bMagnitude = b.abs()
        val divisor = aMagnitude.gcd(bMagnitude)
        val left = if (bMagnitude == divisor) BIG_ONE else bMagnitude / divisor
        val right = if (aMagnitude == divisor) BIG_ONE else aMagnitude / divisor
        return action(left, right)
    }

    private fun combine(other: IntegerConflictRow, left: BigInt, right: BigInt,
        budget: ArithmeticLearningBudget?): IntegerConflictRow? {
        val required = variables.size.toLong() + other.variables.size
        budget?.spend(bytes = required * 16)
        val capacity = required.toInt()
        val mergedVariables = IntArray(capacity)
        val mergedCoefficients = Array(capacity) { BIG_ZERO }
        var first = 0
        var second = 0
        var size = 0
        while (first < variables.size || second < other.variables.size) {
            budget?.spend()
            val firstVariable = variables.getOrElse(first) { Int.MAX_VALUE }
            val secondVariable = other.variables.getOrElse(second) { Int.MAX_VALUE }
            val nextVariable = minOf(firstVariable, secondVariable)
            var coefficient = BIG_ZERO
            if (first < variables.size && firstVariable == nextVariable) {
                budget?.scalar(coefficients[first], left)
                coefficient = if (left == BIG_ONE) coefficients[first] else coefficients[first] * left
                first++
            }
            if (second < other.variables.size && secondVariable == nextVariable) {
                budget?.scalar(other.coefficients[second], right)
                val contribution = if (right == BIG_ONE) {
                    other.coefficients[second]
                } else {
                    other.coefficients[second] * right
                }
                budget?.scalar(coefficient, contribution)
                coefficient += contribution
                second++
            }
            if (coefficient != BIG_ZERO) {
                mergedVariables[size] = nextVariable
                mergedCoefficients[size++] = coefficient
            }
        }
        budget?.scalar(bound, left)
        budget?.scalar(other.bound, right)
        val firstBound = if (left == BIG_ONE) bound else bound * left
        val secondBound = if (right == BIG_ONE) other.bound else other.bound * right
        if (size == 0) return null
        return normalizedSorted(mergedVariables, mergedCoefficients, size, firstBound + secondBound,
            if (guard != Lit.NONE) guard else other.guard, budget)
    }

    companion object {
        fun source(factor: LinearPropagator, useLo: Boolean, guard: Int = Lit.NONE,
            budget: ArithmeticLearningBudget? = null): IntegerConflictRow? {
            val wide = factor.wideCoeffsOrNull
            if (wide != null) return source(factor.vars, wide, factor.exactBound, useLo, guard, budget)
            val compact = factor.coeffs
            budget?.spend(bytes = factor.vars.size.toLong() * 40)
            val coefficients = Array(compact.size) {
                budget?.spend()
                bigIntOf(compact[it])
            }
            return source(factor.vars, coefficients, bigIntOf(factor.bound), useLo, guard, budget)
        }

        fun source(variables: IntArray, coefficients: Array<BigInt>, bound: BigInt, useLo: Boolean,
            guard: Int = Lit.NONE, budget: ArithmeticLearningBudget? = null): IntegerConflictRow? {
            var ordered = true
            for (index in variables.indices) {
                budget?.spend()
                if (coefficients[index] == BIG_ZERO || (index > 0 && variables[index - 1] >= variables[index])) {
                    ordered = false
                    break
                }
            }
            if (ordered && variables.isNotEmpty()) {
                if (useLo) return normalizedSorted(variables, coefficients, variables.size, bound, guard, budget)
                budget?.spend(bytes = variables.size.toLong() * 16 + 64)
                val reversed = Array(variables.size) {
                    budget?.scalar(coefficients[it])
                    -coefficients[it]
                }
                return normalizedSorted(variables, reversed, variables.size, -bound, guard, budget)
            }
            budget?.spend(bytes = variables.size.toLong() * 80)
            val terms = mutableMapOf<Int, BigInt>()
            for (i in variables.indices) {
                budget?.scalar(terms[variables[i]] ?: BIG_ZERO, coefficients[i])
                val coefficient = if (useLo) coefficients[i] else -coefficients[i]
                val variable = variables[i]
                val next = (terms[variable] ?: BIG_ZERO) + coefficient
                if (next == BIG_ZERO) terms.remove(variable) else terms[variable] = next
            }
            return normalized(terms, if (useLo) bound else -bound, guard, budget)
        }

        private fun normalized(terms: Map<Int, BigInt>, bound: BigInt, guard: Int,
            budget: ArithmeticLearningBudget?): IntegerConflictRow? {
            if (terms.isEmpty()) return null
            var divisor = BIG_ZERO
            for (coefficient in terms.values) {
                budget?.scalar(divisor, coefficient)
                divisor = divisor.gcd(coefficient.abs())
                if (divisor == BIG_ONE) break
            }
            val height = Int.SIZE_BITS - terms.size.countLeadingZeroBits()
            budget?.spend(work = terms.size.toLong() * height, bytes = terms.size.toLong() * 16)
            val variables = terms.keys.toIntArray()
            variables.sort()
            val coefficients = Array(variables.size) {
                val coefficient = terms.getValue(variables[it])
                if (divisor == BIG_ONE) {
                    budget?.scalar(coefficient, BIG_ONE)
                    coefficient
                } else {
                    budget?.scalar(coefficient, divisor)
                    coefficient / divisor
                }
            }
            if (divisor == BIG_ONE) return IntegerConflictRow(variables, coefficients, bound, guard)
            budget?.scalar(bound, divisor)
            return IntegerConflictRow(variables, coefficients, floorDiv(bound, divisor), guard)
        }

        private fun normalizedSorted(variables: IntArray, coefficients: Array<BigInt>, size: Int,
            bound: BigInt, guard: Int, budget: ArithmeticLearningBudget?): IntegerConflictRow? {
            if (size == 0) return null
            var divisor = BIG_ZERO
            for (index in 0 until size) {
                budget?.scalar(divisor, coefficients[index])
                divisor = divisor.gcd(coefficients[index].abs())
                if (divisor == BIG_ONE) break
            }
            budget?.spend(work = size.toLong(), bytes = size.toLong() * 16)
            if (divisor == BIG_ONE) {
                for (index in 0 until size) budget?.scalar(coefficients[index], BIG_ONE)
                return IntegerConflictRow(variables.copyOf(size), coefficients.copyOfRange(0, size), bound, guard)
            }
            val normalized = Array(size) {
                budget?.scalar(coefficients[it], divisor)
                coefficients[it] / divisor
            }
            budget?.scalar(bound, divisor)
            return IntegerConflictRow(variables.copyOf(size), normalized, floorDiv(bound, divisor), guard)
        }

        // A word-tier pass found a value outside a word; the exact path decides instead.
        internal val WORD_OVERFLOW = Any()
        private val WORD_FITS = Any()

        // [source] in words for rows with strictly increasing [variables]: [WORD_OVERFLOW] when a value leaves a
        // word, otherwise the row, or a marker when not [build]. Charges, when [build], match [source].
        internal fun sourceWords(variables: IntArray, coefficients: LongArray, bound: Long, guard: Int,
            budget: ArithmeticLearningBudget?, build: Boolean): Any? {
            var ordered = true
            for (index in variables.indices) {
                if (build) budget?.spend() else budget?.poll()
                if (coefficients[index] == 0L || (index > 0 && variables[index - 1] >= variables[index])) {
                    ordered = false
                    break
                }
            }
            if (ordered && variables.isNotEmpty()) {
                return normalizedSortedWords(variables, coefficients, variables.size, bound, guard, budget, build)
            }
            for (index in 1 until variables.size) if (variables[index - 1] >= variables[index]) return WORD_OVERFLOW
            if (!build) {
                var dryDivisor = 0L
                for (coefficient in coefficients) {
                    if (coefficient == 0L) continue
                    budget?.poll()
                    if (coefficient == Long.MIN_VALUE) return WORD_OVERFLOW
                    dryDivisor = gcdMagnitude(dryDivisor, coefficient).toLong()
                    if (dryDivisor == 1L) break
                }
                return if (dryDivisor == 0L) null else WORD_FITS
            }
            budget?.spend(bytes = variables.size.toLong() * 80)
            val kept = IntArray(variables.size)
            val keptCoefficients = LongArray(variables.size)
            var size = 0
            for (index in variables.indices) {
                budget?.scalarWords()
                if (coefficients[index] == 0L) continue
                kept[size] = variables[index]
                keptCoefficients[size++] = coefficients[index]
            }
            if (size == 0) return null
            var divisor = 0L
            for (index in 0 until size) {
                budget?.scalarWords()
                val coefficient = keptCoefficients[index]
                if (coefficient == Long.MIN_VALUE) return WORD_OVERFLOW
                divisor = gcdMagnitude(divisor, coefficient).toLong()
                if (divisor == 1L) break
            }
            val height = Int.SIZE_BITS - size.countLeadingZeroBits()
            budget?.spend(work = size.toLong() * height, bytes = size.toLong() * 16)
            for (index in 0 until size) {
                budget?.scalarWords()
                keptCoefficients[index] /= divisor
            }
            if (divisor == 1L) return fromWords(kept, keptCoefficients, size, bound, guard)
            budget?.scalarWords()
            return fromWords(kept, keptCoefficients, size, floorDivLong(bound, divisor), guard)
        }

        // [normalizedSorted] in words, as [sourceWords] returns.
        internal fun normalizedSortedWords(variables: IntArray, coefficients: LongArray, size: Int, bound: Long,
            guard: Int, budget: ArithmeticLearningBudget?, build: Boolean): Any? {
            if (size == 0) return null
            var divisor = 0L
            for (index in 0 until size) {
                if (build) budget?.scalarWords() else budget?.poll()
                val coefficient = coefficients[index]
                if (coefficient == Long.MIN_VALUE) return WORD_OVERFLOW
                divisor = gcdMagnitude(divisor, coefficient).toLong()
                if (divisor == 1L) break
            }
            if (build) budget?.spend(work = size.toLong(), bytes = size.toLong() * 16)
            if (!build) return WORD_FITS
            if (divisor == 1L) {
                for (index in 0 until size) budget?.scalarWords()
                return fromWords(variables, coefficients, size, bound, guard)
            }
            val normalized = LongArray(size) {
                budget?.scalarWords()
                coefficients[it] / divisor
            }
            budget?.scalarWords()
            return fromWords(variables, normalized, size, floorDivLong(bound, divisor), guard)
        }

        private fun fromWords(variables: IntArray, coefficients: LongArray, size: Int, bound: Long,
            guard: Int): IntegerConflictRow =
            IntegerConflictRow(variables.copyOf(size), Array(size) { bigIntOf(coefficients[it]) }, bigIntOf(bound),
                guard)

        private fun wordScalar(state: PropagationState, budget: ArithmeticLearningBudget?) {
            if (budget == null) state.checkIntegerWordScalarWork() else budget.scalarWords()
        }

        private fun poll(state: PropagationState, budget: ArithmeticLearningBudget?) {
            if (budget == null) state.finiteWork.check() else budget.poll()
        }

        private fun affords(state: PropagationState, budget: ArithmeticLearningBudget?, work: Long): Boolean =
            budget?.affords(work) ?: (work <= state.workLimit - state.work)

        internal fun endpoint(residual: BigInt, coefficient: BigInt): BigInt =
            if (coefficient > BIG_ZERO) floorDiv(residual, coefficient) else ceilDiv(residual, coefficient)

        private fun activity(variables: IntArray, coefficients: Array<BigInt>, size: Int, state: PropagationState,
            trail: Int?, maximum: Boolean, budget: ArithmeticLearningBudget?, excluded: Int = -1,
            box: IntegerConflictBox? = null): BigInt {
            val sum = ExactIntSum()
            for (i in 0 until size) {
                visit(state, budget)
                if (i == excluded) continue
                val coefficient = coefficients[i]
                val lower = (coefficient > BIG_ZERO) != maximum
                val endpoint = if (box != null) {
                    box.bound(variables[i], lower)
                } else {
                    val domain = domain(state, variables[i], trail)
                    if (lower) domain.min else domain.max
                }
                if (coefficient.fitsLong()) {
                    state.checkIntegerWordWork(budget)
                    sum.addProduct(coefficient.toLongExact(), endpoint)
                    continue
                }
                val endpointBig = bigIntOf(endpoint)
                scalar(state, budget, coefficient, endpointBig)
                val contribution = coefficient * endpointBig
                scalar(state, budget, sum.toBigInt(), contribution)
                sum.add(contribution)
            }
            if (sum.fitsLong()) budget?.spend(bytes = 48)
            return sum.toBigInt()
        }

        private fun domain(state: PropagationState, variable: Int, trail: Int?): IntDomain =
            if (trail == null) state.intDomains[variable] else state.domainAt(variable, trail)

        internal fun lowerBound(state: PropagationState, variable: Int, box: IntegerConflictBox?): Long =
            if (box == null) state.intDomains[variable].min else box.bound(variable, lower = true)

        internal fun upperBound(state: PropagationState, variable: Int, box: IntegerConflictBox?): Long =
            if (box == null) state.intDomains[variable].max else box.bound(variable, lower = false)

        private fun scalar(state: PropagationState, budget: ArithmeticLearningBudget?, left: BigInt, right: BigInt) {
            if (budget == null) state.checkIntegerScalarWork(left, right) else budget.scalar(left, right)
        }

        private fun visit(state: PropagationState, budget: ArithmeticLearningBudget?) {
            if (budget == null) state.checkFiniteWork() else budget.spend()
        }
    }
}
