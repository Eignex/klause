package com.eignex.klause.propagation

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.ceilDiv
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus
import kotlin.math.abs

internal fun IntegerConflictRow.reduced(
    state: PropagationState,
    divisor: BigInt = BIG_ONE,
    budget: ArithmeticLearningBudget? = null,
    useWord: Boolean = true,
): IntegerConflictRow? {
    require(divisor > BIG_ZERO)
    if (budget == null) state.checkIntegerScalarWork(bound) else budget.scalar(bound)
    var wide = -bound
    var narrow = 0L
    var promoted = !wide.fitsLong()
    if (!promoted) narrow = wide.toLongExact()
    var largestWeight = BIG_ZERO
    for (index in variables.indices) {
        if (budget == null) state.checkFiniteWork() else budget.spend()
        // Only declared domains are unconditional premises; live branch bounds cannot enter a retained cut.
        val declared = state.problem.intDomainOrNull(variables[index]) ?: return null
        val coefficient = coefficients[index]
        val origin = if (coefficient > BIG_ZERO) declared.max else declared.min
        if (budget == null) state.checkIntegerScalarWork(coefficient, BIG_ONE) else budget.scalar(coefficient, BIG_ONE)
        val weight = coefficient.abs()
        if (weight > largestWeight) largestWeight = weight
        if (!promoted && coefficient.fitsLong()) {
            state.checkIntegerWordWork(budget)
            val contribution = mulExactOrNull(coefficient.toLongExact(), origin)
            val next = contribution?.let { addExactOrNull(narrow, it) }
            if (next != null) {
                narrow = next
                continue
            }
        }
        if (!promoted) {
            budget?.spend(bytes = 48)
            wide = bigIntOf(narrow)
            promoted = true
        }
        budget?.scalar(coefficient, bigIntOf(origin))
        val contribution = coefficient * bigIntOf(origin)
        budget?.scalar(wide, contribution)
        wide += contribution
    }
    if (!promoted) budget?.spend(bytes = 48)
    if (useWord && !promoted && divisor.fitsLong()) {
        if (narrow <= 0L) return null
        return reducedWord(state, narrow, divisor, largestWeight, budget)
    }
    val degree = if (promoted) wide else bigIntOf(narrow)
    if (degree <= BIG_ZERO) return null
    budget?.scalar(degree, divisor)
    val remainder = degree % divisor
    if (remainder == BIG_ZERO && largestWeight <= degree) return this
    budget?.spend(bytes = variables.size.toLong() * 64)
    val quotient = ceilDiv(degree, divisor)
    budget?.scalar(remainder, quotient)
    val nextDegree = if (remainder == BIG_ZERO) degree else remainder * quotient
    var nextBound = -nextDegree
    val nextCoefficients = Array(variables.size) { index ->
        val coefficient = coefficients[index]
        val declared = checkNotNull(state.problem.intDomainOrNull(variables[index]))
        val origin = if (coefficient > BIG_ZERO) declared.max else declared.min
        budget?.scalar(coefficient, divisor)
        val weight = minOf(coefficient.abs(), degree)
        // Scaled MIR for nonnegative integer distances from the declared box endpoint.
        val reduced = if (remainder == BIG_ZERO) weight else
            remainder * (weight / divisor) + minOf(weight % divisor, remainder)
        val signed = if (coefficient > BIG_ZERO) reduced else -reduced
        budget?.scalar(signed, bigIntOf(origin))
        val contribution = signed * bigIntOf(origin)
        budget?.scalar(nextBound, contribution)
        nextBound += contribution
        signed
    }
    return IntegerConflictRow.source(variables, nextCoefficients, nextBound, useLo = true, guard, budget)
}

private fun IntegerConflictRow.reducedWord(
    state: PropagationState,
    degree: Long,
    divisor: BigInt,
    largestWeight: BigInt,
    budget: ArithmeticLearningBudget?,
): IntegerConflictRow? {
    budget?.scalarWordPair()
    val scale = divisor.toLongExact()
    val remainder = degree % scale
    if (remainder == 0L && largestWeight.fitsLong() && largestWeight.toLongExact() <= degree) return this
    budget?.spend(bytes = variables.size.toLong() * 64)
    budget?.scalarWordPair()
    // The rounded degree is at most the available degree.
    val nextDegree = if (remainder == 0L) degree else remainder * (degree / scale + 1L)
    var wordBound = -nextDegree
    var wideBound: BigInt? = null
    val nextCoefficients = Array(variables.size) { index ->
        val coefficient = coefficients[index]
        val declared = checkNotNull(state.problem.intDomainOrNull(variables[index]))
        val positive = coefficient > BIG_ZERO
        val origin = if (positive) declared.max else declared.min
        budget?.scalar(coefficient, divisor)
        val word = coefficient.toLongExact()
        val weight = if (word == Long.MIN_VALUE) degree else minOf(abs(word), degree)
        val reduced = if (remainder == 0L) weight else
            remainder * (weight / scale) + minOf(weight % scale, remainder)
        val signed = if (positive) reduced else -reduced
        budget?.scalarWordPair()
        val product = mulExactOrNull(signed, origin)
        val narrowSum = if (wideBound == null && product != null) addExactOrNull(wordBound, product) else null
        if (narrowSum != null) {
            budget?.scalarWordPair()
            wordBound = narrowSum
        } else {
            val contribution = if (product != null) bigIntOf(product) else bigIntOf(signed) * bigIntOf(origin)
            val partial = wideBound ?: bigIntOf(wordBound)
            budget?.scalar(partial, contribution)
            wideBound = partial + contribution
        }
        if (signed == word) coefficient else bigIntOf(signed)
    }
    val rebuilt = IntegerConflictRow.source(variables, nextCoefficients, wideBound ?: bigIntOf(wordBound),
        useLo = true, guard, budget) ?: return null
    state.integerRowWordBoxReductions++
    return rebuilt
}
