package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.internals.ceilDivLong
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
import com.eignex.util.numbers.subExactOrNull
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal fun IntegerConflictRow.reduced(
    state: PropagationState,
    divisor: BigInt = BIG_ONE,
    budget: ArithmeticLearningBudget? = null,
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
    val degree = if (promoted) wide else bigIntOf(narrow)
    if (degree <= BIG_ZERO) return null
    budget?.scalar(degree, divisor)
    val remainder = when {
        divisor == BIG_ONE -> BIG_ZERO
        degree < divisor -> degree
        degree.fitsLong() -> bigIntOf(degree.toLongExact() % divisor.toLongExact())
        else -> degree % divisor
    }
    if (remainder == BIG_ZERO && largestWeight <= degree) return this
    budget?.spend(bytes = variables.size.toLong() * 64)
    val quotient = when {
        divisor == BIG_ONE -> degree
        degree <= divisor -> BIG_ONE
        degree.fitsLong() -> bigIntOf(1 + (degree.toLongExact() - 1) / divisor.toLongExact())
        else -> ceilDiv(degree, divisor)
    }
    budget?.scalar(remainder, quotient)
    val nextDegree = if (remainder == BIG_ZERO) degree else remainder * quotient
    var nextBound = -nextDegree
    val nextCoefficients = Array(variables.size) { index ->
        val coefficient = coefficients[index]
        val declared = checkNotNull(state.problem.intDomainOrNull(variables[index]))
        val origin = if (coefficient > BIG_ZERO) declared.max else declared.min
        budget?.scalar(coefficient, divisor)
        val weight = minOf(coefficient.abs(), degree)
        val reduced = reducedWeight(weight, divisor, remainder)
        val signed = if (coefficient > BIG_ZERO) reduced else -reduced
        budget?.scalar(signed, bigIntOf(origin))
        val contribution = signed * bigIntOf(origin)
        budget?.scalar(nextBound, contribution)
        nextBound += contribution
        signed
    }
    return IntegerConflictRow.source(variables, nextCoefficients, nextBound, useLo = true, guard, budget)
}

// Divides a reason by its [variable] coefficient so that resolution adds it to the conflict side without scaling
// that side, which keeps learned coefficients near those of the conflict instead of multiplying them at every
// step. Terms are distances from the declared box endpoint that maximizes the activity, as in [reduced], so the
// result holds wherever the reason does. Each term the divisor does not divide is either weakened by its
// remainder or rounded up, whichever keeps more of the reason's violation on [box], the live domains when null. The
// box only picks the rounding. Null when a coordinate has no declared domain or the divided row holds trivially.
internal fun IntegerConflictRow.dividedAtPivot(
    state: PropagationState,
    variable: Int,
    budget: ArithmeticLearningBudget? = null,
    box: IntegerConflictBox? = null,
): IntegerConflictRow? {
    val divisor = coefficient(variable).abs()
    if (divisor == BIG_ZERO) return null
    if (divisor == BIG_ONE) return this
    // Both tiers open with this charge, so it also funds the word tier's uncharged pass and scratch arrays.
    budget?.spend(work = variables.size.toLong(), bytes = variables.size.toLong() * 96)
    // The word tier, as in [IntegerConflictRow.resolveConflict]: an uncharged pass finds whether everything fits a
    // word, and only then the charged pass builds the same row with the same charges.
    val words = if (divisor.fitsLong()) coefficientWords() else null
    if (words != null) {
        val word = divisor.toLongExact()
        if (dividedWords(state, words, word, budget, box, build = false) !== IntegerConflictRow.WORD_OVERFLOW) {
            return dividedWords(state, words, word, budget, box, build = true) as IntegerConflictRow?
        }
    }
    val origins = Array(variables.size) { BIG_ZERO }
    val spans = Array(variables.size) { BIG_ZERO }
    val reaches = Array(variables.size) { BIG_ZERO }
    val weights = Array(variables.size) { BIG_ZERO }
    budget?.scalar(bound)
    var degree = -bound
    for (index in variables.indices) {
        budget?.spend()
        val declared = state.problem.intDomainOrNull(variables[index]) ?: return null
        val coefficient = coefficients[index]
        val positive = coefficient > BIG_ZERO
        origins[index] = bigIntOf(if (positive) declared.max else declared.min)
        budget?.scalar(bigIntOf(declared.max), bigIntOf(declared.min))
        spans[index] = bigIntOf(declared.max) - bigIntOf(declared.min)
        reaches[index] = if (positive) {
            bigIntOf(declared.max) - bigIntOf(IntegerConflictRow.lowerBound(state, variables[index], box))
        } else {
            bigIntOf(IntegerConflictRow.upperBound(state, variables[index], box)) - bigIntOf(declared.min)
        }
        weights[index] = coefficient.abs()
        budget?.scalar(coefficient, origins[index])
        val contribution = coefficient * origins[index]
        budget?.scalar(degree, contribution)
        degree += contribution
    }
    val divided = divideRoundingUp(weights, degree, divisor, budget, span = { spans[it] }) { index, remainder ->
        val reach = reaches[index]
        budget?.scalar(remainder, spans[index])
        budget?.scalar(divisor, reach)
        // Weakening by the remainder gives up remainder·(span - reach) of live violation and rounding up gives up
        // (divisor - remainder)·reach; either step alone is sound.
        if (remainder * (spans[index] - reach) <= (divisor - remainder) * reach) remainder else BIG_ZERO
    }
    if (divided <= BIG_ZERO) return null
    var nextBound = -divided
    val nextCoefficients = Array(variables.size) { index ->
        val weight = weights[index]
        val signed = if (coefficients[index] > BIG_ZERO) weight else -weight
        budget?.scalar(signed, origins[index])
        val contribution = signed * origins[index]
        budget?.scalar(nextBound, contribution)
        nextBound += contribution
        signed
    }
    return IntegerConflictRow.source(variables, nextCoefficients, nextBound, useLo = true, guard, budget)
}

// [dividedAtPivot] in words for a divisor of at least two: [IntegerConflictRow.WORD_OVERFLOW] when a value leaves a
// word, otherwise its result, or a marker when not [build]. Charges, when [build], are the exact path's.
private fun IntegerConflictRow.dividedWords(
    state: PropagationState,
    words: LongArray,
    divisor: Long,
    budget: ArithmeticLearningBudget?,
    box: IntegerConflictBox?,
    build: Boolean,
): Any? {
    val overflow = IntegerConflictRow.WORD_OVERFLOW
    if (!bound.fitsLong()) return overflow
    val size = variables.size
    val origins = LongArray(size)
    val spans = LongArray(size)
    val reaches = LongArray(size)
    val weights = LongArray(size)
    if (build) budget?.scalarWords()
    val exactBound = bound.toLongExact()
    if (exactBound == Long.MIN_VALUE) return overflow
    var degree = -exactBound
    for (index in 0 until size) {
        if (build) budget?.spend() else budget?.poll()
        val declared = state.problem.intDomainOrNull(variables[index]) ?: return null
        val coefficient = words[index]
        val positive = coefficient > 0L
        origins[index] = if (positive) declared.max else declared.min
        if (build) budget?.scalarWords()
        spans[index] = subExactOrNull(declared.max, declared.min) ?: return overflow
        val reach = if (positive) {
            subExactOrNull(declared.max, IntegerConflictRow.lowerBound(state, variables[index], box))
        } else {
            subExactOrNull(IntegerConflictRow.upperBound(state, variables[index], box), declared.min)
        }
        reaches[index] = reach ?: return overflow
        if (coefficient == Long.MIN_VALUE) return overflow
        weights[index] = kotlin.math.abs(coefficient)
        if (build) budget?.scalarWords()
        val contribution = mulExactOrNull(coefficient, origins[index]) ?: return overflow
        if (build) budget?.scalarWords()
        degree = addExactOrNull(degree, contribution) ?: return overflow
    }
    var weakened = degree
    for (index in 0 until size) {
        val weight = weights[index]
        if (build) budget?.scalarWords() else budget?.poll()
        val remainder = weight % divisor
        if (remainder == 0L) continue
        if (build) {
            budget?.scalarWords()
            budget?.scalarWords()
        }
        val kept = mulExactOrNull(remainder, subExactOrNull(spans[index], reaches[index]) ?: return overflow)
            ?: return overflow
        val rounded = mulExactOrNull(divisor - remainder, reaches[index]) ?: return overflow
        if (kept > rounded) continue
        if (build) budget?.scalarWords()
        val paid = mulExactOrNull(remainder, spans[index]) ?: return overflow
        if (build) budget?.scalarWords()
        weakened = subExactOrNull(weakened, paid) ?: return overflow
        weights[index] = weight - remainder
    }
    for (index in 0 until size) {
        if (build) budget?.scalarWords() else budget?.poll()
        weights[index] = ceilDivLong(weights[index], divisor)
    }
    if (build) budget?.scalarWords()
    val divided = ceilDivLong(weakened, divisor)
    if (divided <= 0L) return null
    var nextBound = -divided
    val nextCoefficients = LongArray(size)
    for (index in 0 until size) {
        val weight = weights[index]
        val signed = if (words[index] > 0L) weight else -weight
        if (build) budget?.scalarWords() else budget?.poll()
        val contribution = mulExactOrNull(signed, origins[index]) ?: return overflow
        if (build) budget?.scalarWords()
        nextBound = addExactOrNull(nextBound, contribution) ?: return overflow
        nextCoefficients[index] = signed
    }
    return IntegerConflictRow.sourceWords(variables, nextCoefficients, nextBound, guard, budget, build)
}

// Scaled MIR for nonnegative integer distances from the declared box endpoint.
private fun reducedWeight(weight: BigInt, divisor: BigInt, remainder: BigInt): BigInt = when {
    remainder == BIG_ZERO || weight <= remainder -> weight
    weight <= divisor -> remainder
    weight.fitsLong() -> {
        // Both factors fit since 0 < remainder < divisor < weight. Replacing the divisor with
        // the remainder and clipping the residual can only decrease the reconstructed weight.
        val w = weight.toLongExact()
        val d = divisor.toLongExact()
        val r = remainder.toLongExact()
        bigIntOf(r * (w / d) + minOf(w % d, r))
    }
    else -> remainder * (weight / divisor) + minOf(weight % divisor, remainder)
}
