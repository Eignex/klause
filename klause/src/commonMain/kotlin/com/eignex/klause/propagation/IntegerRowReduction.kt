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
import com.eignex.util.numbers.maxOf
import com.eignex.util.numbers.minOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.rem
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
// result holds wherever the reason does.
internal fun IntegerConflictRow.dividedAtPivot(
    state: PropagationState,
    variable: Int,
    budget: ArithmeticLearningBudget? = null,
): IntegerConflictRow? {
    val divisor = coefficient(variable).abs()
    if (divisor == BIG_ZERO) return null
    return divided(state, divisor, budget)
}

// Divides a row whose activity leaves word arithmetic as a whole, so a wide resolvent can still be retained. Rounding a
// weight up adds less than one to its quotient, so the divided activity is at most activity/divisor plus the summed
// root magnitudes; the divisor is the smallest that this bound guarantees to fit. Null when those magnitudes alone
// fill the room, or as [divided].
internal fun IntegerConflictRow.dividedIntoWord(
    state: PropagationState,
    budget: ArithmeticLearningBudget? = null,
): IntegerConflictRow? {
    var activity = BIG_ZERO
    var magnitudes = BIG_ZERO
    for (index in variables.indices) {
        budget?.spend()
        val domain = state.rootDomains[variables[index]]
        val magnitude = maxOf(bigIntOf(domain.min).abs(), bigIntOf(domain.max).abs())
        budget?.scalar(coefficients[index], magnitude)
        activity += coefficients[index].abs() * magnitude
        magnitudes += magnitude
    }
    // A quarter of the word leaves the bound and the term widths the word kernel also checks.
    val room = bigIntOf(Long.MAX_VALUE / 4) - magnitudes
    if (room <= BIG_ZERO) return null
    budget?.scalar(activity, room)
    val divisor = ceilDiv(activity, room)
    if (divisor <= BIG_ONE) return null
    return divided(state, divisor, budget)
}

// Divides by [divisor] over distances from the declared box endpoint that maximizes the activity. Each term the
// divisor does not divide is either weakened by its remainder or rounded up, whichever keeps more of the row's
// violation on the live box. Null when a coordinate has no declared domain or the divided row holds trivially.
private fun IntegerConflictRow.divided(
    state: PropagationState,
    divisor: BigInt,
    budget: ArithmeticLearningBudget?,
): IntegerConflictRow? {
    if (divisor == BIG_ONE) return this
    budget?.spend(work = variables.size.toLong(), bytes = variables.size.toLong() * 96)
    val origins = Array(variables.size) { BIG_ZERO }
    val spans = Array(variables.size) { BIG_ZERO }
    val reaches = Array(variables.size) { BIG_ZERO }
    val weights = Array(variables.size) { BIG_ZERO }
    budget?.scalar(bound)
    var degree = -bound
    for (index in variables.indices) {
        budget?.spend()
        val declared = state.problem.intDomainOrNull(variables[index]) ?: return null
        val live = state.intDomains[variables[index]]
        val coefficient = coefficients[index]
        val positive = coefficient > BIG_ZERO
        origins[index] = bigIntOf(if (positive) declared.max else declared.min)
        budget?.scalar(bigIntOf(declared.max), bigIntOf(declared.min))
        spans[index] = bigIntOf(declared.max) - bigIntOf(declared.min)
        reaches[index] = if (positive) bigIntOf(declared.max) - bigIntOf(live.min)
        else bigIntOf(live.max) - bigIntOf(declared.min)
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
