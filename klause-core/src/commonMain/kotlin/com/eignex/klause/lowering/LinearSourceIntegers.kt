package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
fun LinearSourceProblem.integralRealBounds(
    stop: ExecutionControl,
): Array<Pair<BigFraction, BigFraction>?>? {
    if (stop()) return null
    val integral = BooleanArray(variableValues.size)
    val lower = arrayOfNulls<BigFraction>(variableValues.size)
    val upper = arrayOfNulls<BigFraction>(variableValues.size)
    val result = arrayOfNulls<Pair<BigFraction, BigFraction>>(variableValues.size)
    for ((id, variable) in variableValues.withIndex()) {
        if (stop.stoppedAfter()) return null
        integral[id] = variable.integer
        lower[id] = variable.lower?.fraction()?.ceil()
        upper[id] = variable.upper?.fraction()?.floor()
    }
    val definitions = ArrayList<Pair<Map<Int, BigFraction>, BigFraction>>()
    for (row in rowValues) {
        if (stop.stoppedAfter()) return null
        val rowLower = row.lower
        if (row.indicator != null || rowLower == null || rowLower != row.upper) continue
        val terms = linkedMapOf<Int, BigFraction>()
        for (term in row.termValues) {
            if (stop.stoppedAfter()) return null
            val sum = (terms[term.column] ?: BigFraction.ZERO) + term.coefficient.fraction()
            if (sum.isZero) terms.remove(term.column) else terms[term.column] = sum
        }
        definitions += terms to rowLower.fraction()
    }
    do {
        var changed = false
        for ((terms, bound) in definitions) {
            if (stop.stoppedAfter()) return null
            var target = -1
            var multiple = false
            for (column in terms.keys) {
                if (stop.stoppedAfter()) return null
                if (!integral[column]) {
                    if (target >= 0) multiple = true else target = column
                }
            }
            if (target < 0 || multiple) continue
            val inverse = requireNotNull(terms[target]).reciprocal()
            val constant = bound * inverse
            if (!constant.isInteger) continue
            var minimum = constant
            var maximum = constant
            var supported = true
            for ((column, value) in terms) {
                if (stop.stoppedAfter()) return null
                if (column == target) continue
                val weight = (value * inverse).negated()
                val lo = lower[column]
                val hi = upper[column]
                if (!weight.isInteger || lo == null || hi == null) {
                    supported = false
                    break
                }
                val first = weight * lo
                val second = weight * hi
                if (first <= second) {
                    minimum += first
                    maximum += second
                } else {
                    minimum += second
                    maximum += first
                }
            }
            if (!supported) continue
            lower[target]?.let { if (it > minimum) minimum = it }
            upper[target]?.let { if (it < maximum) maximum = it }
            if (minimum.numeratorLongOrNull() == null || maximum.numeratorLongOrNull() == null) continue
            integral[target] = true
            lower[target] = minimum
            upper[target] = maximum
            result[target] = minimum to maximum
            changed = true
        }
    } while (changed)
    return result.takeUnless { stop() }
}
