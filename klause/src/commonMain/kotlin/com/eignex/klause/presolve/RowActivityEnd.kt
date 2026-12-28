package com.eignex.klause.presolve

import kotlin.math.abs

// One end of a row's activity in binary64, with the summed term magnitudes and real column bound slacks
// that its rounding error and source-feasible envelope grow with.
internal class RowActivityEnd(size: Int) {
    private val terms = DoubleArray(size)
    private val boundSlacks = DoubleArray(size)
    private var sum = 0.0
    private var boundSlackSum = 0.0
    private var infCount = 0
    private var infIdx = -1
    var magnitude = 0.0
        private set

    // No term is left with a finite remainder.
    val isOpen: Boolean get() = infCount > 1

    private val overflows: Boolean get() = !sum.isFinite() || !magnitude.isFinite() || !boundSlackSum.isFinite()

    fun add(k: Int, term: Double, boundSlack: Double) {
        if (term.isFinite()) {
            terms[k] = term
            boundSlacks[k] = boundSlack
            sum += term
            magnitude += abs(term)
            boundSlackSum += boundSlack
        } else {
            infCount++
            infIdx = k
        }
    }

    // This end moved outward by its rounding error, or infinite when it has no finite sum.
    fun outward(gamma: Double, sign: Double): Double {
        if (infCount > 0 || overflows) return sign * Double.POSITIVE_INFINITY
        return sum + sign * (gamma * magnitude + RELAXED_ROUNDING_ERROR_FLOOR)
    }

    // This end moved outward by both rounding error and every finite real column's bound slack.
    fun outwardWithBoundSlack(gamma: Double, sign: Double): Double {
        if (infCount > 0 || overflows) return sign * Double.POSITIVE_INFINITY
        return sum + sign * (boundSlackSum * (1.0 + gamma) + gamma * magnitude + RELAXED_ROUNDING_ERROR_FLOOR)
    }

    // The terms that the others leave a finite remainder for.
    val tightenable: IntRange
        get() = when {
            overflows || infCount > 1 -> IntRange.EMPTY
            infCount == 1 -> infIdx..infIdx
            else -> terms.indices
        }

    // Writes [sumWithout, magWithout, slackWithout, errMag] for all terms except k.
    // Recomputes directly when term k dominates the sum or bound-slack sum (at most twice per row, so O(n)
    // total across the row), eliminating catastrophic cancellation when a real column carries a huge bound.
    fun remainderWithout(k: Int, out: DoubleArray) {
        if (infCount == 1) {
            out[0] = sum
            out[1] = magnitude
            out[2] = boundSlackSum
            out[3] = magnitude
            return
        }
        if (abs(terms[k]) <= 0.5 * magnitude && boundSlacks[k] <= 0.5 * boundSlackSum) {
            out[0] = sum - terms[k]
            out[1] = (magnitude - abs(terms[k])).coerceAtLeast(0.0)
            out[2] = (boundSlackSum - boundSlacks[k]).coerceAtLeast(0.0)
            out[3] = magnitude
            return
        }
        var s = 0.0
        var m = 0.0
        var b = 0.0
        for (j in terms.indices) {
            if (j == k) continue
            val t = terms[j]
            s += t
            m += abs(t)
            b += boundSlacks[j]
        }
        out[0] = s
        out[1] = m
        out[2] = b
        out[3] = m
    }
}
