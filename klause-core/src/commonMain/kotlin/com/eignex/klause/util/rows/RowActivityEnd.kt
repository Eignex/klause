package com.eignex.klause.util.rows

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.numeric.sumDown
import com.eignex.klause.util.numeric.sumUp
import kotlin.math.abs

// One end of a row's activity in binary64: the greatest value the row takes over its bounds, or the least.
//
// Every sum and difference rounds away from the activity, and only when binary64 cannot hold it, so an end met
// without rounding is exact and any other encloses the true one. The caller rounds each term the same way
// ([termUp] for the greatest end, [termDown] for the least). A term that is not finite counts as infinite in
// that direction, and a sum that overflows stops at the outermost value that still encloses it.
@InternalKlauseApi
class RowActivityEnd(private val greatest: Boolean, private var size: Int = 0) {
    private var terms = DoubleArray(size)
    private var sum = 0.0
    private var magnitude = 0.0
    private var infiniteCount = 0
    private var infiniteIndex = -1

    private val infinite: Double get() = if (greatest) Double.POSITIVE_INFINITY else Double.NEGATIVE_INFINITY

    val value: Double get() = if (infiniteCount > 0) infinite else sum

    // No term is left with a finite remainder.
    val isOpen: Boolean get() = infiniteCount > 1

    // The terms that the others leave a finite remainder for.
    val tightenable: IntRange
        get() = when (infiniteCount) {
            0 -> 0 until size
            1 -> infiniteIndex..infiniteIndex
            else -> IntRange.EMPTY
        }

    // Starts a row of [size] terms, each zero until it is added.
    fun reset(size: Int) {
        if (terms.size < size) terms = DoubleArray(size) else terms.fill(0.0, 0, size)
        this.size = size
        sum = 0.0
        magnitude = 0.0
        infiniteCount = 0
        infiniteIndex = -1
    }

    fun add(k: Int, term: Double) {
        if (!term.isFinite()) {
            infiniteCount++
            infiniteIndex = k
            return
        }
        terms[k] = term
        sum = plus(sum, term)
        magnitude += abs(term)
    }

    // This end over every term but [k]. A term that dominates the row is left out by summing the others again, since
    // the rounding of the whole sum could absorb them. At most two terms do, so a pass over the row stays linear.
    fun without(k: Int): Double {
        if (infiniteCount > 0) return if (infiniteCount == 1 && infiniteIndex == k) sum else infinite
        if (abs(terms[k]) <= 0.5 * magnitude) return plus(sum, -terms[k])
        var rest = 0.0
        for (j in 0 until size) if (j != k) rest = plus(rest, terms[j])
        return rest
    }

    private fun plus(a: Double, b: Double): Double = if (greatest) sumUp(a, b) else sumDown(a, b)
}
