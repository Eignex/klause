package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stableMergeSort
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction

internal val LinearSourceExtension.Piecewise.segmentSelectors: Int get() = if (segments.size == 1) 0 else segments.size

internal fun LinearSourceExtension.Piecewise.lowerPiecewise(
    source: LinearSourceProblem,
    columns: IntArray,
    factors: MutableList<Factor>,
    nextBoolean: () -> Int,
    nextReal: () -> Int,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): Boolean {
    val choiceLits = IntArray(segmentSelectors)
    val x = columns[input]
    val y = columns[result]
    val expected = if (tolerance.valueBandSelectors == 0) y else Term.ofRealVar(nextReal())
    val slack = if (expected == y) tolerance.absolute else BigFraction.ZERO
    for ((index, segment) in segments.withIndex()) {
        if (stop.stoppedAfter()) return false
        val lit = if (choiceLits.isEmpty()) Lit.NONE else Lit.make(nextBoolean(), true).also { choiceLits[index] = it }
        val reification = if (lit == Lit.NONE) Linear.Reification.NONE else Linear.Reification.IMPLIED
        fun emit(terms: IntArray, coefficients: List<BigFraction>, op: LinearOp, bound: BigFraction) {
            factors += Linear.exact(terms, coefficients, op, bound, reification = reification, activatorLit = lit)
        }
        segment.lower?.let {
            val bound = tolerance.shift(it, upper = false)
            emit(intArrayOf(x), listOf(BigFraction.ONE), LinearOp.GE, bound)
        }
        segment.upper?.let {
            val bound = tolerance.shift(it, upper = true)
            emit(intArrayOf(x), listOf(BigFraction.ONE), LinearOp.LE, bound)
        }
        if (tolerance.unrestrictedValue) continue
        val terms = intArrayOf(expected, x)
        val coefficients = listOf(BigFraction.ONE, segment.slope.negated())
        if (slack.isZero) {
            emit(terms, coefficients, LinearOp.EQ, segment.offset)
        } else {
            emit(terms, coefficients, LinearOp.GE, segment.offset - slack)
            emit(terms, coefficients, LinearOp.LE, segment.offset + slack)
        }
    }
    if (choiceLits.isNotEmpty()) factors += Cardinality(choiceLits, 1, 1)
    if (expected != y) tolerance.lowerValueBand(y, expected, factors, nextBoolean)
    if (tolerance.unrestrictedValue || (choiceLits.isEmpty() && expected == y)) return true
    val band = source.variableValues[input].numericalDeclarationBand(tolerance, input in source.binaryColumns)
    val lower = band.lower?.fraction()
    val upper = band.upper?.fraction()
    val points = ArrayList<GraphPoint>()
    var left: BigFraction? = null
    var right: BigFraction? = null
    for (segment in segments) {
        if (stop.stoppedAfter()) return false
        val start = segment.lower?.let { tolerance.shift(it, upper = false) }
        val end = segment.upper?.let { tolerance.shift(it, upper = true) }
        val lo = if (lower != null && (start == null || lower > start)) lower else start
        val hi = if (upper != null && (end == null || upper < end)) upper else end
        if (lo != null && hi != null && lo > hi) continue
        if (lo == null) left = segment.slope else points += GraphPoint(lo, segment.value(lo))
        if (hi == null) right = segment.slope else if (hi != lo) points += GraphPoint(hi, segment.value(hi))
        if (lo == null && hi == null) points += GraphPoint(BigFraction.ZERO, segment.offset)
    }
    if (points.isEmpty()) return true
    // Widened ends can interleave. Equal inputs include both sides of a jump and any isolated value.
    val order = stableMergeSort(
        IntArray(points.size) { it }, IntArray(points.size),
        leftFirst = { a, b -> points[a].x <= points[b].x },
        placed = { if (stop.stoppedAfter()) return false },
    )
    val graph = GraphSupport(x, y, tolerance, factors, stop)
    return graph.emit(points, order, left, right, BigFraction.ONE) &&
        graph.emit(points, order, left, right, BigFraction.MINUS_ONE)
}

private class GraphPoint(val x: BigFraction, val y: BigFraction) {
    fun slopeTo(other: GraphPoint): BigFraction = (other.y - y) * (other.x - x).reciprocal()

    fun aboveChord(first: GraphPoint, last: GraphPoint): Boolean =
        (y - first.y) * (last.x - x) > (last.y - y) * (x - first.x)
}

private class GraphSupport(
    x: Int,
    y: Int,
    private val tolerance: LinearExtensionTolerance,
    private val factors: MutableList<Factor>,
    private val stop: ExecutionControl,
) {
    private val terms = intArrayOf(y, x)
    private val ratio = (BigFraction.ONE + tolerance.relative) * (BigFraction.ONE - tolerance.relative).reciprocal()
    private val inverse = ratio.reciprocal()

    // The upper edge of the value band is a maximum of affine functions. Its chord covers the
    // entire segment, and only the relative terms can change the slope at infinity.
    private fun upper(value: BigFraction, slack: BigFraction): BigFraction {
        val absolute = value + slack
        if (tolerance.relative.isZero) return absolute
        val relative = value * if (value.signum() < 0) inverse else ratio
        return if (relative > absolute) relative else absolute
    }

    // Build the upper hull of y and of -y. A supporting slope must also dominate both extrapolation rays.
    fun emit(
        points: List<GraphPoint>,
        order: IntArray,
        left: BigFraction?,
        right: BigFraction?,
        sign: BigFraction,
    ): Boolean {
        val maximum = left?.let { upper((sign * it).negated(), BigFraction.ZERO).negated() }
        val minimum = right?.let { upper(sign * it, BigFraction.ZERO) }
        if (minimum != null && maximum != null && minimum > maximum) return true
        val hull = ArrayList<GraphPoint>()
        for (index in order) {
            if (stop.stoppedAfter()) return false
            val point = points[index]
            val next = GraphPoint(point.x, upper(sign * point.y, tolerance.absolute))
            if (hull.isNotEmpty() && hull.last().x == next.x) {
                if (hull.last().y >= next.y) continue
                hull.removeAt(hull.lastIndex)
            }
            while (hull.size >= 2) {
                if (stop.stoppedAfter()) return false
                val last = hull.last()
                if (last.aboveChord(hull[hull.lastIndex - 1], next)) break
                hull.removeAt(hull.lastIndex)
            }
            hull += next
        }
        fun support(point: GraphPoint, slope: BigFraction) {
            factors += Linear.exact(terms, listOf(sign, slope.negated()), LinearOp.LE, point.y - slope * point.x)
        }
        var first = 0
        var last = hull.lastIndex
        for (i in 0 until hull.lastIndex) {
            if (stop.stoppedAfter()) return false
            val slope = hull[i].slopeTo(hull[i + 1])
            when {
                maximum != null && slope >= maximum -> first = i + 1
                minimum != null && slope <= minimum -> {
                    last = i
                    break
                }

                else -> support(hull[i], slope)
            }
        }
        if (maximum != null) support(hull[first], maximum)
        if (minimum != null && minimum != maximum) support(hull[last], minimum)
        if (hull.size == 1 && maximum == null && minimum == null) support(hull.single(), BigFraction.ZERO)
        return true
    }
}
