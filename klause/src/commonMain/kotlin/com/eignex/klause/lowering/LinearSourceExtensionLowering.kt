package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal val LinearSourceExtension.selectors: Int get() = when (this) {
    is LinearSourceExtension.OrderedSet -> when {
        adjacentPair && columns.size > 2 -> 2 * columns.size - 3
        !adjacentPair && columns.size > 1 -> columns.size
        else -> 0
    }

    is LinearSourceExtension.SemiRange -> 1
}

internal fun LinearSourceExtension.lower(
    columns: IntArray,
    factors: MutableList<Factor>,
    nextSelector: () -> Int,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): Boolean = when (this) {
    is LinearSourceExtension.OrderedSet -> lowerOrderedSet(columns, factors, nextSelector, tolerance, stop)
    is LinearSourceExtension.SemiRange -> {
        stop.charge(1L)
        if (stop()) false else {
            val selector = nextSelector()
            val term = columns[column]
            factors.addInactiveBound(selector, term, tolerance.absolute)
            lower?.let { bound ->
                factors += enabledBound(selector, true, term, LinearOp.GE, tolerance.shift(bound, upper = false))
            }
            upper?.let { bound ->
                factors += enabledBound(selector, true, term, LinearOp.LE, tolerance.shift(bound, upper = true))
            }
            true
        }
    }
}

private fun LinearSourceExtension.OrderedSet.lowerOrderedSet(
    terms: IntArray,
    factors: MutableList<Factor>,
    nextSelector: () -> Int,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): Boolean {
    if (selectors == 0) return true
    val windows = if (adjacentPair) columns.size - 1 else columns.size
    val chosen = IntArray(windows) {
        stop.charge(1L)
        if (stop()) return false
        nextSelector()
    }
    factors += Linear(IntArray(windows) { 1 }, chosen, LinearOp.EQ, 1)
    for ((position, column) in columns.withIndex()) {
        stop.charge(1L)
        if (stop()) return false
        // At an interior SOS2 position, either adjacent window can contain the member.
        val active = if (!adjacentPair || position == 0) chosen[position]
        else if (position == columns.lastIndex) chosen.last()
        else nextSelector().also {
            factors += Linear(intArrayOf(1, 1, -1), intArrayOf(chosen[position - 1], chosen[position], it),
                LinearOp.EQ, 0)
        }
        factors.addInactiveBound(active, terms[column], tolerance.absolute)
    }
    return true
}

private fun enabledBound(
    selector: Int,
    whenOne: Boolean,
    term: Int,
    op: LinearOp,
    bound: BigFraction,
): LinearIndicator = LinearIndicator(selector, whenOne,
    ExactLinear.of(intArrayOf(term), listOf(BigFraction.ONE), op, bound))

private fun MutableList<Factor>.addInactiveBound(selector: Int, term: Int, slack: BigFraction) {
    if (slack.isZero) {
        add(enabledBound(selector, false, term, LinearOp.EQ, BigFraction.ZERO))
    } else {
        add(enabledBound(selector, false, term, LinearOp.GE, slack.negated()))
        add(enabledBound(selector, false, term, LinearOp.LE, slack))
    }
}

internal class LinearExtensionTolerance(tolerance: SourceTolerance?) {
    val absolute: BigFraction = tolerance?.absolute?.fraction() ?: BigFraction.ZERO
    private val relative: BigFraction = tolerance?.relative?.fraction() ?: BigFraction.ZERO

    // A guarded branch can enter exact integer propagation before the float engine reads its row.
    fun shift(bound: SemanticRational, upper: Boolean): BigFraction {
        val value = bound.fraction()
        val relativeSlack = relative * if (value.signum() < 0) value.negated() else value
        val slack = if (relativeSlack > absolute) relativeSlack else absolute
        return if (upper) value + slack else value - slack
    }
}

private fun SemanticRational.fraction(): BigFraction = BigFraction.of(numerator, denominator)
