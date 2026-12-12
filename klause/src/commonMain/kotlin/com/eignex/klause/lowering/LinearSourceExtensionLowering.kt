package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.SemanticRational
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
    stop: ExecutionControl,
): Boolean = when (this) {
    is LinearSourceExtension.OrderedSet -> lowerOrderedSet(columns, factors, nextSelector, stop)
    is LinearSourceExtension.SemiRange -> {
        stop.charge(1L)
        if (stop()) false else {
            val selector = nextSelector()
            val term = columns[column]
            factors += enabledBound(selector, false, term, LinearOp.EQ, SemanticRational.ZERO)
            lower?.let { factors += enabledBound(selector, true, term, LinearOp.GE, it) }
            upper?.let { factors += enabledBound(selector, true, term, LinearOp.LE, it) }
            true
        }
    }
}

private fun LinearSourceExtension.OrderedSet.lowerOrderedSet(
    terms: IntArray,
    factors: MutableList<Factor>,
    nextSelector: () -> Int,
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
        factors += enabledBound(active, false, terms[column], LinearOp.EQ, SemanticRational.ZERO)
    }
    return true
}

private fun enabledBound(
    selector: Int,
    whenOne: Boolean,
    term: Int,
    op: LinearOp,
    bound: SemanticRational,
): LinearIndicator = LinearIndicator(selector, whenOne,
    ExactLinear.of(intArrayOf(term), listOf(BigFraction.ONE), op, BigFraction.of(bound.numerator, bound.denominator)))
