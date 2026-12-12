package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal val LinearSourceExtension.auxiliaryReals: Int
    get() = if (this is LinearSourceExtension.AbsoluteSum) operands.size else 0

internal val LinearSourceExtension.selectors: Int get() = when (this) {
    is LinearSourceExtension.OrderedSet -> when {
        adjacentPair && columns.size > 2 -> 2 * columns.size - 3
        !adjacentPair && columns.size > 1 -> columns.size
        else -> 0
    }

    is LinearSourceExtension.SemiRange -> 1
    is LinearSourceExtension.Extremum -> extremumSelectors(result, operands.map {
        ExtremumOperand(it.column, it.negated)
    }, constant?.let { BigFraction.of(it.numerator, it.denominator) })
    is LinearSourceExtension.AbsoluteSum -> operands.size * 2
    is LinearSourceExtension.BooleanFold -> 0
    is LinearSourceExtension.Piecewise -> if (segments.size == 1) 0 else segments.size
}

internal fun LinearSourceExtension.lower(
    columns: IntArray,
    factors: MutableList<Factor>,
    nextSelector: () -> Int,
    nextReal: () -> Int,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): Boolean = when (this) {
    is LinearSourceExtension.OrderedSet -> lowerOrderedSet(columns, factors, nextSelector, tolerance, stop)
    is LinearSourceExtension.Extremum -> {
        require(tolerance.relative.isZero) { "extremum constraints require zero relative feasibility tolerance" }
        stop.charge(operands.size.toLong() + 1L)
        if (stop()) false else {
            lowerExtremum(columns[result], operands.map { ExtremumOperand(columns[it.column], it.negated) },
                constant?.let { BigFraction.of(it.numerator, it.denominator) }, maximum, factors, nextSelector,
                slack = tolerance.absolute)
            true
        }
    }

    is LinearSourceExtension.AbsoluteSum -> lowerAbsoluteSum(columns, factors, nextSelector, nextReal, tolerance, stop)
    is LinearSourceExtension.BooleanFold -> lowerBooleanFold(columns, factors, stop)
    is LinearSourceExtension.Piecewise -> lowerPiecewise(columns, factors, nextSelector, tolerance, stop)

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
    val relative: BigFraction = tolerance?.relative?.fraction() ?: BigFraction.ZERO

    // A guarded branch can enter exact integer propagation before the float engine reads its row.
    fun shift(bound: SemanticRational, upper: Boolean): BigFraction {
        val value = bound.fraction()
        val relativeSlack = relative * if (value.signum() < 0) value.negated() else value
        val slack = if (relativeSlack > absolute) relativeSlack else absolute
        return if (upper) value + slack else value - slack
    }
}

private fun SemanticRational.fraction(): BigFraction = BigFraction.of(numerator, denominator)

private fun LinearSourceExtension.BooleanFold.lowerBooleanFold(
    terms: IntArray,
    factors: MutableList<Factor>,
    stop: ExecutionControl,
): Boolean {
    val resultId = Term.intVar(terms[result])
    val arguments = operands.distinct()
    val comparison = if (conjunction) LinearOp.LE else LinearOp.GE
    for (column in arguments) {
        stop.charge(1L)
        if (stop()) return false
        if (column == result) continue
        factors += Linear(intArrayOf(1, -1), intArrayOf(resultId, Term.intVar(terms[column])), comparison, 0)
    }
    if (result !in arguments) {
        val inputs = IntArray(arguments.size + 1) { index ->
            if (index == 0) resultId else Term.intVar(terms[arguments[index - 1]])
        }
        val coefficients = IntArray(inputs.size) { if (it == 0) 1 else -1 }
        factors += if (conjunction) Linear(coefficients, inputs, LinearOp.GE, 1 - arguments.size)
        else Linear(coefficients, inputs, LinearOp.LE, 0)
    }
    return true
}

private fun LinearSourceExtension.AbsoluteSum.lowerAbsoluteSum(
    terms: IntArray,
    factors: MutableList<Factor>,
    nextSelector: () -> Int,
    nextReal: () -> Int,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): Boolean {
    require(tolerance.relative.isZero) { "one-norm constraints require zero relative feasibility tolerance" }
    val coordinates = IntArray(operands.size + 1)
    coordinates[0] = terms[result]
    for ((index, operand) in operands.withIndex()) {
        stop.charge(1L)
        if (stop()) return false
        val argument = terms[operand]
        val absolute = Term.ofRealVar(nextReal())
        coordinates[index + 1] = absolute
        lowerExtremum(absolute, listOf(ExtremumOperand(argument), ExtremumOperand(argument, negated = true)),
            null, max = true, factors, nextSelector)
    }
    val coefficients = List(coordinates.size) { if (it == 0) BigFraction.ONE else BigFraction.MINUS_ONE }
    val slack = tolerance.absolute
    factors += if (slack.isZero) ExactLinear.of(coordinates, coefficients, LinearOp.EQ, BigFraction.ZERO)
    else ExactLinearInterval.of(coordinates, coefficients, slack.negated(), slack)
    return true
}
