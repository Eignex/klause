package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.factor.arithmetic.LinearIntervalIndicator
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal fun LinearSourceProblem.extensionsWithFixedZeroCounts(stop: ExecutionControl): List<LinearSourceExtension>? {
    val absolute = semantics.effective.feasibilityTolerance?.absolute ?: SemanticRational.ZERO
    if (extensions.isEmpty() || absolute != SemanticRational.ZERO) return extensions
    return extensions.map { extension ->
        stop.charge(1L)
        if (stop()) return null
        if (extension !is LinearSourceExtension.NonzeroCount) return@map extension
        val operands = extension.operands.filter { column ->
            stop.charge(1L)
            if (stop()) return null
            val variable = variableValues[column]
            // Relative declaration tolerance leaves a zero endpoint at zero.
            variable.lower != SemanticRational.ZERO || variable.upper != SemanticRational.ZERO
        }
        if (operands.size == extension.operands.size) extension else {
            LinearSourceExtension.NonzeroCount(extension.result, operands)
        }
    }
}

internal fun LinearSourceExtension.auxiliaryReals(tolerance: LinearExtensionTolerance): Int = when (this) {
    is LinearSourceExtension.AbsoluteSum -> when {
        tolerance.unrestrictedValue -> 0
        tolerance.relative.isZero -> operands.size
        else -> operands.size + 1
    }

    is LinearSourceExtension.Extremum, is LinearSourceExtension.NonzeroCount, is LinearSourceExtension.Piecewise ->
        if (tolerance.valueBandSelectors == 0) 0 else 1
    else -> 0
}

internal fun LinearSourceExtension.auxiliaryBooleans(tolerance: LinearExtensionTolerance): Int = when (this) {
    is LinearSourceExtension.NonzeroCount -> if (tolerance.unrestrictedValue) 0 else operands.size * 2
    is LinearSourceExtension.Logical -> auxiliaryBooleans()
    else -> 0
}

internal fun LinearSourceExtension.selectors(tolerance: LinearExtensionTolerance): Int = when (this) {
    is LinearSourceExtension.OrderedSet -> when {
        adjacentPair && columns.size > 2 -> 2 * columns.size - 3
        !adjacentPair && columns.size > 1 -> columns.size
        else -> 0
    }

    is LinearSourceExtension.SemiRange -> 1
    is LinearSourceExtension.Complementarity -> complementaritySelectors(tolerance)
    is LinearSourceExtension.Extremum -> if (tolerance.unrestrictedValue) 0 else {
        val expected = result.takeIf { tolerance.relative.isZero }
        extremumSelectors(expected, operands.map { ExtremumOperand(it.column, it.negated) }, constant?.fraction()) +
            tolerance.valueBandSelectors
    }

    is LinearSourceExtension.AbsoluteSum -> if (tolerance.unrestrictedValue) 0
    else operands.size * 2 + tolerance.valueBandSelectors
    is LinearSourceExtension.NonzeroCount -> if (tolerance.unrestrictedValue) 0
    else operands.size * 2 + tolerance.valueBandSelectors
    is LinearSourceExtension.BooleanFold, is LinearSourceExtension.Logical -> 0
    is LinearSourceExtension.Piecewise -> segmentSelectors + tolerance.valueBandSelectors
}

internal fun LinearSourceExtension.lower(
    columns: IntArray,
    factors: MutableList<Factor>,
    nextSelector: () -> Int,
    nextReal: () -> Int,
    nextBoolean: () -> Int,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): Boolean = when (this) {
    is LinearSourceExtension.OrderedSet -> lowerOrderedSet(columns, factors, nextSelector, tolerance, stop)
    is LinearSourceExtension.Extremum -> lowerSourceExtremum(columns, factors, nextSelector, nextReal, tolerance, stop)
    is LinearSourceExtension.AbsoluteSum -> lowerAbsoluteSum(columns, factors, nextSelector, nextReal, tolerance, stop)
    is LinearSourceExtension.NonzeroCount ->
        lowerNonzeroCount(columns, factors, nextSelector, nextReal, nextBoolean, tolerance, stop)
    is LinearSourceExtension.BooleanFold -> lowerBooleanFold(columns, factors, stop)
    is LinearSourceExtension.Piecewise -> lowerPiecewise(columns, factors, nextSelector, nextReal, tolerance, stop)
    is LinearSourceExtension.Complementarity -> lowerComplementarity(columns, factors, nextSelector, tolerance, stop)
    is LinearSourceExtension.Logical -> lower(columns, factors, nextBoolean, stop)

    is LinearSourceExtension.SemiRange -> {
        stop.charge(1L)
        if (stop()) false else {
            val selector = nextSelector()
            val term = columns[column]
            factors.addInactiveBound(selector, term, tolerance.absolute)
            lower?.let { bound ->
                val side = tolerance.shift(bound.fraction(), upper = false)
                factors += enabledBound(selector, true, term, LinearOp.GE, side)
            }
            upper?.let { bound ->
                val side = tolerance.shift(bound.fraction(), upper = true)
                factors += enabledBound(selector, true, term, LinearOp.LE, side)
            }
            true
        }
    }
}

private fun LinearSourceExtension.Complementarity.complementaritySelectors(tolerance: LinearExtensionTolerance): Int =
    when {
        tolerance.unrestrictedValue || lower == upper -> 0
        lower == null || upper == null -> 2
        else -> 3
    }

private fun LinearSourceExtension.Complementarity.lowerComplementarity(
    terms: IntArray,
    factors: MutableList<Factor>,
    nextSelector: () -> Int,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): Boolean {
    stop.charge(1L)
    if (stop()) return false
    if (tolerance.unrestrictedValue || (lower != null && lower == upper)) return true
    val bodyTerm = terms[body]
    val slack = tolerance.absolute
    if (lower == null && upper == null) {
        factors += Linear.exactInterval(intArrayOf(bodyTerm), listOf(BigFraction.ONE), slack.negated(), slack)
        return true
    }
    val choices = ArrayList<Int>(complementaritySelectors(tolerance))
    val stationary = nextSelector().also { choices += it }
    factors += enabledBound(stationary, true, bodyTerm, LinearOp.GE, slack.negated())
    factors += enabledBound(stationary, true, bodyTerm, LinearOp.LE, slack)
    lower?.let {
        val selector = nextSelector().also { choices += it }
        factors += enabledBound(selector, true, terms[column], LinearOp.LE, tolerance.shift(it.fraction(), true))
        factors += enabledBound(selector, true, bodyTerm, LinearOp.GE, slack.negated())
    }
    upper?.let {
        val selector = nextSelector().also { choices += it }
        factors += enabledBound(selector, true, terms[column], LinearOp.GE, tolerance.shift(it.fraction(), false))
        factors += enabledBound(selector, true, bodyTerm, LinearOp.LE, slack)
    }
    factors += Linear(IntArray(choices.size) { 1 }, choices.toIntArray(), LinearOp.EQ, 1)
    return true
}

private fun LinearSourceExtension.OrderedSet.lowerOrderedSet(
    terms: IntArray,
    factors: MutableList<Factor>,
    nextSelector: () -> Int,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): Boolean {
    if (selectors(tolerance) == 0) return true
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
    Linear.exact(intArrayOf(term), listOf(BigFraction.ONE), op, bound))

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
    val unrestrictedValue: Boolean get() = relative >= BigFraction.ONE
    val valueBandSelectors: Int get() = when {
        relative.isZero || unrestrictedValue -> 0
        absolute.isZero -> 2
        else -> 3
    }

    // A guarded branch can enter exact integer propagation before the float engine reads its row.
    fun shift(bound: BigFraction, upper: Boolean): BigFraction {
        val relativeSlack = relative * if (bound.signum() < 0) bound.negated() else bound
        val slack = if (relativeSlack > absolute) relativeSlack else absolute
        return if (upper) bound + slack else bound - slack
    }
}

private fun SemanticRational.fraction(): BigFraction = BigFraction.of(numerator, denominator)

private fun LinearSourceExtension.Extremum.lowerSourceExtremum(
    terms: IntArray,
    factors: MutableList<Factor>,
    nextSelector: () -> Int,
    nextReal: () -> Int,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): Boolean {
    if (tolerance.unrestrictedValue) return true
    stop.charge(operands.size.toLong() + 1L)
    if (stop()) return false
    val sourceResult = terms[result]
    val arguments = operands.map { ExtremumOperand(terms[it.column], it.negated) }
    if (tolerance.relative.isZero) {
        lowerExtremum(sourceResult, arguments, constant?.fraction(), maximum, factors, nextSelector, tolerance.absolute)
    } else {
        val expected = Term.ofRealVar(nextReal())
        lowerExtremum(expected, arguments, constant?.fraction(), maximum, factors, nextSelector)
        tolerance.lowerValueBand(sourceResult, expected, factors, nextSelector)
    }
    return true
}

internal fun LinearExtensionTolerance.lowerValueBand(
    result: Int,
    expected: Int,
    factors: MutableList<Factor>,
    nextSelector: () -> Int,
) {
    val terms = intArrayOf(result, expected)
    val selectors = IntArray(valueBandSelectors) { nextSelector() }
    val narrow = BigFraction.ONE - relative
    val wide = BigFraction.ONE + relative

    // On either sign of the expected value the relative band is bounded by the same two lines in reverse order.
    fun relativeSide(coefficients: List<BigFraction>, comparison: LinearOp, selector: Int) {
        factors += LinearIndicator(selector, true, Linear.exact(terms, coefficients, comparison, BigFraction.ZERO))
    }
    val lowerPositive = listOf(wide, narrow.negated())
    val upperPositive = listOf(narrow, wide.negated())
    relativeSide(lowerPositive, LinearOp.GE, selectors[0])
    relativeSide(upperPositive, LinearOp.LE, selectors[0])
    relativeSide(upperPositive, LinearOp.GE, selectors[1])
    relativeSide(lowerPositive, LinearOp.LE, selectors[1])
    if (!absolute.isZero) {
        val row = Linear.exactInterval(
            terms, listOf(BigFraction.ONE, BigFraction.MINUS_ONE), absolute.negated(), absolute,
        )
        factors += LinearIntervalIndicator(selectors[2], true, row)
    }
    factors += Linear(IntArray(selectors.size) { 1 }, selectors, LinearOp.EQ, 1)
}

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
    if (tolerance.unrestrictedValue) return true
    val coordinates = IntArray(operands.size + 1)
    val sourceResult = terms[result]
    coordinates[0] = if (tolerance.relative.isZero) sourceResult else Term.ofRealVar(nextReal())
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
    val slack = if (tolerance.relative.isZero) tolerance.absolute else BigFraction.ZERO
    factors += if (slack.isZero) Linear.exact(coordinates, coefficients, LinearOp.EQ, BigFraction.ZERO)
    else Linear.exactInterval(coordinates, coefficients, slack.negated(), slack)
    if (!tolerance.relative.isZero) tolerance.lowerValueBand(sourceResult, coordinates[0], factors, nextSelector)
    return true
}

private fun LinearSourceExtension.NonzeroCount.lowerNonzeroCount(
    terms: IntArray,
    factors: MutableList<Factor>,
    nextSelector: () -> Int,
    nextReal: () -> Int,
    nextBoolean: () -> Int,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): Boolean {
    if (tolerance.unrestrictedValue) return true
    val sourceResult = terms[result]
    val coordinates = IntArray(operands.size * 2 + 1)
    coordinates[0] = if (tolerance.relative.isZero) sourceResult else Term.ofRealVar(nextReal())
    for ((index, operand) in operands.withIndex()) {
        stop.charge(1L)
        if (stop()) return false
        val term = intArrayOf(terms[operand])
        val coefficient = listOf(BigFraction.ONE)
        val negative = nextBoolean()
        val positive = nextBoolean()
        val negativeSelector = nextSelector()
        val positiveSelector = nextSelector()
        factors += Linear.exact(
            term, coefficient, LinearOp.LE, BigFraction.ZERO, strict = true,
            reification = Linear.Reification.EQUIVALENT, activatorLit = Lit.make(negative, true),
        )
        factors += Linear.exact(
            term, coefficient, LinearOp.GE, BigFraction.ZERO, strict = true,
            reification = Linear.Reification.EQUIVALENT, activatorLit = Lit.make(positive, true),
        )
        factors += Clause(intArrayOf(Lit.make(negative, false), Lit.make(positive, false)))
        channelBoolTo01(factors, negative, negativeSelector)
        channelBoolTo01(factors, positive, positiveSelector)
        coordinates[2 * index + 1] = Term.ofIntVar(negativeSelector)
        coordinates[2 * index + 2] = Term.ofIntVar(positiveSelector)
    }
    val coefficients = List(coordinates.size) { if (it == 0) BigFraction.ONE else BigFraction.MINUS_ONE }
    val slack = if (tolerance.relative.isZero) tolerance.absolute else BigFraction.ZERO
    factors += if (slack.isZero) Linear.exact(coordinates, coefficients, LinearOp.EQ, BigFraction.ZERO)
    else Linear.exactInterval(coordinates, coefficients, slack.negated(), slack)
    if (!tolerance.relative.isZero) tolerance.lowerValueBand(sourceResult, coordinates[0], factors, nextSelector)
    return true
}
