package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceVariable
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
        if (stop.stoppedAfter()) return null
        if (extension !is LinearSourceExtension.NonzeroCount) return@map extension
        val operands = extension.operands.filter { column ->
            if (stop.stoppedAfter()) return null
            val variable = variableValues[column]
            // Relative declaration tolerance leaves a zero endpoint at zero.
            variable.lower != SemanticRational.ZERO || variable.upper != SemanticRational.ZERO
        }
        if (operands.size == extension.operands.size) extension else {
            LinearSourceExtension.NonzeroCount(extension.result, operands)
        }
    }
}

@InternalKlauseApi
fun LinearSourceExtension.AbsoluteSum.signs(
    source: LinearSourceProblem,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): IntArray? {
    if (tolerance.unrestrictedValue) return IntArray(0)
    return IntArray(operands.size) { index ->
        if (stop.stoppedAfter()) return null
        val column = operands[index]
        val band = source.variableValues[column].numericalDeclarationBand(tolerance, column in source.binaryColumns)
        val bandLower = band.lower
        val bandUpper = band.upper
        when {
            bandLower != null && bandLower >= SemanticRational.ZERO -> 1
            bandUpper != null && bandUpper <= SemanticRational.ZERO -> -1
            else -> 0
        }
    }
}

internal fun LinearSourceExtension.auxiliaryReals(
    tolerance: LinearExtensionTolerance,
    choices: Int,
): Int = when (this) {
    is LinearSourceExtension.AbsoluteSum -> when {
        tolerance.unrestrictedValue -> 0
        tolerance.relative.isZero -> choices
        else -> choices + 1
    }

    is LinearSourceExtension.Extremum, is LinearSourceExtension.NonzeroCount, is LinearSourceExtension.Piecewise ->
        if (tolerance.valueBandSelectors == 0) 0 else 1
    else -> 0
}

internal fun LinearSourceExtension.auxiliaryBooleans(
    tolerance: LinearExtensionTolerance,
    choices: Int,
): Int = when (this) {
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
    else choices * 2 + tolerance.valueBandSelectors
    is LinearSourceExtension.NonzeroCount -> if (tolerance.unrestrictedValue) 0
    else operands.size * 2 + tolerance.valueBandSelectors
    is LinearSourceExtension.BooleanFold -> 0
    is LinearSourceExtension.Logical -> auxiliaryBooleans()
    is LinearSourceExtension.Piecewise -> segmentSelectors + tolerance.valueBandSelectors
}

@InternalKlauseApi
fun LinearSourceExtension.lower(
    source: LinearSourceProblem,
    columns: IntArray,
    signs: IntArray?,
    factors: MutableList<Factor>,
    nextReal: () -> Int,
    nextBoolean: () -> Int,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): Boolean = when (this) {
    is LinearSourceExtension.OrderedSet -> lowerOrderedSet(source, columns, factors, nextBoolean, tolerance, stop)
    is LinearSourceExtension.Extremum -> lowerSourceExtremum(columns, factors, nextBoolean, nextReal, tolerance, stop)
    is LinearSourceExtension.AbsoluteSum ->
        lowerAbsoluteSum(columns, checkNotNull(signs), factors, nextBoolean, nextReal, tolerance, stop)
    is LinearSourceExtension.NonzeroCount -> lowerNonzeroCount(columns, factors, nextReal, nextBoolean, tolerance, stop)
    is LinearSourceExtension.BooleanFold -> lowerBooleanFold(columns, factors, stop)
    is LinearSourceExtension.Piecewise ->
        lowerPiecewise(source, columns, factors, nextBoolean, nextReal, tolerance, stop)
    is LinearSourceExtension.Complementarity -> lowerComplementarity(columns, factors, nextBoolean, tolerance, stop)
    is LinearSourceExtension.Logical -> lower(columns, factors, nextBoolean, stop)

    is LinearSourceExtension.SemiRange -> {
        if (stop.stoppedAfter()) false else {
            val selector = nextBoolean()
            val term = columns[column]
            val discrete = Term.isInt(term)
            factors.addInactiveBound(selector, term, if (discrete) tolerance.absolute else BigFraction.ZERO)
            lower?.let { bound ->
                val side = if (discrete) tolerance.shift(bound.fraction(), upper = false) else bound.fraction()
                factors += enabledBound(selector, true, term, LinearOp.GE, side)
            }
            upper?.let { bound ->
                val side = if (discrete) tolerance.shift(bound.fraction(), upper = true) else bound.fraction()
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
    nextBoolean: () -> Int,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): Boolean {
    if (stop.stoppedAfter()) return false
    if (tolerance.unrestrictedValue || (lower != null && lower == upper)) return true
    val bodyTerm = terms[body]
    val slack = tolerance.absolute
    if (lower == null && upper == null) {
        factors += Linear.exactInterval(intArrayOf(bodyTerm), listOf(BigFraction.ONE), slack.negated(), slack)
        return true
    }
    val choiceLits = ArrayList<Int>(complementaritySelectors(tolerance))
    val stationary = nextBoolean().also { choiceLits += Lit.make(it, true) }
    factors += enabledBound(stationary, true, bodyTerm, LinearOp.GE, slack.negated())
    factors += enabledBound(stationary, true, bodyTerm, LinearOp.LE, slack)
    lower?.let {
        val selector = nextBoolean().also { choiceLits += Lit.make(it, true) }
        factors += enabledBound(selector, true, terms[column], LinearOp.LE, tolerance.shift(it.fraction(), true))
        factors += enabledBound(selector, true, bodyTerm, LinearOp.GE, slack.negated())
    }
    upper?.let {
        val selector = nextBoolean().also { choiceLits += Lit.make(it, true) }
        factors += enabledBound(selector, true, terms[column], LinearOp.GE, tolerance.shift(it.fraction(), false))
        factors += enabledBound(selector, true, bodyTerm, LinearOp.LE, slack)
    }
    factors += Cardinality(choiceLits.toIntArray(), 1, 1)
    return true
}

private fun LinearSourceExtension.OrderedSet.lowerOrderedSet(
    source: LinearSourceProblem,
    terms: IntArray,
    factors: MutableList<Factor>,
    nextBoolean: () -> Int,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): Boolean {
    val windows = if (adjacentPair) columns.size - 1 else columns.size
    if (windows <= 1) return true
    val chosen = IntArray(windows) {
        if (stop.stoppedAfter()) return false
        nextBoolean()
    }
    factors += Cardinality(IntArray(windows) { Lit.make(chosen[it], true) }, 1, 1)
    for ((position, column) in columns.withIndex()) {
        if (stop.stoppedAfter()) return false
        // At an interior SOS2 position, either adjacent window can contain the member.
        val active = if (!adjacentPair || position == 0) chosen[position]
        else if (position == columns.lastIndex) chosen.last()
        else nextBoolean().also { b ->
            val left = chosen[position - 1]
            val right = chosen[position]
            factors += Clause(intArrayOf(Lit.make(left, false), Lit.make(b, true)))
            factors += Clause(intArrayOf(Lit.make(right, false), Lit.make(b, true)))
            factors += Clause(intArrayOf(Lit.make(left, true), Lit.make(right, true), Lit.make(b, false)))
        }
        val term = terms[column]
        factors.addInactiveBound(active, term, tolerance.absolute)
        if (adjacentPair && Term.isReal(term)) {
            val band = source.variableValues[column].numericalDeclarationBand(tolerance, binary = false)
            factors.addWindowBounds(term, band, tolerance.absolute, chosen, position)
        }
    }
    return true
}

// Nonadjacent members draw on disjoint windows of the same unit sum, even across a fixed zero.
private fun MutableList<Factor>.addWindowBounds(
    term: Int,
    band: LinearSourceVariable,
    slack: BigFraction,
    windows: IntArray,
    position: Int,
) {
    val first = maxOf(0, position - 1)
    val last = minOf(position, windows.lastIndex)
    val refs = IntArray(last - first + 2) {
        if (it == 0) term else Term.ofLit(Lit.make(windows[first + it - 1], true))
    }
    fun side(bound: BigFraction, inactive: BigFraction, op: LinearOp) {
        val weight = inactive - bound
        val coefficients = List(refs.size) { if (it == 0) BigFraction.ONE else weight }
        add(Linear.exact(refs, coefficients, op, inactive))
    }
    band.upper?.fraction()?.let { if (it > slack) side(it, slack, LinearOp.LE) }
    val negative = slack.negated()
    band.lower?.fraction()?.let { if (it < negative) side(it, negative, LinearOp.GE) }
}

private fun enabledBound(
    selector: Int,
    whenOne: Boolean,
    term: Int,
    op: LinearOp,
    bound: BigFraction,
): Linear = Linear.exact(
    intArrayOf(term), listOf(BigFraction.ONE), op, bound,
    reification = Linear.Reification.IMPLIED, activatorLit = Lit.make(selector, whenOne),
)

private fun MutableList<Factor>.addInactiveBound(selector: Int, term: Int, slack: BigFraction) {
    if (slack.isZero) {
        add(enabledBound(selector, false, term, LinearOp.EQ, BigFraction.ZERO))
    } else {
        add(enabledBound(selector, false, term, LinearOp.GE, slack.negated()))
        add(enabledBound(selector, false, term, LinearOp.LE, slack))
    }
}

@InternalKlauseApi
class LinearExtensionTolerance(tolerance: SourceTolerance?) {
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
        val relativeSlack = relative * bound.abs()
        val slack = if (relativeSlack > absolute) relativeSlack else absolute
        return if (upper) bound + slack else bound - slack
    }
}

private fun LinearSourceExtension.Extremum.lowerSourceExtremum(
    terms: IntArray,
    factors: MutableList<Factor>,
    nextBoolean: () -> Int,
    nextReal: () -> Int,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): Boolean {
    if (tolerance.unrestrictedValue) return true
    if (stop.stoppedAfter(operands.size.toLong() + 1L)) return false
    val sourceResult = terms[result]
    val arguments = operands.map { ExtremumOperand(terms[it.column], it.negated) }
    if (tolerance.relative.isZero) {
        lowerExtremum(sourceResult, arguments, constant?.fraction(), maximum, factors, nextBoolean, tolerance.absolute)
    } else {
        val expected = Term.ofRealVar(nextReal())
        lowerExtremum(expected, arguments, constant?.fraction(), maximum, factors, nextBoolean)
        tolerance.lowerValueBand(sourceResult, expected, factors, nextBoolean)
    }
    return true
}

internal fun LinearExtensionTolerance.lowerValueBand(
    result: Int,
    expected: Int,
    factors: MutableList<Factor>,
    nextBoolean: () -> Int,
) {
    val terms = intArrayOf(result, expected)
    val selectorLits = IntArray(valueBandSelectors) { Lit.make(nextBoolean(), true) }
    val narrow = BigFraction.ONE - relative
    val wide = BigFraction.ONE + relative

    // On either sign of the expected value the relative band is bounded by the same two lines in reverse order.
    fun relativeSide(coefficients: List<BigFraction>, comparison: LinearOp, lit: Int) {
        factors += Linear.exact(
            terms, coefficients, comparison, BigFraction.ZERO,
            reification = Linear.Reification.IMPLIED, activatorLit = lit,
        )
    }
    val lowerPositive = listOf(wide, narrow.negated())
    val upperPositive = listOf(narrow, wide.negated())
    relativeSide(lowerPositive, LinearOp.GE, selectorLits[0])
    relativeSide(upperPositive, LinearOp.LE, selectorLits[0])
    relativeSide(upperPositive, LinearOp.GE, selectorLits[1])
    relativeSide(lowerPositive, LinearOp.LE, selectorLits[1])
    if (!absolute.isZero) {
        factors += Linear.exactInterval(
            terms, listOf(BigFraction.ONE, BigFraction.MINUS_ONE), absolute.negated(), absolute,
            reification = Linear.Reification.IMPLIED, activatorLit = selectorLits[2],
        )
    }
    factors += Cardinality(selectorLits, 1, 1)
}

private fun LinearSourceExtension.BooleanFold.lowerBooleanFold(
    terms: IntArray,
    factors: MutableList<Factor>,
    stop: ExecutionControl,
): Boolean {
    val resultTerm = terms[result]
    val arguments = operands.distinct()
    val comparison = if (conjunction) LinearOp.LE else LinearOp.GE
    for (column in arguments) {
        if (stop.stoppedAfter()) return false
        if (column == result) continue
        val argTerm = terms[column]
        factors += if (Term.isInt(resultTerm) && Term.isInt(argTerm)) {
            Linear(intArrayOf(1, -1), intArrayOf(Term.intVar(resultTerm), Term.intVar(argTerm)), comparison, 0)
        } else {
            Linear.exact(intArrayOf(resultTerm, argTerm), listOf(BigFraction.ONE, BigFraction.MINUS_ONE),
                comparison, BigFraction.ZERO)
        }
    }
    if (result !in arguments) {
        val inputs = IntArray(arguments.size + 1) { index ->
            if (index == 0) resultTerm else terms[arguments[index - 1]]
        }
        val bound = if (conjunction) 1L - arguments.size else 0L
        val op = if (conjunction) LinearOp.GE else LinearOp.LE
        factors += if (inputs.all(Term::isInt)) {
            Linear(LongArray(inputs.size) { if (it == 0) 1L else -1L },
                IntArray(inputs.size) { Term.intVar(inputs[it]) }, op, bound)
        } else {
            Linear.exact(inputs, List(inputs.size) { if (it == 0) BigFraction.ONE else BigFraction.MINUS_ONE },
                op, BigFraction.ofLong(bound))
        }
    }
    return true
}

private fun LinearSourceExtension.AbsoluteSum.lowerAbsoluteSum(
    terms: IntArray,
    signs: IntArray,
    factors: MutableList<Factor>,
    nextBoolean: () -> Int,
    nextReal: () -> Int,
    tolerance: LinearExtensionTolerance,
    stop: ExecutionControl,
): Boolean {
    if (tolerance.unrestrictedValue) return true
    val coordinates = IntArray(operands.size + 1)
    val sourceResult = terms[result]
    coordinates[0] = if (tolerance.relative.isZero) sourceResult else Term.ofRealVar(nextReal())
    for ((index, operand) in operands.withIndex()) {
        if (stop.stoppedAfter()) return false
        val argument = terms[operand]
        if (signs[index] != 0) {
            coordinates[index + 1] = argument
            continue
        }
        val absolute = Term.ofRealVar(nextReal())
        coordinates[index + 1] = absolute
        lowerExtremum(absolute, listOf(ExtremumOperand(argument), ExtremumOperand(argument, negated = true)),
            null, max = true, factors, nextBoolean)
    }
    tolerance.lowerSum(sourceResult, coordinates, factors, nextBoolean, signs)
    return true
}

// Fixes the first coordinate to the sum of the others within the tolerance.
private fun LinearExtensionTolerance.lowerSum(
    sourceResult: Int,
    coordinates: IntArray,
    factors: MutableList<Factor>,
    nextBoolean: () -> Int,
    signs: IntArray? = null,
) {
    val coefficients = List(coordinates.size) {
        if (it == 0 || signs?.get(it - 1) == -1) BigFraction.ONE else BigFraction.MINUS_ONE
    }
    val slack = if (relative.isZero) absolute else BigFraction.ZERO
    factors += if (slack.isZero) Linear.exact(coordinates, coefficients, LinearOp.EQ, BigFraction.ZERO)
    else Linear.exactInterval(coordinates, coefficients, slack.negated(), slack)
    if (!relative.isZero) lowerValueBand(sourceResult, coordinates[0], factors, nextBoolean)
}

private fun LinearSourceExtension.NonzeroCount.lowerNonzeroCount(
    terms: IntArray,
    factors: MutableList<Factor>,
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
        if (stop.stoppedAfter()) return false
        val term = intArrayOf(terms[operand])
        val coefficient = listOf(BigFraction.ONE)
        val negative = nextBoolean()
        val positive = nextBoolean()
        val negLit = Lit.make(negative, true)
        val posLit = Lit.make(positive, true)
        factors += Linear.exact(
            term, coefficient, LinearOp.LE, BigFraction.ZERO, strict = true,
            reification = Linear.Reification.EQUIVALENT, activatorLit = negLit,
        )
        factors += Linear.exact(
            term, coefficient, LinearOp.GE, BigFraction.ZERO, strict = true,
            reification = Linear.Reification.EQUIVALENT, activatorLit = posLit,
        )
        factors += Clause(intArrayOf(Lit.make(negative, false), Lit.make(positive, false)))
        coordinates[2 * index + 1] = Term.ofLit(negLit)
        coordinates[2 * index + 2] = Term.ofLit(posLit)
    }
    tolerance.lowerSum(sourceResult, coordinates, factors, nextBoolean)
    return true
}
