package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.toNonlinearOperator
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceIndicator
import com.eignex.klause.ir.LinearSourcePredicate
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SourceCircularFunction
import com.eignex.klause.ir.SourceEuclideanNorm
import com.eignex.klause.ir.SourceExponentialFunction
import com.eignex.klause.ir.SourceLogarithmFunction
import com.eignex.klause.ir.SourceLogisticFunction
import com.eignex.klause.ir.SourceNumericalFunction
import com.eignex.klause.ir.SourcePolynomialFunction
import com.eignex.klause.ir.SourceRationalPower
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MeasuredReal
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.toLong
import kotlin.math.nextUp

// The acceptance of `checkLinearSourceWitness` for a numerical solve, with every residual measured in binary64. A
// point is accepted when its slack covers each miss, rejected when some miss certainly exceeds its slack, and declined
// when the error of a measurement leaves that open.
internal fun checkNumericalSourceWitness(
    source: LinearSourceProblem,
    originals: List<BigFraction>,
    stop: ExecutionControl,
    quadratic: QuadraticSourceProblem? = null,
): LinearSourceCheck {
    if (stop()) return LinearSourceCheck.Declined
    return try {
        NumericalSourcePoint(source, originals, stop, quadratic).check()
    } catch (ended: NumericalCheckEnded) {
        if (stop()) LinearSourceCheck.Declined else ended.verdict
    }
}

private class NumericalCheckEnded(val verdict: LinearSourceCheck) : Exception()

@Suppress("TooManyFunctions")
private class NumericalSourcePoint(
    private val source: LinearSourceProblem,
    private val originals: List<BigFraction>,
    private val stop: ExecutionControl,
    private val quadratic: QuadraticSourceProblem?,
) {
    private val coordinates = originals.mapTo(ArrayList(source.variableValues.size), MeasuredReal::of)
    private val tolerance = source.semantics.effective.feasibilityTolerance
    private val absolute = tolerance?.absolute?.measured ?: MeasuredReal.ZERO
    private val relative = tolerance?.relative?.measured ?: MeasuredReal.ZERO
    private val readsRelative = relative.measuredSign() > 0
    private val relativeCoversAll = relative >= MeasuredReal.ONE
    private var violation = 0.0
    private var visits = 0

    fun check(): LinearSourceCheck {
        for (definition in quadratic?.definitions.orEmpty()) {
            if (definition.result >= source.variableValues.size) break
            visit()
            check(definition.result == coordinates.size)
            coordinates += evaluate(definition)
        }
        if (coordinates.size != source.variableValues.size) reject()
        checkDeclarations()
        val scaledRows = checkRows()
        for (extension in source.extensions) {
            visit()
            record(violation(extension) ?: reject())
        }
        for (function in quadratic?.functions.orEmpty()) {
            visit()
            val result = coordinates[function.result]
            record(residual(result, evaluate(function)) ?: reject())
        }
        val objective = source.objective?.let { affine(it.termValues, it.constant.measured) }
        if (stop() || objective?.isDecided == false) decline()
        val missed = BigFraction.ofDouble(violation) ?: decline()
        return LinearSourceCheck.Accepted(LinearSourceWitness(
            quadratic?.affine ?: source, originals, objective?.fraction(), missed.isZero, missed, scaledRows, quadratic,
        ))
    }

    private fun checkDeclarations() {
        for ((id, variable) in source.variableValues.withIndex()) {
            visit()
            val value = coordinates[id]
            if (id < originals.size) {
                if (variable.integer && !originals[id].isInteger) reject()
                if (id in source.binaryColumns && !value.isZero() && !value.isOne()) reject()
            }
            record(bandMiss(value, variable.lower?.measured, variable.upper?.measured, MeasuredReal.ZERO, absolute)
                ?: reject())
        }
    }

    private fun checkRows(): Map<Int, Int> {
        val scale = source.toleranceRowScale(stop) ?: decline()
        val scaledRows = LinkedHashMap<Int, Int>()
        for ((id, row) in source.rowValues.withIndex()) {
            visit()
            if (row.indicator?.let(::isEnabled) == false) continue
            val activity = MeasuredReal.Sum()
            val magnitude = MeasuredReal.Sum()
            for (term in row.termValues) {
                visit()
                activity.addProduct(term.coefficient.measured, coordinates[term.column])
                if (readsRelative) magnitude.addProductMagnitude(term.coefficient.measured, coordinates[term.column])
            }
            val exponent = scale.exponent(id)
            val floor = if (exponent == 0) absolute else absolute.scaled(-exponent)
            val missed = bandMiss(activity.total(), row.lower?.measured, row.upper?.measured, magnitude.total(), floor)
                ?: reject()
            record(missed)
            if (!(missed - absolute).isAtMostZero()) scaledRows[id] = exponent
        }
        return scaledRows
    }

    private fun isEnabled(guard: LinearSourceIndicator): Boolean =
        if (guard.whenOne) coordinates[guard.column].isOne() else coordinates[guard.column].isZero()

    // The amount `value` lies outside its band, or null when the slack does not cover it.
    private fun bandMiss(
        value: MeasuredReal,
        lower: MeasuredReal?,
        upper: MeasuredReal?,
        magnitude: MeasuredReal,
        floor: MeasuredReal,
    ): MeasuredReal? {
        val low = lower?.let { covered(it - value, slack(it, magnitude, floor)) ?: return null }
        val high = upper?.let { covered(value - it, slack(it, magnitude, floor)) ?: return null }
        return larger(low ?: MeasuredReal.ZERO, high ?: MeasuredReal.ZERO)
    }

    // The positive part of `miss` when `slack` covers it, or null when it certainly does not.
    private fun covered(miss: MeasuredReal, slack: MeasuredReal): MeasuredReal? = when (miss.coveredBy(slack)) {
        true -> larger(miss, MeasuredReal.ZERO)
        false -> null
        null -> decline()
    }

    private fun slack(bound: MeasuredReal, magnitude: MeasuredReal, floor: MeasuredReal): MeasuredReal =
        if (!readsRelative) floor else larger(floor, relative * larger(bound.magnitude(), magnitude))

    // The miss of `result = expected`, read as a row over both values.
    private fun residual(result: MeasuredReal, expected: MeasuredReal): MeasuredReal? {
        val miss = (result - expected).magnitude()
        return covered(miss, slack(MeasuredReal.ZERO, result.magnitude() + expected.magnitude(), absolute))
    }

    @Suppress("CyclomaticComplexMethod")
    private fun violation(extension: LinearSourceExtension): MeasuredReal? = when (extension) {
        is LinearSourceExtension.Logical -> if (holds(extension)) MeasuredReal.ZERO else null
        is LinearSourceExtension.OrderedSet -> {
            val miss = extension.requiredZeroSlack(MeasuredReal.ZERO, naturalOrder(),
                { coordinates[it].magnitude() }, ::visited) ?: decline()
            covered(miss, absolute)
        }
        is LinearSourceExtension.SemiRange -> {
            val value = coordinates[extension.column]
            smallest(listOfNotNull(
                bandMiss(value, extension.lower?.measured, extension.upper?.measured, MeasuredReal.ZERO, absolute),
                covered(value.magnitude(), absolute),
            ))
        }
        is LinearSourceExtension.Complementarity -> complementarity(extension)
        is LinearSourceExtension.Extremum -> {
            val values = extension.operands.mapTo(ArrayList(extension.operands.size + 1)) { operand ->
                visit()
                if (operand.negated) -coordinates[operand.column] else coordinates[operand.column]
            }
            extension.constant?.let { values += it.measured }
            residual(coordinates[extension.result], extremum(values, extension.maximum))
        }
        is LinearSourceExtension.AbsoluteSum -> {
            val norm = MeasuredReal.Sum()
            for (column in extension.operands) {
                visit()
                norm.add(coordinates[column].magnitude())
            }
            residual(coordinates[extension.result], norm.total())
        }
        is LinearSourceExtension.NonzeroCount -> {
            val count = extension.operands.count { column ->
                visit()
                !coordinates[column].isZero()
            }
            residual(coordinates[extension.result], MeasuredReal.exact(count.toDouble()))
        }
        is LinearSourceExtension.Piecewise -> piecewise(extension)
        is LinearSourceExtension.BooleanFold -> {
            val decisive = extension.operands.any { column ->
                visit()
                coordinates[column].isZero() == extension.conjunction
            }
            val result = coordinates[extension.result]
            val holds = if (decisive == extension.conjunction) result.isZero() else result.isOne()
            if (holds) MeasuredReal.ZERO else null
        }
    }

    private fun complementarity(extension: LinearSourceExtension.Complementarity): MeasuredReal? {
        val value = coordinates[extension.column]
        val activity = coordinates[extension.body]
        fun branch(bound: MeasuredReal, endpoint: MeasuredReal, wrongSign: MeasuredReal): MeasuredReal? {
            val atBound = covered(endpoint, slack(bound, MeasuredReal.ZERO, absolute)) ?: return null
            val signed = if (relativeCoversAll) larger(wrongSign, MeasuredReal.ZERO)
            else covered(wrongSign, absolute) ?: return null
            return larger(atBound, signed)
        }
        return smallest(listOfNotNull(
            branch(MeasuredReal.ZERO, MeasuredReal.ZERO, activity.magnitude()),
            extension.lower?.measured?.let { branch(it, value - it, -activity) },
            extension.upper?.measured?.let { branch(it, it - value, activity) },
        ))
    }

    private fun piecewise(extension: LinearSourceExtension.Piecewise): MeasuredReal? {
        val input = coordinates[extension.input]
        val result = coordinates[extension.result]
        return smallest(extension.segments.mapNotNull { segment ->
            visit()
            val outside = bandMiss(input, segment.lower?.let(MeasuredReal::of), segment.upper?.let(MeasuredReal::of),
                MeasuredReal.ZERO, absolute) ?: return@mapNotNull null
            val expected = MeasuredReal.of(segment.slope) * input + MeasuredReal.of(segment.offset)
            residual(result, expected)?.let { larger(it, outside) }
        })
    }

    // The truth of a predicate, which has no slack; undecided when rounding leaves a comparison open.
    private fun holds(extension: LinearSourceExtension.Logical): Boolean = extension.predicateValue(
        stopped = ::visited,
        comparison = { node, _ -> affine(node.difference).sign()?.let(node.relation::holds) },
        distinct = { node, _ -> distinct(node) },
    ) ?: decline()

    private fun distinct(node: LinearSourcePredicate.Distinct): Boolean? {
        val ordered = node.operands.map(::affine).sorted()
        val signs = ordered.zipWithNext { left, right -> (right - left).sign() }
        return if (signs.any { it == 0 }) false else if (signs.any { it == null }) null else true
    }

    private fun affine(value: LinearSourcePredicate.Affine): MeasuredReal =
        affine(value.terms, MeasuredReal.of(value.constant))

    private fun affine(terms: List<LinearSourceTerm>, constant: MeasuredReal): MeasuredReal {
        val sum = MeasuredReal.Sum().add(constant)
        for (term in terms) {
            visit()
            sum.addProduct(term.coefficient.measured, coordinates[term.column])
        }
        return sum.total()
    }

    private fun evaluate(definition: QuadraticSourceDefinition): MeasuredReal = when (definition) {
        is QuadraticSourceDefinition.Product -> coordinates[definition.left] * coordinates[definition.right]
        is QuadraticSourceDefinition.Affine -> affine(definition.terms, definition.constant.measured)
        is QuadraticSourceDefinition.PrincipalRoot -> root(coordinates[definition.radicand])
        is QuadraticSourceDefinition.Reciprocal -> {
            val argument = coordinates[definition.argument]
            if (argument.isZero()) reject()
            argument.reciprocal()
        }
        is QuadraticSourceDefinition.Exponential ->
            image(NonlinearOperator.Exp, coordinates[definition.argument])
        is QuadraticSourceDefinition.Logarithm -> {
            // An exponential may underflow, so its logarithm reads the exponent.
            val argument = quadratic?.definitions?.getOrNull(definition.argument - originals.size)
            if (argument is QuadraticSourceDefinition.Exponential) coordinates[argument.argument]
            else logarithm(coordinates[definition.argument])
        }
        is QuadraticSourceDefinition.Circular ->
            image(definition.function.toNonlinearOperator(), coordinates[definition.argument])
        is QuadraticSourceDefinition.Elementary ->
            image(definition.function.toNonlinearOperator(), coordinates[definition.argument])
        is QuadraticSourceDefinition.Atan2 -> {
            fun negativeZero(column: Int?): Boolean = column != null && coordinates[column].measuredSign() > 0
            image(NonlinearOperator.Atan2(negativeZero(definition.negativeZeroOrdinate),
                negativeZero(definition.negativeZeroAbscissa)),
                coordinates[definition.ordinate], coordinates[definition.abscissa])
        }
        is QuadraticSourceDefinition.Selection ->
            coordinates[if (holds(definition.condition)) definition.whenTrue else definition.whenFalse]
        is QuadraticSourceDefinition.Extremum ->
            extremum(definition.operands.map(coordinates::get), definition.maximum)
    }

    private fun evaluate(function: SourceNumericalFunction): MeasuredReal = when (function) {
        is SourceEuclideanNorm -> {
            val squares = MeasuredReal.Sum()
            for (input in function.inputs) {
                visit()
                squares.addProduct(coordinates[input], coordinates[input])
            }
            root(squares.total())
        }
        is SourceRationalPower -> {
            val base = coordinates[function.input]
            if (base.measuredSign() < 0 || (base.isZero() && function.exponent.signum() < 0)) reject()
            rationalPower(base, function.exponent)
        }
        is SourcePolynomialFunction -> {
            val argument = function.input?.let(coordinates::get) ?: MeasuredReal.ZERO
            val sum = MeasuredReal.Sum()
            for ((degree, coefficient) in function.coefficients) {
                if (!coefficient.isZero) sum.addProduct(MeasuredReal.of(coefficient), power(argument, degree))
            }
            sum.total()
        }
        is SourceExponentialFunction -> {
            val argument = coordinates[function.input]
            val exponent = function.base?.let { logarithm(MeasuredReal.of(it)) * argument } ?: argument
            if (exponent.isZero()) MeasuredReal.ONE else image(NonlinearOperator.Exp, exponent)
        }
        is SourceLogarithmFunction -> {
            val natural = logarithm(coordinates[function.input])
            function.base?.let { natural * logarithm(MeasuredReal.of(it)).reciprocal() } ?: natural
        }
        is SourceLogisticFunction -> image(NonlinearOperator.Logistic, coordinates[function.input])
        is SourceCircularFunction -> image(function.function.toNonlinearOperator(), coordinates[function.input])
    }

    private fun power(base: MeasuredReal, degree: BigInt): MeasuredReal {
        var remaining = degree
        var square = base
        var result = MeasuredReal.ONE
        while (!remaining.isZero()) {
            visit()
            if (remaining.toLong() and 1L != 0L) result *= square
            remaining = remaining shr 1
            if (!remaining.isZero()) square *= square
        }
        return result
    }

    // Repeated square roots keep the pair's digits for a short dyadic exponent; others read the function table.
    private fun rationalPower(base: MeasuredReal, exponent: BigFraction): MeasuredReal {
        val roots = exponent.den.magnitudeBitLength() - 1
        if (exponent.den != BIG_ONE shl roots || exponent.maxBitLength() > SHORT_EXPONENT_BITS) {
            return image(NonlinearOperator.RationalPower(exponent), base)
        }
        var value = power(base, exponent.num.abs())
        repeat(roots) { value = root(value) }
        return if (exponent.signum() < 0) value.reciprocal() else value
    }

    private fun root(radicand: MeasuredReal): MeasuredReal {
        if (radicand.sign() == -1) reject()
        return radicand.squareRoot()
    }

    // The table reads the leading double. For the rest, `r - r^2 <= ln(1 + r) <= r` holds while `|r| <= 1/2`, which
    // keeps the digits of an argument close to one.
    private fun logarithm(argument: MeasuredReal): MeasuredReal {
        val sign = argument.sign() ?: decline()
        if (sign <= 0) reject()
        val leading = MeasuredReal.exact(argument.hi)
        val rest = (argument - leading) * leading.reciprocal()
        val reach = rest.magnitude().upper
        if (!(reach <= MAX_LOGARITHM_REST)) return image(NonlinearOperator.Log, argument)
        val natural = image(NonlinearOperator.Log, leading)
        return if (rest.isZero()) natural
        else natural + rest - MeasuredReal.within(0.0, (reach * reach).nextUp())
    }

    // The value of a function from its outward image at the measured arguments; no image means outside its domain.
    private fun image(operator: NonlinearOperator, vararg arguments: MeasuredReal): MeasuredReal {
        val boxes = arguments.map { argument ->
            if (!argument.isDecided) decline()
            RealBox(argument.lower, argument.upper)
        }
        val image = NonlinearFunctionTable.forwardNumerical(operator, boxes) { stop.charge(1L) }
        if (image.isEmpty) reject()
        return MeasuredReal.within(image.lower, image.upper)
    }

    // The extreme of measured values lies within the largest of their errors of the measured extreme.
    private fun extremum(values: List<MeasuredReal>, maximum: Boolean): MeasuredReal {
        val best = if (maximum) values.reduce(::larger) else values.reduce { left, right ->
            if (left <= right) left else right
        }
        val error = values.maxOf { it.error }
        return if (error == best.error) best else best + MeasuredReal.within(-error, error)
    }

    private fun larger(left: MeasuredReal, right: MeasuredReal): MeasuredReal =
        if (left >= right) left else right

    private fun smallest(values: List<MeasuredReal>): MeasuredReal? =
        values.minOrNull()

    private fun record(missed: MeasuredReal) {
        val upper = missed.upper
        if (!(upper <= violation)) violation = upper
    }

    private fun visit() {
        stop.charge(1L)
        if (++visits % NUMERICAL_POINT_POLL_BATCH == 0 && stop()) decline()
    }

    private fun visited(): Boolean {
        visit()
        return false
    }

    private fun reject(): Nothing = throw NumericalCheckEnded(LinearSourceCheck.Rejected)

    private fun decline(): Nothing = throw NumericalCheckEnded(LinearSourceCheck.Declined)
}

private const val NUMERICAL_POINT_POLL_BATCH = 64
private const val SHORT_EXPONENT_BITS = 6
private const val MAX_LOGARITHM_REST = 0.5
