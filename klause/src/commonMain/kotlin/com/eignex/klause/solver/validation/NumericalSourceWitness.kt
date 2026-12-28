package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.toNonlinearOperator
import com.eignex.klause.ir.LinearSourcePredicate
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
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

// The acceptance of `checkLinearSourceWitness` for a numerical solve, with every residual measured in binary64. A
// point is accepted when its slack covers each miss, rejected when some miss certainly exceeds its slack, and declined
// when the error of a measurement leaves that open.
internal fun checkNumericalSourceWitness(
    source: LinearSourceProblem,
    originals: List<BigFraction>,
    stop: ExecutionControl,
    quadratic: QuadraticSourceProblem? = null,
): LinearSourceCheck =
    if (stop()) LinearSourceCheck.Declined else NumericalSourcePoint(source, originals, stop, quadratic).check()

@Suppress("TooManyFunctions")
private class NumericalSourcePoint(
    source: LinearSourceProblem,
    private val originals: List<BigFraction>,
    stop: ExecutionControl,
    quadratic: QuadraticSourceProblem?,
) : ResidualPointCheck<MeasuredReal>(
    source, originals.mapTo(ArrayList(source.variableValues.size), MeasuredReal::of), stop, quadratic,
) {
    private val tolerance = source.semantics.effective.feasibilityTolerance
    override val zero: MeasuredReal get() = MeasuredReal.ZERO
    override val one: MeasuredReal get() = MeasuredReal.ONE
    override val absolute = tolerance?.absolute?.measured ?: MeasuredReal.ZERO
    override val relative = tolerance?.relative?.measured ?: MeasuredReal.ZERO
    override val readsRelative = relative.measuredSign() > 0
    private var violation = 0.0

    override fun decide(): LinearSourceCheck {
        evaluateGraph()
        if (coordinates.size != source.variableValues.size) reject()
        checkDeclarations(source.variableValues)
        val scaledRows = checkRows(source.toleranceRowScale(stop) ?: decline())
        checkExtensions()
        for (function in quadratic?.functions.orEmpty()) {
            visit()
            val result = coordinates[function.result]
            record(residual(result, evaluate(function)) ?: reject())
        }
        val objective = source.objective?.let { obj ->
            val cols = obj.doubleColumns
            val coeffs = obj.doubleCoeffs
            if (cols != null && coeffs != null) {
                val sum = MeasuredReal.Sum().add(obj.constant.measured)
                for (i in cols.indices) {
                    visit()
                    sum.addProduct(coeffs[i], coordinates[cols[i]])
                }
                sum.total()
            } else {
                affine(obj.termValues, obj.constant)
            }
        }
        if (stop() || objective?.isReportable() == false) decline()
        val missed = BigFraction.ofDouble(violation) ?: decline()
        return LinearSourceCheck.Accepted(LinearSourceWitness(
            quadratic?.affine ?: source, reportedCoordinates(), objective?.fraction(), missed.isZero, missed,
            scaledRows, quadratic,
        ))
    }

    // The original coordinates, followed by the lifted ones when binary64 holds them all.
    private fun reportedCoordinates(): List<BigFraction> {
        val lifted = coordinates.drop(originals.size).map { it.fraction() ?: return originals }
        return originals + lifted
    }

    // A lifted value is measured, so only an original one can be read as an integer.
    override fun isDeclaredInteger(id: Int, binary: Boolean): Boolean = id >= originals.size ||
        (originals[id].isInteger &&
            (!binary || matches(coordinates[id], one = false) || matches(coordinates[id], one = true)))

    override fun measure(row: LinearSourceRow, needParts: Boolean): RowMeasurement<MeasuredReal> {
        val activity = MeasuredReal.Sum()
        val magnitude = MeasuredReal.Sum()
        val positive = if (needParts) MeasuredReal.Sum() else null
        val negative = if (needParts) MeasuredReal.Sum() else null
        val cols = row.doubleColumns
        val coeffs = row.doubleCoeffs
        if (cols != null && coeffs != null) {
            for (i in cols.indices) {
                visit()
                val coord = coordinates[cols[i]]
                activity.addProduct(coeffs[i], coord)
                if (readsRelative) magnitude.addProductMagnitude(coeffs[i], coord)
                if (positive != null && negative != null) {
                    addMeasuredProductParts(coeffs[i], coord, positive, negative)
                }
            }
        } else {
            for (term in row.termValues) {
                visit()
                val coord = coordinates[term.column]
                activity.addProduct(term.coefficient.measured, coord)
                if (readsRelative) magnitude.addProductMagnitude(term.coefficient.measured, coord)
                if (positive != null && negative != null) {
                    addMeasuredProductParts(term.coefficient.measured, coord, positive, negative)
                }
            }
        }
        val partScale = if (positive != null && negative != null) {
            measuredIntervalMax(positive.total(), negative.total())
        } else null
        return RowMeasurement(activity.total(), magnitude.total(), partScale)
    }

    override fun rowSlack(exponent: Int): MeasuredReal = if (exponent == 0) absolute else absolute.scaled(-exponent)

    override fun effectiveFloor(bound: MeasuredReal, floor: MeasuredReal, partScale: MeasuredReal?): MeasuredReal =
        cappedMeasuredFloor(absolute, bound, floor, partScale)

    override fun checkBand(
        value: MeasuredReal,
        lower: SemanticRational?,
        upper: SemanticRational?,
        magnitude: MeasuredReal,
        floor: MeasuredReal,
        partScale: MeasuredReal?,
    ): Boolean {
        val missed = bandMiss(value, lower?.measured, upper?.measured, magnitude, floor, partScale) ?: reject()
        record(missed)
        return !(missed - absolute).isAtMostZero()
    }

    override fun matches(value: MeasuredReal, one: Boolean): Boolean {
        val difference = value - if (one) MeasuredReal.ONE else MeasuredReal.ZERO
        return (difference.sign() ?: decline()) == 0
    }

    // Whether the error of an objective value is too small to matter to the binary64 number it is reported as.
    private fun MeasuredReal.isReportable(): Boolean = error <= MAX_OBJECTIVE_ERROR * maxOf(1.0, magnitude().hi)

    override fun covered(miss: MeasuredReal, slack: MeasuredReal): MeasuredReal? = when (miss.coveredBy(slack)) {
        true -> larger(miss, MeasuredReal.ZERO)
        false -> null
        null -> decline()
    }

    override fun constant(value: BigFraction): MeasuredReal = MeasuredReal.of(value)
    override fun constant(value: SemanticRational): MeasuredReal = value.measured
    override fun compare(left: MeasuredReal, right: MeasuredReal): Int = left.compareTo(right)
    override fun negate(value: MeasuredReal): MeasuredReal = -value
    override fun magnitudeOf(value: MeasuredReal): MeasuredReal = value.magnitude()
    override fun add(left: MeasuredReal, right: MeasuredReal): MeasuredReal = left + right
    override fun subtract(left: MeasuredReal, right: MeasuredReal): MeasuredReal = left - right
    override fun multiply(left: MeasuredReal, right: MeasuredReal): MeasuredReal = left * right
    override fun product(left: MeasuredReal, right: MeasuredReal): MeasuredReal = left * right

    override fun sum(values: List<MeasuredReal>): MeasuredReal {
        val sum = MeasuredReal.Sum()
        for (value in values) sum.add(value)
        return sum.total()
    }

    override fun sign(value: MeasuredReal): Int? = value.sign()

    // A comparison reads no slack and so takes the rounding of cancelled terms as zero.
    override fun comparand(value: LinearSourcePredicate.Affine): MeasuredReal =
        sum(value.terms, MeasuredReal.of(value.constant)).settled()

    override fun distinct(node: LinearSourcePredicate.Distinct): Boolean? {
        val ordered = node.operands.map { comparand(it) }.sorted()
        val signs = ordered.zipWithNext { left, right -> MeasuredReal.Sum().add(right).add(-left).settled().sign() }
        return if (signs.any { it == 0 }) false else if (signs.any { it == null }) null else true
    }

    override fun affine(terms: List<LinearSourceTerm>, constant: SemanticRational): MeasuredReal =
        sum(terms, constant.measured).total()

    private fun sum(terms: List<LinearSourceTerm>, constant: MeasuredReal): MeasuredReal.Sum {
        val sum = MeasuredReal.Sum().add(constant)
        for (term in terms) {
            visit()
            sum.addProduct(term.coefficient.measured, coordinates[term.column])
        }
        return sum
    }

    override fun reciprocal(value: MeasuredReal): MeasuredReal = if (value.isZero()) reject() else value.reciprocal()

    override fun irrational(definition: QuadraticSourceDefinition.Irrational): MeasuredReal = when (definition) {
        is QuadraticSourceDefinition.PrincipalRoot -> root(coordinates[definition.radicand])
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
            if (base.sign() == -1 || (base.isZero() && function.exponent.signum() < 0)) reject()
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
            image(function.base?.let(NonlinearOperator::ExpBase) ?: NonlinearOperator.Exp, coordinates[function.input])
        }
        is SourceLogarithmFunction -> logarithm(coordinates[function.input],
            function.base?.let(NonlinearOperator::LogBase) ?: NonlinearOperator.Log)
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

    private fun logarithm(argument: MeasuredReal, operator: NonlinearOperator = NonlinearOperator.Log): MeasuredReal {
        val sign = argument.sign() ?: decline()
        if (sign <= 0) reject()
        return image(operator, argument)
    }

    private fun image(operator: NonlinearOperator, vararg arguments: MeasuredReal): MeasuredReal {
        if (arguments.any { !it.isDecided }) decline()
        return measuredFunction(operator, arguments.asList()) { stop.charge(1L) } ?: reject()
    }

    // The extreme of measured values lies within the largest of their errors of the measured extreme.
    override fun extremum(values: List<MeasuredReal>, maximum: Boolean): MeasuredReal {
        val best = values.reduce { left, right ->
            if (if (maximum) left >= right else left <= right) left else right
        }
        val error = values.maxOf { it.error }
        return if (error == best.error) best else best + MeasuredReal.within(-error, error)
    }

    override fun record(missed: MeasuredReal) {
        val upper = missed.upper
        if (!(upper <= violation)) violation = upper
    }
}

internal fun addMeasuredProductParts(
    coeff: Double,
    coord: MeasuredReal,
    positive: MeasuredReal.Sum,
    negative: MeasuredReal.Sum,
) {
    if (coeff == 0.0 || coord.isZero()) return
    val coordSign = coord.sign()
    if (coordSign != null) {
        if ((coeff > 0.0) == (coordSign > 0)) positive.addProduct(coeff, coord)
        else negative.addProduct(-coeff, coord)
        return
    }
    addMeasuredUncertainParts(MeasuredReal.exact(coeff) * coord, positive, negative)
}

internal fun addMeasuredProductParts(
    coeff: MeasuredReal,
    coord: MeasuredReal,
    positive: MeasuredReal.Sum,
    negative: MeasuredReal.Sum,
) {
    if (coeff.isZero() || coord.isZero()) return
    val coeffSign = coeff.sign()
    val coordSign = coord.sign()
    if (coeffSign != null && coordSign != null) {
        if ((coeffSign > 0) == (coordSign > 0)) positive.addProduct(coeff, coord)
        else negative.addProduct(-coeff, coord)
        return
    }
    addMeasuredUncertainParts(coeff * coord, positive, negative)
}

private fun addMeasuredUncertainParts(
    product: MeasuredReal,
    positive: MeasuredReal.Sum,
    negative: MeasuredReal.Sum,
) {
    if (!product.isDecided) {
        positive.add(MeasuredReal.UNDECIDED)
        negative.add(MeasuredReal.UNDECIDED)
        return
    }
    val posUpper = product.upper
    val negUpper = (-product).upper
    if (posUpper > 0.0) positive.add(MeasuredReal.within(0.0, posUpper))
    if (negUpper > 0.0) negative.add(MeasuredReal.within(0.0, negUpper))
}

internal fun measuredIntervalMax(left: MeasuredReal, right: MeasuredReal): MeasuredReal = when {
    !left.isDecided || !right.isDecided -> MeasuredReal.UNDECIDED
    (left - right).isAtMostZero() -> right
    (right - left).isAtMostZero() -> left
    else -> MeasuredReal.within(maxOf(left.lower, right.lower), maxOf(left.upper, right.upper))
}

internal fun measuredIntervalMin(left: MeasuredReal, right: MeasuredReal): MeasuredReal = when {
    !left.isDecided || !right.isDecided -> MeasuredReal.UNDECIDED
    (left - right).isAtMostZero() -> left
    (right - left).isAtMostZero() -> right
    else -> MeasuredReal.within(minOf(left.lower, right.lower), minOf(left.upper, right.upper))
}

// Bounds a widened equilibrated row floor (`exponent < 0`, supplying `partScale = max(posact, negact)`) by
// `absolute * max(1, |bound|, partScale)`. If the product overflows binary64 while `partScale` and `bound` are
// decided, the true cap exceeds any finite `floor`, so `floor` stands unchanged.
internal fun cappedMeasuredFloor(
    absolute: MeasuredReal,
    bound: MeasuredReal,
    floor: MeasuredReal,
    partScale: MeasuredReal?,
): MeasuredReal {
    if (partScale == null) return floor
    if (!partScale.isDecided || !bound.isDecided) return MeasuredReal.UNDECIDED
    val evaluatedScale = measuredIntervalMax(MeasuredReal.ONE, measuredIntervalMax(bound.magnitude(), partScale))
    val cap = absolute * evaluatedScale
    return if (!cap.isDecided) floor else measuredIntervalMin(floor, cap)
}
