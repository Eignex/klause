package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.evidence.SourceValue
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
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.absoluteRowSlack
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalInterval
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction

/** Checked declaration-order coordinates and their original source objective value. */
class LinearSourceWitness internal constructor(
    /** Affine portion of the source whose original rows and tolerance accepted this point. */
    val source: LinearSourceProblem,
    values: List<BigFraction>,
    /** Rational original-unit objective value, or null for satisfaction or a nonrational value. */
    val objective: BigFraction?,
    /** Whether every original bound and active row was verified without tolerance. */
    val exact: Boolean,
    /**
     * Upper bound in source units on the largest miss of an original bound or active relation. Zero exactly when
     * [exact]. Rows accept a point within the absolute tolerance of their equilibrated scale, so this amount can
     * exceed the absolute tolerance on a row of large coefficients.
     */
    val violation: BigFraction,
    /**
     * Power-of-two exponent `p(i)` of each original row `i` whose reported miss can exceed the absolute tolerance, by
     * row order. Row `i` reads the absolute tolerance on `2^p(i)` times the row, so it admits `absolute * 2^-p(i)` in
     * source units; every row absent here is within the absolute tolerance as written. Empty when [exact].
     */
    val scaledRowExponents: Map<Int, Int>,
    /** Captured quadratic source, when the checked point belongs to one. */
    val quadraticSource: QuadraticSourceProblem? = null,
    /** Exact nonrational original-unit objective value, when one was checked. */
    val algebraicObjective: AlgebraicReal? = null,
    internal val symbolicObjective: CheckedSymbolicObjective? = null,
) {
    private val coordinates = values.toList()

    /** Independent coordinate container in original declaration order. */
    val values: List<BigFraction> get() = coordinates.take(source.variableValues.size)

    /** Checked original-unit objective in its exact source representation. */
    val checkedObjective: SourceValue? get() = symbolicObjective?.let { SourceValue.Symbolic(it.value) }
        ?: algebraicObjective?.let { SourceValue.Algebraic(it) }
        ?: objective?.let { SourceValue.Rational(it) }

    internal val nonrationalObjectiveBounds: RationalEnclosure?
        get() = symbolicObjective?.bounds ?: algebraicObjective?.let { RationalEnclosure(it.lowerBound, it.upperBound) }

    // An original or lifted coordinate; null when the check kept no value of a lifted one.
    internal fun evaluatedCoordinate(id: Int): BigFraction? = coordinates.getOrNull(id)
}

internal sealed interface LinearSourceCheck {
    class Accepted(val witness: LinearSourceWitness) : LinearSourceCheck
    data object Rejected : LinearSourceCheck
    data object Declined : LinearSourceCheck
}

// Bounds read the absolute tolerance in source units. Row `i` reads it on the row the shared equilibration kernel
// scales, `2^p(i) a(i)·x`, so in source units it admits `absolute * 2^-p(i)`: `LinearSourceProblem.toleranceRowScale`
// fixes `p` once per source. `values` holds the original coordinates, and may go on to hold lifted ones.
internal fun checkLinearSourceWitness(
    source: LinearSourceProblem,
    values: List<BigFraction>,
    stop: ExecutionControl,
    quadratic: QuadraticSourceProblem? = null,
): LinearSourceCheck =
    if (stop()) LinearSourceCheck.Declined else RationalSourcePoint(source, values, stop, quadratic).check()

internal class RationalSourcePoint(
    source: LinearSourceProblem,
    values: List<BigFraction>,
    stop: ExecutionControl,
    quadratic: QuadraticSourceProblem? = null,
) : ResidualPointCheck<BigFraction>(source, ArrayList(values), stop, quadratic) {
    private val tolerance = source.semantics.effective.feasibilityTolerance ?: SourceTolerance()
    override val zero: BigFraction get() = BigFraction.ZERO
    override val one: BigFraction get() = BigFraction.ONE
    override val absolute = tolerance.absolute.fraction()
    override val relative = tolerance.relative.fraction()
    override val readsRelative = !relative.isZero
    private var violation = BigFraction.ZERO

    override fun decide(): LinearSourceCheck {
        evaluateGraph()
        if (coordinates.size != source.variableValues.size) reject()
        val scale = if (tolerance.isExact) null else source.toleranceRowScale(stop) ?: decline()
        checkDeclarations(source.variableValues)
        val scaledRows = checkRows(scale)
        checkExtensions()
        checkSourceFunctionWitnesses(
            quadratic?.functions.orEmpty(), coordinates, absolute, relative, stop, ::visited,
        ) { record(it) }?.let { return it }
        val objective = source.objective?.let { sum(it.termValues, it.constant.fraction()) }
        if (stop()) decline()
        return LinearSourceCheck.Accepted(LinearSourceWitness(
            quadratic?.affine ?: source, coordinates, objective, violation.isZero, violation, scaledRows, quadratic,
        ))
    }

    // Every operand after the first costs a comparison, which the walk leaves uncharged.
    override fun evaluate(definition: QuadraticSourceDefinition): BigFraction {
        if (definition is QuadraticSourceDefinition.Extremum) stop.charge(definition.operands.size - 1L)
        return super.evaluate(definition)
    }

    // Lifted products can grow without bound, so each is charged its width before it is formed.
    override fun product(left: BigFraction, right: BigFraction): BigFraction {
        if (left.isZero || right.isZero) return BigFraction.ZERO
        val width = left.numeratorBitLength().toLong() + left.denominatorBitLength() +
            right.numeratorBitLength() + right.denominatorBitLength()
        if (stop.stoppedAfter(width) || width > Int.MAX_VALUE) decline()
        return left * right
    }

    override fun affine(terms: List<LinearSourceTerm>, constant: SemanticRational): BigFraction =
        terms.fold(constant.fraction()) { value, term ->
            value + product(term.coefficient.fraction(), coordinates[term.column])
        }

    override fun reciprocal(value: BigFraction): BigFraction = if (value.isZero) reject() else value.reciprocal()

    override fun irrational(definition: QuadraticSourceDefinition.Irrational): BigFraction = decline()

    override fun extremum(values: List<BigFraction>, maximum: Boolean): BigFraction =
        values.reduce { best, value -> if ((value > best) == maximum) value else best }

    override fun sign(value: BigFraction): Int = value.signum()

    override fun comparand(value: LinearSourcePredicate.Affine): BigFraction = sum(value.terms, value.constant)

    override fun distinct(node: LinearSourcePredicate.Distinct): Boolean {
        val operands = node.operands.map { comparand(it) }
        return operands.toSet().size == operands.size
    }

    override fun matches(value: BigFraction, one: Boolean): Boolean =
        value == if (one) BigFraction.ONE else BigFraction.ZERO

    override fun isDeclaredInteger(id: Int, binary: Boolean): Boolean = coordinates[id].isDeclaredInteger(binary)

    override fun measure(row: LinearSourceRow, needParts: Boolean): RowMeasurement<BigFraction> {
        var activity = BigFraction.ZERO
        var magnitude = BigFraction.ZERO
        var positive = BigFraction.ZERO
        var negative = BigFraction.ZERO
        for (term in row.termValues) {
            visit()
            val value = term.coefficient.fraction() * coordinates[term.column]
            activity += value
            magnitude += value.magnitude()
            if (needParts) {
                val sign = value.signum()
                if (sign > 0) positive += value else if (sign < 0) negative += value.negated()
            }
        }
        return RowMeasurement(activity, magnitude, if (needParts) larger(positive, negative) else null)
    }

    override fun rowSlack(exponent: Int): BigFraction = absoluteRowSlack(absolute, exponent)

    override fun checkBand(
        value: BigFraction,
        lower: SemanticRational?,
        upper: SemanticRational?,
        magnitude: BigFraction,
        floor: BigFraction,
        partScale: BigFraction?,
    ): Boolean {
        val missed = bandMiss(value, lower?.fraction(), upper?.fraction(), magnitude, floor, partScale) ?: reject()
        record(missed)
        return missed > absolute
    }

    override fun constant(value: BigFraction): BigFraction = value
    override fun constant(value: SemanticRational): BigFraction = value.fraction()
    override fun compare(left: BigFraction, right: BigFraction): Int = left.compareTo(right)
    override fun negate(value: BigFraction): BigFraction = value.negated()
    override fun magnitudeOf(value: BigFraction): BigFraction = value.magnitude()
    override fun add(left: BigFraction, right: BigFraction): BigFraction = left + right
    override fun subtract(left: BigFraction, right: BigFraction): BigFraction = left - right
    override fun multiply(left: BigFraction, right: BigFraction): BigFraction = left * right

    override fun sum(values: List<BigFraction>): BigFraction =
        values.fold(BigFraction.ZERO) { total, value -> total + value }

    override fun covered(miss: BigFraction, slack: BigFraction): BigFraction? =
        if (miss > slack) null else larger(miss, BigFraction.ZERO)

    override fun record(missed: BigFraction) {
        if (missed > violation) violation = missed
    }

    private fun sum(terms: List<LinearSourceTerm>, constant: BigFraction): BigFraction =
        terms.fold(constant) { value, term ->
            visit()
            value + term.coefficient.fraction() * coordinates[term.column]
        }
}

internal fun BigFraction.isDeclaredInteger(binary: Boolean): Boolean =
    isInteger && (!binary || isZero || this == BigFraction.ONE)

internal fun checkSourceFunctionWitnesses(
    functions: List<SourceNumericalFunction>,
    values: List<BigFraction>,
    absolute: BigFraction,
    relative: BigFraction,
    stop: ExecutionControl,
    stoppedAfterVisit: () -> Boolean,
    recordViolation: (BigFraction) -> Unit,
): LinearSourceCheck? {
    fun reject(): LinearSourceCheck = if (stop()) LinearSourceCheck.Declined else LinearSourceCheck.Rejected
    fun bandDecided(band: RationalInterval?, expected: RationalInterval): Boolean =
        band == null ||
            (expected.lower >= band.lower && expected.upper <= band.upper) ||
            expected.upper < band.lower || expected.lower > band.upper
    for (function in functions) {
        if (stoppedAfterVisit()) return LinearSourceCheck.Declined
        val reported = values[function.result]
        val band = acceptanceBand(reported, absolute, relative)
        val expected = when (function) {
            is SourceEuclideanNorm -> {
                val missed = function.violation(values, absolute, relative, stop) ?: return reject()
                recordViolation(missed)
                continue
            }
            is SourceRationalPower -> {
                when (val check = function.checkValue(values, absolute, relative, stop)) {
                    is RationalPowerCheck.Accepted -> recordViolation(check.violation)
                    RationalPowerCheck.Rejected -> return reject()
                    null -> return LinearSourceCheck.Declined
                }
                continue
            }
            is SourcePolynomialFunction -> function.valueBounds(values, stop) { bandDecided(band, it) }
            is SourceExponentialFunction -> function.valueBounds(values, stop)
            is SourceLogisticFunction -> function.valueBounds(values, stop)
            is SourceCircularFunction -> {
                val precision = band?.let { it.upper - it.lower } ?: BigFraction.ONE
                function.circularValueBounds(values[function.input], precision, stop) { bandDecided(band, it) }
            }
            is SourceLogarithmFunction -> {
                val argument = values[function.input]
                if (argument.signum() <= 0) return reject()
                logarithmValueBounds(
                    argument,
                    stop,
                    function.base,
                    exactCandidates = {
                        if (function.base == null || band == null) emptyList()
                        else if (band.lower == band.upper) listOf(band.lower)
                        else listOf(band.lower, band.upper)
                    },
                ) { bandDecided(band, it) }
            }
        } ?: return LinearSourceCheck.Declined
        val lower = expected.lower
        val upper = expected.upper
        val distanceLower = (reported - lower).magnitude()
        val distanceUpper = (reported - upper).magnitude()
        val farthest = if (distanceLower >= distanceUpper) distanceLower else distanceUpper
        if (band != null && (lower < band.lower || upper > band.upper)) {
            if (upper < band.lower || lower > band.upper) return reject()
            return LinearSourceCheck.Declined
        }
        recordViolation(farthest)
    }
    return null
}

// Exact acceptance interval `{x : |v - x| <= max(a, r * (|v| + |x|))}`; null when `r >= 1` accepts all reals.
private fun acceptanceBand(
    value: BigFraction,
    absolute: BigFraction,
    relative: BigFraction,
): RationalInterval? {
    if (relative >= BigFraction.ONE) return null
    val absLower = value - absolute
    val absUpper = value + absolute
    if (relative.isZero || value.isZero) return RationalInterval(absLower, absUpper)
    val plus = BigFraction.ONE + relative
    val minus = BigFraction.ONE - relative
    val first = value * minus * plus.reciprocal()
    val second = value * plus * minus.reciprocal()
    val relLower = if (first <= second) first else second
    val relUpper = if (first >= second) first else second
    return RationalInterval(
        lower = if (absLower <= relLower) absLower else relLower,
        upper = if (absUpper >= relUpper) absUpper else relUpper,
    )
}
