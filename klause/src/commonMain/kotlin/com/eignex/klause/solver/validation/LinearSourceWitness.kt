package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SourceCircularFunction
import com.eignex.klause.ir.SourceEuclideanNorm
import com.eignex.klause.ir.SourceExponentialFunction
import com.eignex.klause.ir.SourceLogarithmFunction
import com.eignex.klause.ir.SourceLogisticFunction
import com.eignex.klause.ir.SourceNumericalFunction
import com.eignex.klause.ir.SourcePolynomialFunction
import com.eignex.klause.ir.SourceRationalPower
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalInterval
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
// fixes `p` once per source.
internal fun checkLinearSourceWitness(
    source: LinearSourceProblem,
    values: List<BigFraction>,
    stop: ExecutionControl,
    quadratic: QuadraticSourceProblem? = null,
): LinearSourceCheck {
    if (stop()) return LinearSourceCheck.Declined
    fun reject(): LinearSourceCheck = if (stop()) LinearSourceCheck.Declined else LinearSourceCheck.Rejected
    if (values.size != source.variableValues.size) return reject()
    var visits = 0
    fun stoppedAfterVisit(): Boolean {
        stop.charge(1L)
        visits++
        return ( visits % SOURCE_POINT_POLL_BATCH == 0) && stop()
    }
    val tolerance = source.semantics.effective.feasibilityTolerance ?: SourceTolerance()
    val absolute = BigFraction.of(tolerance.absolute.numerator, tolerance.absolute.denominator)
    val relative = BigFraction.of(tolerance.relative.numerator, tolerance.relative.denominator)
    val scale = if (tolerance.isExact) null else source.toleranceRowScale(stop) ?: return LinearSourceCheck.Declined
    var violation = BigFraction.ZERO
    val scaledRows = LinkedHashMap<Int, Int>()
    fun slack(floor: BigFraction, bound: BigFraction, magnitude: BigFraction): BigFraction {
        val boundMagnitude = bound.magnitude()
        val scaled = relative * if (boundMagnitude > magnitude) boundMagnitude else magnitude
        return if (floor > scaled) floor else scaled
    }
    fun miss(value: BigFraction, lower: BigFraction?, upper: BigFraction?): BigFraction = when {
        lower != null && value < lower -> lower - value
        upper != null && value > upper -> value - upper
        else -> BigFraction.ZERO
    }
    fun satisfies(
        value: BigFraction,
        lower: BigFraction?,
        upper: BigFraction?,
        magnitude: BigFraction,
        floor: BigFraction,
    ): Boolean {
        val missed = miss(value, lower, upper)
        if (missed > violation) violation = missed
        return (lower == null || value >= lower - slack(floor, lower, magnitude)) &&
            (upper == null || value <= upper + slack(floor, upper, magnitude))
    }
    for ((index, variable) in source.variableValues.withIndex()) {
        if (stoppedAfterVisit()) return LinearSourceCheck.Declined
        val value = values[index]
        if (variable.integer && !value.isInteger) return reject()
        if (index in source.binaryColumns && value != BigFraction.ZERO && value != BigFraction.ONE) return reject()
        if (!satisfies(value, variable.lower?.fraction(), variable.upper?.fraction(), BigFraction.ZERO, absolute)) {
            return reject()
        }
    }
    for ((index, row) in source.rowValues.withIndex()) {
        if (stoppedAfterVisit()) return LinearSourceCheck.Declined
        if (!row.enforcedAt(values)) continue
        var activity = BigFraction.ZERO
        var magnitude = BigFraction.ZERO
        for (term in row.termValues) {
            if (stoppedAfterVisit()) return LinearSourceCheck.Declined
            val value = term.coefficient.fraction() * values[term.column]
            activity += value
            magnitude += value.magnitude()
        }
        val exponent = scale?.exponent(index) ?: 0
        val floor = scale?.absoluteSlack(absolute, exponent) ?: absolute
        val lower = row.lower?.fraction()
        val upper = row.upper?.fraction()
        if (!satisfies(activity, lower, upper, magnitude, floor)) return reject()
        if (miss(activity, lower, upper) > absolute) scaledRows[index] = exponent
    }
    if (source.extensions.isNotEmpty()) {
        val missed = source.extensionViolation(values, absolute, relative, ::stoppedAfterVisit) ?: return reject()
        if (missed > violation) violation = missed
    }
    checkSourceFunctionWitnesses(
        quadratic?.functions.orEmpty(), values, absolute, relative, stop, ::stoppedAfterVisit,
    ) {
        if (it > violation) violation = it
    }?.let { return it }
    val objective = source.objective?.let { objective ->
        var value = objective.constant.fraction()
        for (term in objective.termValues) {
            if (stoppedAfterVisit()) return LinearSourceCheck.Declined
            value += term.coefficient.fraction() * values[term.column]
        }
        value
    }
    return if (stop()) {
        LinearSourceCheck.Declined
    } else {
        val witness = LinearSourceWitness(quadratic?.affine ?: source, values, objective,
            violation.isZero, violation, scaledRows, quadratic)
        LinearSourceCheck.Accepted(witness)
    }
}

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
