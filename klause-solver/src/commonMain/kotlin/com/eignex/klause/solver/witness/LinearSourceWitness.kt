package com.eignex.klause.solver.witness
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
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.RationalSourcePoint
import com.eignex.klause.solver.validation.RationalTolerance
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.real.RationalInterval
import com.eignex.util.numbers.BigFraction

// Bounds read the absolute tolerance in source units. Row `i` reads it on the row the shared equilibration kernel
// scales, `2^p(i) a(i)·x`, so in source units it admits `absolute * 2^-p(i)`: `LinearSourceProblem.toleranceRowScale`
// fixes `p` once per source. `values` holds the original coordinates, and may go on to hold lifted ones.
internal fun checkLinearSourceWitness(
    source: LinearSourceProblem,
    values: List<BigFraction>,
    stop: ExecutionControl,
    quadratic: QuadraticSourceProblem? = null,
): LinearSourceCheck = if (stop()) {
    LinearSourceCheck.Declined
} else {
    RationalSourcePoint(source, values, stop, quadratic, ::checkSourceFunctionWitnesses).check()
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
    val tolerance = RationalTolerance(absolute, relative)
    for (function in functions) {
        if (stoppedAfterVisit()) return LinearSourceCheck.Declined
        val reported = values[function.result]
        val band = tolerance.acceptanceBand(reported)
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
        val distanceLower = (reported - lower).abs()
        val distanceUpper = (reported - upper).abs()
        val farthest = if (distanceLower >= distanceUpper) distanceLower else distanceUpper
        if (band != null && (lower < band.lower || upper > band.upper)) {
            if (upper < band.lower || lower > band.upper) return reject()
            return LinearSourceCheck.Declined
        }
        recordViolation(farthest)
    }
    return null
}
