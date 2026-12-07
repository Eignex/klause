package com.eignex.klause.solver.validation

import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.ToleranceRowScale
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

/** Checked declaration-order coordinates and their original source objective value. */
class LinearSourceWitness internal constructor(
    /** Source whose original rows and tolerance accepted this point. */
    val source: LinearSourceProblem,
    values: List<BigFraction>,
    /** Exact original-unit objective value, or null for satisfaction. */
    val objective: BigFraction?,
    /** Whether every original bound and active row holds without tolerance. */
    val exact: Boolean,
    /**
     * Largest amount, in source units, by which an original bound or active row misses its side. Zero exactly when
     * [exact]. Rows accept a point within the absolute tolerance of their equilibrated scale, so this amount can
     * exceed the absolute tolerance on a row of large coefficients.
     */
    val violation: BigFraction,
    private val scale: ToleranceRowScale?,
) {
    private val coordinates = values.toList()

    /**
     * Power-of-two exponent `p(i)` of each original row, in row order, that accepted this point: row `i` reads the
     * absolute tolerance on `2^p(i)` times the row, so it admits `absolute * 2^-p(i)` in source units. Every exponent
     * is zero under an exact tolerance, which reads each row as written.
     */
    val toleranceRowExponents: List<Int> get() = List(source.rowValues.size) { scale?.exponent(it) ?: 0 }

    /** Independent coordinate container in original declaration order. */
    val values: List<BigFraction> get() = coordinates.toList()
}

internal sealed interface LinearSourceCheck {
    class Accepted(val witness: LinearSourceWitness) : LinearSourceCheck
    data object Rejected : LinearSourceCheck
    data object Declined : LinearSourceCheck
}

// Bounds read the absolute tolerance in source units. Row `i` reads it on the row the LP engine equilibrates, `2^p(i)
// a(i)·x`, so in source units it admits `absolute * 2^-p(i)`: [LinearSourceProblem.toleranceRowScale] fixes `p` once
// per source.
internal fun checkLinearSourceWitness(
    source: LinearSourceProblem,
    values: List<BigFraction>,
    stop: ExecutionControl,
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
    fun slack(floor: BigFraction, bound: BigFraction, magnitude: BigFraction): BigFraction {
        val boundMagnitude = bound.magnitude()
        val scaled = relative * if (boundMagnitude > magnitude) boundMagnitude else magnitude
        return if (floor > scaled) floor else scaled
    }
    fun satisfies(
        value: BigFraction,
        lower: BigFraction?,
        upper: BigFraction?,
        magnitude: BigFraction,
        floor: BigFraction,
    ): Boolean {
        val below = if (lower != null && value < lower) lower - value else BigFraction.ZERO
        val above = if (upper != null && value > upper) value - upper else BigFraction.ZERO
        if (below > violation) violation = below
        if (above > violation) violation = above
        return (lower == null || value >= lower - slack(floor, lower, magnitude)) &&
            (upper == null || value <= upper + slack(floor, upper, magnitude))
    }
    for ((index, variable) in source.variableValues.withIndex()) {
        if (stoppedAfterVisit()) return LinearSourceCheck.Declined
        val value = values[index]
        if (variable.integer && value.den != BIG_ONE) return reject()
        if (!satisfies(value, variable.lower?.fraction(), variable.upper?.fraction(), BigFraction.ZERO, absolute)) {
            return reject()
        }
    }
    for ((index, row) in source.rowValues.withIndex()) {
        if (stoppedAfterVisit()) return LinearSourceCheck.Declined
        val guard = row.indicator
        val trigger = if (guard?.whenOne == true) BigFraction.ONE else BigFraction.ZERO
        if (guard != null && values[guard.column] != trigger) continue
        var activity = BigFraction.ZERO
        var magnitude = BigFraction.ZERO
        for (term in row.termValues) {
            if (stoppedAfterVisit()) return LinearSourceCheck.Declined
            val value = term.coefficient.fraction() * values[term.column]
            activity += value
            magnitude += value.magnitude()
        }
        val floor = scale?.absoluteSlack(absolute, scale.exponent(index)) ?: absolute
        if (!satisfies(activity, row.lower?.fraction(), row.upper?.fraction(), magnitude, floor)) {
            return reject()
        }
    }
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
        LinearSourceCheck.Accepted(LinearSourceWitness(source, values, objective, violation.isZero, violation, scale))
    }
}

private const val SOURCE_POINT_POLL_BATCH = 64

private fun BigFraction.magnitude(): BigFraction = if (this < BigFraction.ZERO) negated() else this

private fun SemanticRational.fraction(): BigFraction = BigFraction.of(numerator, denominator)
