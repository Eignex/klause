package com.eignex.klause.solver.source

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.ToleranceRowScale
import com.eignex.klause.lp.add
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.unaryMinus

// The source with every side moved outward by the slack acceptance gives it: a bound by the absolute tolerance, and
// row `i` by the absolute tolerance on its equilibrated scale, `absolute * 2^-p(i)`.
internal fun LinearSourceProblem.absoluteToleranceEnvelope(stop: ExecutionControl): LinearSourceProblem? {
    val policy = requireNotNull(semantics.effective.feasibilityTolerance)
    require(policy.relative == SemanticRational.ZERO) {
        "linear tolerance envelopes require zero relative feasibility tolerance"
    }
    if (stop()) return null
    if (policy.isExact) return this
    val absolute = BigFraction.of(policy.absolute.numerator, policy.absolute.denominator)
    val scale = toleranceRowScale(stop) ?: return null
    fun shifted(value: SemanticRational?, upper: Boolean, slack: BigFraction): SemanticRational? = value?.let {
        val bound = BigFraction.of(it.numerator, it.denominator) + if (upper) slack else slack.negated()
        SemanticRational.of(bound.num, bound.den)
    }
    val variables = variableValues.mapIndexed { index, variable ->
        if (stop.stoppedAfter()) return null
        variable.copy(lower = shifted(variable.lower, false, absolute), upper = shifted(variable.upper, true, absolute))
            .withinBinaryDomain(index in binaryColumns)
    }
    val rows = rowValues.mapIndexed { index, row ->
        if (stop.stoppedAfter(1L + row.termCount)) return null
        val slack = scale.absoluteSlack(absolute, scale.exponent(index))
        row.withSides(shifted(row.lower, false, slack), shifted(row.upper, true, slack))
    }
    if (stop()) return null
    // The widened sides already state the accepted set; a second feasibility band would enlarge it again.
    return LinearSourceProblem(variables, rows, objective, semantics.withConsumedSlack(), binaryColumns, extensions)
}

private fun EffectiveSourceSemantics.withConsumedSlack(): EffectiveSourceSemantics = EffectiveSourceSemantics(
    declared, effective.copy(feasibilityTolerance = SourceTolerance()), usesFeasibilityEnvelope = true,
)

// The rows of an all-integer source after `withAbsoluteToleranceOnIntegers`, whose thresholds already hold the slack.
internal fun LinearSourceProblem.withConsumedSlack(): LinearSourceProblem = LinearSourceProblem(
    variableValues, rowValues, objective, semantics.withConsumedSlack(), binaryColumns, extensions,
)

// Exact integer propagation consumes source slack before rounding to the coefficient lattice.
internal fun LinearSourceProblem.withAbsoluteToleranceOnIntegers(stop: ExecutionControl): LinearSourceProblem? {
    val policy = requireNotNull(semantics.effective.feasibilityTolerance)
    require(policy.relative == SemanticRational.ZERO)
    val absolute = BigFraction.of(policy.absolute.numerator, policy.absolute.denominator)
    var cachedScale: ToleranceRowScale? = null
    fun rowScale(): ToleranceRowScale? = cachedScale ?: toleranceRowScale(stop)?.also { cachedScale = it }
    var changed = false
    var hasContinuous = false
    val variables = variableValues.mapIndexed { index, variable ->
        if (stop.stoppedAfter()) return null
        if (!variable.integer) {
            hasContinuous = true
            return@mapIndexed variable
        }
        val lower = variable.lower?.withDiscreteSlack(absolute, BIG_ONE, upper = false)
        val upper = variable.upper?.withDiscreteSlack(absolute, BIG_ONE, upper = true)
        if (lower == variable.lower && upper == variable.upper) return@mapIndexed variable
        val relaxed = variable.copy(lower = lower, upper = upper).withinBinaryDomain(index in binaryColumns)
        if (relaxed == variable) return@mapIndexed variable
        changed = true
        relaxed
    }
    val realStamp = if (hasContinuous) IntArray(variableValues.size) else null
    var stampMark = 0
    val rows = buildList {
        for ((index, row) in rowValues.withIndex()) {
            if (stop.stoppedAfter()) return null
            if (realStamp != null && row.termCount > 0) {
                stampMark = nextStampMark(realStamp, stampMark)
                val nonCancelling = hasNonCancellingContinuous(row, variableValues, realStamp, stampMark, stop)
                    ?: return null
                // Any continuous column occurring once with a nonzero coefficient cannot cancel out.
                if (nonCancelling) {
                    add(row)
                    continue
                }
            }
            val terms = mutableMapOf<Int, BigFraction>()
            for (term in row.termValues) {
                if (stop.stoppedAfter()) return null
                val coefficient = term.coefficient
                if (coefficient.isZero) continue
                terms.add(term.column, coefficient.fraction())
            }
            if (terms.keys.any { !variableValues[it].integer }) {
                add(row)
                continue
            }
            val scale = rowScale() ?: return null
            val slack = scale.absoluteSlack(absolute, scale.exponent(index))
            if (terms.isEmpty()) {
                val reduced = row.reduceConstant(slack)
                if (reduced != null) add(reduced)
                if (reduced !== row) changed = true
                continue
            }
            val denominator = terms.values.commonDenominator(stop) ?: return null
            val lower = row.lower?.withDiscreteSlack(slack, denominator, upper = false)
            val upper = row.upper?.withDiscreteSlack(slack, denominator, upper = true)
            if (lower == row.lower && upper == row.upper) {
                add(row)
                continue
            }
            changed = true
            if (lower == upper) {
                add(row.withSides(lower, upper))
            } else {
                // Individual sides support symmetry colouring without remapping tagged variables.
                lower?.let { add(row.withSides(lower = it, upper = null)) }
                upper?.let { add(row.withSides(lower = null, upper = it)) }
            }
        }
    }
    if (stop()) return null
    return if (changed) LinearSourceProblem(variables, rows, objective, semantics, binaryColumns, extensions) else this
}

internal fun LinearSourceProblem.withRelativeToleranceOnConstantRows(stop: ExecutionControl): LinearSourceProblem? {
    val policy = requireNotNull(semantics.effective.feasibilityTolerance)
    val absolute = BigFraction.of(policy.absolute.numerator, policy.absolute.denominator)
    var cachedScale: ToleranceRowScale? = null
    fun rowScale(): ToleranceRowScale? = cachedScale ?: toleranceRowScale(stop)?.also { cachedScale = it }
    // At zero activity and magnitude, relative slack covers a nonzero miss exactly when relative >= 1.
    val relativeCoversZero = policy.relative >= SemanticRational.ONE
    var changed = false
    val rows = buildList {
        for ((index, row) in rowValues.withIndex()) {
            if (stop.stoppedAfter()) return null
            // Nonzero terms can contribute to relative magnitude even when their coefficients cancel.
            val cols = row.doubleColumns
            val coeffs = row.doubleCoeffs
            val constant = if (cols != null && coeffs != null) {
                if (cols.isNotEmpty() && stop.stoppedAfter(cols.size.toLong())) return null
                var allZero = true
                for (c in coeffs) {
                    if (c != 0.0) {
                        allZero = false
                        break
                    }
                }
                allZero
            } else {
                row.termValues.all {
                    if (stop.stoppedAfter()) return null
                    it.coefficient.isZero
                }
            }
            val reduced = when {
                !constant -> row
                relativeCoversZero -> null
                else -> {
                    val scale = rowScale() ?: return null
                    row.reduceConstant(scale.absoluteSlack(absolute, scale.exponent(index)))
                }
            }
            if (reduced != null) add(reduced)
            if (reduced !== row) changed = true
        }
    }
    if (stop()) return null
    return if (changed) LinearSourceProblem(variableValues, rows, objective, semantics, binaryColumns, extensions)
    else this
}

private fun LinearSourceRow.reduceConstant(slack: BigFraction): LinearSourceRow? {
    val accepted = acceptsZero(slack)
    return when {
        termValues.isEmpty() && (!accepted || acceptsZero(BigFraction.ZERO)) -> this
        accepted -> null
        else -> LinearSourceRow(emptyList(), lower = SemanticRational.ONE, indicator = indicator)
    }
}

private fun LinearSourceRow.acceptsZero(slack: BigFraction): Boolean =
    lower?.let { BigFraction.of(it.numerator, it.denominator) <= slack } != false &&
        upper?.let { BigFraction.of(it.numerator, it.denominator) >= slack.negated() } != false

private fun SemanticRational.withDiscreteSlack(slack: BigFraction, scale: BigInt, upper: Boolean): SemanticRational {
    val nominal = BigFraction.of(numerator, denominator)
    val scaled = nominal * BigFraction.of(if (upper) -scale else scale, BIG_ONE)
    val relaxed = (scaled - slack * BigFraction.of(scale, BIG_ONE)).ceilInteger()
    return if (relaxed == scaled.ceilInteger()) this else SemanticRational.of(if (upper) -relaxed else relaxed, scale)
}

internal fun LinearSourceVariable.withinBinaryDomain(binary: Boolean): LinearSourceVariable {
    if (!binary) return this
    return copy(
        lower = maxOf(lower ?: SemanticRational.ZERO, SemanticRational.ZERO),
        upper = minOf(upper ?: SemanticRational.ONE, SemanticRational.ONE),
    )
}

private fun nextStampMark(stamp: IntArray, previous: Int): Int = if (previous == Int.MAX_VALUE) {
    stamp.fill(0)
    1
} else {
    previous + 1
}

private fun recordContinuousOccurrence(
    column: Int,
    variables: List<LinearSourceVariable>,
    stamp: IntArray,
    mark: Int,
    uniqueCount: Int,
): Int {
    if (variables[column].integer) return uniqueCount
    val state = stamp[column]
    return when {
        state != mark && state != -mark -> {
            stamp[column] = mark
            uniqueCount + 1
        }
        state == mark -> {
            stamp[column] = -mark
            uniqueCount - 1
        }
        else -> uniqueCount
    }
}

private fun hasNonCancellingContinuous(
    row: LinearSourceRow,
    variables: List<LinearSourceVariable>,
    stamp: IntArray,
    mark: Int,
    stop: ExecutionControl,
): Boolean? {
    var uniqueContinuous = 0
    val cols = row.doubleColumns
    val coeffs = row.doubleCoeffs
    if (cols != null && coeffs != null) {
        if (stop.stoppedAfter(cols.size.toLong())) return null
        for (i in cols.indices) {
            if (coeffs[i] == 0.0) continue
            uniqueContinuous = recordContinuousOccurrence(cols[i], variables, stamp, mark, uniqueContinuous)
        }
    } else {
        for (term in row.termValues) {
            if (stop.stoppedAfter()) return null
            if (term.coefficient.isZero) continue
            uniqueContinuous = recordContinuousOccurrence(term.column, variables, stamp, mark, uniqueContinuous)
        }
    }
    return uniqueContinuous > 0
}
