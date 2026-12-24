package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.times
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
        stop.charge(1L)
        if (stop()) return null
        variable.copy(lower = shifted(variable.lower, false, absolute), upper = shifted(variable.upper, true, absolute))
            .withinBinaryDomain(index in binaryColumns)
    }
    val rows = rowValues.mapIndexed { index, row ->
        stop.charge(1L + row.termValues.size)
        if (stop()) return null
        val slack = scale.absoluteSlack(absolute, scale.exponent(index))
        LinearSourceRow(row.termValues, shifted(row.lower, false, slack), shifted(row.upper, true, slack),
            row.indicator)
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
    val scale = toleranceRowScale(stop) ?: return null
    var changed = false
    val variables = variableValues.mapIndexed { index, variable ->
        stop.charge(1L)
        if (stop()) return null
        if (!variable.integer) return@mapIndexed variable
        val lower = variable.lower?.withDiscreteSlack(absolute, BIG_ONE, upper = false)
        val upper = variable.upper?.withDiscreteSlack(absolute, BIG_ONE, upper = true)
        if (lower == variable.lower && upper == variable.upper) return@mapIndexed variable
        val relaxed = variable.copy(lower = lower, upper = upper).withinBinaryDomain(index in binaryColumns)
        if (relaxed == variable) return@mapIndexed variable
        changed = true
        relaxed
    }
    val rows = buildList {
        for ((index, row) in rowValues.withIndex()) {
            stop.charge(1L)
            if (stop()) return null
            val terms = mutableMapOf<Int, BigFraction>()
            for (term in row.termValues) {
                stop.charge(1L)
                if (stop()) return null
                val coefficient = term.coefficient
                if (coefficient == SemanticRational.ZERO) continue
                val value = BigFraction.of(coefficient.numerator, coefficient.denominator)
                val sum = (terms[term.column] ?: BigFraction.ZERO) + value
                if (sum.isZero) terms.remove(term.column) else terms[term.column] = sum
            }
            if (terms.keys.any { !variableValues[it].integer }) {
                add(row)
                continue
            }
            val slack = scale.absoluteSlack(absolute, scale.exponent(index))
            if (terms.isEmpty()) {
                val reduced = row.reduceConstant(slack)
                if (reduced != null) add(reduced)
                if (reduced !== row) changed = true
                continue
            }
            var denominator = BIG_ONE
            for (coefficient in terms.values) {
                stop.charge(1L)
                if (stop()) return null
                denominator = denominator / denominator.gcd(coefficient.den) * coefficient.den
            }
            val lower = row.lower?.withDiscreteSlack(slack, denominator, upper = false)
            val upper = row.upper?.withDiscreteSlack(slack, denominator, upper = true)
            if (lower == row.lower && upper == row.upper) {
                add(row)
                continue
            }
            changed = true
            if (lower == upper) {
                add(LinearSourceRow(row.termValues, lower, upper, row.indicator))
            } else {
                // Individual sides support symmetry colouring without remapping tagged variables.
                lower?.let { add(LinearSourceRow(row.termValues, lower = it, indicator = row.indicator)) }
                upper?.let { add(LinearSourceRow(row.termValues, upper = it, indicator = row.indicator)) }
            }
        }
    }
    if (stop()) return null
    return if (changed) LinearSourceProblem(variables, rows, objective, semantics, binaryColumns, extensions) else this
}

internal fun LinearSourceProblem.withRelativeToleranceOnConstantRows(stop: ExecutionControl): LinearSourceProblem? {
    val policy = requireNotNull(semantics.effective.feasibilityTolerance)
    val absolute = BigFraction.of(policy.absolute.numerator, policy.absolute.denominator)
    val scale = toleranceRowScale(stop) ?: return null
    // At zero activity and magnitude, relative slack covers a nonzero miss exactly when relative >= 1.
    val relativeCoversZero = policy.relative >= SemanticRational.ONE
    var changed = false
    val rows = buildList {
        for ((index, row) in rowValues.withIndex()) {
            stop.charge(1L)
            if (stop()) return null
            // Nonzero terms can contribute to relative magnitude even when their coefficients cancel.
            val constant = row.termValues.all {
                stop.charge(1L)
                if (stop()) return null
                it.coefficient == SemanticRational.ZERO
            }
            val reduced = when {
                !constant -> row
                relativeCoversZero -> null
                else -> row.reduceConstant(scale.absoluteSlack(absolute, scale.exponent(index)))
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
