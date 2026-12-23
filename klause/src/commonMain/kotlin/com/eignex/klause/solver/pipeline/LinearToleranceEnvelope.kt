package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.lowerLinearSource
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.LeafToleranceModel
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi
import kotlin.math.nextUp

// Keep the nominal working model for optimization. A failed nominal leaf can query the original absolute
// bands with the same discrete values, before it rejects the leaf or learns a conflict.
@OptIn(ExperimentalAtomicApi::class)
internal fun PreparedLinearSource.leafToleranceModel(
    preparation: FinitePipelinePreparation,
    optimize: Boolean,
): ((ExecutionControl) -> LeafToleranceModel?)? {
    val source = view.source
    val semantics = source.semantics.effective
    if (quadratic?.isAffineMipSource == false || acceptedModelExact ||
        !semantics.format.hasLinearTextTolerance ||
        semantics.feasibilityTolerance?.relative != SemanticRational.ZERO || view.sourceRealCoordinates.isEmpty()
    ) return null
    val model = AtomicReference<LeafToleranceModel?>(null)
    return prepare@{ stop ->
        model.load()?.let { return@prepare it }
        val bands = source.absoluteToleranceLeaf(stop) ?: return@prepare null
        val widened = lowerLinearSource(bands, view.model.settings, numerical = false, stop,
            allowIntegralRealBounds = false) ?: return@prepare null
        val residual = Term.realVar(widened.columns.last())
        val workingReals = preparation.problem.numRealVars
        val objectiveCoordinate = widened.model.numRealVars - 1
        val hasObjectiveCoordinate = workingReals == objectiveCoordinate + 1
        if (!view.columns.indices.all { view.columns[it] == widened.columns[it] } ||
            workingReals != view.model.numRealVars || workingReals < objectiveCoordinate ||
            workingReals > objectiveCoordinate + 1 || view.model.numIntVars != widened.model.numIntVars ||
            // The bands state an indicator's declared bounds as rows, so its channel can take Booleans the pose lacks.
            view.model.numBoolVars != widened.model.numBoolVars || stop()
        ) return@prepare null
        val costs = DoubleArray(widened.model.numRealVars)
        costs[residual] = 1.0
        val candidate = LeafToleranceModel(widened.model, LinearObjective(realCoefficients = costs),
            preparation.reconstruct, witnessOnly = optimize && hasObjectiveCoordinate) { pins, reals, active ->
            val restored = DoubleArray(workingReals)
            reals.copyInto(restored, endIndex = residual)
            // Extension reals follow the source columns in both models, with only the band residual inserted.
            reals.copyInto(restored, destinationOffset = residual, startIndex = residual + 1)
            if (hasObjectiveCoordinate) {
                val point = pins.copy(reals = restored, exactReals = null)
                val checked = check(point, active) as? LinearSourceCheck.Accepted
                val value = checked?.witness?.objective?.toDouble()?.takeIf { it.isFinite() }
                    ?: return@LeafToleranceModel null
                restored[objectiveCoordinate] = value
            }
            restored
        }
        if (model.compareAndSet(null, candidate)) candidate else model.load()
    }
}

// The unit residual interval admits the full bands. Minimizing it seeks a point within their interior.
private fun LinearSourceProblem.absoluteToleranceLeaf(stop: ExecutionControl): LinearSourceProblem? {
    val policy = requireNotNull(semantics.effective.feasibilityTolerance)
    val limit = BigFraction.of(policy.absolute.numerator, policy.absolute.denominator)
    val rounded = limit.toDouble()
    val dyadic = BigFraction.ofDouble(rounded) ?: return null
    val cap = if (dyadic >= limit) dyadic else BigFraction.ofDouble(rounded.nextUp()) ?: return null
    val scale = toleranceRowScale(stop) ?: return null
    val residual = variableValues.size
    val rows = ArrayList<LinearSourceRow>()
    val indicatorColumns = BooleanArray(variableValues.size)
    for (row in rowValues) row.indicator?.let { indicatorColumns[it.column] = true }
    val variables = variableValues.mapIndexed { id, variable ->
        stop.charge(1L)
        if (stop()) return null
        val binaryIndicator = cap < BigFraction.ONE && indicatorColumns[id] && variable.integer &&
            variable.lower == SemanticRational.ZERO && variable.upper == SemanticRational.ONE
        if (binaryIndicator) {
            variable.copy(name = id.toString())
        } else {
            val declaration = LinearSourceRow(listOf(LinearSourceTerm(id, SemanticRational.ONE)),
                variable.lower, variable.upper)
            rows.addToleranceResidual(declaration, residual, SemanticRational.of(cap.num, cap.den))
            variable.copy(name = id.toString(), lower = null, upper = null).withinBinaryDomain(id in binaryColumns)
        }
    } + LinearSourceVariable(residual.toString(), integer = false, SemanticRational.ZERO, SemanticRational.ONE)
    for ((id, row) in rowValues.withIndex()) {
        stop.charge(1L + row.termValues.size)
        if (stop()) return null
        if (row.termValues.all { it.coefficient == SemanticRational.ZERO }) {
            rows += row
        } else {
            val unit = scale.absoluteSlack(cap, scale.exponent(id))
            rows.addToleranceResidual(row, residual, SemanticRational.of(unit.num, unit.den))
        }
    }
    return LinearSourceProblem(variables, rows, null, semantics, binaryColumns, extensions).takeUnless { stop() }
}

internal fun MutableList<LinearSourceRow>.addToleranceResidual(
    row: LinearSourceRow,
    residual: Int,
    unit: SemanticRational,
) {
    row.lower?.let {
        add(LinearSourceRow(row.termValues + LinearSourceTerm(residual, unit), lower = it, indicator = row.indicator))
    }
    row.upper?.let {
        val negative = SemanticRational.of(-unit.numerator, unit.denominator)
        add(LinearSourceRow(row.termValues + LinearSourceTerm(residual, negative),
            upper = it, indicator = row.indicator))
    }
}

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

private fun LinearSourceVariable.withinBinaryDomain(binary: Boolean): LinearSourceVariable {
    if (!binary) return this
    return copy(
        lower = maxOf(lower ?: SemanticRational.ZERO, SemanticRational.ZERO),
        upper = minOf(upper ?: SemanticRational.ONE, SemanticRational.ONE),
    )
}
