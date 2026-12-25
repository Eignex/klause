package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.lowerLinearSource
import com.eignex.klause.solver.execution.FinitePipelinePreparation
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.source.PreparedLinearSource
import com.eignex.klause.solver.source.check
import com.eignex.klause.solver.source.hasLinearTextTolerance
import com.eignex.klause.solver.source.isAffineMipSource
import com.eignex.klause.solver.source.withinBinaryDomain
import com.eignex.klause.solver.validation.LeafToleranceModel
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction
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
        if (stop.stoppedAfter()) return null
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
        if (stop.stoppedAfter(1L + row.termValues.size)) return null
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
