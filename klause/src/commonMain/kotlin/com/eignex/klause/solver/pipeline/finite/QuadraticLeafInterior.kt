package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.semantic
import com.eignex.klause.lowering.lowerQuadraticSource
import com.eignex.klause.solver.execution.FinitePipelinePreparation
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.source.PreparedLinearSource
import com.eignex.klause.solver.validation.LeafToleranceModel
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi

@OptIn(ExperimentalAtomicApi::class)
internal fun PreparedLinearSource.leafInteriorModel(
    preparation: FinitePipelinePreparation,
): ((ExecutionControl) -> LeafToleranceModel?)? {
    val source = quadratic ?: return null
    val policy = source.semantics.effective.feasibilityTolerance ?: return null
    if (policy.absolute == SemanticRational.ZERO || policy.relative != SemanticRational.ZERO ||
        preparation.problem.numRealVars != view.model.numRealVars ||
        source.linearized.extensions.none {
            it is LinearSourceExtension.Complementarity && !source.affine.variableValues[it.column].integer
        }
    ) return null
    val cached = AtomicReference<LeafToleranceModel?>(null)
    return prepare@{ stop ->
        cached.load()?.let { return@prepare it }
        val interior = source.working.withInteriorResidual(source.linearized, source.originalColumnCount, stop)
            ?: return@prepare null
        val lowered = lowerQuadraticSource(source, interior, view.model.settings, stop) ?: return@prepare null
        val residual = Term.realVar(lowered.columns[source.working.variableValues.size])
        val model = lowered.model
        if (model.numRealVars != view.model.numRealVars + 1 || model.numIntVars != view.model.numIntVars ||
            model.numBoolVars != view.model.numBoolVars || stop()
        ) return@prepare null
        val costs = DoubleArray(model.numRealVars)
        costs[residual] = 1.0
        val candidate = LeafToleranceModel(model, LinearObjective(realCoefficients = costs),
            preparation.reconstruct) { _, reals, _ ->
            val restored = DoubleArray(view.model.numRealVars)
            reals.copyInto(restored, endIndex = residual)
            reals.copyInto(restored, destinationOffset = residual, startIndex = residual + 1)
        }
        if (cached.compareAndSet(null, candidate)) candidate else cached.load()
    }
}

// Residual 0 is the source model and residual 1 is the absolute tolerance band. Only original real declarations and
// rows touching real variables share the residual; complementarity guards and expression links stay exact.
private fun LinearSourceProblem.withInteriorResidual(
    original: LinearSourceProblem,
    originalColumnCount: Int,
    stop: ExecutionControl,
): LinearSourceProblem? {
    val absolute = requireNotNull(semantics.effective.feasibilityTolerance).absolute
    val slack = absolute.fraction()
    val scale = original.toleranceRowScale(stop) ?: return null
    val residual = variableValues.size
    var name = "_sourceInterior"
    val names = variableValues.mapTo(HashSet()) { it.name }
    while (name in names) name += "_"
    val rows = ArrayList<LinearSourceRow>(rowValues.size + originalColumnCount * 2)
    val variables = variableValues.mapIndexed { id, declaration ->
        if (stop.stoppedAfter()) return null
        if (id >= originalColumnCount || declaration.integer) return@mapIndexed declaration
        val row = LinearSourceRow(listOf(LinearSourceTerm(id, SemanticRational.ONE)),
            declaration.lower, declaration.upper)
        rows.addToleranceResidual(row, residual, absolute)
        declaration.copy(lower = null, upper = null)
    }
    for ((id, row) in rowValues.withIndex()) {
        if (stop.stoppedAfter(1L + row.termValues.size)) return null
        if (row.termValues.none { !variableValues[it.column].integer }) {
            rows += row
            continue
        }
        val unit = if (id < original.rowValues.size) scale.absoluteSlack(slack, scale.exponent(id)) else slack
        rows.addToleranceResidual(row, residual, unit.semantic())
    }
    return LinearSourceProblem(
        variables + LinearSourceVariable(name, false, SemanticRational.ZERO, SemanticRational.ONE),
        rows, objective, semantics, binaryColumns, extensions,
    )
}

private fun MutableList<LinearSourceRow>.addToleranceResidual(
    row: LinearSourceRow,
    residual: Int,
    unit: SemanticRational,
) {
    row.lower?.let {
        add(LinearSourceRow(row.termValues + LinearSourceTerm(residual, unit), lower = it, indicator = row.indicator))
    }
    row.upper?.let {
        val negative = unit.negated()
        add(LinearSourceRow(row.termValues + LinearSourceTerm(residual, negative),
            upper = it, indicator = row.indicator))
    }
}
