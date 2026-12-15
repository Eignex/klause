package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.lowerQuadraticSource
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.LeafToleranceModel
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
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
        val bands = source.working.numericalSourceBands(source.linearized, stop) ?: return@prepare null
        val interior = bands.withInteriorResidual(source.working, source.linearized, source.originalColumnCount, stop)
            ?: return@prepare null
        val lowered = lowerQuadraticSource(source, interior, view.model.settings, stop) ?: return@prepare null
        val residual = Term.realVar(lowered.columns[bands.variableValues.size])
        val model = lowered.model
        if (model.numRealVars != view.model.numRealVars + 1 || model.numIntVars != view.model.numIntVars ||
            model.numBoolVars != view.model.numBoolVars || stop()
        ) return@prepare null
        val costs = DoubleArray(model.numRealVars)
        costs[residual] = 1.0
        val candidate = LeafToleranceModel(model, LinearObjective(realCoefficients = costs),
            preparation.reconstruct, witnessOnly = true) { _, reals, _ ->
            val restored = DoubleArray(view.model.numRealVars)
            reals.copyInto(restored, endIndex = residual)
            reals.copyInto(restored, destinationOffset = residual, startIndex = residual + 1)
        }
        if (cached.compareAndSet(null, candidate)) candidate else cached.load()
    }
}

// A residual of one retains the same widened leaf. Only original variable and row bands share the residual;
// complementarity guards and expression links still use their original constraints.
private fun LinearSourceProblem.withInteriorResidual(
    nominal: LinearSourceProblem,
    original: LinearSourceProblem,
    originalColumnCount: Int,
    stop: ExecutionControl,
): LinearSourceProblem? {
    val absolute = requireNotNull(semantics.effective.feasibilityTolerance).absolute
    val slack = BigFraction.of(absolute.numerator, absolute.denominator)
    val scale = original.toleranceRowScale(stop) ?: return null
    val residual = variableValues.size
    var name = "_sourceInterior"
    val names = variableValues.mapTo(HashSet()) { it.name }
    while (name in names) name += "_"
    val rows = rowValues.toMutableList()
    for (id in 0 until originalColumnCount) {
        stop.charge(1L)
        if (stop()) return null
        val declaration = nominal.variableValues[id]
        if (declaration.integer) continue
        val row = LinearSourceRow(listOf(LinearSourceTerm(id, SemanticRational.ONE)),
            declaration.lower, declaration.upper)
        rows.addToleranceResidual(row, residual, absolute)
    }
    for ((id, row) in nominal.rowValues.withIndex()) {
        stop.charge(1L + row.termValues.size)
        if (stop()) return null
        if (row.termValues.none { !nominal.variableValues[it.column].integer }) continue
        val unit = if (id < original.rowValues.size) scale.absoluteSlack(slack, scale.exponent(id)) else slack
        rows.addToleranceResidual(row, residual, SemanticRational.fromFraction(unit))
    }
    return LinearSourceProblem(
        variableValues + LinearSourceVariable(name, false, SemanticRational.ZERO, SemanticRational.ONE),
        rows, objective, semantics, binaryColumns, extensions,
    )
}
