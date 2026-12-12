package com.eignex.klause.formats.mps

import com.eignex.klause.formats.MipFunctionalConstraint
import com.eignex.klause.formats.mipNumericalFunctionRows
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.QuadraticSourceBuilder
import com.eignex.klause.lowering.lowerQuadraticSource
import com.eignex.klause.util.ExecutionControl

/** Capture a quadratic MPS source for a source-aware solve. Returns null when capture is interrupted. */
fun MpsModel.toQuadraticSourceProblem(
    semanticOverrides: SemanticOverrides = captureOverrides,
    cancellation: ExecutionControl = ExecutionControl.Never,
): QuadraticSourceProblem? {
    if (hasFunctionConstraints) throw MpsLoweringException("function constraints require functionSource")
    val sections = quadratics ?: throw MpsLoweringException("the MPS model has no quadratic terms")
    return captureQuadraticSource(sections, resolveCapture(semanticOverrides), cancellation)
}

/** Capture the numerical functions and quadratic sections when the graph admits a quadratic lifting. */
fun MpsModel.numericalFunctionSource(
    semanticOverrides: SemanticOverrides = captureOverrides,
    cancellation: ExecutionControl = ExecutionControl.Never,
): QuadraticSourceProblem? {
    val functions = extensions?.functions.orEmpty()
    if (functions.isEmpty()) return null
    val policy = resolveCapture(semanticOverrides)
    require(policy.relaxesFeasibility) { "numerical function sources require positive feasibility tolerance" }
    return captureQuadraticSource(quadratics, policy, cancellation, functions)
}

internal fun MpsModel.compileQuadratics(
    sections: MpsQuadraticSections,
    settings: ProblemSettings,
    overrides: SemanticOverrides,
): MpsCompiled {
    val policy = resolveCapture(overrides)
    if (policy.relaxesFeasibility) {
        throw MpsLoweringException("quadratic source feasibility under positive tolerance requires a source attachment")
    }
    val source = checkNotNull(captureQuadraticSource(sections, policy, ExecutionControl.Never))
    val view = checkNotNull(lowerQuadraticSource(source, source.linearized, settings, ExecutionControl.Never))
    val columns = source.variables.mapIndexed { index, column ->
        val term = view.columns[index]
        MpsColumn(column.name, Term.isReal(term), if (Term.isReal(term)) Term.realVar(term) else Term.intVar(term))
    }
    return MpsCompiled(view.model, view.objective, source.linearized.objective?.sense == ObjectiveSense.MAXIMIZE,
        columns, 1L, columns.count { it.real }).withLinearSource(view.source, null)
}

private fun MpsModel.captureQuadraticSource(
    sections: MpsQuadraticSections?,
    policy: EffectiveSourceSemantics,
    stop: ExecutionControl,
    functions: List<MipFunctionalConstraint> = emptyList(),
): QuadraticSourceProblem? {
    val source = captureLinearSource(policy, stop) ?: return null
    val expansion = QuadraticSourceBuilder(source)
    val magnitudes = MpsRowCoefficientPolicy(policy.effectiveMpsMagnitudes())
    val sourceRows = constraints.mapTo(HashSet()) { it.name }
    sections?.rows?.keys?.firstOrNull { it !in sourceRows }?.let { quadraticInputError("missing row '$it'") }
    val rows = source.rowValues.mapIndexed { index, row ->
        stop.charge(1L)
        if (stop()) return null
        val name = constraints[index].name
        val terms = sections?.rows?.get(name) ?: return@mapIndexed row
        if (row.indicator != null) quadraticInputError("row '$name' has an indicator")
        val lifted = expansion.linearTerms(terms, stop) { term ->
            magnitudes.retained(term.coefficient, "${term.first} * ${term.second}", name)
        } ?: return null
        LinearSourceRow(row.termValues + lifted, row.lower, row.upper)
    }
    val objective = source.objective?.let { objective ->
        val lifted = expansion.linearTerms(sections?.objective.orEmpty(), stop) ?: return null
        LinearSourceObjective(objective.termValues + lifted, objective.constant, objective.sense)
    }
    if (!sections?.objective.isNullOrEmpty() && objective == null) quadraticInputError("missing objective")
    val original = expansion.finish(rows, objective)
    if (functions.isEmpty()) return original
    val functionRows = expansion.mipNumericalFunctionRows(functions, stop) ?: return null
    return expansion.finish(rows + functionRows.map { it.row }, objective, original, functionRows.map { it.function })
}

private fun quadraticInputError(reason: String): Nothing = throw MpsLoweringException("quadratic matrix: $reason")

private fun QuadraticSourceBuilder.linearTerms(
    terms: List<MpsQuadraticTerm>,
    stop: ExecutionControl,
    coefficient: (MpsQuadraticTerm) -> SemanticRational? = { SemanticRational.fromFraction(it.coefficient) },
): List<LinearSourceTerm>? = terms.mapNotNull { term ->
    stop.charge(1L)
    if (stop()) return null
    val retained = coefficient(term) ?: return@mapNotNull null
    val first = column(term.first) ?: quadraticInputError("references missing column '${term.first}'")
    val second = column(term.second) ?: quadraticInputError("references missing column '${term.second}'")
    LinearSourceTerm(product(first, second), retained)
}
