package com.eignex.klause.formats.mps

import com.eignex.klause.formats.MipExpressionSections
import com.eignex.klause.formats.MipFunctionalConstraint
import com.eignex.klause.formats.finishMipFunctionSource
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.QuadraticSourceActivities
import com.eignex.klause.lowering.QuadraticSourceBuilder
import com.eignex.klause.lowering.QuadraticSourceTerm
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
    if (!hasFunctionConstraints) return null
    val policy = resolveCapture(semanticOverrides)
    require(policy.relaxesFeasibility) { "numerical function sources require positive feasibility tolerance" }
    return captureQuadraticSource(quadratics, policy, cancellation, functions, extensions?.expressions)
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
    val source = checkNotNull(captureQuadraticSource(sections, policy, ExecutionControl.Never, foldDeclarations = true))
    val view = checkNotNull(lowerQuadraticSource(source, source.linearized, settings, ExecutionControl.Never,
        allowBooleanIndicators = !hasFunctionConstraints))
    val columns = source.variables.mapIndexed { index, column ->
        val term = view.columns[index]
        when {
            Term.isReal(term) -> MpsColumn(column.name, real = true, id = Term.realVar(term))
            Term.isBool(term) -> MpsColumn(column.name, real = false, id = Lit.variable(Term.lit(term)), bool = true)
            else -> MpsColumn(column.name, real = false, id = Term.intVar(term))
        }
    }
    return MpsCompiled(view.model, view.objective, source.linearized.objective?.sense == ObjectiveSense.MAXIMIZE,
        columns, 1L, columns.count { it.real }).withLinearSource(view.source, null)
}

private fun MpsModel.captureQuadraticSource(
    sections: MpsQuadraticSections?,
    policy: EffectiveSourceSemantics,
    stop: ExecutionControl,
    functions: List<MipFunctionalConstraint> = emptyList(),
    expressions: MipExpressionSections? = null,
    foldDeclarations: Boolean = false,
): QuadraticSourceProblem? {
    val source = captureLinearSource(policy, stop) ?: return null
    val expansion = QuadraticSourceBuilder(source)
    val activities = QuadraticSourceActivities(source, expansion, stop, foldDeclarations)
    val magnitudes = MpsRowCoefficientPolicy(policy.effectiveMpsMagnitudes())
    val sourceRows = constraints.mapTo(HashSet()) { it.name }
    sections?.rows?.keys?.firstOrNull { it !in sourceRows }?.let { quadraticInputError("missing row '$it'") }
    val rows = source.rowValues.mapIndexed { index, row ->
        stop.charge(1L)
        if (stop()) return null
        val name = constraints[index].name
        val terms = sections?.rows?.get(name) ?: return@mapIndexed row
        if (row.indicator != null) quadraticInputError("row '$name' has an indicator")
        activities.row(row, terms) { term ->
            val coefficient = magnitudes.retained(term.coefficient, "${term.first} * ${term.second}", name)
            coefficient?.let { expansion.indexedTerm(term, it) }
        } ?: return null
    }
    val objective = source.objective?.let { objective ->
        activities.objective(objective, sections?.objective.orEmpty()) { term ->
            expansion.indexedTerm(term, SemanticRational.fromFraction(term.coefficient))
        } ?: return null
    }
    if (!sections?.objective.isNullOrEmpty() && objective == null) quadraticInputError("missing objective")
    return expansion.finishMipFunctionSource(rows, objective, source.extensions, functions, stop, expressions)
}

private fun quadraticInputError(reason: String): Nothing = throw MpsLoweringException("quadratic matrix: $reason")

private fun QuadraticSourceBuilder.indexedTerm(
    term: MpsQuadraticTerm,
    coefficient: SemanticRational,
): QuadraticSourceTerm {
    val first = column(term.first) ?: quadraticInputError("references missing column '${term.first}'")
    val second = column(term.second) ?: quadraticInputError("references missing column '${term.second}'")
    return QuadraticSourceTerm(first, second, coefficient)
}
