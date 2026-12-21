package com.eignex.klause.formats.mps

import com.eignex.klause.formats.MipExpressionSections
import com.eignex.klause.formats.MipFunctionalConstraint
import com.eignex.klause.formats.MipQuadraticTerms
import com.eignex.klause.formats.captureMipQuadratics
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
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
    stop: ExecutionControl,
): MpsCompiled? {
    val policy = resolveCapture(overrides)
    if (policy.relaxesFeasibility) {
        throw MpsLoweringException("quadratic source feasibility under positive tolerance requires a source attachment")
    }
    val source = captureQuadraticSource(sections, policy, stop, foldDeclarations = true) ?: return null
    val view = lowerQuadraticSource(
        source, source.linearized, settings, stop, allowBooleanIndicators = !hasFunctionConstraints,
    ) ?: return null
    val columns = source.affine.variableValues.mapMpsColumns(view.columns, stop) ?: return null
    return MpsCompiled(view.model, view.objective, source.linearized.objective?.sense == ObjectiveSense.MAXIMIZE,
        columns, 1L, columns.count { it.real }).withLinearSource(view.source, null).takeUnless { stop() }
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
    val magnitudes = MpsRowCoefficientPolicy(policy.effectiveMpsMagnitudes())
    if (sections != null && sections.rows.isNotEmpty()) {
        val missing = sections.rows.keys.toMutableSet()
        for (row in constraints) {
            stop.charge(1L)
            if (stop()) return null
            missing.remove(row.name)
            if (missing.isEmpty()) break
        }
        missing.firstOrNull()?.let { quadraticInputError("missing row '$it'") }
    }
    if (!sections?.objective.isNullOrEmpty() && source.objective == null) quadraticInputError("missing objective")
    fun rowTerms(index: Int): List<MpsQuadraticTerm>? {
        val name = constraints[index].name
        val terms = sections?.rows?.get(name) ?: return null
        if (source.rowValues[index].indicator != null) quadraticInputError("row '$name' has an indicator")
        return terms
    }
    val terms = MipQuadraticTerms(sections?.objective.orEmpty(), ::rowTerms) { index, term ->
        val coefficient = if (index == null) SemanticRational.fromFraction(term.coefficient)
        else magnitudes.retained(term.coefficient, "${term.first} * ${term.second}", constraints[index].name)
        coefficient?.let { indexedTerm(term, it) }
    }
    return source.captureMipQuadratics(terms, stop, foldDeclarations, functions, expressions)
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
