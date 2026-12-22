package com.eignex.klause.formats.mps

import com.eignex.klause.formats.MipExpressionSections
import com.eignex.klause.formats.MipFunctionalConstraint
import com.eignex.klause.formats.MipQuadraticTerms
import com.eignex.klause.formats.captureMipQuadratics
import com.eignex.klause.formats.mapMipColumns
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.lowering.QuadraticSourceBuilder
import com.eignex.klause.lowering.QuadraticSourceTerm
import com.eignex.klause.lowering.lowerQuadraticSource
import com.eignex.klause.util.ExecutionControl

internal class CapturedMpsQuadraticSource(
    val source: QuadraticSourceProblem,
    val droppedCoefficients: Long,
)

internal class PreparedMpsExactQuadratic(
    val model: Problem,
    val objective: LinearObjectiveSpec?,
    val columns: Map<String, Int>,
    val droppedCoefficients: Long,
)

internal fun MpsModel.compileQuadratics(
    sections: MpsQuadraticSections,
    settings: ProblemSettings,
    overrides: SemanticOverrides,
    stop: ExecutionControl,
): MpsCompiled? = compileQuadraticsWithCount(sections, settings, overrides, stop)?.first

internal fun MpsModel.compileQuadraticsWithCount(
    sections: MpsQuadraticSections,
    settings: ProblemSettings,
    overrides: SemanticOverrides,
    stop: ExecutionControl,
): Pair<MpsCompiled, Long>? {
    val policy = resolveCapture(overrides)
    if (policy.relaxesFeasibility) {
        throw MpsLoweringException("quadratic source feasibility under positive tolerance requires a source attachment")
    }
    val captured = captureQuadraticSource(sections, policy, stop, foldDeclarations = true) ?: return null
    val source = captured.source
    val view = lowerQuadraticSource(
        source, source.linearized, settings, stop, allowBooleanIndicators = !hasFunctionConstraints,
    ) ?: return null
    val columns = source.affine.variableValues.mapMpsColumns(view.columns, stop) ?: return null
    val compiled = MpsCompiled(
        view.model, view.objective, source.linearized.objective?.sense == ObjectiveSense.MAXIMIZE,
        columns, 1L, columns.count { it.real },
    ).withLinearSource(view.source, null).takeUnless { stop() } ?: return null
    return compiled to captured.droppedCoefficients
}

internal fun MpsModel.prepareExactQuadratics(
    sections: MpsQuadraticSections,
    settings: ProblemSettings,
    overrides: SemanticOverrides,
    stop: ExecutionControl,
): PreparedMpsExactQuadratic? {
    val policy = resolveCapture(overrides)
    if (policy.relaxesFeasibility) {
        throw MpsLoweringException("quadratic source feasibility under positive tolerance requires a source attachment")
    }
    val captured = captureQuadraticSource(sections, policy, stop, foldDeclarations = true) ?: return null
    val source = captured.source
    val view = lowerQuadraticSource(
        source, source.linearized, settings, stop, allowBooleanIndicators = true,
    ) ?: return null
    val columns = source.affine.variableValues.mapMipColumns(view.columns, stop) { name, term -> name to term }
        ?.toMap() ?: return null
    return PreparedMpsExactQuadratic(view.model, view.objective, columns, captured.droppedCoefficients)
        .takeUnless { stop() }
}

internal fun MpsModel.captureQuadraticSource(
    sections: MpsQuadraticSections?,
    policy: EffectiveSourceSemantics,
    stop: ExecutionControl,
    functions: List<MipFunctionalConstraint> = emptyList(),
    expressions: MipExpressionSections? = null,
    foldDeclarations: Boolean = false,
): CapturedMpsQuadraticSource? {
    val linear = captureLinearSource(policy, stop) ?: return null
    val source = linear.source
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
    val quadratic = source.captureMipQuadratics(terms, stop, foldDeclarations, functions, expressions) ?: return null
    return CapturedMpsQuadraticSource(quadratic, linear.droppedCoefficients)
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
