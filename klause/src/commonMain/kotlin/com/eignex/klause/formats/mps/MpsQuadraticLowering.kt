package com.eignex.klause.formats.mps

import com.eignex.klause.formats.MipQuadraticTerms
import com.eignex.klause.formats.captureMipQuadratics
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.lowering.QuadraticSourceBuilder
import com.eignex.klause.lowering.QuadraticSourceTerm
import com.eignex.klause.lowering.lowerQuadraticSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter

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
    val terms = quadraticTerms(sections, policy, stop) ?: return null
    val source = captureLinearSource(policy, stop)?.source
        ?.captureMipQuadratics(terms, stop, foldDeclarations = true) ?: return null
    val view = lowerQuadraticSource(source, source.linearized, settings, stop) ?: return null
    val columns = source.affine.variableValues.mapMpsColumns(view.columns, stop) ?: return null
    return MpsCompiled(
        view.model, view.objective, source.linearized.objective?.sense == ObjectiveSense.MAXIMIZE,
        columns, 1L, columns.count { it.real },
    ).withLinearSource(view.source, null).takeUnless { stop() }
}

// The matrix terms of each row and the objective, or null once `stop` interrupts the row lookup.
internal fun MpsModel.quadraticTerms(
    sections: MpsQuadraticSections,
    policy: EffectiveSourceSemantics,
    stop: ExecutionControl,
): MipQuadraticTerms<MpsQuadraticTerm>? {
    val filter = MpsCoefficientFilter(policy.effectiveMpsMagnitudes())
    if (sections.rows.isNotEmpty()) {
        val missing = sections.rows.keys.toMutableSet()
        for (row in constraints) {
            if (stop.stoppedAfter()) return null
            missing.remove(row.name)
            if (missing.isEmpty()) break
        }
        missing.firstOrNull()?.let { quadraticInputError("missing row '$it'") }
    }
    if (sections.objective.isNotEmpty() && embeddedObjectiveSense == null) quadraticInputError("missing objective")
    fun rowTerms(index: Int): List<MpsQuadraticTerm>? {
        val row = constraints[index]
        val terms = sections.rows[row.name] ?: return null
        if (row.indicator != null) quadraticInputError("row '${row.name}' has an indicator")
        return terms
    }
    return MipQuadraticTerms(sections.objective, ::rowTerms) { index, term ->
        if (index == null ||
            filter.keeps(term.coefficient, "${term.first} * ${term.second}", constraints[index].name)
        ) indexedTerm(term) else null
    }
}

private fun quadraticInputError(reason: String): Nothing = throw MpsLoweringException("quadratic matrix: $reason")

private fun QuadraticSourceBuilder.indexedTerm(term: MpsQuadraticTerm): QuadraticSourceTerm {
    val first = column(term.first) ?: quadraticInputError("references missing column '${term.first}'")
    val second = column(term.second) ?: quadraticInputError("references missing column '${term.second}'")
    return QuadraticSourceTerm(first, second, SemanticRational.fromFraction(term.coefficient))
}
