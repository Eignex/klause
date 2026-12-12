package com.eignex.klause.formats.mps

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.QuadraticSourceProduct
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.Term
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
    sections: MpsQuadraticSections,
    policy: EffectiveSourceSemantics,
    stop: ExecutionControl,
): QuadraticSourceProblem? {
    val source = captureLinearSource(policy, stop) ?: return null
    val expansion = MpsQuadraticExpansion(source.variableValues)
    val magnitudes = MpsRowCoefficientPolicy(policy.effectiveMpsMagnitudes())
    val sourceRows = constraints.mapTo(HashSet()) { it.name }
    sections.rows.keys.firstOrNull { it !in sourceRows }?.let { quadraticInputError("missing row '$it'") }
    val rows = source.rowValues.mapIndexed { index, row ->
        stop.charge(1L)
        if (stop()) return null
        val name = constraints[index].name
        val terms = sections.rows[name] ?: return@mapIndexed row
        if (row.indicator != null) quadraticInputError("row '$name' has an indicator")
        val lifted = expansion.linearTerms(terms, stop) { term ->
            magnitudes.retained(term.coefficient, "${term.first} * ${term.second}", name)
        } ?: return null
        LinearSourceRow(row.termValues + lifted, row.lower, row.upper)
    }
    val objective = source.objective?.let { objective ->
        val lifted = expansion.linearTerms(sections.objective, stop) ?: return null
        LinearSourceObjective(objective.termValues + lifted, objective.constant, objective.sense)
    }
    if (sections.objective.isNotEmpty() && objective == null) quadraticInputError("missing objective")
    val lifted = LinearSourceProblem(expansion.columns, rows, objective, policy, source.binaryColumns,
        source.extensions)
    return QuadraticSourceProblem(source, lifted, expansion.products.values.toList())
}

private fun quadraticInputError(reason: String): Nothing = throw MpsLoweringException("quadratic matrix: $reason")

private class MpsQuadraticExpansion(original: List<LinearSourceVariable>) {
    val columns = original.toMutableList()
    val products = LinkedHashMap<Pair<Int, Int>, QuadraticSourceProduct>()
    private val indices = original.mapIndexed { index, column -> column.name to index }.toMap()
    private val names = original.mapTo(HashSet()) { it.name }

    fun linearTerms(
        terms: List<MpsQuadraticTerm>,
        stop: ExecutionControl,
        coefficient: (MpsQuadraticTerm) -> SemanticRational? = { SemanticRational.fromFraction(it.coefficient) },
    ): List<LinearSourceTerm>? = terms.mapNotNull { term ->
        stop.charge(1L)
        if (stop()) return null
        val retained = coefficient(term) ?: return@mapNotNull null
        val first = column(term.first)
        val second = column(term.second)
        val product = products.getOrPut(first to second) {
            val id = columns.size
            var name = "_quadratic$id"
            while (!names.add(name)) name += "_"
            columns += LinearSourceVariable(name, integer = false)
            QuadraticSourceProduct(first, second, id)
        }
        LinearSourceTerm(product.result, retained)
    }

    private fun column(name: String): Int = indices[name]
        ?: throw MpsLoweringException("quadratic matrix references missing column '$name'")
}
