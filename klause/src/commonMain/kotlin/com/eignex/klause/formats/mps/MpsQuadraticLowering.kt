package com.eignex.klause.formats.mps

import com.eignex.klause.factor.arithmetic.ContinuousProduct
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.lowerLinearSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.unaryMinus

internal fun MpsModel.compileQuadratics(
    sections: MpsQuadraticSections,
    settings: ProblemSettings,
    overrides: SemanticOverrides,
): MpsCompiled {
    val policy = resolveCapture(overrides)
    if (policy.relaxesFeasibility) {
        throw MpsLoweringException("quadratic source feasibility under positive tolerance is unsupported")
    }
    val source = checkNotNull(captureLinearSource(policy, ExecutionControl.Never))
    val expansion = MpsQuadraticExpansion(source.variableValues)
    val magnitudes = MpsRowCoefficientPolicy(policy.effectiveMpsMagnitudes())
    val sourceRows = constraints.mapTo(HashSet()) { it.name }
    val missingRow = sections.rows.keys.firstOrNull { it !in sourceRows }
    if (missingRow != null) throw MpsLoweringException("quadratic matrix references missing row '$missingRow'")
    val rows = source.rowValues.mapIndexed { index, row ->
        val name = constraints[index].name
        val terms = sections.rows[name] ?: return@mapIndexed row
        if (row.indicator != null) throw MpsLoweringException("quadratic row '$name' has an indicator")
        LinearSourceRow(row.termValues + expansion.linearTerms(terms) { term ->
            magnitudes.retained(term.coefficient, "${term.first} * ${term.second}", name)
        }, row.lower, row.upper)
    }
    val objectiveColumn = source.objective?.let { objective ->
        expansion.defineObjective(objective.termValues + expansion.linearTerms(sections.objective), objective.constant)
    }
    if (sections.objective.isNotEmpty() && objectiveColumn == null) {
        throw MpsLoweringException("quadratic matrix references missing objective")
    }
    val extended = LinearSourceProblem(expansion.columns, rows + expansion.links, null, policy,
        source.binaryColumns, source.extensions)
    val view = checkNotNull(lowerLinearSource(extended, settings, numerical = false, ExecutionControl.Never,
        allowIntegralRealBounds = false))
    val products = expansion.products.map { (operands, result) ->
        ContinuousProduct(Term.realVar(view.columns[operands.first]), Term.realVar(view.columns[operands.second]),
            Term.realVar(view.columns[result]))
    }
    val columns = source.variableValues.mapIndexed { index, column ->
        val term = view.columns[index]
        MpsColumn(column.name, Term.isReal(term), if (Term.isReal(term)) Term.realVar(term) else Term.intVar(term))
    }
    val objective = objectiveColumn?.let { column ->
        val id = Term.realVar(view.columns[column])
        LinearObjectiveSpec(realCoefficients = DoubleArray(view.model.numRealVars) { if (it == id) 1.0 else 0.0 })
    }
    return MpsCompiled(view.model.withFactors(view.model.factors.toList() + products), objective,
        source.objective?.sense == ObjectiveSense.MAXIMIZE, columns, 1L,
        source.variableValues.count { !it.integer }).withLinearSource(extended, null)
}

private class MpsQuadraticExpansion(original: List<LinearSourceVariable>) {
    val columns = original.toMutableList()
    val links = ArrayList<LinearSourceRow>()
    val products = LinkedHashMap<Pair<Int, Int>, Int>()
    private val indices = original.mapIndexed { index, column -> column.name to index }.toMap()
    private val names = original.mapTo(HashSet()) { it.name }
    private val lifts = HashMap<Int, Int>()
    private var nextName = 0

    fun linearTerms(
        terms: List<MpsQuadraticTerm>,
        coefficient: (MpsQuadraticTerm) -> SemanticRational? = { SemanticRational.fromFraction(it.coefficient) },
    ): List<LinearSourceTerm> = terms.mapNotNull { term ->
        val retained = coefficient(term) ?: return@mapNotNull null
        val first = realColumn(term.first)
        val second = realColumn(term.second)
        val result = products.getOrPut(first to second, ::addedColumn)
        LinearSourceTerm(result, retained)
    }

    fun defineObjective(terms: List<LinearSourceTerm>, constant: SemanticRational): Int {
        val id = addedColumn()
        val bound = SemanticRational.of(-constant.numerator, constant.denominator)
        links += LinearSourceRow(terms + LinearSourceTerm(id, SemanticRational.ofLong(-1L)), bound, bound)
        return id
    }

    private fun realColumn(name: String): Int {
        val column = indices[name] ?: throw MpsLoweringException("quadratic matrix references missing column '$name'")
        if (!columns[column].integer) return column
        return lifts.getOrPut(column) {
            val real = addedColumn()
            links += LinearSourceRow(listOf(LinearSourceTerm(column, SemanticRational.ONE),
                LinearSourceTerm(real, SemanticRational.ofLong(-1L))), SemanticRational.ZERO, SemanticRational.ZERO)
            real
        }
    }

    private fun addedColumn(): Int {
        val index = columns.size
        var name: String
        do {
            name = "_quadratic${nextName++}"
        } while (!names.add(name))
        columns += LinearSourceVariable(name, integer = false)
        return index
    }
}
