package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.ContinuousProduct
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.unaryMinus

// Link working coordinates after source tolerances have been applied to declarations and row sides.
internal fun lowerQuadraticSource(
    source: QuadraticSourceProblem,
    working: LinearSourceProblem,
    settings: ProblemSettings,
    stop: ExecutionControl,
): LinearSourceView? {
    if (stop()) return null
    val columns = working.variableValues.toMutableList()
    val names = columns.mapTo(HashSet()) { it.name }
    fun realColumn(): Int {
        val id = columns.size
        var name = "_quadratic$id"
        while (!names.add(name)) name += "_"
        columns += LinearSourceVariable(name, integer = false)
        return id
    }
    val links = ArrayList<LinearSourceRow>()
    val integers = HashMap<Int, Int>()
    fun realOperand(id: Int): Int {
        if (!columns[id].integer) return id
        return integers.getOrPut(id) {
            val real = realColumn()
            val terms = listOf(LinearSourceTerm(id, SemanticRational.ONE), LinearSourceTerm(real, NEGATIVE_ONE))
            links += LinearSourceRow(terms, SemanticRational.ZERO, SemanticRational.ZERO)
            real
        }
    }
    val operands = source.products.map { product ->
        stop.charge(1L)
        if (stop()) return null
        realOperand(product.left) to realOperand(product.right)
    }
    val objectiveColumn = working.objective?.let { objective ->
        val id = realColumn()
        val offset = objective.constant
        val bound = SemanticRational.of(-offset.numerator, offset.denominator)
        links += LinearSourceRow(objective.termValues + LinearSourceTerm(id, NEGATIVE_ONE), bound, bound)
        id
    }
    val linked = LinearSourceProblem(columns, working.rowValues + links, null, working.semantics,
        working.binaryColumns, working.extensions)
    val view = lowerLinearSource(linked, settings, numerical = false, stop, allowIntegralRealBounds = false)
        ?: return null
    fun real(id: Int): Int = Term.realVar(view.columns[id])
    val products = source.products.mapIndexed { index, product ->
        stop.charge(1L)
        if (stop()) return null
        val (left, right) = operands[index]
        ContinuousProduct(real(left), real(right), real(product.result))
    }
    val objective = objectiveColumn?.let { column ->
        val id = real(column)
        LinearObjectiveSpec(realCoefficients = DoubleArray(view.model.numRealVars) { if (it == id) 1.0 else 0.0 })
    }
    val model = view.model.withFactors(view.model.factors.toList() + products)
    return LinearSourceView(view.source, model, objective, view.columns, view.sourceIntegerCoordinates,
        view.sourceRealCoordinates, view.exact, view.constraintsExact, BigFraction.ONE, model.numFactors)
}

private val NEGATIVE_ONE = SemanticRational.ofLong(-1L)
