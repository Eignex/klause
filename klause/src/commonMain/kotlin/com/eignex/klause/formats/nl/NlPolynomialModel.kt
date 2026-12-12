package com.eignex.klause.formats.nl

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.QuadraticCoefficient
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.lowering.FunctionSourceLowering
import com.eignex.klause.lowering.PolynomialRealLowering
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.and
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.constant
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.or
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.product
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.relation
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.sum
import com.eignex.util.numbers.BigFraction

internal class NlPolynomialModel(
    private val declarations: List<LinearSourceVariable>,
    private val lowering: PolynomialRealLowering,
) {
    private val assertions = ArrayList<PolynomialRealFormula>()
    private val integers = LinkedHashMap<String, Int>()
    private val reals = LinkedHashMap<String, Int>()

    init {
        for ((index, column) in declarations.withIndex()) {
            val names = if (column.integer) integers else reals
            names[column.name] = index
            addBounds(variable(index), column.lower?.fraction(), column.upper?.fraction())
        }
    }

    fun define(index: Int, expression: PolynomialExpression) {
        reals["common${index - declarations.size}"] = index
        assertions += relation(variable(index), PolynomialRelation.EQ, expression)
    }

    fun addRow(body: PolynomialExpression, bounds: NlBounds) {
        val complementarity = bounds.complementarity
        if (complementarity == null) addBounds(body, bounds.lower, bounds.upper)
        else assertions += complementarity.lower(declarations[complementarity.column], body)
    }

    fun addLogical(formula: PolynomialRealFormula) {
        if (formula != PolynomialRealFormula.Constant(true)) assertions += formula
    }

    fun finish(
        objective: PolynomialExpression?,
        sense: ObjectiveSense?,
        semantics: EffectiveSourceSemantics,
    ): AmplNlModel {
        val objectiveSpec = objective?.let { expression ->
            val term = QuadraticVariable.Real(SourceRealId(reals.size))
            defineObjective(expression)
            QuadraticObjectiveSpec(listOf(QuadraticObjectiveTerm(QuadraticCoefficient.ONE, term)))
        }
        val formula = lowering.formula(assertions)
        val source = if (integers.isEmpty()) {
            PolynomialRealProblem(formula, lowering.realCount, 0, reals.size, 0, reals, emptyMap(), semantics)
        } else {
            NonlinearIntegerProblem(formula, lowering.realCount, 0, integers, reals, emptyMap(), semantics)
        }
        return AmplNlModel(source, declarations.size, objectiveSpec, sense)
    }

    fun finishFunctions(
        objective: PolynomialExpression?,
        sense: ObjectiveSense?,
        semantics: EffectiveSourceSemantics,
        functions: FunctionSourceLowering,
    ): AmplNlModel {
        // The native optimizer can bound its objective coordinate while the formula checks the function value.
        val cost = objective?.let { functions.expression(defineObjective(it)) }
        val source = TranscendentalProblem(
            functions.formula(PolynomialRealFormula.And(assertions)), integers, reals, emptyMap(),
            cost, sense ?: ObjectiveSense.MINIMIZE, semantics, auxiliaryCount = functions.auxiliaryCount,
        )
        return AmplNlModel(source, declarations.size, null, sense)
    }

    private fun defineObjective(expression: PolynomialExpression): PolynomialExpression {
        val coordinate = reals.size + integers.size
        reals["objective"] = coordinate
        val value = variable(coordinate)
        assertions += relation(value, PolynomialRelation.EQ, expression)
        return value
    }

    private fun addBounds(expression: PolynomialExpression, lower: BigFraction?, upper: BigFraction?) {
        if (lower != null && lower == upper) {
            assertions += relation(expression, PolynomialRelation.EQ, constant(lower))
        } else {
            lower?.let { assertions += relation(expression, PolynomialRelation.GE, constant(it)) }
            upper?.let { assertions += relation(expression, PolynomialRelation.LE, constant(it)) }
        }
    }
}

private fun NlComplementarity.lower(
    declaration: LinearSourceVariable,
    body: PolynomialExpression,
): PolynomialRealFormula {
    val lowerBound = declaration.lower?.fraction()
    val upperBound = declaration.upper?.fraction()
    if (lower != (lowerBound != null) || upper != (upperBound != null)) {
        throw AmplNlFormatException("complementarity flags disagree with the bounds on '${declaration.name}'")
    }
    if (lowerBound != null && lowerBound == upperBound) {
        throw AmplNlFormatException("complementarity with a fixed variable is unsupported")
    }
    val x = variable(column)
    val active = ArrayList<PolynomialRealFormula>(3)
    lowerBound?.let {
        active += and(listOf(relation(x, PolynomialRelation.EQ, constant(it)),
            relation(body, PolynomialRelation.GE, ZERO)))
    }
    upperBound?.let {
        active += and(listOf(relation(x, PolynomialRelation.EQ, constant(it)),
            relation(body, PolynomialRelation.LE, ZERO)))
    }
    active += relation(body, PolynomialRelation.EQ, ZERO)
    return or(active)
}

internal fun combineNlTerms(body: PolynomialExpression, terms: List<LinearSourceTerm>): PolynomialExpression =
    sum(listOf(body) + terms.map {
        product(listOf(constant(it.coefficient.fraction()), variable(it.column)))
    })

private fun variable(index: Int) = PolynomialExpression.Variable(SourceRealId(index))
private fun SemanticRational.fraction() = BigFraction.of(numerator, denominator)
private val ZERO = constant(BigFraction.ZERO)
