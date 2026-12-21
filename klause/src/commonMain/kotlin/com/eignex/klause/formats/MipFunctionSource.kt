package com.eignex.klause.formats

import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.SingletonSourceDeclarations
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.times

/** An exact MIP function graph and the declaration order of its original columns. */
class MipFunctionSource internal constructor(
    /** Shared factor and exact real-function source with a source-unit objective. */
    val problem: TranscendentalProblem,
    /** Original column names in file order. */
    val columnNames: List<String>,
)

internal fun mipFunctionSource(
    factors: Problem,
    columns: Map<String, Int>,
    affineSource: LinearSourceProblem,
    relations: List<MipFunctionalConstraint>,
    objective: LinearObjectiveSpec?,
    objectiveScale: BigFraction,
    sense: ObjectiveSense,
    stop: ExecutionControl,
    expressions: MipExpressionSections? = null,
): MipFunctionSource? = try {
    stop.polynomialSourceCheckpoint()
    val integerNames = arrayOfNulls<String>(factors.numIntVars)
    val realNames = arrayOfNulls<String>(factors.numRealVars)
    fun variable(reference: Int): TranscendentalExpression.Variable =
        if (Term.isReal(reference)) functionVariable(factors.numIntVars + Term.realVar(reference))
        else functionVariable(Term.intVar(reference))
    for ((name, reference) in columns) {
        stop.polynomialSourceCheckpoint(1L)
        if (Term.isReal(reference)) realNames[Term.realVar(reference)] = name
        else integerNames[Term.intVar(reference)] = name
    }
    val usedNames = columns.keys.toMutableSet()
    var next = 0
    fun names(values: Array<String?>, offset: Int): Map<String, Int> = values.mapIndexed { index, original ->
        stop.polynomialSourceCheckpoint(1L)
        val name = original ?: generateSequence { "_aux${next++}" }.first(usedNames::add)
        name to (index + offset)
    }.toMap()
    val declarationIndices by lazy(LazyThreadSafetyMode.NONE) {
        buildMap {
            affineSource.variableValues.forEachIndexed { index, variable ->
                stop.polynomialSourceCheckpoint(1L)
                put(variable.name, index)
            }
        }
    }
    val declarations by lazy(LazyThreadSafetyMode.NONE) { SingletonSourceDeclarations(affineSource, stop) }
    val columnLowers by lazy(LazyThreadSafetyMode.NONE) {
        buildMap<Int, BigFraction> {
            for ((name, reference) in columns) {
                stop.polynomialSourceCheckpoint(1L)
                val lower = affineSource.variableValues[declarationIndices.getValue(name)].lower ?: continue
                val index = if (Term.isReal(reference)) factors.numIntVars + Term.realVar(reference)
                else Term.intVar(reference)
                put(index, BigFraction.of(lower.numerator, lower.denominator))
            }
        }
    }
    val capture = MipExactExpressionCapture(factors.numIntVars + factors.numRealVars,
        { name -> variable(columns.getValue(name)) },
        { name -> declarations.value(declarationIndices.getValue(name)) },
        stop,
        columnLower = columnLowers::get)
    val constraints = relations.map { relation ->
        stop.polynomialSourceCheckpoint(1L)
        relation.formula(capture)
    } + expressions?.rows.orEmpty().map { row ->
        val bound = functionConstant(BigFraction.of(row.bound.numerator, row.bound.denominator))
        TranscendentalFormula.Atom(capture.capture(row.expression), row.relation, bound)
    }
    val affineCost = objective?.let { spec ->
        val inverseScale = objectiveScale.reciprocal()
        fun term(coefficient: BigFraction, index: Int): TranscendentalExpression {
            val scaled = functionConstant(coefficient * inverseScale)
            return TranscendentalExpression.Product(listOf(scaled, functionVariable(index)))
        }
        val terms = ArrayList<TranscendentalExpression>()
        if (spec.constant != 0L) terms += functionConstant(BigFraction.ofLong(spec.constant) * inverseScale)
        spec.intCoefficientValues.forEachIndexed { id, value ->
            stop.polynomialSourceCheckpoint(1L)
            if (value != 0L) terms += term(BigFraction.ofLong(value), id)
        }
        spec.realCoefficientValues.forEachIndexed { id, value ->
            stop.polynomialSourceCheckpoint(1L)
            if (value != 0.0) terms += term(requireNotNull(BigFraction.ofDouble(value)), factors.numIntVars + id)
        }
        if (terms.isEmpty()) functionConstant(BigFraction.ZERO) else TranscendentalExpression.Sum(terms)
    }
    val expressionCost = expressions?.objective?.let(capture::capture)
    val cost = if (affineCost == null) expressionCost else if (expressionCost == null) affineCost
    else TranscendentalExpression.Sum(listOf(affineCost, expressionCost))
    val formula = TranscendentalFormula.And(constraints + capture.domains)
    val expanded = factors.withAdditionalOpenReals(capture.auxiliaryCount)
    val realColumns = names(realNames.copyOf(expanded.numRealVars), factors.numIntVars)
    val source = TranscendentalProblem(formula, names(integerNames, 0), realColumns,
        names(arrayOfNulls(factors.numBoolVars), 0), cost, sense, factors.semantics).withFactors(expanded)
    MipFunctionSource(source, columns.keys.toList())
} catch (_: PolynomialSourceInterrupted) {
    null
}

internal fun functionVariable(index: Int): TranscendentalExpression.Variable =
    TranscendentalExpression.Variable(SourceRealId(index))

internal fun functionConstant(value: BigFraction): TranscendentalExpression.Constant =
    TranscendentalExpression.Constant(PolynomialExpression.Constant.of(value.num, value.den))

internal fun functionEquality(
    left: TranscendentalExpression,
    right: TranscendentalExpression,
): TranscendentalFormula = TranscendentalFormula.Atom(left, PolynomialRelation.EQ, right)
