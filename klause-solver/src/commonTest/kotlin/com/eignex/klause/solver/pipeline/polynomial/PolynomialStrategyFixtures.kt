package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.realSource
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticObjectiveTerm
import com.eignex.klause.ir.QuadraticVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceIntId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.defaultIrSemantics
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.propagation.BuiltInPropagationProjectionProvider
import com.eignex.klause.propagation.PropagationProjectionProvider
import com.eignex.klause.propagation.inertPropagation
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.open.pipelineRequest
import com.eignex.klause.solver.plan.FactorProjectionProviders
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.theory.PolynomialStrategyParams
import com.eignex.klause.solver.theory.PolynomialTheoryRequest
import com.eignex.klause.solver.theory.polynomialRequest
import com.eignex.util.numbers.BigInt

internal fun integerVariable(id: Int = 0): QuadraticVariable = QuadraticVariable.Int(SourceIntId(id))

internal fun realVariable(id: Int = 0): QuadraticVariable = QuadraticVariable.Real(SourceRealId(id))

// The sum of the squares of `variables`, each multiplied by `weight`.
internal fun squares(vararg variables: QuadraticVariable, weight: Long = 1L) = QuadraticObjectiveSpec(
    variables.map { QuadraticObjectiveTerm(SemanticRational.ofLong(weight), it, it) },
)

// One integer column.
internal fun integerProblem(formula: PolynomialRealFormula) =
    NonlinearIntegerProblem(formula, 1, 0, mapOf("i" to 0), emptyMap(), emptyMap())

// One integer and one real column, the integer in column `integerColumn`.
internal fun integerBesideReal(formula: PolynomialRealFormula, integerColumn: Int = 0) = NonlinearIntegerProblem(
    formula, 2, 0, mapOf("i" to integerColumn), mapOf("x" to 1 - integerColumn), emptyMap(),
)

internal fun columnAtom(column: Int, relation: PolynomialRelation, value: BigInt) = PolynomialRealFormula.Atom(
    PolynomialExpression.Variable(SourceRealId(column)), relation, PolynomialExpression.Constant.of(value),
)

// A bounded local search with a fixed seed, for every strategy that repairs or perturbs a point.
internal fun heuristicStrategy(
    maxFlips: Long,
    alnsIterations: Int = Int.MAX_VALUE,
    assumptions: Assumptions = Assumptions.None,
    backtrack: BacktrackParams = BacktrackParams(),
) = PolynomialStrategyParams(
    backtrack = backtrack,
    localSearch = LocalSearchParams(maxFlips = maxFlips, randomSeed = 17),
    assumptions = assumptions,
    alnsIterations = alnsIterations,
)

internal fun irRealRequest(script: String): PolynomialTheoryRequest =
    SmtLibPolynomial.parse(script).realSource(defaultIrSemantics).pipelineRequest()

// A unit clause beside a real product, where the deduction of the clause runs `onOpen` instead of propagating.
internal fun observedClauseRequest(onOpen: () -> Unit): PolynomialTheoryRequest {
    val clause = Clause(intArrayOf(0))
    val source = realProblem(
        clause,
        Product.mixed(0, 0, 0),
        numBoolVars = 1,
        intDomains = arrayOf(IntDomain(1, 1)),
        realLower = doubleArrayOf(1.0),
        realUpper = doubleArrayOf(1.0),
    )
    val propagation = PropagationProjectionProvider { factor ->
        if (factor !== clause) {
            BuiltInPropagationProjectionProvider.select(factor)
        } else {
            inertPropagation("The original clause is checked at complete points.", onOpen)
        }
    }
    return source.prepareExecutionPlan(FactorProjectionProviders(propagation = propagation)).polynomialRequest()
}
