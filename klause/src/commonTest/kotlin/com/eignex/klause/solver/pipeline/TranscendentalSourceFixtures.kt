package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.formats.functionConstant
import com.eignex.klause.formats.functionVariable
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.util.numbers.BigFraction

internal fun functionConstant(value: Long): TranscendentalExpression.Constant =
    functionConstant(BigFraction.ofLong(value))

internal fun expOf(column: Int) =
    TranscendentalExpression.Function(TranscendentalFunction.EXP, functionVariable(column))

// A formula over the single real column x.
internal fun functionsOfX(formula: TranscendentalFormula) =
    TranscendentalProblem(formula, emptyMap(), mapOf("x" to 0), emptyMap())

internal fun expOfXIs(value: Long) =
    functionsOfX(TranscendentalFormula.Atom(expOf(0), PolynomialRelation.EQ, functionConstant(value)))

// The Boolean b beside exp(x) = 2.
internal fun booleanAndExpOfXIsTwo() = TranscendentalProblem(
    TranscendentalFormula.And(
        listOf(
            TranscendentalFormula.BooleanVariable(SourceBoolId(0)),
            TranscendentalFormula.Atom(expOf(0), PolynomialRelation.EQ, functionConstant(2)),
        ),
    ),
    emptyMap(),
    mapOf("x" to 0),
    mapOf("b" to 0),
)

// Formula columns 0 to 3 are the integers u, a and b and the real r. Integer u has no upper bound, and a native
// factor keeps a and b apart.
internal fun openBesideDistinctPair(
    formula: TranscendentalFormula,
    domains: Array<IntDomain>,
    boolNames: Map<String, Int> = emptyMap(),
    realLower: Double = 0.0,
    realUpper: Double = 0.0,
) = TranscendentalProblem(formula, linkedMapOf("u" to 0, "a" to 1, "b" to 2), mapOf("r" to 3), boolNames).withFactors(
    Problem(
        boolNames.size, 3, domains, arrayOf(AllDifferent(intArrayOf(1, 2), 0, 2)),
        openIntHi = booleanArrayOf(true, false, false),
        numRealVars = 1, realLower = doubleArrayOf(realLower), realUpper = doubleArrayOf(realUpper),
    ),
)
