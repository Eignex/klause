package com.eignex.klause.theory.transcendental

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertSame

class TranscendentalLpSearchTest {
    @Test
    fun `a pending regional cursor should leave a later witness reachable`() {
        val x = TranscendentalExpression.Variable(SourceRealId(0))
        fun at(value: BigFraction) = TranscendentalFormula.Atom(x, PolynomialRelation.EQ,
            TranscendentalExpression.Constant(PolynomialExpression.Constant.of(value.num)))
        val guard = TranscendentalFormula.BooleanVariable(SourceBoolId(0))
        val formula = TranscendentalFormula.Conditional(guard, at(BigFraction.ONE), at(BigFraction.MINUS_ONE))
        val source = TranscendentalProblem(formula, emptyMap(), mapOf("x" to 0), mapOf("b" to 0))
        val polynomial = PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 0))
        val arithmetic = ExactRealArithmetic(TranscendentalArithmetic(), AlgebraicArithmetic(polynomial))
        val value = listOf(arithmetic.rational(BigFraction.ONE))
        val witness = TranscendentalCheckResult.Witness(TranscendentalWitness(booleanArrayOf(true), emptyList(),
            value, value))

        val result = TranscendentalLpSearch(source, TranscendentalCondition(), polynomial, arithmetic,
            ExecutionControl.Never, { Long.MAX_VALUE }, emptyList(), formula).use { search ->
            var decided: TranscendentalCheckResult? = null
            repeat(64) {
                if (decided == null) decided = search.advance({ _, _ -> null }) { _, bools ->
                    object : TranscendentalPolynomialCompletion {
                        override fun advance(): TranscendentalCheckResult? = witness.takeIf { bools[0] }

                        override fun close() = Unit
                    }
                }
            }
            decided
        }

        assertSame(witness, result)
    }
}
