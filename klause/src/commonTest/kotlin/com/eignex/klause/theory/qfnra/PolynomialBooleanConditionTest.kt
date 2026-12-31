package com.eignex.klause.theory.qfnra

import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceBoolId
import com.eignex.klause.ir.SourceRealId
import com.eignex.util.numbers.BIG_ZERO
import kotlin.test.Test
import kotlin.test.assertEquals

class PolynomialBooleanConditionTest {
    @Test
    fun `a pinned Boolean should remove the inactive side of its indicator`() {
        val selector = PolynomialRealFormula.BooleanVariable(SourceBoolId(0))
        val column = PolynomialExpression.Variable(SourceRealId(0))
        val inactive = PolynomialRealFormula.Not(selector)
        val active = PolynomialRealFormula.Atom(
            column, PolynomialRelation.LE, PolynomialExpression.Constant.of(BIG_ZERO),
        )
        val source = PolynomialRealFormula.Or(listOf(inactive, active))

        val conditioned = PolynomialBooleanCondition.apply(source, mapOf(0 to true), {})

        assertEquals(active, conditioned)
    }
}
