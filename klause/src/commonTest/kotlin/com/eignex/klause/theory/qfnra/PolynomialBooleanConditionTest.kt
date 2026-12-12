package com.eignex.klause.theory.qfnra

import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceRealId
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import kotlin.test.Test
import kotlin.test.assertEquals

class PolynomialBooleanConditionTest {
    @Test
    fun `a pinned integer should remove the inactive side of its indicator`() {
        val selector = PolynomialExpression.Variable(SourceRealId(0))
        val column = PolynomialExpression.Variable(SourceRealId(1))
        val inactive = PolynomialRealFormula.Atom(
            selector, PolynomialRelation.NE, PolynomialExpression.Constant.of(BIG_ONE),
        )
        val active = PolynomialRealFormula.Atom(
            column, PolynomialRelation.LE, PolynomialExpression.Constant.of(BIG_ZERO),
        )
        val source = PolynomialRealFormula.Or(listOf(inactive, active))

        val conditioned = PolynomialBooleanCondition.apply(source, emptyMap(), {}, integerPins = mapOf(0 to 1L))

        assertEquals(active, conditioned)
    }
}
