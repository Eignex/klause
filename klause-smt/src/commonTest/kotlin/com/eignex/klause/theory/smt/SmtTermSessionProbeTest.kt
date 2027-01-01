package com.eignex.klause.theory.smt

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SmtTermSessionProbeTest {
    @Test
    fun `nonlinear probe can use open comparisons to meet a product before refinement`() {
        SmtTermSession().use { session ->
            val x = session.declareConst("x", SmtTermSort.Int)
            val y = session.declareConst("y", SmtTermSort.Int)
            val one = session.intConst(1L)
            session.lt(x, one)
            session.lt(y, one)
            session.gt(x, one)
            session.gt(y, one)
            session.assertFormula(session.eq(session.mulNonlinear(x, y), one))

            val result = session.checkSatWithProbe(probe = SmtProbeLimits(maxRefinements = 0))

            val model = assertIs<SmtTermCheckResult.Satisfiable>(result).model
            assertEquals(BIG_ONE, model.intValue(x) * model.intValue(y))
        }
    }

    @Test
    fun `nonlinear probe checks full relaxation along the trail without registered products`() {
        SmtTermSession().use { session ->
            val x = session.declareConst("x", SmtTermSort.Int)
            val y = session.declareConst("y", SmtTermSort.Int)
            val low = session.le(session.add(listOf(x, y)), session.intConst(0L))
            val high = session.ge(
                session.add(listOf(session.mul(bigIntOf(2L), x), y)),
                session.intConst(1L),
            )
            session.assertFormula(session.le(session.sub(x, y), session.intConst(0L)))
            repeat(6) { index ->
                val guard = session.declareConst("u$index", SmtTermSort.Bool)
                session.assertFormula(session.or(listOf(session.not(guard), low)))
                session.assertFormula(session.or(listOf(session.not(guard), high)))
                session.assertFormula(session.or(listOf(guard, low)))
                session.assertFormula(session.or(listOf(guard, high)))
            }

            val result = session.checkSatWithProbe(probe = SmtProbeLimits(maxDecisions = 3L))

            assertIs<SmtTermCheckResult.Unsatisfiable>(result)
        }
    }
}
