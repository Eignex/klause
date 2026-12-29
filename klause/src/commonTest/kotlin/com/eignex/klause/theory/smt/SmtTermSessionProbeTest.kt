package com.eignex.klause.theory.smt

import com.eignex.util.numbers.BIG_ONE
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
}
