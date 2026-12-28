package com.eignex.klause.theory.smt

import kotlin.test.Test
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtTermSessionArithmeticTest {
    @Test
    fun `inactive arithmetic predicates reflect the exact point without decisions`() {
        SmtTermSession().use { s ->
            val x = s.declareConst("x", SmtTermSort.Int)
            val below = s.lt(x, s.intConst(5))
            val same = s.eq(x, s.intConst(3))
            s.assertFormula(s.ge(x, s.intConst(3)))
            s.assertFormula(s.le(x, s.intConst(3)))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat(maxDecisions = 0))

            assertTrue(sat.model.boolValue(below))
            assertTrue(sat.model.boolValue(same))
        }
    }

    @Test
    fun `transitive integer bounds refute a disjunction without branching`() {
        SmtTermSession().use { s ->
            val x = s.declareConst("x", SmtTermSort.Int)
            val y = s.declareConst("y", SmtTermSort.Int)
            val z = s.declareConst("z", SmtTermSort.Int)
            s.assertFormula(s.le(x, y))
            s.assertFormula(s.le(y, z))
            s.assertFormula(s.or(listOf(s.lt(z, x), s.lt(z, y))))

            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat(maxDecisions = 0))
        }
    }
}
