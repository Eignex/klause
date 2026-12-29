package com.eignex.klause.theory.smt

import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class IncrementalNonlinearComponentTest {
    @Test
    fun `integer squares and bilinear products find exact witnesses and refute prime factorizations`() {
        SmtTermSession().use { s ->
            val x = s.declareConst("x", SmtTermSort.Int)
            val y = s.declareConst("y", SmtTermSort.Int)
            val xy = s.mulNonlinear(x, y)
            val x2 = s.mulNonlinear(x, x)

            s.push(1)
            s.assertFormula(s.ge(x, s.intConst(2L)))
            s.assertFormula(s.ge(y, s.intConst(2L)))
            s.assertFormula(s.eq(xy, s.intConst(15L)))
            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())
            val vx = sat.model.intValue(x)
            val vy = sat.model.intValue(y)
            assertEquals(bigIntOf(15L), sat.model.intValue(xy))
            assertTrue(vx >= bigIntOf(2L) && vy >= bigIntOf(2L))
            assertEquals(bigIntOf(15L), vx * vy)
            s.pop(1)

            s.push(1)
            s.assertFormula(s.ge(x, s.intConst(2L)))
            s.assertFormula(s.ge(y, s.intConst(2L)))
            s.assertFormula(s.eq(xy, s.intConst(7L)))
            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat())
            s.pop(1)

            s.push(1)
            s.assertFormula(s.eq(x2, s.intConst(2L)))
            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat())
            s.pop(1)

            s.push(1)
            s.assertFormula(s.eq(x2, s.intConst(9L)))
            s.assertFormula(s.lt(x, s.intConst(0L)))
            val negSquare = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())
            assertEquals(bigIntOf(-3L), negSquare.model.intValue(x))
            assertEquals(bigIntOf(9L), negSquare.model.intValue(x2))
            s.pop(1)
        }
    }

    @Test
    fun `shifted affine products reuse shared product variables and preserve unsat cores`() {
        SmtTermSession().use { s ->
            val x = s.declareConst("x", SmtTermSort.Int)
            val y = s.declareConst("y", SmtTermSort.Int)
            val xy = s.mulNonlinear(x, y)
            val shifted = s.mulNonlinear(s.add(listOf(x, s.intConst(1L))), s.add(listOf(y, s.intConst(2L))))
            val expected = s.add(listOf(xy, s.mul(bigIntOf(2L), x), y, s.intConst(2L)))

            s.assertFormula(s.ge(x, s.intConst(1L)), name = "x_pos")
            s.assertFormula(s.distinct(listOf(shifted, expected)), name = "algebra_conflict")
            val unsat = assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat())
            assertEquals(listOf("algebra_conflict"), unsat.unsatCore)
        }
    }

    @Test
    fun `real products handle zero sign tangents and rational witnesses`() {
        SmtTermSession().use { s ->
            val a = s.declareConst("a", SmtTermSort.Real)
            val b = s.declareConst("b", SmtTermSort.Real)
            val prod = s.mulNonlinear(a, b)
            val half = BigFraction.of(1L, 2L)

            s.push(1)
            s.assertFormula(s.eq(a, s.realConst(half)))
            s.assertFormula(s.eq(prod, s.realConst(BigFraction.of(3L, 4L))))
            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())
            assertEquals(half, sat.model.realValue(a))
            assertEquals(BigFraction.of(3L, 2L), sat.model.realValue(b))
            assertEquals(BigFraction.of(3L, 4L), sat.model.realValue(prod))
            s.pop(1)

            s.push(1)
            s.assertFormula(s.gt(a, s.realConst(0L)))
            s.assertFormula(s.lt(b, s.realConst(0L)))
            s.assertFormula(s.ge(prod, s.realConst(0L)))
            assertIs<SmtTermCheckResult.Unsatisfiable>(s.checkSat())
            s.pop(1)
        }
    }

    @Test
    fun `real irrational square respects logical work limit without spinning`() {
        SmtTermSession().use { s ->
            val x = s.declareConst("x", SmtTermSort.Real)
            val x2 = s.mulNonlinear(x, x)
            s.assertFormula(s.eq(x2, s.realConst(2L)))
            s.assertFormula(s.ge(x, s.realConst(0L)))

            var work = 0L
            val stop = ExecutionControl(Cancellation { work >= 2_000L }, WorkMeter { work += it })
            val verdict = s.checkSat(queryCancellation = stop, maxDecisions = 64L)
            assertIs<SmtTermCheckResult.Unknown>(verdict)
            assertFalse(s.lastCheckProbeExhausted)
        }
    }

    @Test
    fun `nonlinear probe marks stall when refinement limit is reached without caller cancellation`() {
        SmtTermSession().use { s ->
            val x = s.declareConst("x", SmtTermSort.Real)
            val x2 = s.mulNonlinear(x, x)
            s.assertFormula(s.eq(x2, s.realConst(2L)))
            s.assertFormula(s.ge(x, s.realConst(0L)))

            val verdict = s.checkSatWithProbe(probe = SmtProbeLimits(maxRefinements = 4))
            assertIs<SmtTermCheckResult.Unknown>(verdict)
            assertTrue(s.lastCheckProbeExhausted)
        }
    }

    @Test
    fun `products that share a factor are solved for the others at its candidate value`() {
        SmtTermSession().use { s ->
            val x = s.declareConst("x", SmtTermSort.Real)
            val y = s.declareConst("y", SmtTermSort.Real)
            val z = s.declareConst("z", SmtTermSort.Real)
            s.assertFormula(s.ge(x, s.realConst(3L)))
            s.assertFormula(s.eq(s.mulNonlinear(x, y), s.realConst(7L)))
            s.assertFormula(s.eq(s.mulNonlinear(x, z), s.realConst(5L)))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(
                s.checkSatWithProbe(probe = SmtProbeLimits(maxRefinements = 1)),
            )
            val vx = sat.model.realValue(x)
            assertEquals(BigFraction.of(7L, 1L), vx * sat.model.realValue(y))
            assertEquals(BigFraction.of(5L, 1L), vx * sat.model.realValue(z))
        }
    }

    @Test
    fun `a moved candidate keeps the terms that congruence tells apart`() {
        SmtTermSession().use { s ->
            val f = s.declareFun("f", listOf(SmtTermSort.Real), SmtTermSort.Real)
            val x = s.declareConst("x", SmtTermSort.Real)
            val y = s.declareConst("y", SmtTermSort.Real)
            s.assertFormula(s.ge(x, s.realConst(2L)))
            s.assertFormula(s.eq(s.mulNonlinear(x, y), s.realConst(4L)))
            s.assertFormula(s.distinct(listOf(s.apply(f, listOf(x)), s.apply(f, listOf(y)))))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())
            val vx = sat.model.realValue(x)
            val vy = sat.model.realValue(y)
            assertEquals(BigFraction.of(4L, 1L), vx * vy)
            assertFalse(vx == vy)
        }
    }

    @Test
    fun `a moved candidate keeps the comparisons that choose a word`() {
        SmtTermSession(ExecutionControl.Never, recorder = null, eagerWordClauses = 0L).use { s ->
            val word = SmtTermSort.BitVector(2)
            val x = s.declareConst("x", SmtTermSort.Real)
            val y = s.declareConst("y", SmtTermSort.Real)
            val low = s.declareConst("low", word)
            val high = s.declareConst("high", word)
            val large = s.ge(y, s.realConst(1L))
            val chosen = s.ite(large, high, low)
            s.assertFormula(s.eq(low, s.bvConst("01")))
            s.assertFormula(s.eq(high, s.bvConst("10")))
            s.assertFormula(s.ge(x, s.realConst(2L)))
            s.assertFormula(s.eq(s.mulNonlinear(x, y), s.realConst(4L)))

            val sat = assertIs<SmtTermCheckResult.Satisfiable>(s.checkSat())
            val isLarge = sat.model.realValue(y) >= BigFraction.ONE
            assertEquals(sat.model.bitVectorValue(if (isLarge) high else low), sat.model.bitVectorValue(chosen))
        }
    }
}
