package com.eignex.klause.theory.smt

import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SmtObjectiveDescentTest {
    @Test
    fun `a descent paused before every decision should reach the optimum`() {
        SmtTermSession().use { smt ->
            val seats = List(3) { smt.declareConst("seat$it", SmtTermSort.Int) }
            for (seat in seats) smt.assertFormula(smt.or(List(3) { smt.eq(seat, smt.intConst(it.toLong())) }))
            for (i in seats.indices) for (j in 0 until i) smt.assertFormula(smt.not(smt.eq(seats[i], seats[j])))
            var pause = true
            val descent = SmtObjectiveDescent(
                smt, smt.neg(seats[0]), pauseBeforeDecision = { pause.also { pause = !pause } },
            ) { _, _ -> true }

            var pauses = 0
            while (!descent.advance()) pauses++

            assertTrue(pauses > descent.costs.size)
            assertEquals(SmtDescentEnd.Optimal, descent.end)
            assertEquals(BigFraction.ofLong(-2L), descent.bound)
        }
    }

    @Test
    fun `an optimal cost from outside should end the descent without a model`() {
        SmtTermSession().use { smt ->
            val x = smt.declareConst("x", SmtTermSort.Real)
            smt.assertFormula(smt.or(listOf(smt.ge(x, smt.realConst(5L)), smt.eq(x, smt.realConst(3L)))))
            val optimum = BigFraction.ofLong(3L)
            val descent = SmtObjectiveDescent(smt, x, standing = { optimum }) { _, _ -> true }

            descent.run()

            assertEquals(SmtDescentEnd.Exhausted, descent.end)
            assertEquals(optimum, descent.bound)
            assertTrue(descent.costs.isEmpty())
        }
    }

    @Test
    fun `a cost from outside that no model reaches should take over a running descent`() {
        SmtTermSession().use { smt ->
            val x = smt.declareConst("x", SmtTermSort.Int)
            smt.assertFormula(smt.or(listOf(smt.ge(x, smt.intConst(5L)), smt.eq(x, smt.intConst(3L)))))
            var outside: BigFraction? = null
            val descent = SmtObjectiveDescent(smt, x, standing = { outside }) { _, _ -> true }

            while (descent.costs.isEmpty()) descent.advance()
            outside = BigFraction.ofLong(2L)
            descent.run()

            assertEquals(SmtDescentEnd.Exhausted, descent.end)
            assertEquals(outside, descent.bound)
        }
    }

    @Test
    fun `a cost from outside should be undercut by every model`() {
        SmtTermSession().use { smt ->
            val x = smt.declareConst("x", SmtTermSort.Int)
            smt.assertFormula(smt.or(listOf(smt.ge(x, smt.intConst(5L)), smt.eq(x, smt.intConst(3L)))))
            val descent = SmtObjectiveDescent(smt, x, standing = { BigFraction.ofLong(5L) }) { _, _ -> true }

            assertIs<SmtTermCheckResult.Satisfiable>(descent.run())

            assertEquals(SmtDescentEnd.Optimal, descent.end)
            assertEquals(listOf(BigFraction.ofLong(3L)), descent.costs)
        }
    }

    @Test
    fun `closing a paused descent should leave the session ready for the next check`() {
        SmtTermSession().use { smt ->
            val x = smt.declareConst("x", SmtTermSort.Int)
            smt.assertFormula(smt.or(listOf(smt.ge(x, smt.intConst(5L)), smt.eq(x, smt.intConst(3L)))))
            SmtObjectiveDescent(smt, x, pauseBeforeDecision = { true }) { _, _ -> true }.use { it.advance() }

            assertIs<SmtTermCheckResult.Satisfiable>(smt.checkSat())
        }
    }
}
