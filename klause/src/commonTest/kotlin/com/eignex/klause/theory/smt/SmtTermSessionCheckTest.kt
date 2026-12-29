package com.eignex.klause.theory.smt

import kotlin.test.Test
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertTrue

class SmtTermSessionCheckTest {
    @Test
    fun `a check paused before every decision should reach the refutation`() {
        SmtTermSession().use { smt ->
            seat(smt, guests = 4, chairs = 3)
            val (verdict, pauses) = pausingAtEveryDecision(smt)
            assertIs<SmtTermCheckResult.Unsatisfiable>(verdict)
            assertTrue(pauses > 0)
        }
    }

    @Test
    fun `a check paused before every decision should reach a model`() {
        SmtTermSession().use { smt ->
            val seats = seat(smt, guests = 3, chairs = 3)
            val (verdict, pauses) = pausingAtEveryDecision(smt)
            val model = assertIs<SmtTermCheckResult.Satisfiable>(verdict).model
            assertNotEquals(model.intValue(seats[0]), model.intValue(seats[1]))
            assertTrue(pauses > 0)
        }
    }

    @Test
    fun `a check should pause between refinements that take no decision`() {
        SmtTermSession().use { smt ->
            val side = smt.declareConst("side", SmtTermSort.Real)
            smt.assertFormula(smt.ge(side, smt.realConst(2L)))
            smt.assertFormula(smt.le(smt.mulNonlinear(side, side), smt.realConst(3L)))
            val (verdict, pauses) = pausingAtEveryDecision(smt)
            assertIs<SmtTermCheckResult.Unsatisfiable>(verdict)
            assertTrue(pauses > smt.lastCheckDecisions)
        }
    }

    @Test
    fun `closing a paused check should leave the session ready for the next one`() {
        SmtTermSession().use { smt ->
            seat(smt, guests = 4, chairs = 3)
            smt.openCheck(pauseBeforeDecision = { true }).use { check -> assertTrue(check.next() == null) }
            assertIs<SmtTermCheckResult.Unsatisfiable>(smt.checkSat())
        }
    }

    private fun pausingAtEveryDecision(smt: SmtTermSession): Pair<SmtTermCheckResult, Int> {
        var pauses = 0
        var pause = true
        smt.openCheck(pauseBeforeDecision = { pause.also { pause = !pause } }).use { check ->
            while (true) {
                check.next()?.let { return it to pauses }
                pauses++
            }
        }
    }

    // Every guest takes one chair, and no two guests share theirs.
    private fun seat(smt: SmtTermSession, guests: Int, chairs: Int): List<SmtTerm> {
        val seats = List(guests) { smt.declareConst("seat$it", SmtTermSort.Int) }
        for (seat in seats) smt.assertFormula(smt.or(List(chairs) { smt.eq(seat, smt.intConst(it.toLong())) }))
        for (i in seats.indices) for (j in 0 until i) smt.assertFormula(smt.not(smt.eq(seats[i], seats[j])))
        return seats
    }
}
