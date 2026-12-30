package com.eignex.klause.propagation

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.DeducedRestrictions
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PropagationSessionSeedingTest {
    @Test
    fun `popping bound decisions should preserve an earlier exact integer pin`() {
        for (lower in listOf(false, true)) {
            val session = PropagationSession(Problem(0, 1, arrayOf(IntDomain(0, 3)), emptyArray()))
            session.pinInt(0, 2L)
            if (lower) session.pinIntAtLeast(0, 1L) else session.pinIntAtMost(0, 3L)

            session.popLast()

            assertEquals(Assumptions(ints = mapOf(0 to 2L)), session.currentAssumptions())
            if (lower) session.pinIntAtLeast(0, 1L) else session.pinIntAtMost(0, 3L)
            repeat(2) { session.popLast() }
            assertEquals(IntDomain(0, 3), session.intDomain(0))
            assertTrue(session.currentAssumptions().isEmpty)
            assertEquals(0, session.decisionLevel)
        }
    }

    @Test
    fun `reseeding should discard bound decisions above an exact integer pin`() {
        val session = PropagationSession(Problem(0, 1, arrayOf(IntDomain(0, 3)), emptyArray()))
        val assumptions = Assumptions(ints = mapOf(0 to 2L))
        session.seed(assumptions)
        session.pinIntAtLeast(0, 1L)

        session.reseedFrom(assumptions)

        assertEquals(assumptions, session.currentAssumptions())
        assertEquals(1, session.decisionLevel)
    }

    @Test
    fun `survivor restriction exclusions should retain their seed level until reseeding`() {
        for (maximum in listOf(3L, Long.MAX_VALUE)) {
            val session = PropagationSession(Problem(0, 1, arrayOf(IntDomain(0, maximum)), emptyArray()))
            val assumptions = Assumptions(
                intArrayOf(), booleanArrayOf(), intArrayOf(), longArrayOf(),
                DeducedRestrictions(intSetKeys = intArrayOf(0), intSetOffsets = intArrayOf(0, 2),
                    intSetValues = longArrayOf(1, maximum)),
            )
            assertIs<PropagationResult.Implied>(session.seed(assumptions))

            val equality = session.equalityLit(0, 2L, positive = true)
            val state = session.explanationState

            assertEquals(false, session.litTruth(equality))
            assertEquals(1, state.atomLevelForConflict(Lit.variable(equality)))
            assertTrue(state.carvedAt(0, 2L) > 0)
            assertIs<PropagationResult.Implied>(session.reseedFrom(Assumptions.None))
            assertNull(session.litTruth(equality))
            assertFalse(state.holeHistHas(0, 2L))
            assertEquals(-1, state.carvedAt(0, 2L))
        }
    }

    @Test
    fun `bound restriction snapshots should not fabricate exact integer pins`() {
        val session = PropagationSession(Problem(0, 1, arrayOf(IntDomain(0, 3)), emptyArray()))
        session.seed(Assumptions.None.withTightenedMin(0, 1L))

        val snapshot = session.currentAssumptions()

        assertTrue(snapshot.ints.isEmpty())
    }

    @Test
    fun `domain restriction seeds should apply and disappear on reseeding`() {
        val allowed = Assumptions(
            intArrayOf(), booleanArrayOf(), intArrayOf(), longArrayOf(),
            DeducedRestrictions(intSetKeys = intArrayOf(0), intSetOffsets = intArrayOf(0, 2),
                intSetValues = longArrayOf(1, 3)),
        )
        val cases = listOf(
            Assumptions.None.withTightenedMin(0, 1L) to listOf(1L, 2L, 3L),
            Assumptions.None.withTightenedMax(0, 2L) to listOf(0L, 1L, 2L),
            Assumptions.None.withIntHole(0, 1L) to listOf(0L, 2L, 3L),
            allowed to listOf(1L, 3L),
        )

        for ((assumptions, values) in cases) {
            for (prepared in listOf(false, true)) {
                val session = PropagationSession(Problem(0, 1, arrayOf(IntDomain(0, 3)), emptyArray()))

                val result = if (prepared) session.prepareSeed(assumptions).asSequence().filterNotNull().last()
                else session.seed(assumptions)

                assertIs<PropagationResult.Implied>(result)
                assertEquals(values, (0L..3L).filter { it in session.intDomain(0) })
                assertIs<PropagationResult.Implied>(session.reseedFrom(Assumptions.None))
                assertEquals(IntDomain(0, 3), session.intDomain(0))
                assertEquals(0, session.decisionLevel)
                assertIs<PropagationResult.Implied>(session.reseedFrom(assumptions))
                assertEquals(values, (0L..3L).filter { it in session.intDomain(0) })
            }
        }
    }

    @Test
    fun `cancelled domain restriction reseeding should retry under a fresh invocation`() {
        var cancelled = false
        val session = PropagationSession(
            Problem(0, 1, arrayOf(IntDomain(0, 3)), emptyArray()),
            ExecutionControl { cancelled },
        )
        val assumptions = Assumptions.None.withTightenedMin(0, 2L)
        cancelled = true
        assertIs<PropagationResult.Implied>(session.reseedFrom(assumptions))
        assertTrue(session.fixpointCancelled)

        cancelled = false
        val result = session.reseedFrom(assumptions)

        assertIs<PropagationResult.Implied>(result)
        assertFalse(session.fixpointCancelled)
        assertEquals(IntDomain(2, 3), session.intDomain(0))
    }

    @Test
    fun `interrupted reseeding should retract an incomplete equality before retrying`() {
        var armed = false
        lateinit var session: PropagationSession
        val token = ExecutionControl {
            armed && session.litTruth(session.boundGeLit(0, 16, true)) == true
        }
        session = PropagationSession(Problem(0, 2, Array(2) { IntDomain(0, 255) }, emptyArray()), token)
        repeat(128) { session.boundGeLit(0, it.toLong() + 1, true) }
        val desired = Assumptions.None.withInt(0, 129).withInt(1, 17)
        armed = true

        assertIs<PropagationResult.Implied>(session.reseedFrom(desired))

        assertTrue(session.fixpointCancelled)
        assertEquals(0, session.decisionLevel)
        assertEquals(IntDomain(0, 255), session.intDomain(0))
        assertEquals(IntDomain(0, 255), session.intDomain(1))
        armed = false
        assertIs<PropagationResult.Implied>(session.reseedFrom(desired))
        assertFalse(session.fixpointCancelled)
        assertEquals(IntDomain(129, 129), session.intDomain(0))
        assertEquals(IntDomain(17, 17), session.intDomain(1))
    }

    @Test
    fun `cancelled reseeding should retain only its completed prefix`() {
        for (boolean in listOf(false, true)) {
            var armed = false
            lateinit var session: PropagationSession
            val token = ExecutionControl {
                armed && if (boolean) session.boolValue(0) == true else session.intDomain(0).isFixed
            }
            session = PropagationSession(Problem(2, 2, Array(2) { IntDomain(0, 1) }, emptyArray()), token)
            val desired = if (boolean) {
                Assumptions.None.withBool(0, true).withBool(1, true)
            } else {
                Assumptions.None.withInt(0, 1).withInt(1, 1)
            }
            armed = true

            assertIs<PropagationResult.Implied>(session.reseedFrom(desired))

            assertTrue(session.fixpointCancelled)
            assertEquals(1, session.decisionLevel)
            if (boolean) assertNull(session.boolValue(1)) else assertEquals(IntDomain(0, 1), session.intDomain(1))
            armed = false
            assertIs<PropagationResult.Implied>(session.reseedFrom(desired))
            assertFalse(session.fixpointCancelled)
            assertEquals(2, session.decisionLevel)
        }
    }

    @Test
    fun `cancelled seeding should leave the remaining assumptions unapplied`() {
        for (boolean in listOf(false, true)) {
            val problem = if (boolean) {
                Problem(2, 0, emptyArray(), arrayOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))))
            } else {
                intProblem(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1), *Array(2) { IntDomain(0, 1) })
            }
            var polls = 0
            val session = PropagationSession(problem, ExecutionControl { ++polls >= 3 }, propagationCancelFloor = 0)
            val assumptions = if (boolean) {
                Assumptions.None.withBool(0, true).withBool(1, true)
            } else {
                Assumptions.None.withInt(0, 1L).withInt(1, 1L)
            }

            assertIs<PropagationResult.Implied>(session.seed(assumptions))

            assertTrue(session.fixpointCancelled)
            if (boolean) {
                assertEquals(true, session.boolValue(0))
                assertNull(session.boolValue(1))
            } else {
                assertEquals(IntDomain(1, 1), session.intDomain(0))
                assertEquals(IntDomain(0, 1), session.intDomain(1))
            }
        }
    }

    @Test
    fun `re-seed should clear the prior trail`() {
        val p = Problem(3, 0, emptyArray(), emptyList())
        val s = PropagationSession(p)
        s.seed(Assumptions(bools = mapOf(0 to true)))
        s.pinBool(1, false)
        assertEquals(2, s.decisionLevel)
        s.seed(Assumptions(bools = mapOf(2 to true)))
        assertEquals(1, s.decisionLevel)
        assertEquals(Assumptions(bools = mapOf(2 to true)), s.currentAssumptions())
    }

    @Test
    fun `reseedFrom should leave the session identical to a fresh seed of the same set`() {
        fun problem() = intProblem(
            arrayOf(IntDomain(0, 3), IntDomain(0, 3)),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 3),
            numBoolVars = 3,
        )
        val cases = listOf(
            Assumptions(bools = mapOf(0 to false)) to Assumptions(bools = mapOf(2 to true), ints = mapOf(0 to 3L)),
            Assumptions(bools = mapOf(0 to false, 2 to true)) to
                Assumptions(bools = mapOf(0 to false), ints = mapOf(0 to 3L)),
            Assumptions(bools = mapOf(0 to false), ints = mapOf(0 to 3L)) to
                Assumptions(bools = mapOf(0 to false), ints = mapOf(0 to 3L)),
        )
        for ((from, to) in cases) {
            val incremental = PropagationSession(problem())
            incremental.seed(from)
            val incrementalResult = incremental.reseedFrom(to)

            val fresh = PropagationSession(problem())
            val freshResult = fresh.seed(to)

            assertEquals(freshResult, incrementalResult, "implied facts diverge for $from → $to")
            assertEquals(fresh.currentAssumptions(), incremental.currentAssumptions())
            assertEquals(fresh.decisionLevel, incremental.decisionLevel)
        }
    }

    @Test
    fun `reseedFrom should pop leftover search decisions above the seed`() {
        val p = Problem(5, 0, emptyArray(), emptyList())
        val s = PropagationSession(p)
        s.seed(Assumptions(bools = mapOf(0 to true)))
        s.pinBool(3, true)
        s.pinBool(4, false)
        assertEquals(3, s.decisionLevel)
        s.reseedFrom(Assumptions(bools = mapOf(0 to true, 1 to false)))
        assertEquals(2, s.decisionLevel)
        assertEquals(Assumptions(bools = mapOf(0 to true, 1 to false)), s.currentAssumptions())
    }

    @Test
    fun `reseedFrom onto an infeasible fragment should return Unsat`() {
        val p = boolProblem(2, Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))))
        val s = PropagationSession(p)
        s.seed(Assumptions(bools = mapOf(0 to true)))
        assertIs<PropagationResult.Unsat>(s.reseedFrom(Assumptions(bools = mapOf(0 to false, 1 to false))))
    }

    @Test
    fun `seed pins should occupy levels 1 through N`() {
        val p = boolProblem(2, Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))))
        val u = assertIs<PropagationResult.Unsat>(
            p.propagate(Assumptions(bools = mapOf(0 to false, 1 to false))),
        )
        assertEquals(setOf(1, 2), u.conflictLevels.toSet())
        assertEquals(setOf(0, 1), u.conflictBools.toSet())
    }
}
