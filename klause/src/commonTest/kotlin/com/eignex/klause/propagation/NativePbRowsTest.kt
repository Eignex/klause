package com.eignex.klause.propagation

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class NativePbRowsTest {
    private fun nativeSession(
        numBoolVars: Int,
        vararg clauses: Clause,
        pbLearning: Boolean = true,
    ): PropagationSession {
        val factors = if (clauses.isEmpty()) {
            listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(0, false))))
        } else clauses.toList()
        return PropagationSession(
            Problem(numBoolVars, 0, emptyArray(), factors),
            nativeSat = true,
            pbLearning = pbLearning,
        ).also { assertTrue(it.usesNativeSat) }
    }

    @Test
    fun `native PB row should propagate and resync across backtracking below admission level`() {
        val session = nativeSession(5)
        // Push two decisions before admitting a PB row at level 2.
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        // 2·x2 + x0 + x1 + x3 >= 3 (limit = 2). With x0=false, x1=false, slack = 0 -> forces x2=true and x3=true.
        val result = session.addLearnedPb(
            longArrayOf(2, 1, 1, 1),
            intArrayOf(Lit.make(2, true), Lit.make(0, true), Lit.make(1, true), Lit.make(3, true)),
            degree = 3,
            lbd = 2,
        )
        assertIs<PropagationResult.Implied>(result)
        assertEquals(true, session.boolValue(2))
        assertEquals(true, session.boolValue(3))

        // Backtrack below admission level to level 1 (only x0=false, slack = 1 -> x2=true is still forced, x3 open).
        session.popToLevel(1)
        assertIs<PropagationResult.Implied>(session.pinBool(4, true))
        assertEquals(true, session.boolValue(2))
        assertNull(session.boolValue(3))

        // Backtrack to level 0 (slack = 2 -> neither forced), then verify propagation from fresh falsification.
        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        assertEquals(true, session.boolValue(2))
        assertNull(session.boolValue(3))
        assertIs<PropagationResult.Implied>(session.pinBool(3, false))
        assertEquals(true, session.boolValue(0))
    }

    @Test
    fun `wide native PB row should propagate and supply arithmetic premises`() {
        val scale = bigIntOf(Long.MAX_VALUE) + bigIntOf(1)
        val session = nativeSession(
            5,
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, false))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(3, false))),
        )
        assertIs<PropagationResult.Implied>(
            session.addLearnedPb(
                Array(4) { scale },
                intArrayOf(Lit.make(0, false), Lit.make(2, true), Lit.make(3, true), Lit.make(4, true)),
                scale * bigIntOf(2),
                lbd = 3,
            ),
        )
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(1, false))

        val learned = assertIs<ConflictAnalyzer.AnalysisResult.LearnedPb>(conflict.learnedClause)
        session.popToLevel(learned.backjumpLevel)
        assertIs<PropagationResult.Implied>(
            session.addLearnedPb(learned.weights, learned.literals, learned.degree, learned.lbd),
        )
        assertEquals(true, session.boolValue(1))
    }

    @Test
    fun `native PB row admitted inside a binding should retire on unbind`() {
        val session = nativeSession(4)
        assertIs<PropagationResult.Implied>(session.pinBool(0, true))
        session.beginBindingScope(session.decisionLevel)
        // Under the binding, forbid x1=false and x2=false simultaneously with weight: 2·x1 + 2·x2 + x3 >= 3.
        assertIs<PropagationResult.Implied>(
            session.addLearnedPb(
                longArrayOf(2, 2, 1),
                intArrayOf(Lit.make(1, true), Lit.make(2, true), Lit.make(3, true)),
                degree = 3,
                lbd = 2,
            ),
        )
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        assertEquals(true, session.boolValue(2))

        session.popToLevel(1)
        session.endBindingScope()
        session.popToLevel(0)
        // After unbind, setting x1=false leaves x2 open.
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        assertNull(session.boolValue(2))
    }

    @Test
    fun `native PB row reduction at root should retire idle rows under the posting cap`() {
        val session = nativeSession(12)
        repeat(30) { i ->
            val lits = intArrayOf(
                Lit.make(i % 4, true),
                Lit.make(4 + (i % 4), true),
                Lit.make(8 + (i % 4), true),
            )
            assertIs<PropagationResult.Implied>(
                session.addLearnedPb(longArrayOf(2, 2, 1), lits, degree = 2, lbd = 8),
            )
        }
        val before = checkNotNull(session.explanationState.nativeEngine?.pbRows).activeCount
        assertEquals(30, before)

        val retired = session.maintainCapWindow(
            cap = 10,
            maxWork = Long.MAX_VALUE,
            maxScratchBytes = Long.MAX_VALUE,
            cancelled = { false },
            canDrop = { true },
            keep = { false },
            retiredPerMille = 750,
        )

        val after = checkNotNull(session.explanationState.nativeEngine?.pbRows).activeCount
        assertTrue(retired > 0)
        assertTrue(after < before)
    }

    @Test
    fun `PB row reduction above root should protect trail reasons and restore batched undo in either store`() {
        for (native in listOf(true, false)) {
            val session = PropagationSession(
                Problem(12, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(0, false))))),
                nativeSat = native,
                pbLearning = true,
            )
            assertEquals(native, session.usesNativeSat)
            // Row 0: 2·x0 + 2·x1 + x2 >= 3 (limit = 2). Setting x0=false at level 1 forces x1=true
            // with row 0 as reason.
            assertIs<PropagationResult.Implied>(
                session.addLearnedPb(
                    longArrayOf(2, 2, 1),
                    intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)),
                    degree = 3,
                    lbd = 8,
                ),
            )
            // Add 20 idle rows that will not be used as reasons at level 1.
            repeat(20) { i ->
                val lits = intArrayOf(
                    Lit.make(3 + (i % 3), true),
                    Lit.make(6 + (i % 3), true),
                    Lit.make(9 + (i % 3), true),
                )
                assertIs<PropagationResult.Implied>(
                    session.addLearnedPb(longArrayOf(2, 2, 1), lits, degree = 2, lbd = 8),
                )
            }
            assertIs<PropagationResult.Implied>(session.pinBool(0, false))
            assertEquals(true, session.boolValue(1))
            assertEquals(1, session.decisionLevel)

            val retired = if (native) {
                session.reduceNativePb(cap = 5, tiered = true, glueThreshold = 2, midThreshold = 6)
            } else {
                session.reducePbRows(cap = 5, tiered = true, glueThreshold = 2, midThreshold = 6)
            }
            assertTrue(retired > 0)

            // Backtrack to level 0; row 0 survived reduction and its batched undo restores slack cleanly.
            session.popToLevel(0)
            assertNull(session.boolValue(1))
            assertIs<PropagationResult.Implied>(session.pinBool(1, false))
            assertEquals(true, session.boolValue(0))
        }
    }

    @Test
    fun `PB rows should keep propagating and reducing after repeated reductions and compaction in either store`() {
        for (native in listOf(true, false)) {
            val session = PropagationSession(
                Problem(12, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(0, false))))),
                nativeSat = native,
                pbLearning = true,
            )
            fun admitIdleRows() = repeat(20) { i ->
                val lits = intArrayOf(
                    Lit.make(3 + (i % 3), true),
                    Lit.make(6 + (i % 3), true),
                    Lit.make(9 + (i % 3), true),
                )
                assertIs<PropagationResult.Implied>(
                    session.addLearnedPb(longArrayOf(2, 2, 1), lits, degree = 2, lbd = 8),
                )
            }
            fun reduce() = session.reducePbRows(cap = 5, tiered = true, glueThreshold = 2, midThreshold = 6)

            // The kept row 2·x0 + 2·x1 + x2 >= 3 follows idle rows, so compaction moves it.
            admitIdleRows()
            assertIs<PropagationResult.Implied>(
                session.addLearnedPb(
                    longArrayOf(2, 2, 1),
                    intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)),
                    degree = 3,
                    lbd = 8,
                    permanent = true,
                ),
            )
            assertIs<PropagationResult.Implied>(session.pinBool(0, false))
            repeat(3) {
                admitIdleRows()
                assertTrue(reduce() > 0)
            }
            session.popToLevel(0)
            assertNull(session.boolValue(1))
            admitIdleRows()
            assertTrue(reduce() > 0)
            if (!native) {
                assertTrue(session.compactLearnedClauses(Long.MAX_VALUE, Long.MAX_VALUE, { false }) { _, _ -> true })
            }

            admitIdleRows()
            assertTrue(reduce() > 0)
            assertIs<PropagationResult.Implied>(session.pinBool(1, false))
            assertEquals(true, session.boolValue(0))
        }
    }

    @Test
    fun `native lane optimization with PB cutoff learning should prove the exact optimum`() {
        // 8 Boolean variables: hard clauses require at least 1 of each pair (0,1), (2,3), (4,5), (6,7),
        // plus mutual conflicts coupling pairs so exact minimum cost is deterministic.
        val clauses = listOf(
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Clause(intArrayOf(Lit.make(2, true), Lit.make(3, true))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(5, true))),
            Clause(intArrayOf(Lit.make(6, true), Lit.make(7, true))),
            Clause(intArrayOf(Lit.make(0, false), Lit.make(2, false))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(6, false))),
            Clause(intArrayOf(Lit.make(1, false), Lit.make(5, false))),
        )
        val weights = longArrayOf(2, 5, 3, 6, 4, 7, 1, 8)
        val problem = Problem(8, 0, emptyArray(), clauses)
        val objective = LinearObjective(weights, longArrayOf())

        val pbOn = BacktrackSolver(problem.bake()).minimize(
            objective,
            BacktrackParams(nativeSat = true, pbLearning = true, randomSeed = 1L),
        )
        val pbOff = BacktrackSolver(problem.bake()).minimize(
            objective,
            BacktrackParams(nativeSat = true, pbLearning = false, randomSeed = 1L),
        )

        val optOn = assertIs<MinimizeResult.Optimal>(pbOn)
        val optOff = assertIs<MinimizeResult.Optimal>(pbOff)
        assertEquals(optOff.objective, optOn.objective)
    }

    @Test
    fun `wide native PB clausal fallback should retain oversized premises`() {
        val scale = bigIntOf(Long.MAX_VALUE) + bigIntOf(1) + bigIntOf(Long.MAX_VALUE) + bigIntOf(1)
        // S*a + S*b + S*c + d >= S + 1; with a=false at level 1 and b=c=false at level 2, excess is S - 1.
        // a must stay in the learned clause because a=true, d=true, b=false, c=false satisfies the row.
        val session = nativeSession(
            5,
            Clause(intArrayOf(Lit.make(4, true), Lit.make(1, false))),
            Clause(intArrayOf(Lit.make(4, true), Lit.make(2, false))),
            pbLearning = false,
        )
        assertIs<PropagationResult.Implied>(
            session.addLearnedPb(
                arrayOf(scale, scale, scale, BIG_ONE),
                intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true), Lit.make(3, true)),
                scale + BIG_ONE,
                lbd = 3,
            ),
        )
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))

        val conflict = assertIs<PropagationResult.Unsat>(session.pinBool(4, false))
        val learned = assertIs<ConflictAnalyzer.AnalysisResult.Learned>(conflict.learnedClause)
        assertTrue(Lit.make(0, true) in learned.literals)
    }

    @Test
    fun `compact PB accumulator should keep active variables unique across cancellation and reintroduction`() {
        val acc = PbAccumulator(4)
        val reason = PbAccumulator(4)
        assertTrue(
            acc.loadPb(
                longArrayOf(1, 1, 2, 2),
                intArrayOf(Lit.make(0, true), Lit.make(0, false), Lit.make(1, true), Lit.make(2, true)),
                geBound = 3,
            ),
        )
        assertTrue(
            reason.loadPb(
                longArrayOf(2, 2, 2),
                intArrayOf(Lit.make(0, true), Lit.make(1, false), Lit.make(3, true)),
                geBound = 4,
            ),
        )
        assertTrue(acc.addScaled(reason, mulSelf = 1L, mulOther = 1L))
        val learned = assertNotNull(acc.materialize())
        assertTrue(Lit.make(0, true) in learned.literals)
        assertEquals(3, learned.literals.size)
        assertEquals(2L, learned.compactDegree)
    }

    @Test
    fun `native PB row root pin should survive compaction and backtrack recheck`() {
        val session = nativeSession(12)
        // Row 0: 3·x0 + x1 >= 3 (limit = 1) forces x0=true at root.
        assertIs<PropagationResult.Implied>(
            session.addLearnedPb(
                longArrayOf(3L, 1L),
                intArrayOf(Lit.make(0, true), Lit.make(1, true)),
                degree = 3L,
                lbd = 1,
            ),
        )
        assertEquals(true, session.boolValue(0))
        // Add idle rows so root reduction triggers compaction while row 0 holds a level-0 reason reference.
        repeat(20) { i ->
            assertIs<PropagationResult.Implied>(
                session.addLearnedPb(
                    longArrayOf(2L, 2L, 1L),
                    intArrayOf(Lit.make(2 + (i % 3), true), Lit.make(5 + (i % 3), true), Lit.make(8 + (i % 3), true)),
                    degree = 2L,
                    lbd = 8,
                ),
            )
        }
        // Row 21: 2·x1 + 2·x2 + x3 >= 3 (limit = 2) survives compaction if kept as core.
        assertIs<PropagationResult.Implied>(
            session.addLearnedPb(
                longArrayOf(2L, 2L, 1L),
                intArrayOf(Lit.make(1, true), Lit.make(2, true), Lit.make(3, true)),
                degree = 3L,
                lbd = 1,
            ),
        )

        val retired = session.reduceNativePb(cap = 5, tiered = true, glueThreshold = 2, midThreshold = 6,
            retiredPerMille = 750)
        assertTrue(retired > 0)
        assertEquals(true, session.boolValue(0))
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        assertEquals(true, session.boolValue(2))
        assertEquals(true, session.boolValue(3))
    }

    @Test
    fun `pending native PB row remains checkable after an earlier pending row conflicts`() {
        val scale = bigIntOf(Long.MAX_VALUE) + bigIntOf(1)
        val session = nativeSession(7)
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertIs<PropagationResult.Implied>(session.pinBool(6, true))
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        // Admit row 1 (compact) before row 0 (wide) so LIFO undo queues row 0 ahead of row 1.
        assertIs<PropagationResult.Implied>(
            session.addLearnedPb(
                longArrayOf(2, 1, 1, 1),
                intArrayOf(Lit.make(4, true), Lit.make(0, true), Lit.make(1, true), Lit.make(5, true)),
                degree = 3,
                lbd = 2,
            ),
        )
        assertIs<PropagationResult.Implied>(
            session.addLearnedPb(
                arrayOf(scale * bigIntOf(2), scale, scale, scale),
                intArrayOf(Lit.make(2, true), Lit.make(0, true), Lit.make(1, true), Lit.make(3, true)),
                degree = scale * bigIntOf(3),
                lbd = 2,
            ),
        )

        // Retracting to level 2 queues both rows for pending checks; falsifying x2 makes row 0 conflict first.
        session.popToLevel(2)
        assertIs<PropagationResult.Unsat>(session.pinBool(2, false))

        // Retracting below level 2 must be able to re-queue row 1 so it still forces x4=true when x0=false.
        session.popToLevel(1)
        assertIs<PropagationResult.Implied>(session.pinBool(6, false))
        assertEquals(true, session.boolValue(2))
        assertEquals(true, session.boolValue(4))
    }

    @Test
    fun `cancelled native PB pending check preserves remaining pending rows for the next pass`() {
        var cancel = false
        val session = PropagationSession(
            Problem(7, 0, emptyArray(), listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(0, false))))),
            cancellation = ExecutionControl { cancel },
            nativeSat = true,
            pbLearning = true,
        )
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        assertIs<PropagationResult.Implied>(
            session.addLearnedPb(
                longArrayOf(2, 1, 1, 1),
                intArrayOf(Lit.make(2, true), Lit.make(0, true), Lit.make(1, true), Lit.make(3, true)),
                degree = 3,
                lbd = 2,
            ),
        )
        assertIs<PropagationResult.Implied>(
            session.addLearnedPb(
                longArrayOf(2, 1, 1, 1),
                intArrayOf(Lit.make(4, true), Lit.make(0, true), Lit.make(1, true), Lit.make(5, true)),
                degree = 3,
                lbd = 2,
            ),
        )

        session.popToLevel(1)
        cancel = true
        session.pinBool(6, true)
        assertNull(session.boolValue(2))
        assertNull(session.boolValue(4))

        cancel = false
        assertIs<PropagationResult.Implied>(session.pinBool(3, true))
        assertEquals(true, session.boolValue(2))
        assertEquals(true, session.boolValue(4))
    }
}
