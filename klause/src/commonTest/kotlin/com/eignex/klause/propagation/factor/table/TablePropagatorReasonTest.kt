package com.eignex.klause.propagation.factor.table

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.citedAtoms
import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.SurvivorsDomain
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.holeReasonFor
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.restrictIntToSurvivors
import com.eignex.klause.propagation.rootPropagatedState
import com.eignex.klause.propagation.setIntAsDecision
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class TablePropagatorReasonTest {
    @Test
    fun `an interval excluded by one survivor restriction should cite its premise within bounded work`() {
        val table = Table(
            intArrayOf(0, 1),
            longArrayOf(0, 0, 1, 1, 1025, 0),
            hi = longArrayOf(0, 0, 1024, 1, 1025, 0),
        )
        val state = rootPropagatedState(intProblem(table, IntDomain(0, 1025), IntDomain(0, 1), IntDomain(0, 1)))
        check(state.setIntAsDecision(2, 1))
        val premise = Lit.make(state.atomVarGe(2, 1), false)
        check(state.restrictIntToSurvivors(0, longArrayOf(0, 1025), intArrayOf(premise)))
        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(0L, state.intDomains[1].max)
        state.workLimit = state.work + 256

        val reason = state.reasonOf(assertNotNull(state.intMaxAntecedents[1]))

        assertEquals(listOf(premise), reason?.toList())
    }

    @Test
    fun `an interval reason should retain earlier holes allowed by the restriction and ignore later removals`() {
        val table = Table(
            intArrayOf(0, 1),
            longArrayOf(0, 0, 1, 1),
            hi = longArrayOf(6, 0, 4, 1),
        )
        val state = rootPropagatedState(intProblem(table, IntDomain(0, 6), IntDomain(0, 1), IntDomain(0, 1)))
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        check(state.excludeIntValue(0, 2))
        check(state.setIntAsDecision(2, 1))
        val premise = Lit.make(state.atomVarGe(2, 1), false)
        check(state.restrictIntToSurvivors(0, longArrayOf(0, 2, 5, 6), intArrayOf(premise)))
        assertNull(state.runToFixpoint(allFactors = false))
        val marker = assertNotNull(state.intMaxAntecedents[1])
        check(state.restrictIntToSurvivors(0, longArrayOf(0, 6)))

        val reason = assertNotNull(state.reasonOf(marker))

        assertEquals(setOf(premise, Lit.make(state.atomVarEq(0, 2), true)), reason.toSet())
    }

    @Test
    fun `indexed table deductions should be implied by their historical reasons`() {
        val tuples = LongArray(9 * 16 * 3) { cell ->
            val row = cell / 3 % 9
            when (cell % 3) {
                0 -> (row / 3).toLong()
                1 -> (row % 3).toLong()
                else -> ((row / 3 + row % 3) % 3).toLong()
            }
        }
        val problem = intProblem(Table(intArrayOf(0, 1, 2), tuples), *Array(3) { IntDomain(0, 2) })

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "indexed-delta") { state ->
            state.setInt(0, 0) && state.excludeIntValue(1, 1)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `interrupted delayed table reasons should withhold partial premises`() {
        val problem = Problem(
            0, 2, arrayOf(IntDomain(0, 127), IntDomain(0, 2)),
            arrayOf<Factor>(Table(intArrayOf(0, 1), LongArray(256) { cell ->
                val row = cell / 2
                if (cell % 2 == 0) row.toLong() else when (row) {
                    0 -> 0L
                    127 -> 2L
                    else -> 1L
                }
            })),
        )
        val state = rootPropagatedState(problem)
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        check(state.setInt(0, 0))
        assertNull(state.runToFixpoint(allFactors = false))
        val reason = assertNotNull(state.intMaxAntecedents[1])
        var polls = 0
        state.finiteWork.cancellation = ExecutionControl { ++polls >= 2 }

        assertNull(state.reasonOf(reason))

        assertTrue(state.runCancelled)
        assertFalse(state.lazyReasonMemo.containsKey(reason))
    }

    @Test
    fun `interval deductions across support words should be implied by sparse domain reasons`() {
        val problem = intProblem(
            Table(
                xs = intArrayOf(0, 1),
                tuples = longArrayOf(0, 0, 0, 64, 1, 63),
                hi = longArrayOf(0, 63, 0, 130, 1, 64),
            ),
            IntDomain(0, 1), SurvivorsDomain(0, 130, longArrayOf(0, 63, 64, 130)),
        )

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "interval words") { state ->
            state.excludeIntValue(1, 63) && state.tightenIntMin(0, 1)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `a table prune should cite only what ruled out the tuples holding the removed values`() {
        val problem = intProblem(
            Table(xs = intArrayOf(0, 1, 2), tuples = longArrayOf(0, 0, 0, 1, 0, 0, 2, 1, 0, 3, 2, 0, 4, 3, 0)),
            IntDomain(0, 4), IntDomain(0, 3), IntDomain(0, 1),
        )
        val state = recordingState(problem, level = 1)
        check(state.excludeIntValue(0, 2L) && state.tightenIntMax(0, 3L) && state.tightenIntMax(2, 0L))
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))

        val cited = state.citedAtoms(state.holeReasonFor(1, 1L))
        assertEquals(setOf(Triple(0, AtomKind.EQ, 2L)), cited.toSet())
    }

    @Test
    fun `one ground deduction should cite two distinct holes in the same column`() {
        val table = Table(intArrayOf(0, 1), longArrayOf(0, 0, 1, 1, 1, 2, 2, 3))
        val problem = Problem(0, 2, arrayOf(IntDomain(0, 2), IntDomain(0, 3)), listOf(table))
        val state = rootPropagatedState(problem)
        state.levelToDecisionVar.add(problem.numBoolVars + 1)
        state.currentLevel = 1
        check(state.excludeIntValue(1, 1) && state.excludeIntValue(1, 2))

        assertNull(state.runToFixpoint(allFactors = false))
        val reason = assertNotNull(state.reasonOf(assertNotNull(state.holeReasonFor(0, 1))))

        assertEquals(listOf(1L, 2L), reason.map { state.atoms.threshold[Lit.variable(it)] }.sorted())
    }

    @Test
    fun `historical ground support should ignore later removals in repeated cells`() {
        for (shortSupport in listOf(false, true)) {
            val tuples = longArrayOf(0, 0, 0, 1, 1, 1, 2, 1, 2, 3, 2, 3)
            val problem = intProblem(
                Table(intArrayOf(0, 1, 2), tuples, hi = if (shortSupport) tuples else null),
                *Array(3) { IntDomain(0, 3) },
            )
            val state = rootPropagatedState(problem)
            state.levelToDecisionVar.add(0)
            state.currentLevel = 1
            check(state.excludeIntValue(0, 1))
            assertNull(state.runToFixpoint(allFactors = false))
            val reason = assertNotNull(state.holeReasonFor(2, 1))
            check(state.excludeIntValue(0, 2))
            assertNull(state.runToFixpoint(allFactors = false))

            val cited = state.citedAtoms(reason)

            assertEquals(listOf(Triple(0, AtomKind.EQ, 1L)), cited)
        }
    }

    @Test
    fun `delayed table reasons should retain historical holes across sibling branches`() {
        for (base in listOf(1L, 5_000_000_000L)) {
            val values = longArrayOf(0, base, base + 1, base + 2, base + 3)
            val problem = intProblem(
                Table(xs = intArrayOf(0, 1), tuples = values.flatMap { listOf(it, it) }.toLongArray()),
                *Array<IntDomain>(2) { SurvivorsDomain(0, base + 3, values) },
            )
            val state = rootPropagatedState(problem)
            val mark = state.mark()
            state.levelToDecisionVar.add(problem.numBoolVars)
            state.currentLevel = 1
            check(state.excludeIntValue(0, base) && state.excludeIntValue(0, base + 1))
            assertNull(state.runToFixpoint(allFactors = false))
            val reason = assertNotNull(state.holeReasonFor(1, base))
            val second = assertNotNull(state.holeReasonFor(1, base + 1))
            check(state.excludeIntValue(0, base + 2) && state.tightenIntMax(0, base + 2))

            val cited = state.citedAtoms(reason)

            assertEquals(listOf(Triple(0, AtomKind.EQ, base)), cited)
            val secondCited = state.citedAtoms(second)
            assertEquals(listOf(Triple(0, AtomKind.EQ, base + 1)), secondCited)
            state.undoTo(mark)
            state.levelToDecisionVar.add(problem.numBoolVars)
            state.currentLevel = 1
            check(state.excludeIntValue(0, base + 2))
            assertNull(state.runToFixpoint(allFactors = false))
            assertTrue(base in state.intDomains[1] && base + 1 in state.intDomains[1])
            val sibling = state.citedAtoms(state.holeReasonFor(1, base + 2))
            assertEquals(listOf(Triple(0, AtomKind.EQ, base + 2)), sibling)
        }
    }

    @Test
    fun `table deductions should be implied by their reasons under carved holes`() {
        val tuples = longArrayOf(0, 1, 2, 1, 2, 3, 2, 0, 1, 3, 3, 0)
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 3) }, listOf(Table(intArrayOf(0, 1, 2), tuples)))
        val d = PropagationReasonOracle.assertReasonsImply(problem, "table-deduction") { state ->
            state.excludeIntValue(1, 2) && state.tightenIntMin(0, 1) && state.tightenIntMax(2, 2)
        }
        assertEquals(Outcome.DEDUCTION, d)
        val c = PropagationReasonOracle.assertReasonsImply(problem, "table-conflict") { state ->
            state.excludeIntValue(1, 2) && state.tightenIntMin(0, 1) && state.tightenIntMax(2, 2) &&
                state.excludeIntValue(0, 2) && state.tightenIntMax(1, 2)
        }
        assertEquals(Outcome.CONFLICT, c)
    }

    @Test
    fun `interval table deductions should be implied by their reasons under carved holes`() {
        val lo = longArrayOf(0, 1, 2, 2, 0, 4, 4, 3, 0, 1, 4, 2)
        val hi = longArrayOf(1, 2, 3, 3, 1, 5, 5, 4, 1, 2, 5, 4)
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 5) }, listOf(Table(intArrayOf(0, 1, 2), lo, hi = hi)))
        val d = PropagationReasonOracle.assertReasonsImply(problem, "interval-table-deduction") { state ->
            state.excludeIntValue(0, 2) && state.tightenIntMin(1, 2) && state.tightenIntMax(2, 4)
        }
        assertEquals(Outcome.DEDUCTION, d)
        val c = PropagationReasonOracle.assertReasonsImply(problem, "interval-table-conflict") { state ->
            state.tightenIntMin(0, 3) && state.tightenIntMax(1, 2) && state.excludeIntValue(0, 3)
        }
        assertEquals(Outcome.CONFLICT, c)
    }

    @Test
    fun `historical explanation should treat overflowing wildcard cell with a hole as live`() {
        val problem = intProblem(
            Table(
                xs = intArrayOf(0, 1, 2),
                tuples = longArrayOf(Long.MIN_VALUE, 1L, 0L, 0L, 0L, 1L),
                hi = longArrayOf(Long.MAX_VALUE, 1L, 0L, 0L, 0L, 1L),
            ),
            IntDomain(Long.MIN_VALUE, 0L),
            IntDomain(0L, 1L),
            IntDomain(0L, 1L),
        )
        val state = rootPropagatedState(problem)
        state.levelToDecisionVar.add(problem.numBoolVars)
        state.currentLevel = 1
        check(state.excludeIntValue(0, -1L) && state.setInt(1, 0L))

        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(IntDomain(1L, 1L), state.intDomains[2])
        val cited = state.citedAtoms(state.intMinAntecedents[2])

        assertEquals(listOf(Triple(1, AtomKind.LE, 0L)), cited)
    }

    @Test
    fun `an unsupported column with unchanged bounds should record sound reasons for interior exclusions`() {
        for (base in listOf(0L, 5_000_000_000L)) {
            for (interval in listOf(false, true)) {
                val tuples = longArrayOf(0, base, 0, base + 2L, 1, base + 1L)
                val problem = intProblem(
                    Table(intArrayOf(0, 1), tuples, hi = if (interval) tuples else null),
                    IntDomain(0, 1),
                    IntDomain(base, base + 2L),
                )

                val label = "hole-only-$base-$interval"
                val outcome = PropagationReasonOracle.assertReasonsImply(problem, label) { state ->
                    state.tightenIntMax(0, 0L)
                }

                assertEquals(Outcome.DEDUCTION, outcome)
            }
        }
    }

    @Test
    fun `a table sweep without undo logging should record coarse reasons after a no-op column`() {
        for (base in listOf(0L, 5_000_000_000L)) {
            for (interval in listOf(false, true)) {
                val tuples = longArrayOf(
                    0, 0, base + 1L,
                    1, 0, base + 3L,
                    0, 1, base,
                    1, 1, base + 2L,
                    0, 1, base + 4L,
                )
                val problem = intProblem(
                    Table(intArrayOf(0, 1, 2), tuples, hi = if (interval) tuples else null),
                    IntDomain(0, 1),
                    IntDomain(0, 1),
                    IntDomain(base, base + 4L),
                )
                val state = PropagationState(problem, Assumptions.None)
                assertNull(state.runToFixpoint(allFactors = true))
                state.levelToDecisionVar.add(problem.numBoolVars + 1)
                state.currentLevel = 1
                check(state.tightenIntMax(1, 0L))

                assertNull(state.runToFixpoint(allFactors = false))

                assertEquals(IntDomain(0, 1), state.intDomains[0])
                assertEquals(base + 1L, state.intDomains[2].min)
                assertEquals(base + 3L, state.intDomains[2].max)
                assertFalse((base + 2L) in state.intDomains[2])
                val minReason = assertNotNull(state.intMinAntecedents[2])
                val maxReason = assertNotNull(state.intMaxAntecedents[2])
                val holeReason = assertNotNull(state.holeReasonFor(2, base + 2L))
                assertSame(minReason, maxReason)
                assertSame(minReason, holeReason)
                assertEquals(listOf(Triple(1, AtomKind.LE, 0L)), state.citedAtoms(minReason))
            }
        }
    }

    @Test
    fun `an interval column should share one lazy reason across bound tightening and interior exclusions`() {
        for (base in listOf(0L, 5_000_000_000L)) {
            val tuples = longArrayOf(0, base + 1L, 0, base + 3L, 1, base, 1, base + 2L, 1, base + 4L)
            val problem = intProblem(
                Table(intArrayOf(0, 1), tuples, hi = tuples),
                IntDomain(0, 1),
                IntDomain(base, base + 4L),
            )
            val state = recordingState(problem, level = 1)
            check(state.tightenIntMax(0, 0L))
            state.currentFactor = 0

            assertTrue(state.factorAt(0).propagate(state, 0))

            val minReason = assertNotNull(state.intMinAntecedents[1])
            val maxReason = assertNotNull(state.intMaxAntecedents[1])
            val holeReason = assertNotNull(state.holeReasonFor(1, base + 2L))
            assertSame(minReason, maxReason)
            assertSame(minReason, holeReason)
            assertEquals(listOf(Triple(0, AtomKind.LE, 0L)), state.citedAtoms(minReason))
        }
    }
}
