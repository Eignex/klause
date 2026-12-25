package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.ReifiedCardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.Inverse
import com.eignex.klause.factor.global.LexLess
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class PropagationProblemTest {

    private fun preparedProjection(problem: Problem): PropagationProblem =
        PropagationProblem.preparation(problem).asSequence().filterNotNull().single()

    @Test
    fun `sessions sharing a native projection should keep their decisions independent`() {
        val problem = Problem(
            3,
            0,
            emptyArray(),
            listOf(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true)))),
        )
        val projection = PropagationProblem(problem)
        val first = PropagationSession(projection, nativeSat = true)
        val second = PropagationSession(projection, nativeSat = true)

        first.pinBool(0, false)
        first.pinBool(1, false)
        second.pinBool(2, false)
        second.pinBool(1, false)

        assertEquals(listOf(false, false, true), (0..2).map(first::boolValue))
        assertEquals(listOf(true, false, false), (0..2).map(second::boolValue))
    }

    @Test
    fun `the watcher-filtered bool list should drop a watcher-using factor from every variable`() {
        val clause = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        val pb = PseudoBoolean(longArrayOf(1, 2), intArrayOf(Lit.make(1, true), Lit.make(2, true)), PbOp.LE, 2L)
        val reified = ReifiedCardinality(2, intArrayOf(Lit.make(1, true)), min = 1, max = 1)
        val problem = Problem(3, 0, emptyArray(), listOf(clause, pb, reified))
        for (occ in listOf(PropagationProblem(problem), preparedProjection(problem))) {
            assertEquals(listOf(0), occ.boolOccurrences[0].toList())
            assertEquals(listOf(0, 1, 2), occ.boolOccurrences[1].toList())
            assertEquals(listOf(1, 2), occ.boolOccurrences[2].toList())
            assertTrue(occ.nonBoolWatcherBoolOccurrences[0].isEmpty())
            assertEquals(listOf(2), occ.nonBoolWatcherBoolOccurrences[1].toList())
            assertEquals(listOf(2), occ.nonBoolWatcherBoolOccurrences[2].toList())
        }
    }

    @Test
    fun `prepared wakeup rows should share their full row when every factor wakes`() {
        val clause = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        val reified = ReifiedCardinality(2, intArrayOf(Lit.make(1, true)), min = 1, max = 1)
        val problem = Problem(3, 0, emptyArray(), listOf(clause, reified, reified))

        val projection = preparedProjection(problem)

        assertSame(projection.boolOccurrences[2], projection.nonBoolWatcherBoolOccurrences[2])
    }

    @Test
    fun `filtered wake rows for one factor retain a single primitive slot`() {
        val literals = IntArray(64) { Lit.make(it, true) }
        val factors = listOf(
            Clause(literals),
            ReifiedCardinality(literals.size, literals, min = 2, max = literals.size),
        )
        val projection = preparedProjection(Problem(literals.size + 1, 0, emptyArray(), factors))

        val rows = projection.nonBoolWatcherBoolOccurrences.take(literals.size)

        assertTrue(rows.all { it.size == 1 && it[0] == 1 })
        assertEquals(1, rows.distinct().sumOf { it.size })
    }

    @Test
    fun `a one shot root wake leaves the shared bool occurrence table deferred`() {
        val pin = Clause(intArrayOf(Lit.make(0, true)))
        val pb = PseudoBoolean(longArrayOf(1, 2), intArrayOf(Lit.make(0, true), Lit.make(1, true)), PbOp.LE, 2L)
        val endpoint = PseudoBoolean(longArrayOf(2), intArrayOf(Lit.make(0, true)), PbOp.LE, 2L)
        val projection = PropagationProblem(Problem(2, 0, emptyArray(), listOf(endpoint, endpoint, pb, endpoint, pin)))
        val root = PropagationState.root(projection, Assumptions.None)

        assertNull(root.runToFixpoint(allFactors = true))

        assertEquals(false, root.boolValues[1])
        assertNull(projection.readyBoolOccurrences(0))
    }

    @Test
    fun `the event-filtered int list should drop a factor only for the variables it watches`() {
        val watching = AllDifferent(intArrayOf(0, 1), domainMin = 0, domainSize = 3, boundsConsistent = true)
        val plain = AllDifferent(intArrayOf(1, 2), domainMin = 0, domainSize = 3)
        val domains = arrayOf(IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2))
        val problem = Problem(0, 3, domains, listOf(watching, plain))
        for (occ in listOf(PropagationProblem(problem), preparedProjection(problem))) {
            assertEquals(listOf(0), occ.intOccurrences[0].toList())
            assertEquals(listOf(0, 1), occ.intOccurrences[1].toList())
            assertEquals(listOf(1), occ.intOccurrences[2].toList())
            assertTrue(occ.nonIntEventWatcherIntOccurrences[0].isEmpty())
            assertEquals(listOf(1), occ.nonIntEventWatcherIntOccurrences[1].toList())
            assertEquals(listOf(1), occ.nonIntEventWatcherIntOccurrences[2].toList())
        }
    }

    @Test
    fun `interleaved CP failures should keep their own premises through peer success and undo`() {
        val cases = listOf(
            Triple<Factor, List<Pair<Int, Long>>, List<Pair<Int, Long>>>(
                LexLess(intArrayOf(0, 1), intArrayOf(2, 3), strict = true),
                listOf(0 to 2L, 2 to 1L, 1 to 1L, 3 to 2L),
                listOf(0 to 1L, 2 to 1L, 1 to 2L, 3 to 1L),
            ),
            Triple(Circuit(intArrayOf(0, 1, 2, 3)), listOf(0 to 2L, 1 to 2L), listOf(2 to 1L, 3 to 1L)),
            Triple(
                Cumulative(intArrayOf(0, 1, 2), longArrayOf(1, 1, 1), longArrayOf(1, 1, 1), 1),
                listOf(0 to 1L, 1 to 1L, 2 to 3L),
                listOf(0 to 3L, 1 to 1L, 2 to 1L),
            ),
        )
        for ((factor, firstPins, secondPins) in cases) {
            val label = factor::class.simpleName.orEmpty()
            val count = factor.intVars.max() + 1
            val projection = PropagationProblem(Problem(0, count, Array(count) { IntDomain(0, 3) }, listOf(factor)))
            val propagator = projection.propagators[0]
            val first = PropagationState(projection, Assumptions.None).apply { undoLogging = true }
            val second = PropagationState(projection, Assumptions.None).apply { undoLogging = true }
            val firstRoot = first.mark()
            val secondRoot = second.mark()

            assertNotNull(first.propagateAtLevelOne(firstPins), label)
            val firstReason = assertNotNull(propagator.conflictReason(first, 0), label).copyOf()
            second.currentLevel = 1
            for (v in count - 1 downTo 0) second.atomVarGe(v, 1)
            assertNotNull(second.propagateAtLevelOne(secondPins), label)
            val secondReason = assertNotNull(propagator.conflictReason(second, 0), label).copyOf()
            second.undoTo(secondRoot)
            assertNull(second.propagateAtLevelOne(emptyList()), label)
            assertContentEquals(firstReason, propagator.conflictReason(first, 0), label)
            first.undoTo(firstRoot)
            assertNull(first.propagateAtLevelOne(emptyList()), label)
            second.undoTo(secondRoot)
            assertNotNull(second.propagateAtLevelOne(secondPins), label)
            assertContentEquals(secondReason, propagator.conflictReason(second, 0), label)
        }
    }

    @Test
    fun `inverse Hall failures should remain private when a peer succeeds and backtracks`() {
        val factor = Inverse(intArrayOf(0, 1, 2, 3), intArrayOf(4, 5, 6, 7))
        val projection = PropagationProblem(Problem(0, 8, Array(8) { IntDomain(0, 3) }, listOf(factor)))
        val first = PropagationState(projection, Assumptions.None)
        val second = PropagationState(projection, Assumptions.None)
        first.undoLogging = true
        second.undoLogging = true
        first.currentLevel = 1
        first.currentFactor = 0
        for (v in 0..2) check(first.tightenIntMax(v, 1))
        val propagator = projection.propagators[0]
        assertNotNull(first.runToFixpoint(allFactors = true))
        val reason = assertNotNull(propagator.conflictReason(first, 0)).copyOf()
        val root = second.mark()
        second.currentFactor = 0
        assertNull(second.runToFixpoint(allFactors = true))
        second.currentLevel = 1
        for (v in 4..6) check(second.tightenIntMax(v, 1))
        assertNotNull(second.runToFixpoint(allFactors = true))

        assertContentEquals(reason, propagator.conflictReason(first, 0))
        second.undoTo(root)
        second.currentFactor = 0
        assertNull(second.runToFixpoint(allFactors = true))
        assertContentEquals(reason, propagator.conflictReason(first, 0))
    }

    @Test
    fun `a published pseudo Boolean propagator should enforce its own row in another problem`() {
        val row = PseudoBoolean(longArrayOf(2L), intArrayOf(Lit.make(0, true)), PbOp.GE, 2L)
        val propagator = PropagationProblem(Problem(1, 0, emptyArray(), listOf(row))).propagators.single()
        val slack = PseudoBoolean(longArrayOf(1L), intArrayOf(Lit.make(0, true)), PbOp.LE, 1L)
        val state = PropagationState(Problem(1, 0, emptyArray(), listOf(slack)), Assumptions.None)

        assertTrue(propagator.propagate(state, 0))

        assertEquals(true, state.boolValues[0])
    }
}

private fun PropagationState.propagateAtLevelOne(pins: List<Pair<Int, Long>>): IntArray? {
    currentLevel = 1
    currentFactor = 0
    for ((v, value) in pins) check(tightenIntMin(v, value) && tightenIntMax(v, value))
    return runToFixpoint(allFactors = true)
}
