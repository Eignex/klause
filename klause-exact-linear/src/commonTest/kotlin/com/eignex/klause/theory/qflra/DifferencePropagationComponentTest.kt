package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.RealDifferenceDisequality
import com.eignex.klause.arithmetic.difference.RealDifferenceEdge
import com.eignex.klause.arithmetic.difference.RealDifferenceFragment
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.openBounds
import com.eignex.klause.propagation.startedSession
import com.eignex.klause.realRow
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class DifferencePropagationComponentTest {
    @Test
    fun `tight chords inside a known zero-weight cycle preserve the checked disequality prefix`() {
        val count = 64
        val edges = buildList {
            for (i in 0 until count) {
                add(RealDifferenceEdge(i, (i + 1) % count, BigFraction.ZERO))
            }
            for (i in 0 until count) {
                add(RealDifferenceEdge(i, (i + 2) % count, BigFraction.ZERO, guard = Lit.make(i, true)))
            }
        }
        val disequalities = List(count) { RealDifferenceDisequality(0, 1, BigFraction.ofLong(it + 1L)) }
        val fragment = RealDifferenceFragment(edges, disequalities)
        val graph = assertNotNull(DifferencePropagation.prepare(fragment, count, ExecutionControl.Never))
        val session = startedSession(count)
        val trail = IntArrayList()
        val values = IntArray(count) { LIRA_UNASSIGNED }
        val levels = IntArray(count) { it + 1 }
        assertIs<ComponentResult.Consistent>(
            graph.propagate(trail, values, levels, session, ExecutionControl.Never, null),
        )
        var work = 0L
        val slice = ExecutionControl(Cancellation { work >= 16L }, WorkMeter { work += it })
        val costs = LongArray(count)

        for (variable in 0 until count) {
            trail.add(variable)
            values[variable] = LIRA_TRUE
            work = 0L
            assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, slice, null))
            costs[variable] = work
        }

        assertEquals(costs[0], costs.last())
    }

    @Test
    fun `activating a disequality after implied chords still refutes entailed equality`() {
        val chordA = Lit.make(0, true)
        val chordB = Lit.make(1, true)
        val conflictDiseq = Lit.make(2, true)
        val openDiseq = Lit.make(3, true)
        val fragment = RealDifferenceFragment(
            listOf(
                RealDifferenceEdge(1, 2, BigFraction.ZERO),
                RealDifferenceEdge(2, 3, BigFraction.ZERO),
                RealDifferenceEdge(3, 4, BigFraction.ZERO),
                RealDifferenceEdge(4, 1, BigFraction.ZERO),
                RealDifferenceEdge(1, 3, BigFraction.ZERO, guard = chordA),
                RealDifferenceEdge(2, 4, BigFraction.ZERO, guard = chordB),
            ),
            listOf(
                RealDifferenceDisequality(1, 2, BigFraction.ofLong(2L)),
                RealDifferenceDisequality(1, 3, BigFraction.ZERO, guard = conflictDiseq),
                RealDifferenceDisequality(1, 3, BigFraction.ONE, guard = openDiseq),
            ),
        )
        val graph = assertNotNull(DifferencePropagation.prepare(fragment, 4, ExecutionControl.Never))
        val session = startedSession(4)
        val trail = IntArrayList()
        val values = IntArray(4) { LIRA_UNASSIGNED }
        val levels = intArrayOf(1, 1, 2, 1)
        val unlimited = ExecutionControl.Never
        assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, unlimited, null))
        trail.add(0)
        values[0] = LIRA_TRUE
        trail.add(1)
        values[1] = LIRA_TRUE
        assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, unlimited, null))

        trail.add(2)
        values[2] = LIRA_TRUE
        val conflict = assertIs<ComponentResult.Conflict>(
            graph.propagate(trail, values, levels, session, unlimited, null),
        )

        val literals = assertNotNull(conflict.explanation).literals
        assertTrue(Lit.negate(conflictDiseq) in literals)
        for (lit in literals) {
            val value = values[Lit.variable(lit)]
            assertTrue(value != LIRA_UNASSIGNED && (value == LIRA_TRUE) != Lit.isPositive(lit))
        }

        graph.retract(0, 0)
        trail.clear()
        values.fill(LIRA_UNASSIGNED)
        trail.add(3)
        values[3] = LIRA_TRUE
        assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, unlimited, null))
        val point = assertNotNull(graph.sourcePoint(5, { null }, { null }, unlimited))
        assertEquals(point[1], point[3])
    }

    @Test
    fun `retracting a cycle edge and activating another component edge still detects conflict`() {
        val closeSmall = Lit.make(0, true)
        val chord = Lit.make(1, true)
        val closeLarge = Lit.make(2, true)
        val fragment = RealDifferenceFragment(
            listOf(
                RealDifferenceEdge(0, 1, BigFraction.ZERO),
                RealDifferenceEdge(1, 2, BigFraction.ZERO),
                RealDifferenceEdge(2, 0, BigFraction.ZERO, guard = closeSmall),
                RealDifferenceEdge(0, 2, BigFraction.ZERO, guard = chord),
                RealDifferenceEdge(2, 3, BigFraction.ZERO),
                RealDifferenceEdge(3, 0, BigFraction.ZERO, guard = closeLarge),
            ),
            listOf(RealDifferenceDisequality(0, 3, BigFraction.ZERO)),
        )
        val graph = assertNotNull(DifferencePropagation.prepare(fragment, 3, ExecutionControl.Never))
        val session = startedSession(3)
        val trail = IntArrayList()
        val values = IntArray(3) { LIRA_UNASSIGNED }
        val levels = intArrayOf(1, 2, 1)
        val unlimited = ExecutionControl.Never
        assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, unlimited, null))
        trail.add(0)
        values[0] = LIRA_TRUE
        assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, unlimited, null))
        trail.add(1)
        values[1] = LIRA_TRUE
        assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, unlimited, null))

        graph.retract(0, 0)
        trail.clear()
        values.fill(LIRA_UNASSIGNED)
        trail.add(2)
        values[2] = LIRA_TRUE

        val conflict = assertIs<ComponentResult.Conflict>(
            graph.propagate(trail, values, levels, session, unlimited, null),
        )
        assertContentEquals(intArrayOf(Lit.negate(closeLarge)), assertNotNull(conflict.explanation).literals)
    }

    @Test
    fun `implied chord preserves completed guard sweep when implications are enabled`() {
        val count = 32
        val edges = buildList {
            for (i in 0 until count) {
                add(RealDifferenceEdge(i, (i + 1) % count, BigFraction.ZERO))
            }
            add(RealDifferenceEdge(0, 2, BigFraction.ZERO, guard = Lit.make(0, true)))
            for (i in 1 until count) {
                add(RealDifferenceEdge(i, (i + 1) % count, BigFraction.ONE, guard = Lit.make(i, true)))
            }
        }
        val disequalities = List(count) {
            RealDifferenceDisequality(0, 1, BigFraction.ofLong(it + 1L), guard = Lit.make(count + it, true))
        }
        val numBools = count * 2
        val fragment = RealDifferenceFragment(edges, disequalities)
        val graph = assertNotNull(DifferencePropagation.prepare(fragment, numBools, ExecutionControl.Never))
        val session = startedSession(numBools)
        val trail = IntArrayList()
        val values = IntArray(numBools) { LIRA_UNASSIGNED }
        val levels = IntArray(numBools) { 1 }
        val imply: (Int, SearchExplanation) -> ComponentResult = { _, _ -> ComponentResult.Consistent }
        assertIs<ComponentResult.Consistent>(
            graph.propagate(trail, values, levels, session, ExecutionControl.Never, imply),
        )
        var work = 0L
        val slice = ExecutionControl(Cancellation { work >= 16L }, WorkMeter { work += it })

        trail.add(0)
        values[0] = LIRA_TRUE

        assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, slice, imply))
    }

    @Test
    fun `short work grants finish component walk during disequality propagation`() {
        val length = 256
        val diseqGuard = Lit.make(0, true)
        val edges = List(length) { i ->
            RealDifferenceEdge(i, i + 1, BigFraction.ZERO)
        }
        val fragment = RealDifferenceFragment(
            edges,
            listOf(RealDifferenceDisequality(0, length, BigFraction.ONE, guard = diseqGuard)),
        )
        val graph = assertNotNull(DifferencePropagation.prepare(fragment, 1, ExecutionControl.Never))
        val session = startedSession(1)
        val trail = IntArrayList()
        val values = IntArray(1) { LIRA_UNASSIGNED }
        val levels = IntArray(1) { 1 }
        assertIs<ComponentResult.Consistent>(
            graph.propagate(trail, values, levels, session, ExecutionControl.Never, null),
        )
        trail.add(0)
        values[0] = LIRA_TRUE

        var result: ComponentResult = ComponentResult.Indeterminate
        var calls = 0
        while (result is ComponentResult.Indeterminate && calls < 32) {
            var work = 0L
            val grant = ExecutionControl(Cancellation { work >= 64L }, WorkMeter { work += it })
            calls++
            result = graph.propagate(trail, values, levels, session, grant, null)
        }

        assertIs<ComponentResult.Consistent>(result)
        assertTrue(calls > 1)
    }

    @Test
    fun `guard implication over a short cycle fits a short grant on a large graph`() {
        val nodeCount = 4096
        val guard = Lit.make(0, true)
        val edges = listOf(
            RealDifferenceEdge(0, 1, BigFraction.ofLong(-2L)),
            RealDifferenceEdge(1, 2, BigFraction.ofLong(-3L)),
            RealDifferenceEdge(2, 0, BigFraction.ofLong(4L), guard = guard),
        )
        val fragment = RealDifferenceFragment(edges, extraNodes = IntArray(nodeCount) { it })
        val graph = assertNotNull(DifferencePropagation.prepare(fragment, 1, ExecutionControl.Never))
        val session = startedSession(1)
        val trail = IntArrayList()
        val values = IntArray(1) { LIRA_UNASSIGNED }
        val levels = IntArray(1) { 1 }
        assertIs<ComponentResult.Consistent>(
            graph.propagate(trail, values, levels, session, ExecutionControl.Never, null),
        )
        val implied = IntArrayList()
        val imply: (Int, SearchExplanation) -> ComponentResult = { lit, _ ->
            implied.add(lit)
            ComponentResult.Consistent
        }
        var work = 0L
        val grant = ExecutionControl(Cancellation { work >= 64L }, WorkMeter { work += it })

        val result = graph.propagate(trail, values, levels, session, grant, imply)

        assertIs<ComponentResult.Consistent>(result)
        assertContentEquals(intArrayOf(Lit.negate(guard)), implied.toIntArray())
    }

    @Test
    fun `one-way order-preserving tight edges between components preserve the checked disequality prefix`() {
        fun measureEdgeWork(unrelatedDisequalities: Int): Long {
            val edgeCount = 32
            val edges = List(edgeCount) { i ->
                RealDifferenceEdge(i + 3, i + 2, BigFraction.ZERO, guard = Lit.make(i, true))
            }
            val disequalities = List(unrelatedDisequalities) { i ->
                RealDifferenceDisequality(0, 1, BigFraction.ofLong(i + 1L))
            }
            val fragment = RealDifferenceFragment(edges, disequalities)
            val graph = assertNotNull(DifferencePropagation.prepare(fragment, edgeCount, ExecutionControl.Never))
            val session = startedSession(edgeCount)
            val trail = IntArrayList()
            val values = IntArray(edgeCount) { LIRA_UNASSIGNED }
            val levels = IntArray(edgeCount) { it + 1 }
            assertIs<ComponentResult.Consistent>(
                graph.propagate(trail, values, levels, session, ExecutionControl.Never, null),
            )
            var work = 0L
            val metered = ExecutionControl(accounting = WorkMeter { work += it })
            for (variable in 0 until edgeCount) {
                trail.add(variable)
                values[variable] = LIRA_TRUE
                assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, metered, null))
            }
            return work
        }

        assertEquals(measureEdgeWork(unrelatedDisequalities = 1), measureEdgeWork(unrelatedDisequalities = 256))
    }

    @Test
    fun `closing a cycle after an order-preserving tight edge refutes disequality and enables guard implication`() {
        val forwardGuard = Lit.make(0, true)
        val openGuard = Lit.make(1, true)
        val closeGuard = Lit.make(2, true)
        val fragment = RealDifferenceFragment(
            listOf(
                RealDifferenceEdge(3, 2, BigFraction.ZERO, guard = forwardGuard),
                RealDifferenceEdge(2, 3, BigFraction.MINUS_ONE, guard = openGuard),
                RealDifferenceEdge(2, 3, BigFraction.ZERO, guard = closeGuard),
            ),
            listOf(
                RealDifferenceDisequality(0, 1, BigFraction.ONE),
                RealDifferenceDisequality(2, 3, BigFraction.ZERO),
            ),
        )
        val graph = assertNotNull(DifferencePropagation.prepare(fragment, 3, ExecutionControl.Never))
        val session = startedSession(3)
        val trail = IntArrayList()
        val values = IntArray(3) { LIRA_UNASSIGNED }
        val levels = intArrayOf(1, 1, 2)
        val implied = IntArrayList()
        val imply: (Int, SearchExplanation) -> ComponentResult = { lit, _ ->
            implied.add(lit)
            ComponentResult.Consistent
        }
        assertIs<ComponentResult.Consistent>(
            graph.propagate(trail, values, levels, session, ExecutionControl.Never, imply),
        )
        assertEquals(0, implied.size)

        assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(forwardGuard)))
        trail.add(0)
        values[0] = LIRA_TRUE
        assertIs<ComponentResult.Consistent>(
            graph.propagate(trail, values, levels, session, ExecutionControl.Never, imply),
        )
        assertContentEquals(intArrayOf(Lit.negate(openGuard)), implied.toIntArray())

        trail.add(2)
        values[2] = LIRA_TRUE
        val conflict = assertIs<ComponentResult.Conflict>(
            graph.propagate(trail, values, levels, session, ExecutionControl.Never, null),
        )
        assertContentEquals(
            intArrayOf(Lit.negate(forwardGuard), Lit.negate(closeGuard)),
            assertNotNull(conflict.explanation).literals.sortedArray(),
        )
    }

    @Test
    fun `short grants finish active disequality conflict path search across single and dual sink fanouts`() {
        for (bothEndpoints in listOf(false, true)) {
            val sinkCount = if (bothEndpoints) 512 else 1024
            val diseqGuard = Lit.make(0, true)
            val edges = buildList {
                add(RealDifferenceEdge(0, 1, BigFraction.ZERO))
                add(RealDifferenceEdge(1, 0, BigFraction.ZERO))
                for (i in 0 until sinkCount) {
                    add(RealDifferenceEdge(1, i + 2, BigFraction.ZERO))
                    if (bothEndpoints) add(RealDifferenceEdge(0, sinkCount + i + 2, BigFraction.ZERO))
                }
            }
            val fragment = RealDifferenceFragment(
                edges,
                listOf(
                    RealDifferenceDisequality(0, 1, BigFraction.ONE),
                    RealDifferenceDisequality(0, 1, BigFraction.ZERO, guard = diseqGuard),
                ),
            )
            val graph = assertNotNull(DifferencePropagation.prepare(fragment, 1, ExecutionControl.Never))
            val session = startedSession(1)
            val trail = IntArrayList().apply { add(0) }
            val values = intArrayOf(LIRA_UNASSIGNED)
            val levels = intArrayOf(1)
            assertIs<ComponentResult.Consistent>(
                graph.propagate(IntArrayList(), values, levels, session, ExecutionControl.Never, null),
            )
            values[0] = LIRA_TRUE

            var result: ComponentResult = ComponentResult.Indeterminate
            var calls = 0
            while (result is ComponentResult.Indeterminate && calls < 64) {
                var work = 0L
                val grant = ExecutionControl(Cancellation { work >= 256L }, WorkMeter { work += it })
                calls++
                result = graph.propagate(trail, values, levels, session, grant, null)
            }

            val conflict = assertIs<ComponentResult.Conflict>(result)
            assertTrue(calls > 1)
            assertContentEquals(intArrayOf(Lit.negate(diseqGuard)), assertNotNull(conflict.explanation).literals)
        }
    }

    @Test
    fun `closing zero-weight cycles skips unrelated disequalities outside merged components`() {
        fun measureCycleWork(unrelatedDisequalities: Int): Long {
            val pairs = 32
            val edges = buildList(1 + pairs * 3) {
                add(RealDifferenceEdge(0, 1, BigFraction.ONE))
                for (i in 0 until pairs) {
                    val a = 2 + i * 2
                    val b = a + 1
                    add(RealDifferenceEdge(1, a, BigFraction.ONE))
                    add(RealDifferenceEdge(a, b, BigFraction.ZERO))
                    add(RealDifferenceEdge(b, a, BigFraction.ZERO, guard = Lit.make(i, true)))
                }
            }
            val disequalities = List(unrelatedDisequalities) { i ->
                RealDifferenceDisequality(0, 1, BigFraction.ofLong(i + 1L))
            }
            val fragment = RealDifferenceFragment(edges, disequalities)
            val graph = assertNotNull(DifferencePropagation.prepare(fragment, pairs, ExecutionControl.Never))
            val session = startedSession(pairs)
            val trail = IntArrayList()
            val values = IntArray(pairs) { LIRA_UNASSIGNED }
            val levels = IntArray(pairs) { it + 1 }
            assertIs<ComponentResult.Consistent>(
                graph.propagate(trail, values, levels, session, ExecutionControl.Never, null),
            )
            var work = 0L
            val metered = ExecutionControl(accounting = WorkMeter { work += it })
            for (variable in 0 until pairs) {
                trail.add(variable)
                values[variable] = LIRA_TRUE
                assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, metered, null))
            }
            return work
        }

        assertEquals(measureCycleWork(unrelatedDisequalities = 1), measureCycleWork(unrelatedDisequalities = 1024))
    }

    @Test
    fun `closing a cycle refutes checked disequalities on the merged component across retract`() {
        val closeA = Lit.make(0, true)
        val closeB = Lit.make(1, true)
        val fragment = RealDifferenceFragment(
            listOf(
                RealDifferenceEdge(0, 1, BigFraction.ONE),
                RealDifferenceEdge(1, 2, BigFraction.ONE),
                RealDifferenceEdge(2, 3, BigFraction.ZERO),
                RealDifferenceEdge(3, 2, BigFraction.ZERO, guard = closeA),
                RealDifferenceEdge(1, 4, BigFraction.ONE),
                RealDifferenceEdge(4, 5, BigFraction.ZERO),
                RealDifferenceEdge(5, 4, BigFraction.ZERO, guard = closeB),
            ),
            listOf(
                RealDifferenceDisequality(0, 1, BigFraction.ONE),
                RealDifferenceDisequality(2, 3, BigFraction.ZERO),
                RealDifferenceDisequality(4, 5, BigFraction.ZERO),
            ),
        )
        val graph = assertNotNull(DifferencePropagation.prepare(fragment, 2, ExecutionControl.Never))
        val session = startedSession(2)
        val trail = IntArrayList()
        val values = IntArray(2) { LIRA_UNASSIGNED }
        val levels = intArrayOf(1, 1)
        val unlimited = ExecutionControl.Never
        assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, unlimited, null))

        trail.add(0)
        values[0] = LIRA_TRUE
        val firstConflict = assertIs<ComponentResult.Conflict>(
            graph.propagate(trail, values, levels, session, unlimited, null),
        )
        assertContentEquals(intArrayOf(Lit.negate(closeA)), assertNotNull(firstConflict.explanation).literals)

        graph.retract(0, 0)
        trail.clear()
        values.fill(LIRA_UNASSIGNED)
        trail.add(1)
        values[1] = LIRA_TRUE
        val secondConflict = assertIs<ComponentResult.Conflict>(
            graph.propagate(trail, values, levels, session, unlimited, null),
        )
        assertContentEquals(intArrayOf(Lit.negate(closeB)), assertNotNull(secondConflict.explanation).literals)
    }

    @Test
    fun `short work grants resume scoped rechecks across a merged component disequality chain`() {
        val chainLength = 256
        val closeGuard = Lit.make(0, true)
        val disequalities = buildList(chainLength + 2) {
            add(RealDifferenceDisequality(2, 3, BigFraction.ZERO))
            for (i in 1..chainLength) {
                add(RealDifferenceDisequality(2, 3, BigFraction.ofLong(i.toLong())))
            }
            add(RealDifferenceDisequality(0, 1, BigFraction.ONE))
        }
        val fragment = RealDifferenceFragment(
            listOf(
                RealDifferenceEdge(0, 1, BigFraction.ONE),
                RealDifferenceEdge(1, 2, BigFraction.ONE),
                RealDifferenceEdge(2, 3, BigFraction.ZERO),
                RealDifferenceEdge(3, 2, BigFraction.ZERO, guard = closeGuard),
            ),
            disequalities,
        )
        val graph = assertNotNull(DifferencePropagation.prepare(fragment, 1, ExecutionControl.Never))
        val session = startedSession(1)
        val trail = IntArrayList()
        val values = IntArray(1) { LIRA_UNASSIGNED }
        val levels = intArrayOf(1)
        assertIs<ComponentResult.Consistent>(
            graph.propagate(trail, values, levels, session, ExecutionControl.Never, null),
        )

        trail.add(0)
        values[0] = LIRA_TRUE
        var result: ComponentResult = ComponentResult.Indeterminate
        var calls = 0
        while (result is ComponentResult.Indeterminate && calls < 64) {
            var work = 0L
            val grant = ExecutionControl(Cancellation { work >= 32L }, WorkMeter { work += it })
            calls++
            result = graph.propagate(trail, values, levels, session, grant, null)
        }

        val conflict = assertIs<ComponentResult.Conflict>(result)
        assertTrue(calls > 1)
        assertContentEquals(intArrayOf(Lit.negate(closeGuard)), assertNotNull(conflict.explanation).literals)
    }

    @Test
    fun `retracting a deeper level preserves an unchecked pending tight edge at a surviving level`() {
        val closeA = Lit.make(0, true)
        val closeB = Lit.make(1, true)
        val fragment = RealDifferenceFragment(
            listOf(
                RealDifferenceEdge(0, 1, BigFraction.ONE),
                RealDifferenceEdge(1, 2, BigFraction.ONE),
                RealDifferenceEdge(2, 3, BigFraction.ZERO),
                RealDifferenceEdge(3, 2, BigFraction.ZERO, guard = closeA),
                RealDifferenceEdge(1, 4, BigFraction.ONE),
                RealDifferenceEdge(4, 5, BigFraction.ZERO),
                RealDifferenceEdge(5, 4, BigFraction.ZERO, guard = closeB),
            ),
            listOf(
                RealDifferenceDisequality(0, 1, BigFraction.ONE),
                RealDifferenceDisequality(2, 3, BigFraction.ZERO),
            ),
        )
        val graph = assertNotNull(DifferencePropagation.prepare(fragment, 2, ExecutionControl.Never))
        val session = startedSession(2)
        val trail = IntArrayList()
        val values = IntArray(2) { LIRA_UNASSIGNED }
        val levels = intArrayOf(1, 2)
        val unlimited = ExecutionControl.Never
        assertIs<ComponentResult.Consistent>(graph.propagate(trail, values, levels, session, unlimited, null))

        trail.add(0)
        values[0] = LIRA_TRUE
        trail.add(1)
        values[1] = LIRA_TRUE
        var work = 0L
        val tightGrant = ExecutionControl(Cancellation { work >= 4L }, WorkMeter { work += it })
        assertIs<ComponentResult.Indeterminate>(graph.propagate(trail, values, levels, session, tightGrant, null))

        graph.retract(1, 1)
        trail.truncateTo(1)
        values[1] = LIRA_UNASSIGNED
        val conflict = assertIs<ComponentResult.Conflict>(
            graph.propagate(trail, values, levels, session, unlimited, null),
        )
        assertContentEquals(intArrayOf(Lit.negate(closeA)), assertNotNull(conflict.explanation).literals)
    }

    @Test
    fun `real difference guard sweep should bound open buckets per pass and resume from its cursor`() {
        val numTargets = DIFFERENCE_GUARD_HEAD_SWEEP_BUDGET + 10
        val numReals = numTargets + 1
        val factors = ArrayList<Linear>()
        for (i in 0 until numTargets) {
            factors += exactReifiedDiff(Lit.make(i, true), i, numTargets, LinearOp.LE, BigFraction.ofLong(5L))
        }
        val violatedBool = numTargets
        factors += realRow(intArrayOf(numTargets, numTargets - 1), doubleArrayOf(1.0, -1.0), LinearOp.LE, -1.0)
        factors += exactReifiedDiff(
            Lit.make(violatedBool, true), numTargets - 1, numTargets, LinearOp.LE, BigFraction.ZERO,
        )
        val numBools = numTargets + 2
        val model = Problem(
            numBoolVars = numBools,
            intBounds = openBounds(0),
            numRealVars = numReals,
            realLower = DoubleArray(numReals) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(numReals) { Double.POSITIVE_INFINITY },
            factors = factors.toTypedArray(),
        )
        assertNotNull(prepareExactLiraSource(model, ExecutionControl.Never)).open().use { component ->
            val session = startedSession(numBools, component)

            assertEquals(null, session.boolValue(violatedBool))

            assertIs<ComponentResult.Consistent>(session.push(SearchDecision.Bool(Lit.make(0, true))))
            assertEquals(false, session.boolValue(violatedBool))
        }
    }

    @Test
    fun `one real difference guard sweep should imply violated guards across distinct target buckets`() {
        val multiCount = 8
        val edges = ArrayList<RealDifferenceEdge>()
        for (i in 0 until multiCount) {
            edges += RealDifferenceEdge(multiCount, i, BigFraction.MINUS_ONE)
            edges += RealDifferenceEdge(i, multiCount, BigFraction.ZERO, guard = Lit.make(i, true))
        }
        val fragment = RealDifferenceFragment(edges)
        val prop = assertNotNull(
            DifferencePropagation.prepare(fragment, multiCount, ExecutionControl.Never),
        )
        val session = startedSession(multiCount)
        val trail = IntArrayList()
        val bools = IntArray(multiCount) { LIRA_UNASSIGNED }
        val levels = IntArray(multiCount) { -1 }
        val impliedLits = ArrayList<Int>()
        val singlePass = prop.propagate(trail, bools, levels, session, ExecutionControl.Never, imply = { lit, reason ->
            impliedLits += lit
            val v = Lit.variable(lit)
            bools[v] = if (Lit.isPositive(lit)) LIRA_TRUE else 0
            levels[v] = 0
            trail.add(v)
            session.imply(lit, reason)
        })
        assertIs<ComponentResult.Consistent>(singlePass)
        assertEquals(multiCount, impliedLits.size)
        for (i in 0 until multiCount) {
            assertEquals(false, session.boolValue(i))
        }
    }

    private fun exactReifiedDiff(
        activator: Int,
        a: Int,
        b: Int,
        op: LinearOp,
        bound: BigFraction,
    ): Linear = Linear.exact(
        intArrayOf(Term.ofRealVar(a), Term.ofRealVar(b)),
        listOf(BigFraction.ONE, BigFraction.MINUS_ONE),
        op,
        bound,
        reification = Linear.Reification.EQUIVALENT,
        activatorLit = activator,
    )
}
