package com.eignex.klause.theory.qflra

import com.eignex.klause.arithmetic.difference.RealDifferenceDisequality
import com.eignex.klause.arithmetic.difference.RealDifferenceEdge
import com.eignex.klause.arithmetic.difference.RealDifferenceFragment
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.startedSession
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
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class DifferenceGuardsTest {
    private class GuardHarness(fragment: RealDifferenceFragment, numBools: Int) {
        val graph = assertNotNull(DifferencePropagation.prepare(fragment, numBools, ExecutionControl.Never))
        val session = startedSession(numBools)
        val trail = IntArrayList()
        val values = IntArray(numBools) { LIRA_UNASSIGNED }
        val levels = IntArray(numBools) { 1 }
        val implied = IntArrayList()
        val imply: (Int, SearchExplanation) -> ComponentResult = { lit, _ ->
            implied.add(lit)
            ComponentResult.Consistent
        }

        init {
            assertIs<ComponentResult.Consistent>(
                graph.propagate(trail, values, levels, session, ExecutionControl.Never, null),
            )
        }

        fun runGrants(grantUnits: Long, maxCalls: Int): Pair<ComponentResult, Int> {
            var result: ComponentResult = ComponentResult.Indeterminate
            var calls = 0
            while (result is ComponentResult.Indeterminate && calls < maxCalls) {
                var work = 0L
                val grant = ExecutionControl(Cancellation { work >= grantUnits }, WorkMeter { work += it })
                calls++
                result = graph.propagate(trail, values, levels, session, grant, imply)
            }
            return result to calls
        }
    }

    @Test
    fun `short grants resume a wide open edge bucket and imply the final contradicted guard`() {
        val guardCount = 1024
        val edges = buildList(guardCount + 2) {
            add(RealDifferenceEdge(0, 1, BigFraction.ZERO))
            add(RealDifferenceEdge(1, 0, BigFraction.ZERO))
            for (i in 0 until guardCount - 1) {
                add(RealDifferenceEdge(0, 1, BigFraction.ONE, guard = Lit.make(i, true)))
            }
            add(RealDifferenceEdge(0, 1, BigFraction.MINUS_ONE, guard = Lit.make(guardCount - 1, true)))
        }
        val harness = GuardHarness(RealDifferenceFragment(edges), guardCount)

        val (result, calls) = harness.runGrants(grantUnits = 256L, maxCalls = 64)

        assertIs<ComponentResult.Consistent>(result)
        assertTrue(calls > 1)
        assertContentEquals(intArrayOf(Lit.make(guardCount - 1, false)), harness.implied.toIntArray())
    }

    @Test
    fun `short grants resume a wide guarded disequality sweep and imply the final contradicted guard`() {
        val guardCount = 1024
        val edges = listOf(
            RealDifferenceEdge(0, 1, BigFraction.ZERO),
            RealDifferenceEdge(1, 0, BigFraction.ZERO),
        )
        val disequalities = List(guardCount) { i ->
            val bound = if (i == guardCount - 1) BigFraction.ZERO else BigFraction.ofLong(i + 1L)
            RealDifferenceDisequality(0, 1, bound, guard = Lit.make(i, true))
        }
        val harness = GuardHarness(RealDifferenceFragment(edges, disequalities), guardCount)

        val (result, calls) = harness.runGrants(grantUnits = 256L, maxCalls = 64)

        assertIs<ComponentResult.Consistent>(result)
        assertTrue(calls > 1)
        assertContentEquals(intArrayOf(Lit.make(guardCount - 1, false)), harness.implied.toIntArray())
    }

    @Test
    fun `short grants resume a wide violated edge bucket without duplicating implications`() {
        val guardCount = 1024
        val edges = buildList(guardCount + 2) {
            add(RealDifferenceEdge(0, 1, BigFraction.ZERO))
            add(RealDifferenceEdge(1, 0, BigFraction.ZERO))
            add(RealDifferenceEdge(0, 1, BigFraction.MINUS_ONE, guard = Lit.make(0, true)))
            for (i in 1 until guardCount - 1) {
                add(RealDifferenceEdge(2, 1, BigFraction.MINUS_ONE, guard = Lit.make(i, true)))
            }
            add(RealDifferenceEdge(0, 1, BigFraction.MINUS_ONE, guard = Lit.make(guardCount - 1, true)))
        }
        val harness = GuardHarness(RealDifferenceFragment(edges), guardCount)

        val (result, calls) = harness.runGrants(grantUnits = 256L, maxCalls = 64)

        assertIs<ComponentResult.Consistent>(result)
        assertTrue(calls > 1)
        assertContentEquals(
            intArrayOf(Lit.make(0, false), Lit.make(guardCount - 1, false)),
            harness.implied.toIntArray(),
        )
    }

    @Test
    fun `short grants resume shortest path search across a wide active fanout`() {
        val fanout = 256
        val targetNode = fanout + 1
        val guard = Lit.make(0, true)
        val edges = buildList(fanout + 2) {
            // Activated first so it sits at the tail of node 0's active adjacency list behind the fanout edges.
            add(RealDifferenceEdge(0, targetNode, BigFraction.ZERO))
            for (i in 1..fanout) {
                add(RealDifferenceEdge(0, i, BigFraction.ONE))
            }
            add(RealDifferenceEdge(targetNode, 0, BigFraction.ofLong(-2L), guard = guard))
        }
        val harness = GuardHarness(RealDifferenceFragment(edges), 1)

        val (result, calls) = harness.runGrants(grantUnits = 64L, maxCalls = 32)

        assertIs<ComponentResult.Consistent>(result)
        assertTrue(calls > 1)
        assertContentEquals(intArrayOf(Lit.negate(guard)), harness.implied.toIntArray())
    }

    @Test
    fun `activating a new edge after a paused bucket scan resets and checks earlier guards`() {
        val guardCount = 512
        val tightenVar = guardCount
        val edges = buildList(guardCount + 2) {
            add(RealDifferenceEdge(0, 1, BigFraction.ZERO))
            add(RealDifferenceEdge(1, 0, BigFraction.ZERO, guard = Lit.make(tightenVar, true)))
            add(RealDifferenceEdge(0, 1, BigFraction.MINUS_ONE, guard = Lit.make(0, true)))
            for (i in 1 until guardCount) {
                add(RealDifferenceEdge(0, 1, BigFraction.ONE, guard = Lit.make(i, true)))
            }
        }
        val harness = GuardHarness(RealDifferenceFragment(edges), guardCount + 1)
        val (paused, _) = harness.runGrants(grantUnits = 128L, maxCalls = 1)
        assertIs<ComponentResult.Indeterminate>(paused)
        assertContentEquals(intArrayOf(), harness.implied.toIntArray())

        assertIs<ComponentResult.Consistent>(
            harness.session.push(SearchDecision.Bool(Lit.make(tightenVar, true))),
        )
        harness.trail.add(tightenVar)
        harness.values[tightenVar] = LIRA_TRUE

        val (result, _) = harness.runGrants(grantUnits = 256L, maxCalls = 16)

        assertIs<ComponentResult.Consistent>(result)
        assertContentEquals(intArrayOf(Lit.make(0, false)), harness.implied.toIntArray())
    }

    @Test
    fun `retracting after a paused disequality scan resets and checks unassigned earlier guards`() {
        val guardCount = 512
        val edges = listOf(
            RealDifferenceEdge(0, 1, BigFraction.ZERO),
            RealDifferenceEdge(1, 0, BigFraction.ZERO),
        )
        val disequalities = buildList(guardCount) {
            add(RealDifferenceDisequality(0, 1, BigFraction.ZERO, guard = Lit.make(0, true)))
            for (i in 1 until guardCount) {
                add(RealDifferenceDisequality(0, 1, BigFraction.ofLong(i.toLong()), guard = Lit.make(i, true)))
            }
        }
        val harness = GuardHarness(RealDifferenceFragment(edges, disequalities), guardCount)
        assertIs<ComponentResult.Consistent>(harness.session.push(SearchDecision.Bool(Lit.make(0, false))))
        harness.trail.add(0)
        harness.values[0] = 0
        val (paused, _) = harness.runGrants(grantUnits = 128L, maxCalls = 1)
        assertIs<ComponentResult.Indeterminate>(paused)
        assertContentEquals(intArrayOf(), harness.implied.toIntArray())

        harness.session.popTo(0)
        harness.graph.retract(0, 0)
        harness.trail.clear()
        harness.values[0] = LIRA_UNASSIGNED

        val (result, _) = harness.runGrants(grantUnits = 256L, maxCalls = 16)

        assertIs<ComponentResult.Consistent>(result)
        assertContentEquals(intArrayOf(Lit.make(0, false)), harness.implied.toIntArray())
    }
}
