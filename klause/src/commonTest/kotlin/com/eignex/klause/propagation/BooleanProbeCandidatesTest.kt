package com.eignex.klause.propagation

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class BooleanProbeCandidatesTest {
    @Test
    fun `both polarities should retain their own edges when other literals are unprobed`() {
        val problem = boolProblem(
            32,
            Clause(intArrayOf(Lit.make(3, false), Lit.make(8, true))),
            Clause(intArrayOf(Lit.make(3, false), Lit.make(6, false))),
            Clause(intArrayOf(Lit.make(3, true), Lit.make(5, true))),
        )

        val graph = problem.propagatedImplicationGraph(1)

        assertContentEquals(intArrayOf(Lit.make(6, false), Lit.make(8, true)), graph[Lit.make(3, true)])
        assertContentEquals(intArrayOf(Lit.make(5, true)), graph[Lit.make(3, false)])
        assertTrue(graph[Lit.make(8, false)].isEmpty())
    }

    @Test
    fun `unused columns should not construct a probe root`() {
        val source = Problem(16, 0, emptyArray(), emptyList())
        for (problem in listOf(source, source.bake())) {
            val budget = PresolveBudget(Long.MAX_VALUE)

            val graph = problem.propagatedImplicationGraph(4, budget.orSpent(ExecutionControl.Never))

            assertTrue(graph.all { it.isEmpty() })
            assertEquals(0L, budget.rootConstructionEntries)
        }
    }

    @Test
    fun `unused and root fixed columns should leave the cap for live candidates`() {
        val source = boolProblem(
            8,
            Clause(intArrayOf(Lit.make(4, true))),
            Clause(intArrayOf(Lit.make(4, false), Lit.make(5, true))),
            Clause(intArrayOf(Lit.make(6, false), Lit.make(7, true))),
        )
        for (problem in listOf(source, source.bake())) {
            val graph = problem.propagatedImplicationGraph(1)

            assertTrue(graph[Lit.make(4, true)].isEmpty())
            assertTrue(graph[Lit.make(5, true)].isEmpty())
            assertTrue(Lit.make(7, true) in graph[Lit.make(6, true)])
        }
    }

    @Test
    fun `sweep stops at first candidate when native root admission is declined`() {
        val count = 128
        val clauses = Array(count) { i ->
            Clause(intArrayOf(Lit.make(i, false), Lit.make((i + 1) % count, true)))
        }
        val problem = boolProblem(count, *clauses)
        val candidates = IntArray(count) { it }
        var callbacks = 0

        val finished = problem.sweepBooleanProbes(
            candidates = candidates,
            cancellation = PresolveBudget(1).orSpent(ExecutionControl.Never),
            afterPositive = { _, _ ->
                callbacks++
                true
            },
            afterNegative = { _, _, _ -> callbacks++ },
        )

        assertEquals(0, finished)
        assertEquals(0, callbacks)
    }
}
