package com.eignex.klause.backtrack

import com.eignex.klause.boolProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.resources.THEORY_WORK_PER_NODE
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.MeteredSearchComponent
import com.eignex.klause.solver.search.branchWith
import com.eignex.klause.solver.search.leafCheck
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class FiniteTraversalTest {

    private class FakeMeteredComponent(var work: Long = 0L) : MeteredSearchComponent {
        override val nativeWork: Long get() = work
    }

    private fun newTraversal(): FiniteTraversal {
        val baked = boolProblem(1).bake()
        return FiniteTraversal(baked, BacktrackParams(), PropagationSession(baked))
    }

    @Test
    fun `component work should stay zero before open and with no metered components`() {
        val traversal = newTraversal()
        assertEquals(0L, traversal.componentWork())
        assertFalse(traversal.hasMeteredComponents)

        traversal.open(
            listOf(traversal.cp, leafCheck { ComponentCheck.Feasible }),
            branchWith { null },
            rebindable = false,
        )

        assertEquals(0L, traversal.componentWork())
        assertFalse(traversal.hasMeteredComponents)
    }

    @Test
    fun `component work should track a single metered component`() {
        val traversal = newTraversal()
        val metered = FakeMeteredComponent(17L)

        traversal.open(
            listOf(traversal.cp, leafCheck { ComponentCheck.Feasible }, metered),
            branchWith { null },
            rebindable = false,
        )

        assertTrue(traversal.hasMeteredComponents)
        assertEquals(17L, traversal.componentWork())
        metered.work = Long.MAX_VALUE
        assertEquals(Long.MAX_VALUE, traversal.componentWork())
    }

    @Test
    fun `component work should sum across multiple metered components`() {
        val traversal = newTraversal()
        val first = FakeMeteredComponent(10L)
        val second = FakeMeteredComponent(25L)
        val third = FakeMeteredComponent(7L)

        traversal.open(
            listOf(traversal.cp, first, leafCheck { ComponentCheck.Feasible }, second, third),
            branchWith { null },
            rebindable = false,
        )

        assertTrue(traversal.hasMeteredComponents)
        assertEquals(42L, traversal.componentWork())
        second.work = 100L
        assertEquals(117L, traversal.componentWork())
    }

    @Test
    fun `component work should saturate when multiple metered components overflow`() {
        val traversal = newTraversal()
        val first = FakeMeteredComponent(Long.MAX_VALUE - 5L)
        val second = FakeMeteredComponent(10L)
        val third = FakeMeteredComponent(3L)

        traversal.open(listOf(traversal.cp, first, second, third), branchWith { null }, rebindable = false)

        assertEquals(Long.MAX_VALUE, traversal.componentWork())
    }

    @Test
    fun `reopening with no metered components should clear previous metering`() {
        val traversal = newTraversal()
        traversal.open(listOf(traversal.cp, FakeMeteredComponent(19L)), branchWith { null }, rebindable = false)
        assertEquals(19L, traversal.componentWork())

        traversal.open(listOf(traversal.cp), branchWith { null }, rebindable = false)

        assertFalse(traversal.hasMeteredComponents)
        assertEquals(0L, traversal.componentWork())
    }

    @Test
    fun `resumable satisfaction should pause a work-bounded slice when metered component work exceeds it`() {
        val baked = boolProblem(1).bake()
        val solver = BacktrackSolver(baked)
        val control = ResumableSatisfaction(
            solver,
            BacktrackParams(componentFactory = { listOf(leafCheck { ComponentCheck.Feasible }) }),
        )
        try {
            assertIs<SolveResult.Sat>(control.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 4L))
        } finally {
            control.close()
        }

        val metered = FakeMeteredComponent(5L * THEORY_WORK_PER_NODE)
        val search = ResumableSatisfaction(
            solver,
            BacktrackParams(componentFactory = { listOf(metered) }),
        )
        try {
            assertNull(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 4L))
            assertIs<SolveResult.Sat>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 4L))
        } finally {
            search.close()
        }
    }
}
