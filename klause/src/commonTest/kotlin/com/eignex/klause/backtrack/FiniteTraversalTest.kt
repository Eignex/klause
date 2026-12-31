package com.eignex.klause.backtrack

import com.eignex.klause.boolProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.resources.THEORY_WORK_PER_NODE
import com.eignex.klause.solver.search.MeteredSearchComponent
import com.eignex.klause.solver.search.SearchBrancher
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class FiniteTraversalTest {

    private class FakeMeteredComponent(var work: Long = 0L) : MeteredSearchComponent {
        override val nativeWork: Long get() = work
    }

    private class PlainComponent : SearchComponent

    private object EmptyBrancher : SearchBrancher {
        override fun nextBranch(context: SearchContext): List<SearchDecision>? = null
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

        traversal.open(listOf(traversal.cp, PlainComponent()), EmptyBrancher, rebindable = false)

        assertEquals(0L, traversal.componentWork())
        assertFalse(traversal.hasMeteredComponents)
    }

    @Test
    fun `component work should track a single metered component`() {
        val traversal = newTraversal()
        val metered = FakeMeteredComponent(17L)

        traversal.open(listOf(traversal.cp, PlainComponent(), metered), EmptyBrancher, rebindable = false)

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
            listOf(traversal.cp, first, PlainComponent(), second, third),
            EmptyBrancher,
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

        traversal.open(listOf(traversal.cp, first, second, third), EmptyBrancher, rebindable = false)

        assertEquals(Long.MAX_VALUE, traversal.componentWork())
    }

    @Test
    fun `reopening with no metered components should clear previous metering`() {
        val traversal = newTraversal()
        traversal.open(listOf(traversal.cp, FakeMeteredComponent(19L)), EmptyBrancher, rebindable = false)
        assertEquals(19L, traversal.componentWork())

        traversal.open(listOf(traversal.cp), EmptyBrancher, rebindable = false)

        assertFalse(traversal.hasMeteredComponents)
        assertEquals(0L, traversal.componentWork())
    }

    @Test
    fun `resumable satisfaction should charge work from component factory metered components`() {
        val baked = boolProblem(1).bake()
        val metered = FakeMeteredComponent(2L * THEORY_WORK_PER_NODE)
        val solver = BacktrackSolver(baked)
        val search = ResumableSatisfaction(
            solver,
            BacktrackParams(componentFactory = { listOf(metered) }),
        )
        try {
            assertEquals(2L, search.work)
            metered.work = 5L * THEORY_WORK_PER_NODE
            assertEquals(5L, search.work)
        } finally {
            search.close()
        }
    }
}
