package com.eignex.klause.solver.result

import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class SearchEventTest {

    @Test
    fun `local search should emit improving incumbent events while minimizing`() {
        val n = 8
        val problem = Problem(n, 0, emptyArray(), emptyList())
        val events = mutableListOf<SearchEvent>()
        val objective = LinearObjective(boolWeights = LongArray(n) { (it + 1).toLong() })
        LocalSearchSolver(problem.bake()).minimize(
            objective,
            LocalSearchParams(
                randomSeed = 1L,
                maxFlips = 128,
                onEvent = { events.add(it) },
            ),
        )
        val incumbents = events.filterIsInstance<SearchEvent.Incumbent>()
        assertTrue(incumbents.isNotEmpty(), "got $events")
        assertEquals(incumbents.map { it.objective }, incumbents.map { it.objective }.sortedDescending())
    }
}
