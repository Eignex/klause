package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.LpBoundTrail
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull

class LpCheckedDirectionalHistoryTest {
    @Test
    fun `a missing child keeps its first specific stop`() {
        val search = Fixture()
        search.openChargedChild()
        search.history.beginNode(1, 100.0)
        search.history.noteNodeStop("NODE_QUERY_FUNDING")
        search.history.noteNodeStop("LP_PATH_WITHOUT_BOUND")

        search.history.finishNode()

        assertEquals(listOf("FINITE_BOUND_CENSUS_CHILD_MISSING_NODE_QUERY_FUNDING"),
            search.events.filter { it.startsWith("FINITE_BOUND_CENSUS_CHILD_MISSING_") })
    }

    @Test
    fun `a changed child cutoff is attributed to its scope reset`() {
        val search = Fixture()
        search.openChargedChild()
        search.history.beginNode(1, 90.0)

        search.recordBound(12.0)
        search.history.finishNode()

        assertEquals(listOf("FINITE_BOUND_CENSUS_CHILD_SCOPE_CHANGED_CUTOFF"),
            search.events.filter { it.startsWith("FINITE_BOUND_CENSUS_CHILD_") })
    }

    private class Fixture {
        private val relaxation: LpRelaxation
        val events = ArrayList<String>()
        val history: LpCheckedDirectionalHistory

        init {
            val builder = LpBuilder()
            builder.addVar(0, 1, cost = 1L)
            val trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            relaxation = LpRelaxation(assertNotNull(trail.state.ownerWorkingModel()), intArrayOf(0),
                booleanArrayOf(false), 0L, intArrayOf(0), IntArray(0))
            history = LpCheckedDirectionalHistory(false, events::add, {}, { it === relaxation.model })
        }

        fun openChargedChild() {
            val decision = SearchDecision.IntAtMost(0, 0)
            history.beginNode(0, 100.0)
            recordBound(10.0)
            history.observeCensusOrder(VarRef.IntVar(0), 0.5, decision, false)
            history.recordChargedDecision(decision, ExecutionControl.Never) { 1 }
        }

        fun recordBound(bound: Double) {
            history.recordCensusScalarPoint(relaxation)
            history.record(relaxation, bound)
        }
    }
}
