package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.LpBoundTrail
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.search.SearchDecision
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull

class LpSiblingDecisionTraceTest {
    @Test
    fun `assertions stay with their own nominated frame across restarts`() {
        val builder = LpBuilder()
        builder.addVar(0, 10, cost = 1L)
        val trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        val relaxation = LpRelaxation(assertNotNull(trail.state.ownerWorkingModel()), intArrayOf(0),
            booleanArrayOf(false), 0L, intArrayOf(0), IntArray(0))
        val events = ArrayList<String>()
        val trace = LpSiblingDecisionTrace(events::add, tracePrefix = true)
        val forecast = LpDirectionalHistory.SiblingForecast(10.0, 4.0, 1.0, 5, 5.0, 2.0, 10)
        val firstUp = SearchDecision.IntAtLeast(0, 3)
        val secondUp = SearchDecision.IntAtLeast(0, 3)
        fun parent(stamp: Int) = LpSiblingDecisionTrace.Parent(stamp, 0, 2.5, relaxation, trail.state, 20.0, forecast)

        trace.nominate(parent(12), listOf(firstUp, SearchDecision.IntAtMost(0, 2)), 1, applied = true)
        trace.assertion(firstUp, "assertion-conflict")
        trace.restart()
        trace.nominate(parent(24), listOf(secondUp, SearchDecision.IntAtMost(0, 2)), 1, applied = true)
        trace.assertion(secondUp, "committed")
        trace.assertion(SearchDecision.IntAtLeast(0, 3), "attempted")

        assertEquals(listOf(
            "prefix-nomination index=0 restart=0 stamp=12",
            "prefix-assertion index=0 stamp=12 depth=1 position=first status=assertion-conflict",
            "prefix-nomination index=1 restart=1 stamp=24",
            "prefix-assertion index=1 stamp=24 depth=1 position=first status=committed",
        ), events.filter { it.startsWith("prefix-") }.map {
            if (it.startsWith("prefix-nomination")) it.substringBefore(" depth=") else it.substringBefore(" decision=")
        })
    }
}
