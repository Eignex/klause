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

class LpChildOutcomeCensusTest {
    @Test
    fun `chronological exit preserves the frame for the other child`() {
        val scope = scope()
        val lower = SearchDecision.IntAtMost(0, 2)
        val upper = SearchDecision.IntAtLeast(0, 3)
        val events = ArrayList<String>()
        var trailDecision: SearchDecision = lower
        var work = 100L
        val census = LpChildOutcomeCensus(events::add, { level -> trailDecision.takeIf { level == 2 } }, { work })

        census.nominate(12, 2, 2.5, 20.0, lower, upper, scope)
        census.commit(lower, 2)
        census.beginNode(2, 20.0)
        census.optimum(scope.relaxation)
        work += 8
        census.retract(1, "chronological")
        trailDecision = upper
        census.commit(upper, 2)
        census.beginNode(2, 20.0)
        census.optimum(scope.relaxation)
        work += 7
        census.incumbent(17.0)
        work += 1
        census.retract(1, "chronological")

        assertEquals(listOf(
            "outcome-census end id=0 side=lower work=108 exit=chronological cutoff=20.0 scope=matched " +
                "firstWork=-1 objective=NaN publication=-1",
            "outcome-census end id=0 side=upper work=116 exit=chronological cutoff=20.0 scope=matched " +
                "firstWork=7 objective=17.0 publication=0",
        ), events.filter { it.startsWith("outcome-census end ") })
    }

    @Test
    fun `a backjump censors the child and discards the frame`() {
        val lower = SearchDecision.IntAtMost(0, 2)
        val upper = SearchDecision.IntAtLeast(0, 3)
        val events = ArrayList<String>()
        val census = LpChildOutcomeCensus(events::add, { lower }, { 100L })

        census.nominate(12, 2, 2.5, 20.0, lower, upper, scope())
        census.commit(lower, 2)
        census.retract(1, "backjump")
        census.commit(upper, 2)

        assertEquals(listOf(
            "outcome-census start id=0 side=lower work=100",
            "outcome-census end id=0 side=lower work=100 exit=backjump cutoff=NaN scope=unobserved " +
                "firstWork=-1 objective=NaN publication=-1",
        ), events.drop(1))
    }

    private fun scope(): LpChildOutcomeCensus.Scope {
        val builder = LpBuilder()
        builder.addVar(0, 10, cost = 1L)
        val trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        val relaxation = LpRelaxation(assertNotNull(trail.state.ownerWorkingModel()), intArrayOf(0),
            booleanArrayOf(false), 0L, intArrayOf(0), IntArray(0))
        return LpChildOutcomeCensus.Scope(relaxation, trail.state)
    }
}
