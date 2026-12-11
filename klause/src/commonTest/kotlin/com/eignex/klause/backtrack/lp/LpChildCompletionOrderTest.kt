package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.LpBoundTrail
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.search.SearchDecision
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LpChildCompletionOrderTest {
    @Test
    fun `two separated completion pairs prefer the upper child`() {
        val search = Fixture()
        search.recordPair(1, lowerWork = 34, upperWork = 5)
        search.recordPair(2, lowerWork = 20, upperWork = 9)

        assertTrue(search.observe(3))
    }

    @Test
    fun `an unfinished sibling provides no completion pair`() {
        val search = Fixture()
        search.recordPair(1, lowerWork = 34, upperWork = 5)
        search.observe(2)
        search.visit(search.lower, 20, chronological = true)
        search.visit(search.upper, 3, chronological = false)

        assertFalse(search.observe(3))
    }

    @Test
    fun `evidence under a looser cutoff preserves ordinary order`() {
        val search = Fixture()
        search.recordPair(1, lowerWork = 34, upperWork = 5)
        search.recordPair(2, lowerWork = 20, upperWork = 9)

        assertFalse(search.observe(3, cutoff = 19.0))
    }

    @Test
    fun `a completion pair expires after the next 256 scalar points`() {
        val search = Fixture()
        search.recordPair(1, lowerWork = 34, upperWork = 5)
        search.recordPair(2, lowerWork = 20, upperWork = 9)
        for (stamp in 3..256) search.advance(stamp)

        assertTrue(search.observe(257))
        assertFalse(search.observe(258))
    }

    @Test
    fun `restart observations report a committed opportunity without changing order`() {
        val outcomes = mutableListOf<String>()
        val search = Fixture { outcomes += it }
        search.recordPair(1, lowerWork = 34, upperWork = 5)
        search.restart()
        search.recordPair(2, lowerWork = 20, upperWork = 9)
        search.restart()

        assertFalse(search.observe(3))
        search.visit(search.lower, 10, chronological = true)

        assertEquals(1, outcomes.count { it == "PASSIVE_COMPLETION_RESTART_ONLY_COMMIT" })
        assertEquals(1, outcomes.count { it == "PASSIVE_COMPLETION_RESTART_SPLIT_0_2" })
    }

    @Test
    fun `a chronological exit without child attestation is reported separately from completion`() {
        val outcomes = mutableListOf<String>()
        val search = Fixture { outcomes += it }
        search.observe(1)

        search.visit(search.lower, 10, chronological = true, attest = false)

        assertEquals(1, outcomes.count { it == "PASSIVE_COMPLETION_CENSUS_CHRONOLOGICAL_UNATTESTED" })
        assertEquals(0, outcomes.count { it == "PASSIVE_COMPLETION_DIAGNOSTIC_PAIR" })
    }

    @Test
    fun `a confirmed linear prune can complete a stable sibling pair`() {
        val outcomes = mutableListOf<String>()
        val search = Fixture { outcomes += it }
        search.recordPair(1, lowerWork = 34, upperWork = 5)
        search.observe(2)
        search.visit(search.lower, 20, chronological = true)
        search.visit(search.upper, 3, chronological = true, attest = false, linearPruned = true)
        search.observe(3)

        search.visit(search.lower, 10, chronological = true)

        assertEquals(1, outcomes.count { it == "PASSIVE_COMPLETION_CENSUS_LINEAR_SUPPORTED_COMMIT" })
    }

    @Test
    fun `a mature ordinary commitment reports both prior work pairs`() {
        val outcomes = mutableListOf<String>()
        val search = Fixture { outcomes += it }
        search.recordPair(1, lowerWork = 34, upperWork = 5)
        search.recordPair(2, lowerWork = 20, upperWork = 9)
        search.observe(3)

        assertTrue(outcomes.none { it.startsWith("PASSIVE_COMPLETION_CENSUS_WORK_FRAME") })

        search.visit(search.lower, 10, chronological = true)

        assertEquals(1, outcomes.count { it == "PASSIVE_COMPLETION_CENSUS_WORK_FRAME_0_2_34_5_20_9" })
    }

    private class Fixture(observeRestart: ((String) -> Unit)? = null) {
        private val relaxation: LpRelaxation
        private val trail: LpBoundTrail
        val lower = SearchDecision.IntAtMost(0, 2)
        val upper = SearchDecision.IntAtLeast(0, 3)
        private var work = 0L
        private var active: SearchDecision? = null
        private val order = LpChildCompletionOrder({}, { work }, { active }, observeRestart) { trail.state }

        init {
            val builder = LpBuilder()
            builder.addVar(0, 10, cost = 1L)
            trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
            relaxation = LpRelaxation(assertNotNull(trail.state.ownerWorkingModel()), intArrayOf(0),
                booleanArrayOf(false), 0L, intArrayOf(0), IntArray(0))
        }

        fun advance(stamp: Int) = order.advance(stamp)

        fun restart() = order.reset(atRestart = true)

        fun observe(stamp: Int, cutoff: Double = 20.0): Boolean {
            advance(stamp)
            return order.observe(lower, upper, 2, stamp, LpChildCompletionOrder.Scope(relaxation, trail.state, cutoff))
        }

        fun recordPair(stamp: Int, lowerWork: Long, upperWork: Long) {
            observe(stamp)
            visit(lower, lowerWork, chronological = true)
            visit(upper, upperWork, chronological = true)
        }

        fun visit(
            decision: SearchDecision, visitWork: Long, chronological: Boolean, attest: Boolean = true,
            linearPruned: Boolean = false,
        ) {
            active = decision
            order.commit(decision, 2)
            order.beginNode(2, 20.0)
            if (attest) order.recordObjective(LpChildCompletionOrder.Scope(relaxation, trail.state, 20.0))
            if (linearPruned) order.recordLinearPrune()
            work += visitWork
            order.retract(1, chronological)
            active = null
        }
    }
}
