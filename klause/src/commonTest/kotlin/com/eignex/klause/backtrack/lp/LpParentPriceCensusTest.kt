package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FloatDeductionCertificate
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
import kotlin.test.assertTrue

class LpParentPriceCensusTest {
    @Test
    fun `a restored parent box cannot repeat an opposing price`() {
        val search = Fixture()
        search.chargeOrdinary()

        search.chargeOrdinary()

        assertEquals(0, search.opposingCommitments)
    }

    @Test
    fun `distinct charged parent boxes can attest the opposite direction`() {
        val search = Fixture()
        search.chargeOrdinary()
        search.tightenOtherColumn()

        search.chargeOrdinary()

        assertEquals(1, search.opposingCommitments)
    }

    private class Fixture {
        private val trail: LpBoundTrail
        private val events = ArrayList<String>()
        private val census = LpParentPriceCensus(events::add)
        val opposingCommitments: Int get() = events.count { it == "FINITE_PARENT_PRICE_CENSUS_OPPOSITE_CHARGED" }

        init {
            val builder = LpBuilder()
            builder.addVar(0, 1, cost = -1L)
            builder.addVar(0, 1, cost = 0L)
            trail = LpBoundTrail(assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel()))
        }

        fun tightenOtherColumn() {
            assertTrue(trail.assertBound(1, upper = true, ExactLpSide(ExactLpNumber.of(0L)), witness = 1L))
        }

        fun chargeOrdinary() {
            val model = assertNotNull(trail.state.ownerWorkingModel())
            val relaxation = LpRelaxation(model, intArrayOf(0, 1), booleanArrayOf(false, false), 0L,
                intArrayOf(0, 1), IntArray(0))
            val price = assertNotNull(FloatDeductionCertificate.of(model, DoubleArray(0)))
            val lower = SearchDecision.IntAtMost(0, 0)
            val upper = SearchDecision.IntAtLeast(0, 1)
            census.beginNode(100.0)
            census.record(relaxation, price, price)
            census.observe(VarRef.IntVar(0), 0.5, listOf(lower, upper)) { it === model }
            census.commit(lower, ExecutionControl.Never) { it === model }
        }
    }
}
