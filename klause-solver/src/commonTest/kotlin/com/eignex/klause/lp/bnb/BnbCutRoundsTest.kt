package com.eignex.klause.lp.bnb

import com.eignex.klause.bnb.BnbLocalRow
import com.eignex.klause.bnb.BnbNodeLpResult
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.bnb.binaryKnapsackModel
import com.eignex.klause.bnb.relaxationOptimum
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.scopedRow
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BnbCutRoundsTest {
    @Test
    fun `node cut schedule gates depth and cadence`() {
        val tuning = BnbTuning.DEFAULT.copy(
            nodeCutMaxDepth = 4,
            nodeCutFullDepth = 2,
            nodeCutCadence = 3L,
            nodeCutMaxCuts = 4,
        )
        val schedule = BnbNodeCutSchedule(tuning)

        assertFalse(schedule.shouldSeparate(0))
        assertTrue(schedule.shouldSeparate(1))
        assertTrue(schedule.shouldSeparate(2))
        assertFalse(schedule.shouldSeparate(5))
        // Depth 3 uses cadence: opportunities 0 (depth 1), 1 (depth 2) already consumed; next is 2, 3, 4, 5.
        assertFalse(schedule.shouldSeparate(3))
        assertTrue(schedule.shouldSeparate(3))
        assertFalse(schedule.shouldSeparate(3))
        assertFalse(schedule.shouldSeparate(3))
        assertTrue(schedule.shouldSeparate(3))
    }

    @Test
    fun `isCutTailingOff detects small relative improvements and rejects non-finite bounds`() {
        assertTrue(isCutTailingOff(10.0, 10.0005, 1e-4))
        assertFalse(isCutTailingOff(10.0, 10.01, 1e-4))
        assertFalse(isCutTailingOff(Double.NEGATIVE_INFINITY, 10.0, 1e-4))
    }

    @Test
    fun `node cut rounds preserves strongest certified bound across fallback refinement`() {
        val model = binaryKnapsackModel()
        val sink = SolveStatsSink("cut-rounds-test", LpRoute.NODE)
        val initial = BnbNodeLpResult.Optimal(
            objective = -7.5,
            certifiedBound = -7.5,
            exactBound = BigFraction.of(-15L, 2L),
            primal = doubleArrayOf(1.0, 1.0, 0.0, 0.0),
            duals = DoubleArray(0),
            basis = null,
            iterations = 2,
        )
        val cutRow = scopedRow(id = 100L, 0 to 1L, 1 to 1L, rhs = 1L)
        BnbNodeLpDriver.open(model, LpSolveContext.finite(true), ExecutionControl.Never).use { driver ->
            val rounds = BnbNodeCutRounds(driver, sink, initial, minPrimalSize = 4, numericalMode = true)
            val improved = BnbNodeLpResult.Optimal(
                objective = -7.0,
                certifiedBound = -7.0,
                exactBound = BigFraction.ofLong(-7L),
                primal = doubleArrayOf(1.0, 0.0, 1.0, 0.0),
                duals = DoubleArray(0),
                basis = null,
                iterations = 4,
            )
            assertNull(rounds.resolve(listOf(BnbLocalRow(cutRow)), ExecutionControl.Never) { improved })
            assertFalse(rounds.finished)

            val fallback = BnbNodeLpResult.Optimal(
                objective = -8.0,
                certifiedBound = -8.0,
                exactBound = BigFraction.ofLong(-8L),
                primal = DoubleArray(0),
                duals = DoubleArray(0),
                basis = null,
                iterations = 1,
                isFallback = true,
            )
            assertNull(rounds.absorb(fallback, ExecutionControl.Never))
            assertTrue(rounds.finished)

            val final = rounds.result()
            assertEquals(-7.0, final.certifiedBound, 1e-9)
            assertEquals(BigFraction.ofLong(-7L), final.exactBound)
            assertFalse(final.isFallback)
        }
    }

    @Test
    fun `node cut rounds propagates infeasibility and paused indeterminate`() {
        val model = binaryKnapsackModel()
        val sink = SolveStatsSink("cut-rounds-stop-test", LpRoute.NODE)
        val initial = relaxationOptimum(objective = -7.5, primal = doubleArrayOf(1.0, 1.0, 0.0, 0.0))
        BnbNodeLpDriver.open(model, LpSolveContext.finite(true), ExecutionControl.Never).use { driver ->
            val rounds = BnbNodeCutRounds(driver, sink, initial, minPrimalSize = 4, numericalMode = true)
            val paused = assertIs<BnbNodeLpResult.Indeterminate>(
                rounds.absorb(
                    BnbNodeLpResult.Indeterminate(paused = true, reason = TerminationReason.Cancelled, iterations = 2),
                    ExecutionControl.Never,
                ),
            )
            assertTrue(paused.paused)

            val inf = assertIs<BnbNodeLpResult.Infeasible>(
                rounds.absorb(
                    BnbNodeLpResult.Infeasible(exactCertified = true, iterations = 3),
                    ExecutionControl.Never,
                ),
            )
            assertTrue(inf.exactCertified)
        }
    }
}
