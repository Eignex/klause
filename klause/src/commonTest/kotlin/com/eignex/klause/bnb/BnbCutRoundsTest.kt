package com.eignex.klause.bnb

import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.sqrt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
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
    fun `depth cadence runs unconditionally through fullDepth and periodically below`() {
        val cadence = BnbDepthCadence(fullDepth = 2, cadence = 3L)

        assertTrue(cadence.shouldRun(0))
        assertTrue(cadence.shouldRun(2))
        assertTrue(cadence.shouldRun(3))
        assertFalse(cadence.shouldRun(3))
        assertFalse(cadence.shouldRun(3))
        assertTrue(cadence.shouldRun(4))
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
        val cutRow = LpScopedRow(
            id = 100L,
            terms = listOf(0 to ExactLpNumber.of(1L), 1 to ExactLpNumber.of(1L)),
            rhs = ExactLpNumber.of(1L),
            logical = ExactLpColumn(ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))), integral = false),
            metadata = ExactLpRow(global = false),
        )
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
            assertEquals(5, final.iterations)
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
            assertEquals(2, paused.iterations)

            val inf = assertIs<BnbNodeLpResult.Infeasible>(
                rounds.absorb(
                    BnbNodeLpResult.Infeasible(exactCertified = true, iterations = 3),
                    ExecutionControl.Never,
                ),
            )
            assertTrue(inf.exactCertified)
            assertEquals(5, inf.iterations)
        }
    }

    @Test
    fun `root cut driver defers up to stalled deferral limit then yields without losing progress`() {
        val model = binaryKnapsackModel()
        val sink = SolveStatsSink("root-cut-defer-test", LpRoute.ROOT)
        val tuning = BnbTuning.DEFAULT.copy(rootCutMaxStalledDeferrals = 2)
        BnbNodeLpDriver.open(model, LpSolveContext.finite(true), ExecutionControl.Never).use { driver ->
            val cutDriver = BnbRootCutDriver(
                driver = driver,
                sink = sink,
                tuning = tuning,
                cutTuning = CutTuning.DEFAULT,
                numericalMode = true,
                feasibilityTolerance = 1e-6,
                hasObjective = true,
            )
            assertTrue(cutDriver.hasPendingInitialCuts(cutsEnabled = true, maxRounds = 3))
            assertTrue(cutDriver.deferForNextSlice(cutsEnabled = true, maxRounds = 3))
            assertTrue(cutDriver.deferForNextSlice(cutsEnabled = true, maxRounds = 3))
            assertFalse(cutDriver.deferForNextSlice(cutsEnabled = true, maxRounds = 3))
            assertTrue(cutDriver.hasPendingInitialCuts(cutsEnabled = true, maxRounds = 3))

            cutDriver.finish()
            assertFalse(cutDriver.hasPendingInitialCuts(cutsEnabled = true, maxRounds = 3))
            assertFalse(cutDriver.deferForNextSlice(cutsEnabled = true, maxRounds = 3))
        }
    }

    @Test
    fun `cutToScopedRow converts GE and EQ cuts and cutEfficacyAt scores Euclidean violation`() {
        val geCut = Cut(intArrayOf(0, 1), longArrayOf(1L, 1L), Relation.GE, rhs = 2L, global = true)
        val geRow = assertNotNull(cutToScopedRow(geCut, id = 7L))
        assertEquals(7L, geRow.id)
        assertEquals(BigFraction.ofLong(-2L), geRow.rhs.value)
        assertTrue(geRow.metadata.global)
        assertNull(geRow.logical.bounds.upper)
        assertEquals(1.0 / sqrt(2.0), cutEfficacyAt(geCut, doubleArrayOf(0.5, 0.5)), 1e-9)
        assertEquals(0.0, cutEfficacyAt(geCut, doubleArrayOf(1.5, 1.0)), 1e-9)

        val eqCut = Cut(intArrayOf(0), longArrayOf(2L), Relation.EQ, rhs = 1L, global = false)
        val eqRow = assertNotNull(cutToScopedRow(eqCut, id = 8L))
        assertNotNull(eqRow.logical.bounds.upper)
        assertEquals(0.5, cutEfficacyAt(eqCut, doubleArrayOf(0.0)), 1e-9)

        val emptyCut = Cut(intArrayOf(), longArrayOf(), Relation.LE, rhs = 0L)
        assertNull(cutToScopedRow(emptyCut, id = 9L))
    }
}
