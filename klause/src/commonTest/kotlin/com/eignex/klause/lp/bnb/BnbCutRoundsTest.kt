package com.eignex.klause.lp.bnb

import com.eignex.klause.bnb.BnbLocalRow
import com.eignex.klause.bnb.BnbNodeLpResult
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.bnb.binaryKnapsackModel
import com.eignex.klause.bnb.relaxationOptimum
import com.eignex.klause.bnb.rootNode
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.scopedRow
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

    @Test
    fun `root cut driver enforces cumulative cut cap across initial and in-root restart rounds`() {
        val model = binaryKnapsackModel()
        val sink = SolveStatsSink("root-cut-cumulative-cap-test", LpRoute.ROOT)
        val cutTuning = CutTuning.DEFAULT.copy(maxRootCuts = 2, maxRootCutsPerRound = 2)
        val initial = relaxationOptimum(objective = -7.5, primal = doubleArrayOf(1.0, 1.0, 0.0, 0.0))
        var nextId = 100L
        var stepObj = -7.5
        val advance = {
            stepObj += 0.25
            relaxationOptimum(objective = stepObj, primal = initial.primal)
        }
        BnbNodeLpDriver.open(model, LpSolveContext.finite(true), ExecutionControl.Never).use { driver ->
            val cutDriver = BnbRootCutDriver(
                driver = driver, sink = sink, tuning = BnbTuning.DEFAULT, cutTuning = cutTuning,
                numericalMode = true, feasibilityTolerance = 1e-6, hasObjective = true,
            )
            val root = rootNode(bound = -7.5)
            val afterInitial = assertIs<BnbNodeLpResult.Optimal>(
                cutDriver.separateInitial(
                    node = root, initial = initial, cutsEnabled = true, maxRounds = 1, allDiscreteFixed = false,
                    stop = ExecutionControl.Never, sliceStop = ExecutionControl.Never, nextRowId = { nextId++ },
                    separateStructure = { round, _, _ ->
                        round.rows.add(scopedRow(id = nextId++, 0 to 1L, 1 to 1L, rhs = 1L))
                    },
                    admit = { false }, stopBeforeRound = { _, _ -> false },
                    resolvePendingRootLp = { _, _, _, _ -> initial },
                    resolveRootPausable = { _, _, _, _ -> advance() },
                    resolveRootSync = { _, _, _ -> advance() },
                    onGlobalRowsAppended = {}, onExchangeCuts = {},
                ),
            )
            assertTrue(cutDriver.cutsAddedCount > 0)
            assertTrue(cutDriver.remainingInRootExtraRounds() > 0)

            val afterRestart = assertIs<BnbNodeLpResult.Optimal>(
                cutDriver.separateAtRestart(
                    syntheticRoot = root, rootLp = afterInitial, resumeInitial = false, maxRounds = 2,
                    cutStop = ExecutionControl.Never, nextRowId = { nextId++ },
                    separateStructure = { round, _, _ ->
                        round.rows.add(scopedRow(id = nextId++, 0 to 1L, 2 to 1L, rhs = 1L))
                        round.rows.add(scopedRow(id = nextId++, 1 to 1L, 2 to 1L, rhs = 1L))
                    },
                    admit = { false }, stopBeforeRound = { _, _ -> false },
                    resolveRootPausable = { _, _, _, _ -> afterInitial },
                    resolveRootSync = { _, _, _ -> advance() },
                    onGlobalRowsAppended = {},
                ),
            )
            assertTrue(cutDriver.cutsAddedCount <= cutTuning.maxRootCuts)
            assertEquals(0, cutDriver.remainingInRootExtraRounds())
            assertEquals(stepObj, afterRestart.objective, 1e-9)

            val afterCappedRestart = assertIs<BnbNodeLpResult.Optimal>(
                cutDriver.separateAtRestart(
                    syntheticRoot = root, rootLp = afterRestart, resumeInitial = false, maxRounds = 2,
                    cutStop = ExecutionControl.Never, nextRowId = { nextId++ },
                    separateStructure = { round, _, _ ->
                        round.rows.add(scopedRow(id = nextId++, 0 to 1L, 3 to 1L, rhs = 1L))
                    },
                    admit = { false }, stopBeforeRound = { _, _ -> false },
                    resolveRootPausable = { _, _, _, _ -> afterRestart },
                    resolveRootSync = { _, _, _ -> advance() },
                    onGlobalRowsAppended = {},
                ),
            )
            assertEquals(afterRestart.objective, afterCappedRestart.objective, 1e-9)
        }
    }

    @Test
    fun `in-root restart stops after a single stalled round and continues after an improving round`() {
        val model = binaryKnapsackModel()
        val initial = relaxationOptimum(objective = -7.5, primal = doubleArrayOf(1.0, 1.0, 0.0, 0.0))

        fun runRestart(deltas: DoubleArray): Pair<Double, Int> {
            var nextId = 200L
            var idx = 0
            var currentObj = initial.objective
            val sink = SolveStatsSink("restart-stall-test", LpRoute.ROOT)
            return BnbNodeLpDriver.open(model, LpSolveContext.finite(true), ExecutionControl.Never).use { driver ->
                val cutDriver = BnbRootCutDriver(
                    driver = driver,
                    sink = sink,
                    tuning = BnbTuning.DEFAULT,
                    cutTuning = CutTuning.DEFAULT,
                    numericalMode = true,
                    feasibilityTolerance = 1e-6,
                    hasObjective = true,
                )
                val result = assertIs<BnbNodeLpResult.Optimal>(
                    cutDriver.separateAtRestart(
                        syntheticRoot = rootNode(bound = initial.objective),
                        rootLp = initial,
                        resumeInitial = false, maxRounds = 2,
                        cutStop = ExecutionControl.Never,
                        nextRowId = { nextId++ },
                        separateStructure = { round, _, _ ->
                            round.rows.add(scopedRow(id = nextId++, 0 to 1L, 1 to 1L, rhs = 1L))
                        },
                        admit = { false },
                        stopBeforeRound = { _, _ -> false },
                        resolveRootPausable = { _, _, _, _ -> initial },
                        resolveRootSync = { _, _, _ ->
                            currentObj += deltas[idx++]
                            relaxationOptimum(objective = currentObj, primal = initial.primal)
                        },
                        onGlobalRowsAppended = {},
                    ),
                )
                result.objective to cutDriver.roundsRun
            }
        }

        val (stalledObj, stalledRounds) = runRestart(doubleArrayOf(0.0, 0.5))
        val (improvingObj, improvingRounds) = runRestart(doubleArrayOf(0.25, 0.5))
        assertTrue(stalledRounds > 0, "expected stalled restart to run its initial round")
        assertTrue(stalledRounds < improvingRounds, "expected stalled restart to run fewer rounds than improving one")
        assertEquals(initial.objective, stalledObj, 1e-9)
        assertTrue(improvingObj > initial.objective + 0.5, "expected improving restart to continue into second round")
    }
}
