package com.eignex.klause.bnb

import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.cut.RootCutPoint
import com.eignex.klause.lp.cut.separateRootCuts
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
    fun `root cut caps scale with compact base row counts and honor explicit ceilings`() {
        val tuning = CutTuning.DEFAULT
        assertEquals(16, tuning.effectiveRootCutCap(baseRowCount = 5))
        assertEquals(8, tuning.effectiveRootCutsPerRound(baseRowCount = 5))
        assertEquals(22, tuning.effectiveRootCutCap(baseRowCount = 11))
        assertEquals(11, tuning.effectiveRootCutsPerRound(baseRowCount = 11))
        assertEquals(80, tuning.effectiveRootCutCap(baseRowCount = 40))
        assertEquals(24, tuning.effectiveRootCutsPerRound(baseRowCount = 40))
        assertEquals(128, tuning.effectiveRootCutCap(baseRowCount = 95))
        assertEquals(24, tuning.effectiveRootCutsPerRound(baseRowCount = 95))

        val explicit = tuning.copy(maxRootCuts = 10, maxRootCutsPerRound = 4)
        assertEquals(10, explicit.effectiveRootCutCap(baseRowCount = 11))
        assertEquals(4, explicit.effectiveRootCutsPerRound(baseRowCount = 11))
        assertEquals(0, tuning.copy(maxRootCuts = 0).effectiveRootCutCap(baseRowCount = 11))
    }

    @Test
    fun `root cut driver enforces cumulative cut cap across initial and in-root restart rounds`() {
        val model = binaryKnapsackModel()
        val sink = SolveStatsSink("root-cut-cumulative-cap-test", LpRoute.ROOT)
        val cutTuning = CutTuning.DEFAULT.copy(maxRootCuts = 3, maxRootCutsPerRound = 2, rootCutRowFloor = 2)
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
                numericalMode = true, feasibilityTolerance = 1e-6, hasObjective = true, baseRowCount = 1,
            )
            assertEquals(2, cutDriver.effectiveMaxRootCuts())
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
            assertEquals(1, cutDriver.cutsAddedCount)
            assertTrue(cutDriver.remainingInRootExtraRounds() > 0)

            val afterRestart = assertIs<BnbNodeLpResult.Optimal>(
                cutDriver.separateExtraAtRestart(
                    syntheticRoot = root, rootLp = afterInitial, maxExtraRounds = 2,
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
            assertEquals(2, cutDriver.cutsAddedCount)
            assertEquals(0, cutDriver.remainingInRootExtraRounds())
            assertEquals(stepObj, afterRestart.objective, 1e-9)
        }
    }

    @Test
    fun `in-root restart stops after a single stalled round and continues after an improving round`() {
        val model = binaryKnapsackModel()
        val initial = relaxationOptimum(objective = -7.5, primal = doubleArrayOf(1.0, 1.0, 0.0, 0.0))

        fun runRestart(deltas: DoubleArray): Int {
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
                    baseRowCount = 10,
                )
                cutDriver.separateExtraAtRestart(
                    syntheticRoot = rootNode(bound = initial.objective),
                    rootLp = initial,
                    maxExtraRounds = 2,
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
                )
                cutDriver.roundsRun
            }
        }

        assertEquals(1, runRestart(doubleArrayOf(0.0, 0.0)))
        assertEquals(2, runRestart(doubleArrayOf(0.25, 0.0)))
    }

    @Test
    fun `separateRootCuts gives first round up to half of root work budget when maxRounds is large`() {
        val model = binaryKnapsackModel()
        // At primal (1/3, 1, 1, 0), 3*x0 + 2*x1 + 2*x2 + 2*x3 <= 5 is tight with fractional x0 = 1/3.
        // ModelCutSeparator needs ~20 work ops to extract rows and emit the single-row MIR cut:
        // with rootCutWorkLimit = 100 and maxRounds = 10, divisor 10 caps round 1 at 10 ops (starved),
        // while divisor 2 allows 50 ops and separates in round 1.
        val initial = RootCutPoint(
            result = -22.0 / 3.0,
            objective = -22.0 / 3.0,
            primal = doubleArrayOf(1.0 / 3.0, 1.0, 1.0, 0.0),
            basis = null,
        )
        BnbNodeLpDriver.open(model, LpSolveContext.finite(true), ExecutionControl.Never).use { driver ->
            var nextId = 300L
            var defaultDivisorRounds = 0
            driver.solver.separateRootCuts(
                initial = initial,
                maxRounds = 10,
                numericalMode = true,
                feasibilityTolerance = 1e-6,
                stop = ExecutionControl.Never,
                nextRowId = { nextId++ },
                tuning = CutTuning.DEFAULT.copy(rootCutWorkLimit = 100L, rootCutRoundWorkDivisor = 2),
            ) { _, point ->
                defaultDivisorRounds++
                RootCutPoint(point.objective + 0.5, point.objective + 0.5, point.primal, point.basis)
            }
            var starvedDivisorRounds = 0
            driver.solver.separateRootCuts(
                initial = initial,
                maxRounds = 10,
                numericalMode = true,
                feasibilityTolerance = 1e-6,
                stop = ExecutionControl.Never,
                nextRowId = { nextId++ },
                tuning = CutTuning.DEFAULT.copy(rootCutWorkLimit = 100L, rootCutRoundWorkDivisor = 10),
            ) { _, point ->
                starvedDivisorRounds++
                RootCutPoint(point.objective + 0.5, point.objective + 0.5, point.primal, point.basis)
            }
            assertTrue(defaultDivisorRounds >= 1, "expected round 1 separation with divisor 2")
            assertEquals(0, starvedDivisorRounds, "expected even 1/10 split to starve model-cut separation")
        }
    }
}
