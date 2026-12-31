package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.ExactBox
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.engine.BnbProbeResult
import com.eignex.klause.lp.engine.BnbProbeSide
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.exactColumn
import com.eignex.klause.lp.engine.exactModel
import com.eignex.klause.lp.lp
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class BnbColumnProbingTest {
    private fun boxModel() = exactModel(
        columns = listOf(
            exactColumn(lower = null, upper = null, integral = false),
            exactColumn(0L, 10L, integral = false),
            exactColumn(0L, integral = false),
            exactColumn(0L, integral = false),
        ),
        matrix = listOf(
            listOf(ExactLpEntry(0, ExactLpNumber.of(1L)), ExactLpEntry(1, ExactLpNumber.of(-1L))),
            listOf(ExactLpEntry(0, ExactLpNumber.of(1L)), ExactLpEntry(1, ExactLpNumber.of(-1L))),
        ),
        // 2 <= x + y <= 6, y in [0, 10] => x in [-8, 6].
        rhs = longArrayOf(6L, -2L),
        objective = ExactLpObjective(
            listOf(ExactLpNumber.of(1L), ExactLpNumber.of(1L), ExactLpNumber.of(0L), ExactLpNumber.of(0L)),
        ),
    )

    @Test
    fun `withObjectiveOffset shifts finite probe objectives and keeps null or zero offset unchanged`() {
        val raw = BnbProbeResult(
            down = BnbProbeSide(objective = -4.0, infeasible = false, iterations = 2),
            up = BnbProbeSide(objective = null, infeasible = true, iterations = 1),
        )
        assertSame(raw, raw.withObjectiveOffset(0.0))
        assertSame(raw, raw.withObjectiveOffset(Double.NaN))

        val shifted = raw.withObjectiveOffset(10.0)
        assertEquals(6.0, shifted.down.objective)
        assertNull(shifted.up.objective)
        assertTrue(shifted.up.infeasible)
    }

    @Test
    fun `computeProbeSideWorkLimit stays within bounding work limits`() {
        val model = binaryKnapsackModel()
        val solveContext = LpSolveContext.finite(true)
        BnbNodeLpDriver.open(model, solveContext, ExecutionControl.Never).use { driver ->
            val workingModel = assertNotNull(driver.solver.state.ownerWorkingModel())
            val tuning = LpTuning.DEFAULT
            val limit = computeProbeSideWorkLimit(workingModel, tuning)
            assertTrue(limit in tuning.bounding.initialNodeWorkOps..tuning.bounding.maxNodeWorkOps)
        }
    }

    @Test
    fun `probeDiscreteColumnsAtRoot implies forced side when opposite branch is infeasible`() {
        val lpModel = exactModel(
            columns = listOf(
                exactColumn(0L, 1L),
                exactColumn(0L, 1L),
                exactColumn(0L, integral = false),
            ),
            matrix = listOf(
                listOf(ExactLpEntry(0, ExactLpNumber.of(2L))),
                listOf(ExactLpEntry(0, ExactLpNumber.of(0L))),
            ),
            rhs = longArrayOf(1L),
            objective = ExactLpObjective(
                listOf(ExactLpNumber.of(-1L), ExactLpNumber.of(0L), ExactLpNumber.of(0L)),
            ),
        )
        val probeProblem = intProblem(arrayOf(IntDomain(0, 1), IntDomain(0, 1))).bake()
        val probeSession = PropagationSession(probeProblem, ExecutionControl.Never)
        try {
            BnbNodeLpDriver.open(lpModel, LpSolveContext.finite(true), ExecutionControl.Never).use { driver ->
                val outcome = probeDiscreteColumnsAtRoot(
                    driver = driver,
                    session = probeSession,
                    primal = doubleArrayOf(0.5, 0.0),
                    basis = null,
                    colVarId = intArrayOf(0, 1),
                    colIsBool = booleanArrayOf(false, false),
                    colRealId = intArrayOf(-1, -1),
                    numericalMode = true,
                    integralityTolerance = 1e-6,
                    maxCandidates = 4,
                    lpIterCap = 20,
                    workLimit = 0L,
                    stop = ExecutionControl.Never,
                )
                assertFalse(outcome.infeasible)
                assertEquals(1, outcome.fixings)
                assertEquals(0L, probeSession.intDomain(0).max)
            }
        } finally {
            probeSession.releaseRetainedState()
        }
    }

    @Test
    fun `float OBBT closes open column bounds and restores original objective`() {
        val model = boxModel()
        val solveContext = LpSolveContext.finite(true)
        BnbNodeLpDriver.open(model, solveContext, ExecutionControl.Never).use { driver ->
            val originalObj = driver.solver.state.model.objective
            val boxes = arrayOf(RealBox.ENTIRE, RealBox(0.0, 10.0))

            val changes = BnbObbtProber.runFloatBatch(
                driver = driver,
                columns = intArrayOf(0),
                boxes = boxes,
                feasibilityTolerance = solveContext.feasibilityTolerance,
                iterationLimit = 100,
                restartLimit = 2,
                rowSlack = null,
                maxLpBound = 1e10,
                minImprovement = 1e-9,
                shouldRefresh = { _, _, _ -> true },
                fitsLp = { true },
                includeBounded = false,
                stop = ExecutionControl.Never,
            )

            assertNotNull(changes)
            assertEquals(2, changes.size)
            val loChange = assertNotNull(changes.firstOrNull { !it.upper })
            val hiChange = assertNotNull(changes.firstOrNull { it.upper })
            assertTrue(loChange.bound.approximation <= -8.0 + 1e-6 && loChange.bound.approximation >= -8.01)
            assertTrue(hiChange.bound.approximation >= 6.0 - 1e-6 && hiChange.bound.approximation <= 6.01)
            assertEquals(originalObj, driver.solver.state.model.objective)
        }
    }

    @Test
    fun `exact OBBT closes open column bounds and restores original objective`() {
        val model = boxModel()
        val solveContext = LpSolveContext.Production
        BnbNodeLpDriver.open(model, solveContext, ExecutionControl.Never).use { driver ->
            val originalObj = driver.solver.state.model.objective
            var queries = 0
            val changes = BnbObbtProber.runExactOnColumn(
                driver = driver,
                col = 0,
                exactBox = ExactBox.ENTIRE,
                fitsLp = { true },
                stop = ExecutionControl.Never,
                onQuery = { queries++ },
            )

            assertNotNull(changes)
            assertEquals(2, queries)
            assertEquals(BigFraction.ofLong(-8L), changes.first { !it.upper }.bound.value)
            assertEquals(BigFraction.ofLong(6L), changes.first { it.upper }.bound.value)
            assertEquals(originalObj, driver.solver.state.model.objective)
        }
    }

    @Test
    fun `reduced cost fixing onBoxBound tightens continuous upper bound from positive reduced cost`() {
        // min 2*x + 0*y s.t. x in [0, 10], y in [0, 10], x + y >= 0 -> opt at x = 0 with reduced cost +2.
        // Cutoff = 5 implies x <= 2.5.
        val model = exactModel(
            columns = listOf(
                exactColumn(0L, 10L, integral = false),
                exactColumn(0L, 10L, integral = false),
                exactColumn(0L, integral = false),
            ),
            matrix = listOf(
                listOf(ExactLpEntry(0, ExactLpNumber.of(-1L))),
                listOf(ExactLpEntry(0, ExactLpNumber.of(-1L))),
            ),
            rhs = longArrayOf(0L),
            objective = ExactLpObjective(
                listOf(ExactLpNumber.of(2L), ExactLpNumber.of(0L), ExactLpNumber.of(0L)),
            ),
        )
        val solveContext = LpSolveContext.finite(true)
        val sink = SolveStatsSink("rc-box-test", LpRoute.NODE)
        val certifier = BnbDualBoundCertifier(solveContext, numericalMode = true, sink = sink)
        BnbNodeLpDriver.open(model, solveContext, ExecutionControl.Never).use { driver ->
            val outcome = driver.solveNodeFloat(rootNode(), null, ExecutionControl.Never, sink.lp)
            val res = assertNotNull(outcome.result)
            val workingModel = assertNotNull(driver.solver.state.ownerWorkingModel())
            val cert = assertNotNull(certifier.floatCertificate(workingModel, res.duals, ExecutionControl.Never))
            val fixing = assertNotNull(
                ReducedCostFixing.of(
                    workingModel,
                    cert,
                    cutoff = 5.0,
                    feasibilityTolerance = solveContext.feasibilityTolerance,
                ),
            )

            var tightenedUpper: Double? = null
            var empty = false
            fixing.onBoxBound(
                col = 0,
                lower = 0.0,
                upper = 10.0,
                real = true,
                onEmpty = { empty = true },
                onBound = { isUpper, next -> if (isUpper) tightenedUpper = next },
            )
            assertFalse(empty)
            val bound = assertNotNull(tightenedUpper)
            assertTrue(bound >= 2.5 && bound < 2.51, "expected outward upper bound near 2.5, got $bound")
        }
    }
}
