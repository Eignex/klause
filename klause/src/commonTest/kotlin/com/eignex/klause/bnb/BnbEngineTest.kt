package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.OpenTheoryOptimum
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.round
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class BnbEngineTest {
    @Test
    fun `pseudocost store retains history past 128 visits and falls back to global average`() {
        val store = PseudocostStore(reliabilityThreshold = 4)
        assertEquals(PseudocostStore.DEFAULT_PSEUDOCOST, store.globalAvgDown())
        assertEquals(PseudocostStore.DEFAULT_PSEUDOCOST, store.globalAvgUp())

        repeat(200) {
            store.observe(column = 0, upper = true, deltaObjective = 2.0, fraction = 0.5)
            store.observe(column = 0, upper = false, deltaObjective = 4.0, fraction = 0.5)
        }
        assertTrue(store.isReliable(0))
        assertEquals(200, store.downObservations(0))
        assertEquals(200, store.upObservations(0))
        assertEquals(4.0, store.pseudocostDown(0), 1e-9)
        assertEquals(8.0, store.pseudocostUp(0), 1e-9)

        // Unseen column falls back to global average (4.0 down, 8.0 up), not declaration order.
        assertFalse(store.hasHistory(5))
        assertEquals(4.0, store.pseudocostDown(5), 1e-9)
        assertEquals(8.0, store.pseudocostUp(5), 1e-9)
    }

    @Test
    fun `restart preserves all open nodes and persistent global dual bound`() {
        val model = binaryKnapsackModel()
        val driver = BnbNodeLpDriver(LpScopedSolver(LpExactState(model), context = LpSolveContext.finite(true)))
        val adapter = SimpleMipAdapter(driver, model)
        val engine = BnbEngine(
            adapter = adapter,
            config = BnbConfig(restartNodeInterval = 1L, plungeLimit = 2, rootCutRounds = false),
        )
        driver.use {
            val firstSlice = engine.runSlice(ExecutionControl.Never, sliceNodes = 2L)
            assertEquals(null, firstSlice)
            val boundBeforeRestart = engine.globalDualBound
            assertTrue(boundBeforeRestart.isFinite())
            val openBefore = engine.tree.openCount
            engine.restart()
            assertTrue(engine.tree.openCount >= openBefore)
            assertEquals(boundBeforeRestart, engine.globalDualBound, 1e-9)

            val terminal = engine.run(ExecutionControl.Never)
            val opt = assertIs<BnbTerminal.Optimal>(terminal)
            assertEquals(-7.0, opt.objective, 1e-6)
            assertTrue(engine.stats.restarts >= 1L)
            assertEquals(engine.stats.nodesProcessed, engine.stats.nodeLpSolves)
            assertTrue(
                engine.stats.probeDecisions + engine.stats.pseudocostDecisions + engine.stats.fallbackDecisions > 0L)
        }
    }

    @Test
    fun `node carries real column box updates and local linear rows before warm started LP solve`() {
        // Minimize -x_0 (real in [0, 4]) subject to x_0 <= 4, with a local row x_0 <= 1.5 and box [0.5, 2.0].
        val x0 = ExactLpColumn(
            ExactLpBounds(ExactLpSide(ExactLpNumber.of(0L)), ExactLpSide(ExactLpNumber.of(4L))),
            integral = false,
        )
        val s0 = ExactLpColumn(ExactLpBounds(ExactLpSide(ExactLpNumber.of(0L))), integral = false)
        val model = ExactLpModel(
            matrix = listOf(listOf(ExactLpEntry(0, ExactLpNumber.of(1L)))),
            rhs = listOf(ExactLpNumber.of(4L)),
            columns = listOf(x0, s0),
            rows = listOf(ExactLpRow()),
            objective = ExactLpObjective(listOf(ExactLpNumber.of(-1L), ExactLpNumber.of(0L))),
        )
        BnbNodeLpDriver(LpScopedSolver(LpExactState(model), context = LpSolveContext.finite(true))).use { driver ->
            val root = BnbNode(
                id = 1L, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY, estimate = Double.NEGATIVE_INFINITY,
            )
            assertEquals(true, driver.syncTo(root))
            val (_, rootRes) = driver.solveCurrentFloat(root, null, ExecutionControl.Never)
            assertEquals(-4.0, requireNotNull(rootRes).objective, 1e-6)

            val localRow = LpScopedRow(
                id = 100L,
                terms = ExactLpRowTerms.fromColumns(intArrayOf(0)) { ExactLpNumber.of(1L) },
                rhs = ExactLpNumber.ofIeee(1.5),
                logical = ExactLpColumn(ExactLpBounds(ExactLpSide(ExactLpNumber.of(0L))), integral = false),
                metadata = ExactLpRow(global = false),
            )
            val child = BnbNode(
                id = 2L, parent = root, depth = 1,
                boundChanges = listOf(
                    BnbBoundChange(0, upper = false, ExactLpNumber.ofIeee(0.5)),
                    BnbBoundChange(0, upper = true, ExactLpNumber.ofIeee(2.0)),
                ),
                localRows = listOf(BnbLocalRow(localRow)),
                dualBound = -4.0, exactDualBound = null, warmBasis = rootRes.basis,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = -4.0, estimate = -4.0,
            )
            assertEquals(true, driver.syncTo(child))
            val (_, childRes) = driver.solveCurrentFloat(child, child.warmBasis, ExecutionControl.Never)
            assertEquals(-1.5, requireNotNull(childRes).objective, 1e-6)

            // Switching back to root pops both the real box update and the local linear row.
            assertEquals(true, driver.syncTo(root))
            val (_, backRes) = driver.solveCurrentFloat(root, rootRes.basis, ExecutionControl.Never)
            assertEquals(-4.0, requireNotNull(backRes).objective, 1e-6)
        }
    }

    @Test
    fun `finite bnb search proves optimum with default root cuts in exact and numerical modes`() {
        // Minimize x0 + x1 + x2 + x3 s.t. 2*x_i + 2*x_j >= 1 (so at least 2 vars must be 1 -> opt = 2),
        // with fractional LP relaxation 0.5 + 0.5 + 0.5 + 0.5 = 2 or knapsack cover cuts.
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 5,
            intDomains = Array(5) { IntDomain(0, 1) },
            factors = arrayOf(
                Linear(intArrayOf(3, 3, 3, 2, 2), intArrayOf(0, 1, 2, 3, 4), LinearOp.LE, 5),
                Linear(intArrayOf(2, 2, 2, 3, 3), intArrayOf(0, 1, 2, 3, 4), LinearOp.LE, 5),
            ),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-5, -4, -4, -3, -3))
        for (numerical in listOf(true, false)) {
            FiniteBnbSearch(
                problem = problem,
                objective = objective,
                params = BacktrackParams(lpConfig = LpConfig(LpEmphasis.DEFAULT)),
                lpConfig = LpConfig(LpEmphasis.DEFAULT),
                solveContext = LpSolveContext.finite(numerical),
                readExternalBound = { Double.POSITIVE_INFINITY },
            ).use { search ->
                val res = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}
                val opt = assertIs<MinimizeResult.Optimal>(res)
                assertEquals(-8.0, opt.objective, 1e-6)
                val telemetry = opt.stats.search.learning
                val nodes = telemetry["bnbNodes"] ?: 0L
                val lpSolves = telemetry["bnbNodeLpSolves"] ?: 0L
                assertTrue(nodes >= 1L)
                assertEquals(nodes, lpSolves)
                if (numerical) {
                    assertEquals(0.0, opt.stats.lp.certified.sum)
                    assertEquals(0.0, opt.stats.lp.rationalFallbacks.sum)
                }
            }
        }
    }

    @Test
    fun `numerical open linear mps runs on bnb engine with zero exact certification`() {
        val mpsText = """
            NAME          NUMBNB
            ROWS
             N  OBJ
             G  R1
             G  R2
             G  R4
            COLUMNS
                M1        'MARKER'                 'INTORG'
                X0        OBJ       3.0
                X0        R1        2.0
                X0        R2        2.0
                X1        OBJ       4.0
                X1        R1        2.0
                X1        R2        2.0
                X2        OBJ       5.0
                X2        R1        2.0
                X2        R2        2.0
                X3        OBJ       6.0
                X3        R4        2.0
                M2        'MARKER'                 'INTEND'
                Y0        OBJ       1.0
                Y0        R4        1.0
            RHS
                RHS1      R1        3.0
                RHS1      R2        3.0
                RHS1      R4        3.0
            BOUNDS
             UP BND       X0        1.0
             UP BND       X1        1.0
             UP BND       X2        1.0
             LO BND       X3        0.0
             LO BND       Y0        0.0
            ENDATA
        """.trimIndent()
        val parsed = requireNotNull(Mps.parse(mpsText).toLinearSourceProblem())
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(parsed, ProblemSettings()),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.FIXED,
            ),
        )
        val result = assertIs<SourceExecutionResult.Linear>(
            SourceSetup.execute(SourceExecutionRequest(invocation)),
        )
        val opt = assertIs<OpenTheoryOptimum.Optimal>(
            assertIs<com.eignex.klause.solver.pipeline.OpenTheoryExecution.Optimize>(result.result).result,
        )
        // R1: 2*(X0+X1+X2) >= 3 requires at least two of {X0,X1,X2} = 1 (min 3+4=7); R4: 2*X3 + Y0 >= 3 -> Y0=3 (cost 3).
        assertEquals(BigFraction.ofLong(10L), result.linearSource?.incumbent?.objective)
        val stages = opt.stats.smt.completeSearchStages.orEmpty()
        assertTrue((stages["bnbNodes"] ?: 0L) >= 1L)
        assertEquals(0L, opt.stats.smt.sourceLp.boundCertificationWork)
        assertEquals(0L, opt.stats.smt.sourceLp.conflictCertificationWork)
    }

    // min -4 x0 - 3 x1 - 3 x2 - 2 x3 s.t. 3 x0 + 2 x1 + 2 x2 + 2 x3 <= 5, x in {0, 1}^4.
    // Optimal integer solution: x0=1, x1=1 (or x2=1) -> obj = -7.
    private fun binaryKnapsackModel(): ExactLpModel {
        val weights = longArrayOf(3L, 2L, 2L, 2L)
        val costs = longArrayOf(-4L, -3L, -3L, -2L)
        val matrix = List(4) { j -> listOf(ExactLpEntry(0, ExactLpNumber.of(weights[j]))) }
        val vars = List(4) {
            ExactLpColumn(
                ExactLpBounds(ExactLpSide(ExactLpNumber.of(0L)), ExactLpSide(ExactLpNumber.of(1L))),
                integral = true,
            )
        } + ExactLpColumn(ExactLpBounds(ExactLpSide(ExactLpNumber.of(0L))), integral = false)
        val objCosts = List(4) { ExactLpNumber.of(costs[it]) } + ExactLpNumber.of(0L)
        return ExactLpModel(
            matrix = matrix,
            rhs = listOf(ExactLpNumber.of(5L)),
            columns = vars,
            rows = listOf(ExactLpRow()),
            objective = ExactLpObjective(objCosts),
        )
    }

    private class SimpleMipAdapter(
        private val driver: BnbNodeLpDriver,
        private val model: ExactLpModel,
    ) : BnbNodeAdapter {
        override val numColumns: Int get() = model.n
        override val integralObjective: Boolean get() = true
        override val numericalMode: Boolean get() = true
        override fun columnKind(column: Int): BnbColumnKind =
            if (model.column(column).integral) BnbColumnKind.INTEGER else BnbColumnKind.REAL

        override fun columnLower(column: Int): Double =
            driver.solver.state.model.column(column).bounds.lower?.number?.approximation ?: Double.NEGATIVE_INFINITY

        override fun columnUpper(column: Int): Double =
            driver.solver.state.model.column(column).bounds.upper?.number?.approximation ?: Double.POSITIVE_INFINITY

        override fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome =
            when (driver.syncTo(node, stop = stop)) {
                true -> BnbPropagationOutcome.Consistent()
                false -> BnbPropagationOutcome.Infeasible()
                null -> BnbPropagationOutcome.Indeterminate(com.eignex.klause.solver.result.TerminationReason.Cancelled)
            }

        override fun solveNodeLp(
            node: BnbNode,
            warm: com.eignex.klause.lp.engine.Basis?,
            stop: ExecutionControl,
        ): BnbNodeLpResult {
            val (term, res) = driver.solveCurrentFloat(node, warm, stop)
            val iters = driver.solver.lastMetrics.pivots
            return when (term) {
                LpFloatTermination.INFEASIBLE_CANDIDATE ->
                    BnbNodeLpResult.Infeasible(exactCertified = false, iterations = iters)
                LpFloatTermination.OPTIMAL_CANDIDATE -> {
                    val r = requireNotNull(res)
                    BnbNodeLpResult.Optimal(r.objective, r.objective, null, r.primal, r.duals, r.basis, iters)
                }
                else -> BnbNodeLpResult.Indeterminate(iterations = iters)
            }
        }

        override fun probeColumn(
            node: BnbNode,
            result: BnbNodeLpResult.Optimal,
            column: Int,
            floorValue: Long,
            iterationLimit: Int,
            stop: ExecutionControl,
        ): BnbProbeResult? = driver.probeColumnFloat(column, floorValue, result.basis, iterationLimit, stop)

        override fun checkPrimalPoint(
            node: BnbNode,
            result: BnbNodeLpResult.Optimal,
            stop: ExecutionControl,
        ): BnbIncumbentCheck {
            for (j in 0 until numColumns) {
                if (columnKind(j) == BnbColumnKind.REAL) continue
                val v = result.primal[j]
                if (abs(v - round(v)) > 1e-6) return BnbIncumbentCheck.NeedsBranching()
            }
            return BnbIncumbentCheck.Feasible(
                result.objective,
                BigFraction.ofDouble(result.objective),
                result.primal.copyOf(),
            )
        }

        override fun createIntegerChildren(
            node: BnbNode,
            column: Int,
            value: Double,
            floorValue: Long,
            result: BnbNodeLpResult.Optimal,
            downEstimate: Double,
            upEstimate: Double,
            preferUpper: Boolean,
        ): List<BnbBranchChild> {
            val frac = value - floor(value)
            val down = BnbBranchChild(
                boundChanges = listOf(BnbBoundChange(column, upper = true, ExactLpNumber.of(floorValue))),
                preferred = !preferUpper,
                branchColumn = column,
                branchUpper = true,
                branchFraction = frac,
                estimatedBound = downEstimate,
            )
            val up = BnbBranchChild(
                boundChanges = listOf(BnbBoundChange(column, upper = false, ExactLpNumber.of(floorValue + 1L))),
                preferred = preferUpper,
                branchColumn = column,
                branchUpper = false,
                branchFraction = frac,
                estimatedBound = upEstimate,
            )
            return listOf(down, up)
        }
    }
}
