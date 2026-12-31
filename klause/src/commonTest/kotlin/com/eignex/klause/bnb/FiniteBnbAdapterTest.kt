package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.lp.bnb.withLpTolerances
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.portfolio.PoolClauseExchange
import com.eignex.klause.portfolio.SharedClausePool
import com.eignex.klause.portfolio.SharedVarBounds
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class FiniteBnbAdapterTest {
    @Test
    fun `a slice ending during root preparation should resume before searching`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 1) },
            Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.GE, 1),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 2L))
        val config = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        var boundsRead = false
        val params = BacktrackParams(
            relaxation = LpBacktrackConfig(lpConfig = config),
            globalVarLowerSupplier = {
                boundsRead = true
                Long.MIN_VALUE
            },
            globalVarUpperSupplier = { Long.MAX_VALUE },
        )
        val slice = SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, pause = Cancellation { boundsRead })

        FiniteBnbSearch(problem, objective, params, config, LpSolveContext.finite(true)).use { search ->
            assertNull(search.runSlice(slice) {})
            assertTrue(search.preparationPending)

            val done = assertIs<MinimizeResult.Optimal>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE) {})
            assertEquals(1.0, done.objective)
        }
    }

    @Test
    fun `root bound conflicting with cutoff reduced cost fixing returns ExhaustedByCutoff`() {
        // Row 1: 3*x0 + 3*x1 >= 1 (cost 2*x0 + 100*x1); external cutoff 3.5 triggers root RC fixing x1 = 0.
        // Row 2: 2*x2 + 2*x3 >= 1 (cost 1*x2 + 1*x3); LP optimum has x2 = 0.5 so root branches without closing.
        // After slice 1 pauses, peer publishes global x1 >= 1 which conflicts with root RC fixing x1 <= 0.
        // Because x1 <= 0 relied on cutoff 3.5, the conflict proves only "no solution < 3.5", never Infeasible!
        val problem = intProblem(
            Array(4) { IntDomain(0, 1) },
            Linear(intArrayOf(3, 3), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(2, 2), intArrayOf(2, 3), LinearOp.GE, 1),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(2L, 100L, 1L, 1L))
        val varBounds = SharedVarBounds(4)
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            relaxation = LpBacktrackConfig(lpConfig = lpConfig),
            globalVarLowerSupplier = varBounds::lowerOf,
            globalVarUpperSupplier = varBounds::upperOf,
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { 2.5 },
            bnbConfig = BnbConfig(rootCutRounds = false).withLpTolerances(),
        ).use { search ->
            val slice1 = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 1L) {}
            assertNull(slice1)
            varBounds.publish(1, 1L, 1L, origin = 1)
            val done = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}
            assertTrue(
                done !is MinimizeResult.Infeasible && done !is MinimizeResult.Optimal,
                "conflict between global bound and cutoff-relative RC fixing must return ExhaustedByCutoff, got $done",
            )
            val reason = when (done) {
                is MinimizeResult.Unknown -> done.reason
                is MinimizeResult.BestFound -> done.reason
                else -> error("unexpected $done")
            }
            assertEquals(TerminationReason.SearchExhausted, reason)
        }
    }

    @Test
    fun `reduced cost fixing stays sound after slice resume when fixed column changes reduced cost sign`() {
        // 6-binary MIP reproducing the p0282 failure shape:
        //   min 100*x0 + 1*x1 + 3*x2 + 1*x3 + 1*x4 + 10*x5
        //   400*x0 + 10*x1 + 7*x2 >= 7
        //   10*x1 - 3*x5 <= 8
        //   2*x3 + 2*x4 >= 1
        // At root LP: x=(0, 0.7, 0, 0.5, 0, 0), obj=1.2, y0=0.1, y1=0, rc(x0)=+60 -> cutoff 15.0 RC-fixes x0=0.
        // After slice 1 pauses, slice 2 resumes via syncSharedStateAtRoot (which pops cpTrail to root).
        // In child x1=0: workingModel keeps x0=0 fixed, forcing x2=1, so y0=3/7 and rc(x0)=100-1200/7=-71.43.
        // True optimum is x=(0, 0, 1, 1, 0, 0) with objective 4.0 (x1=1 branch has optimum 12.0).
        val problem = intProblem(
            Array(6) { IntDomain(0, 1) },
            Linear(intArrayOf(400, 10, 7), intArrayOf(0, 1, 2), LinearOp.GE, 7),
            Linear(intArrayOf(10, -3), intArrayOf(1, 5), LinearOp.LE, 8),
            Linear(intArrayOf(2, 2), intArrayOf(3, 4), LinearOp.GE, 1),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(100L, 1L, 3L, 1L, 1L, 10L))
        val pool = SharedClausePool()
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            relaxation = LpBacktrackConfig(lpConfig = lpConfig),
            clauseExchange = PoolClauseExchange(pool, origin = 0),
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { 15.0 },
            bnbConfig = BnbConfig(
                branchingMode = BnbBranchingMode.FIRST_FRACTIONAL,
                rootCutRounds = false,
            ).withLpTolerances(),
        ).use { search ->
            val slice1 = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 1L) {}
            assertNull(slice1, "expected root slice to pause after branching")
            val done = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals(4.0, done.objective, 1e-6)
            assertEquals(0L, done.assignment.ints[0])
            assertEquals(0L, done.assignment.ints[1])
            assertEquals(1L, done.assignment.ints[2])
        }
    }

    @Test
    fun `reduced cost fixing forwards cp propagated consequences to node lp`() {
        // 2*x0 + x1 >= 2 with x0, x1 in [0, 2] and cost 100*x0 + 0*x1.
        // At root LP: x0=0, x1=2 (neither fixed in workingModel). With cutoff 5.0, RC fixing pins x0 <= 0,
        // CP propagation immediately implies x1 >= 2, and both bounds must be forwarded to the node LP.
        val problem = intProblem(
            arrayOf(IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 1), IntDomain(0, 1)),
            Linear(intArrayOf(2, 1), intArrayOf(0, 1), LinearOp.GE, 2),
            Linear(intArrayOf(2, 2), intArrayOf(2, 3), LinearOp.GE, 1),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(100L, 0L, 1L, 1L))
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val opened = FiniteBnbAdapter.opening(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig)),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { 5.0 },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
        ).complete()
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            val root = BnbNode(
                id = 0L,
                parent = null,
                depth = 0,
                boundChanges = emptyList(),
                localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY,
                exactDualBound = null,
                warmBasis = null,
                branchColumn = -1,
                branchUpper = false,
                branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY,
                estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            val rcOutcome = assertIs<BnbPropagationOutcome.Consistent>(
                it.applyReducedCostFixing(root, lp, cutoff = 5.0, ExecutionControl.Never),
            )
            assertEquals(2L, it.session.intDomain(1).min, "expected CP propagation to fix x1 = 2")
            assertEquals(2L, it.session.intDomain(1).max, "expected CP propagation to fix x1 = 2")
            assertEquals(2, rcOutcome.boundChanges.size, "expected both RC-fixed x0 and CP-propagated x1")
            // Verify the LP working model received both the RC fixing and the CP-propagated bound.
            val working = assertNotNull(it.driver.solver.state.ownerWorkingModel())
            for (change in rcOutcome.boundChanges) {
                assertTrue(working.fixed(change.column), "expected column ${change.column} fixed in node LP")
            }
        }
    }

    @Test
    fun `large non exact objective constant never rounds dual bound up or falsely prunes`() {
        // Constant 2^53 + 3 rounds UP to 2^53 + 4 in binary64.
        // Model: 2*x0 + 2*x1 >= 1 (x0, x1 in {0, 1}), min 1*x0 + 1*x1 + (2^53 + 3).
        // True optimum is (2^53 + 4). Without downward rounding / rounding margin, dual bound or RC gap
        // could overshoot by 1 ULP and falsely prune the feasible optimum.
        val bigConstant = (1L shl 53) + 3L
        val problem = intProblem(
            Array(2) { IntDomain(0, 1) },
            Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.GE, 1),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L, 1L), constant = bigConstant)
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig)),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { (bigConstant + 1L).toDouble() },
            bnbConfig = BnbConfig(rootCutRounds = false).withLpTolerances(),
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals((bigConstant + 1L).toDouble(), opt.objective, 0.0)
        }
    }

    @Test
    fun `strong branching probes and subsequent child plunge preserve valid bounds and lp optima`() {
        val problem = fractionalCutProblem()
        val objective = fractionalCutObjective()
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val opened = FiniteBnbAdapter.opening(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig)),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { Double.POSITIVE_INFINITY },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
        ).complete()
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            val root = BnbNode(
                id = 0L,
                parent = null,
                depth = 0,
                boundChanges = emptyList(),
                localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY,
                exactDualBound = null,
                warmBasis = null,
                branchColumn = -1,
                branchUpper = false,
                branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY,
                estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val lp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            var downZeroEstimate = Double.NaN
            for (col in 0 until 3) {
                val probe = assertNotNull(
                    it.probeColumn(root, lp, col, 0L, iterationLimit = 50, ExecutionControl.Never),
                    "expected probe on column $col to succeed",
                )
                val downObj = assertNotNull(probe.down.objective, "expected finite down objective for col $col")
                val upObj = assertNotNull(probe.up.objective, "expected finite up objective for col $col")
                assertTrue(downObj >= lp.objective - 1e-6, "probe down bound must not fall below parent LP")
                assertTrue(upObj >= lp.objective - 1e-6, "probe up bound must not fall below parent LP")
                if (col == 0) downZeroEstimate = downObj
            }
            val child = BnbNode(
                id = 1L,
                parent = root,
                depth = 1,
                boundChanges = listOf(
                    BnbBoundChange(0, upper = true, 0L),
                ),
                localRows = emptyList(),
                dualBound = lp.certifiedBound,
                exactDualBound = null,
                warmBasis = lp.basis,
                branchColumn = 0,
                branchUpper = true,
                branchFraction = 0.5,
                parentLpObjective = lp.objective,
                estimate = lp.certifiedBound,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(child, ExecutionControl.Never))
            val childLp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(child, lp.basis, ExecutionControl.Never))
            assertEquals(downZeroEstimate, childLp.objective, 1e-5)
            assertTrue(childLp.primal[0] <= 1e-6, "expected child plunge to respect x0 <= 0")
        }
    }

    @Test
    fun `in root restart runs root probing and cuts to tighten dual bound and fix variables`() {
        // 2*x0 - y <= 0, y <= 1, 2*x1 + 2*x2 <= 3, min -2*x0 - 2*x1 - 2*x2 over x_i in [0, 1], y in [0, 10].
        // Root LP gives x0=0.5, x1=1, x2=0.5 (bound -4.0). Probing x0 >= 1 at level 0 detects LP infeasibility
        // (2 - y <= 0, y <= 1), fixing x0 = 0 at root and cutting 2*x1 + 2*x2 <= 3 to tighten the bound to -2.0.
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 1) },
            factors = listOf(
                Linear.real(
                    intArrayOf(0), doubleArrayOf(2.0),
                    intArrayOf(0), doubleArrayOf(-1.0),
                    LinearOp.LE, 0.0,
                ),
                Linear.real(
                    intArrayOf(), doubleArrayOf(),
                    intArrayOf(0), doubleArrayOf(1.0),
                    LinearOp.LE, 1.0,
                ),
                Linear(intArrayOf(2, 2), intArrayOf(1, 2), LinearOp.LE, 3),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-2L, -2L, -2L))
        val lpConfig = LpConfig(LpEmphasis.DEFAULT)
        val params = BacktrackParams(
            randomSeed = 0L,
            relaxation = LpBacktrackConfig(lpConfig = lpConfig),
            toleranceCheck = { s ->
                val y = s.reals[0]
                y in -1e-6..1.0 + 1e-6 && 2.0 * s.ints[0] - y <= 1e-6 && 2L * s.ints[1] + 2L * s.ints[2] <= 3L
            },
        )
        val opened = FiniteBnbAdapter.opening(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { Double.POSITIVE_INFINITY },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
        ).complete()
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            BnbEngine(it, BnbConfig(rootCutRounds = false).withLpTolerances()).use { engine ->
                // Process root node (no root cuts yet -> root LP bound is -4.0 and branches on x0/x2).
                val paused = engine.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 1L)
                assertNull(paused)
                val boundBefore = engine.globalDualBound
                assertTrue(boundBefore <= -3.5, "expected initial root bound near -4.0, got $boundBefore")

                // Trigger a full in-root restart: probes x0 -> fixes x0 = 0 at level 0 and runs root cuts.
                engine.restart(ExecutionControl.Never)
                assertEquals(0L, it.session.intDomain(0).max, "expected root probing to fix x0 = 0")
                assertTrue(
                    engine.globalDualBound > boundBefore + 0.5,
                    "expected in-root restart to raise globalDualBound from $boundBefore to ${engine.globalDualBound}",
                )

                val opt = assertIs<BnbTerminal.Optimal>(engine.run(ExecutionControl.Never))
                assertEquals(-2.0, opt.objective, 1e-6)
            }
        }
    }

    @Test
    fun `standalone in root restart below root pops cp trail before probing`() {
        // Same problem without any shared pools or learned clauses: stepping to a depth-1 child leaves
        // session at level > 0, and explicit restart() must still pop CP to root and probe x0 = 0.
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 1) },
            factors = listOf(
                Linear.real(
                    intArrayOf(0), doubleArrayOf(2.0),
                    intArrayOf(0), doubleArrayOf(-1.0),
                    LinearOp.LE, 0.0,
                ),
                Linear.real(
                    intArrayOf(), doubleArrayOf(),
                    intArrayOf(0), doubleArrayOf(1.0),
                    LinearOp.LE, 1.0,
                ),
                Linear(intArrayOf(2, 2), intArrayOf(1, 2), LinearOp.LE, 3),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-2L, -2L, -2L))
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val params = BacktrackParams(
            randomSeed = 0L,
            relaxation = LpBacktrackConfig(lpConfig = lpConfig),
            toleranceCheck = { s ->
                val y = s.reals[0]
                y in -1e-6..1.0 + 1e-6 && 2.0 * s.ints[0] - y <= 1e-6 && 2L * s.ints[1] + 2L * s.ints[2] <= 3L
            },
        )
        val opened = FiniteBnbAdapter.opening(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { Double.POSITIVE_INFINITY },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
        ).complete()
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        adapter.use {
            BnbEngine(it, BnbConfig(rootCutRounds = false, inRootRestarts = false).withLpTolerances()).use { engine ->
                // Advance 2 nodes so session sits at a depth-1 branch below root with no shared pools wired.
                engine.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 2L)
                engine.restart(ExecutionControl.Never)
                assertEquals(0L, it.session.intDomain(0).max, "expected standalone restart to pop CP and fix x0 = 0")
            }
        }
    }

    @Test
    fun `in root restart in exact mode keeps exact optimality without float probe fixings`() {
        val problem = fractionalCutProblem()
        val objective = fractionalCutObjective()
        val lpConfig = LpConfig(LpEmphasis.DEFAULT)
        val tuning = BnbTuning.DEFAULT.copy(inRootRestartMinNodes = 2L, inRootRestartMaxCount = 2)
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig)),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(false),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = BnbConfig(rootCutRounds = false, inRootRestarts = true, tuning = tuning)
                .withLpTolerances(numericalMode = false),
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals(-2.0, opt.objective, 1e-6)
        }
    }

    @Test
    fun `pure continuous lp finds optimal witness in numerical and exact modes`() {
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = listOf(
                Linear.real(
                    intArrayOf(), doubleArrayOf(),
                    intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, 1.0),
                    LinearOp.GE, 4.0,
                ),
                Linear.real(
                    intArrayOf(), doubleArrayOf(),
                    intArrayOf(0, 1), doubleArrayOf(2.0, 1.0),
                    LinearOp.LE, 6.0,
                ),
                Linear.real(
                    intArrayOf(), doubleArrayOf(),
                    intArrayOf(1, 2), doubleArrayOf(1.0, 2.0),
                    LinearOp.LE, 5.0,
                ),
            ),
            numRealVars = 3,
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(10.0, 10.0, 10.0),
        ).bake()
        val objective = LinearObjective(realCoefficients = doubleArrayOf(4.0, 2.0, 1.0))
        val check: (Sample) -> Boolean = { s ->
            val y0 = s.reals[0]
            val y1 = s.reals[1]
            val y2 = s.reals[2]
            y0 in -1e-6..10.0 + 1e-6 &&
                y1 in -1e-6..10.0 + 1e-6 &&
                y2 in -1e-6..10.0 + 1e-6 &&
                y0 + y1 + y2 >= 4.0 - 1e-6 &&
                2.0 * y0 + y1 <= 6.0 + 1e-6 &&
                y1 + 2.0 * y2 <= 5.0 + 1e-6
        }
        val lpConfig = LpConfig(LpEmphasis.DEFAULT)

        for (numerical in listOf(true, false)) {
            FiniteBnbSearch(
                problem = problem,
                objective = objective,
                params = BacktrackParams(
                    randomSeed = 0L,
                    relaxation = LpBacktrackConfig(lpConfig = lpConfig),
                    toleranceCheck = if (numerical) check else null,
                ),
                lpConfig = lpConfig,
                solveContext = LpSolveContext.finite(numerical),
                readExternalBound = { Double.POSITIVE_INFINITY },
            ).use { search ->
                val opt = assertIs<MinimizeResult.Optimal>(
                    search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
                    "numerical=$numerical",
                )
                assertEquals(7.0, opt.objective, 1e-6, "numerical=$numerical")
                if (!numerical) assertNotNull(opt.assignment.exactReals)
                assertTrue(check(opt.assignment), "numerical=$numerical")
            }
        }
    }

    @Test
    fun `fixed leaf reoptimizes reals when reduced cost fixing changes discrete assignment`() {
        // Root LP sits at x0 = 1/3, x1 = 0, y = 2/3 (objective 4/3). Under external cutoff 5.0,
        // reduced-cost fixing pins x1 = 0 and CP propagates x0 = 1. The stale node LP point y = 2/3
        // remains feasible for y >= 1 - x0 but is suboptimal (2.667 vs true optimum 2.0 at y = 0).
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
            factors = listOf(
                Linear(intArrayOf(3, 3), intArrayOf(0, 1), LinearOp.GE, 1),
                Linear.real(
                    intArrayOf(0), doubleArrayOf(-1.0),
                    intArrayOf(0), doubleArrayOf(-1.0),
                    LinearOp.LE, -1.0,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        ).bake()
        val objective = LinearObjective(
            intCoefficients = longArrayOf(2L, 100L),
            realCoefficients = doubleArrayOf(1.0),
        )
        val check: (Sample) -> Boolean = { s ->
            val y = s.reals[0]
            y in -1e-6..10.0 + 1e-6 &&
                3L * s.ints[0] + 3L * s.ints[1] >= 1L &&
                s.ints[0] + y >= 1.0 - 1e-6
        }
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))

        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(
                randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig), toleranceCheck = check,
            ),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { 5.0 },
            bnbConfig = BnbConfig(rootCutRounds = false).withLpTolerances(),
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals(2.0, opt.objective, 1e-6)
            assertEquals(listOf(1L, 0L), opt.assignment.ints.toList())
            assertEquals(0.0, opt.assignment.reals[0], 1e-6)
        }
    }

    @Test
    fun `fallback branching splits wide sparse integer domain without midpoint overflow`() {
        val wide = 6_000_000_000_000_000_000L
        val problem = intProblem(
            arrayOf(intDomainFromSurvivors(longArrayOf(-wide, wide)), IntDomain(0L, wide)),
            Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
            Linear(intArrayOf(-1, -1), intArrayOf(0, 1), LinearOp.LE, 0),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(0L, 1L))
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))

        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(
                randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig), nodeBudget = NodeBudget(20L),
            ),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = BnbConfig(rootCutRounds = false).withLpTolerances(),
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            assertEquals(wide.toDouble(), opt.objective, 1e6)
            assertTrue(opt.assignment.ints[0] == -wide || opt.assignment.ints[0] == wide)
            assertEquals(wide, opt.assignment.ints[1])
        }
    }
}
