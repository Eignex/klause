package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class FiniteBnbAdapterCutsTest {
    @Test
    fun `root cuts defer to next slice instead of aborting permanently when slice expires`() {
        val problem = fractionalCutProblem()
        val objective = fractionalCutObjective()
        val lpConfig = LpConfig(LpEmphasis.AGGRESSIVE)
        val opened = FiniteBnbAdapter.opening(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig),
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

            // Slice 1 arrives at separateRootCuts with an already-expired slice stop -> defers once (paused).
            val expiredSlice = ExecutionControl { true }
            val deferred = assertIs<BnbNodeLpResult.Indeterminate>(it.separateRootCuts(root, lp, expiredSlice))
            assertTrue(deferred.paused, "expected root cuts to pause for next slice when slice budget expired")

            // Slice 2 runs with fresh budget -> deferred root cuts strictly tighten the root LP bound.
            val tightened = assertIs<BnbNodeLpResult.Optimal>(it.separateRootCuts(root, lp, ExecutionControl.Never))
            assertTrue(
                tightened.objective > lp.objective + 1e-6,
                "expected deferred root cuts to tighten root LP bound above ${lp.objective}, " +
                    "got ${tightened.objective}",
            )
        }
    }

    @Test
    fun `tree node cuts tighten child nodes without leaking local cuts across sibling branches`() {
        // Branching on x0 splits into two subproblems; child x0 = 0 exposes 2*x1 + 2*x2 <= 3 (tightened by
        // local cut x1 + x2 <= 1) while sibling x0 = 1 allows x1 + x2 = 2 via 2*x1 + 2*x2 - 2*x0 <= 3.
        val problem = intProblem(
            Array(3) { IntDomain(0, 1) },
            Linear(intArrayOf(-2, 2, 2), intArrayOf(0, 1, 2), LinearOp.LE, 3),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(5L, -2L, -2L))
        val lpConfig = LpConfig(LpEmphasis.DEFAULT)
        val bnbConfig = BnbConfig(
            rootCutRounds = false,
            tuning = BnbTuning(nodeCutMaxDepth = 4, nodeCutFullDepth = 2, nodeCutCadence = 1L, nodeCutMaxCuts = 4),
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = bnbConfig,
        ).use { search ->
            val opt = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
            )
            // Optimum is x0 = 0, x1 = 1, x2 = 0 (or x1 = 0, x2 = 1) with objective -2.
            assertEquals(-2.0, opt.objective, 1e-6)
        }
    }

    @Test
    fun `infeasible node and root cut separation survive lp row compaction`() {
        // Bounds-consistent in CP at x3 = 1, yet LP-infeasible since 2*(x0 + x1 + x2) >= 3 > 2.
        val problem = intProblem(
            Array(4) { IntDomain(0, 1) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1),
            Linear(intArrayOf(1, 1, 1, 1), intArrayOf(0, 1, 2, 3), LinearOp.LE, 2),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-1, -1, -1, -1))
        val lpConfig = LpConfig(LpEmphasis.AGGRESSIVE)
        val open = FiniteBnbAdapter.opening(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { Double.POSITIVE_INFINITY },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
            tuning = BnbTuning(
                nodeLpCompactRetiredRows = 1,
                inRootProbeCandidates = 0,
                inRootCutRoundsPerRestart = 1,
            ),
            lpTuning = LpTuning(cut = CutTuning(maxRootCutsPerRound = 1)),
        ).complete()
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(open).adapter
        adapter.use {
            val root = rootNode(id = 0L)
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val rootLp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            assertIs<BnbNodeLpResult.Optimal>(it.separateRootCuts(root, rootLp, ExecutionControl.Never))

            // Append scoped rows at depth 1, then run an in-root restart while they sit retired so
            // `separateStructuralCuts` binds `relaxation` above the post-compaction row count.
            val zero = ExactLpSide(ExactLpNumber.of(0L))
            val localRows = List(3) { col ->
                BnbLocalRow(
                    LpScopedRow(
                        id = 0L,
                        terms = ExactLpRowTerms.fromColumns(intArrayOf(col, 3)) { ExactLpNumber.of(1L) },
                        rhs = ExactLpNumber.of(2L),
                        logical = ExactLpColumn(ExactLpBounds(lower = zero), integral = false),
                        metadata = ExactLpRow(global = false),
                    ),
                )
            }
            val depthOne = BnbNode(
                id = 1L,
                parent = root,
                depth = 1,
                boundChanges = listOf(BnbBoundChange(0, upper = false, ExactLpNumber.of(1L))),
                localRows = localRows,
                dualBound = rootLp.certifiedBound,
                exactDualBound = rootLp.exactBound,
                warmBasis = rootLp.basis,
                branchColumn = 0,
                branchUpper = false,
                branchFraction = 0.5,
                parentLpObjective = rootLp.objective,
                estimate = rootLp.certifiedBound,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(depthOne, ExecutionControl.Never))
            val rowsBeforeCompact = it.driver.solver.state.model.m

            it.onInRootRestart(ExecutionControl.Never)

            val sibling = BnbNode(
                id = 2L,
                parent = root,
                depth = 1,
                boundChanges = listOf(BnbBoundChange(1, upper = false, ExactLpNumber.of(1L))),
                localRows = emptyList(),
                dualBound = rootLp.certifiedBound,
                exactDualBound = rootLp.exactBound,
                warmBasis = null,
                branchColumn = 1,
                branchUpper = false,
                branchFraction = 0.5,
                parentLpObjective = rootLp.objective,
                estimate = rootLp.certifiedBound,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(sibling, ExecutionControl.Never))

            val infeasibleNode = BnbNode(
                id = 3L,
                parent = root,
                depth = 1,
                boundChanges = listOf(BnbBoundChange(3, upper = false, ExactLpNumber.of(1L))),
                localRows = emptyList(),
                dualBound = rootLp.certifiedBound,
                exactDualBound = rootLp.exactBound,
                warmBasis = null,
                branchColumn = 3,
                branchUpper = false,
                branchFraction = 0.5,
                parentLpObjective = rootLp.objective,
                estimate = rootLp.certifiedBound,
            )
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(infeasibleNode, ExecutionControl.Never))
            assertTrue(it.driver.solver.state.model.m < rowsBeforeCompact)

            assertIs<BnbNodeLpResult.Infeasible>(it.solveNodeLp(infeasibleNode, null, ExecutionControl.Never))
            it.onInRootRestart(ExecutionControl.Never)
        }
    }

    @Test
    fun `root cut rounds should tighten a numerical mip with open-sided continuous columns`() {
        // Compact 3-player, 2-bin max-min ball distribution:
        // min -z s.t. z - x_i <= 0, 2*x_i - sum_j y_{i,j} = 0, sum_i y_{i,j} = 2,
        // with open-above continuous z, x_i in [0, +inf) and binary y_{i,j} in [0, 1].
        // Root LP optimum is -2/3; integer optimum is -0.5.
        val factors = buildList {
            for (i in 0 until 3) {
                add(
                    Linear.real(
                        intArrayOf(),
                        doubleArrayOf(),
                        intArrayOf(0, i + 1),
                        doubleArrayOf(1.0, -1.0),
                        LinearOp.LE,
                        0.0,
                    ),
                )
                add(
                    Linear.real(
                        intArrayOf(i * 2, i * 2 + 1),
                        doubleArrayOf(-1.0, -1.0),
                        intArrayOf(i + 1),
                        doubleArrayOf(2.0),
                        LinearOp.EQ,
                        0.0,
                    ),
                )
            }
            for (j in 0 until 2) {
                add(Linear(intArrayOf(1, 1, 1), intArrayOf(j, 2 + j, 4 + j), LinearOp.EQ, 2))
            }
        }
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 6,
            intDomains = Array(6) { IntDomain(0, 1) },
            factors = factors,
            numRealVars = 4,
            realLower = DoubleArray(4) { 0.0 },
            realUpper = DoubleArray(4) { Double.POSITIVE_INFINITY },
        ).bake()
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0, 0.0, 0.0, 0.0))
        val lpConfig = LpConfig(LpEmphasis.DEFAULT)
        val open = FiniteBnbAdapter.opening(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            sink = SolveStatsSink(backend = "bnb"),
            boundSupplier = { Double.POSITIVE_INFINITY },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = ExecutionControl.Never,
        ).complete()
        val adapter = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(open).adapter
        adapter.use {
            val root = rootNode(id = 0L)
            assertIs<BnbPropagationOutcome.Consistent>(it.syncToNode(root, ExecutionControl.Never))
            val rootLp = assertIs<BnbNodeLpResult.Optimal>(it.solveNodeLp(root, null, ExecutionControl.Never))
            val tightened = assertIs<BnbNodeLpResult.Optimal>(
                it.separateRootCuts(root, rootLp, ExecutionControl.Never),
            )

            assertTrue(it.rootCutRoundsRun >= 1)
            assertTrue(it.rootCutsAddedCount >= 1)
            assertTrue(tightened.certifiedBound > rootLp.certifiedBound + 1e-3)
            assertTrue(tightened.certifiedBound <= -0.5 + 1e-6)
        }
    }
}
