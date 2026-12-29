package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BnbEngineParallelTest {
    // Multi-constraint 0-1 packing MIP generating a non-trivial search tree for parallel stealing tests.
    private fun multiNodePackingProblem(): Pair<BakedProblem, LinearObjective> {
        val problem = intProblem(
            Array(10) { IntDomain(0, 1) },
            Linear(intArrayOf(2, 2, 2, 0, 0, 0, 0, 0, 0, 0), IntArray(10) { it }, LinearOp.LE, 3),
            Linear(intArrayOf(0, 0, 2, 2, 2, 0, 0, 0, 0, 0), IntArray(10) { it }, LinearOp.LE, 3),
            Linear(intArrayOf(0, 0, 0, 0, 2, 2, 2, 0, 0, 0), IntArray(10) { it }, LinearOp.LE, 3),
            Linear(intArrayOf(0, 0, 0, 0, 0, 0, 2, 2, 2, 0), IntArray(10) { it }, LinearOp.LE, 3),
            Linear(intArrayOf(2, 0, 0, 0, 0, 0, 0, 0, 2, 2), IntArray(10) { it }, LinearOp.LE, 3),
            Linear(intArrayOf(3, 2, 2, 3, 2, 2, 3, 2, 2, 3), IntArray(10) { it }, LinearOp.LE, 11),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-5, -4, -5, -4, -5, -4, -5, -4, -5, -4))
        return problem to objective
    }

    @Test
    fun `parallel work stealing tree search matches single worker optimum and shares one tree`() {
        val (problem, objective) = multiNodePackingProblem()
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val bnbConfig = BnbConfig(rootCutRounds = false, plungeLimit = 2)

        fun createAdapter(idx: Int): FiniteBnbAdapter {
            val opened = FiniteBnbAdapter.opening(
                problem = problem,
                objective = objective,
                params = BacktrackParams(randomSeed = idx.toLong(), lpConfig = lpConfig),
                lpConfig = lpConfig,
                solveContext = LpSolveContext.finite(true),
                sink = SolveStatsSink("bnb", LpRoute.NODE),
                boundSupplier = { Double.POSITIVE_INFINITY },
                onLocalIncumbent = { _, _ -> },
                onDualBound = {},
                stop = ExecutionControl.Never,
            ).complete()
            return assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        }

        val single = BnbEngine.runParallel(1, bnbConfig, ExecutionControl.Never, createAdapter = ::createAdapter)
        val parallel = BnbEngine.runParallel(4, bnbConfig, ExecutionControl.Never, createAdapter = ::createAdapter)

        val singleOpt = assertIs<BnbTerminal.Optimal>(single.terminal)
        val parallelOpt = assertIs<BnbTerminal.Optimal>(parallel.terminal)
        assertEquals(singleOpt.objective, parallelOpt.objective, 1e-6)
        val sample = assertIs<com.eignex.klause.solution.Sample>(parallelOpt.witness)
        assertEquals(parallelOpt.objective, objective.evaluate(sample), 1e-6)
        assertTrue(parallel.stats.nodesProcessed > 0L)
        assertEquals(4, parallel.workerStats.size)
    }

    @Test
    fun `parallel work stealing tree search proves infeasibility without premature exhaustion`() {
        // 2*(x0+x1+x2+x3+x4) == 5 with x_i in [0, 1] is LP-feasible and integer-infeasible.
        val problem = intProblem(
            Array(5) { IntDomain(0, 1) },
            Linear(intArrayOf(2, 2, 2, 2, 2), intArrayOf(0, 1, 2, 3, 4), LinearOp.EQ, 5),
        ).bake()
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        val bnbConfig = BnbConfig(rootCutRounds = false, dfsTieBreak = true, plungeLimit = 1)

        val parallel = BnbEngine.runParallel(4, bnbConfig, ExecutionControl.Never) { idx ->
            val opened = FiniteBnbAdapter.opening(
                problem = problem,
                objective = null,
                params = BacktrackParams(randomSeed = idx.toLong(), lpConfig = lpConfig),
                lpConfig = lpConfig,
                solveContext = LpSolveContext.finite(true),
                sink = SolveStatsSink("bnb", LpRoute.NODE),
                boundSupplier = { Double.POSITIVE_INFINITY },
                onLocalIncumbent = { _, _ -> },
                onDualBound = {},
                stop = ExecutionControl.Never,
            ).complete()
            assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
        }

        assertIs<BnbTerminal.Infeasible>(parallel.terminal)
        assertTrue(parallel.stats.nodesProcessed > 1L)
    }

    @Test
    fun `single worker search with automatic in root restarts is deterministic across repeated runs`() {
        val (problem, objective) = multiNodePackingProblem()
        val lpConfig = LpConfig(LpEmphasis.DEFAULT)
        val tuning = BnbTuning.DEFAULT.copy(inRootRestartMinNodes = 4L, inRootRestartMaxCount = 2)
        val bnbConfig = BnbConfig(inRootRestarts = true, tuning = tuning)

        fun runOnce(): MinimizeResult.Optimal = FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 7L, lpConfig = lpConfig),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = bnbConfig,
        ).use { search ->
            assertIs<MinimizeResult.Optimal>(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
        }

        val first = runOnce()
        val second = runOnce()
        assertEquals(first.objective, second.objective, 0.0)
        assertEquals(first.assignment.ints.toList(), second.assignment.ints.toList())
        assertEquals(first.objective, objective.evaluate(first.assignment), 1e-6)
    }

    @Test
    fun `shared tree preserves external cutoff dependency when a different worker exhausts the frontier`() {
        val shared = BnbSharedTree(concurrent = true)
        val cutoff = 5.0
        val workerA = object : IntegerNodeAdapter(numColumns = 1, upper = 1.0) {
            override fun externalIncumbentCutoff(): Double = cutoff
            override fun mayDependOnExternalCutoff(): Boolean = true
            override fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome =
                if (node.depth > 0 && node.branchUpper) BnbPropagationOutcome.Infeasible()
                else BnbPropagationOutcome.Consistent()

            override fun relaxation(node: BnbNode): BnbNodeLpResult =
                BnbNodeLpResult.Optimal(0.0, 0.0, null, doubleArrayOf(0.5), doubleArrayOf(), null, 1)

            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck =
                BnbIncumbentCheck.NeedsBranching()

            override fun children(node: BnbNode): List<BnbBranchChild> =
                listOf(halfChild(0, upper = true), halfChild(0, upper = false))
        }
        val workerB = object : IntegerNodeAdapter(numColumns = 1, upper = 1.0) {
            override fun externalIncumbentCutoff(): Double = cutoff
            override fun mayDependOnExternalCutoff(): Boolean = false
            override fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome =
                BnbPropagationOutcome.Infeasible()

            override fun relaxation(node: BnbNode): BnbNodeLpResult =
                BnbNodeLpResult.Infeasible(exactCertified = false)

            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck =
                BnbIncumbentCheck.Infeasible

            override fun children(node: BnbNode): List<BnbBranchChild> = emptyList()
        }

        BnbEngine(workerA, firstFractional, shared.pseudocosts, shared = shared).use { engineA ->
            BnbEngine(workerB, firstFractional, shared.pseudocosts, shared = shared).use { engineB ->
                // Worker A expands root (2 children) and closes left child under a cutoff-dependent deduction.
                assertNull(engineA.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 2L))
                // Worker B (without external cutoff dependency) steals the remaining child and exhausts the tree.
                val terminal = engineB.run(ExecutionControl.Never)
                val exhausted = assertIs<BnbTerminal.ExhaustedByCutoff>(terminal)
                assertEquals(cutoff, exhausted.cutoff, 0.0)
            }
        }
    }

    @Test
    fun `shared bnb trees registry shares compatible layouts and isolates distinct modes`() {
        val registry = SharedBnbTrees()
        val cfg = BnbConfig()
        val keyA = BnbTreeLayoutKey(
            numColumns = 2,
            numericalMode = true,
            satisfactionOnly = false,
            colVarId = intArrayOf(0, 1),
            colIsBool = booleanArrayOf(false, false),
            colRealId = intArrayOf(-1, -1),
            colRealSign = intArrayOf(0, 0),
        )
        val keySame = BnbTreeLayoutKey(
            numColumns = 2,
            numericalMode = true,
            satisfactionOnly = false,
            colVarId = intArrayOf(0, 1),
            colIsBool = booleanArrayOf(false, false),
            colRealId = intArrayOf(-1, -1),
            colRealSign = intArrayOf(0, 0),
        )
        val keyExact = BnbTreeLayoutKey(
            numColumns = 2,
            numericalMode = false,
            satisfactionOnly = false,
            colVarId = intArrayOf(0, 1),
            colIsBool = booleanArrayOf(false, false),
            colRealId = intArrayOf(-1, -1),
            colRealSign = intArrayOf(0, 0),
        )
        val keyPermuted = BnbTreeLayoutKey(
            numColumns = 2,
            numericalMode = true,
            satisfactionOnly = false,
            colVarId = intArrayOf(1, 0),
            colIsBool = booleanArrayOf(false, false),
            colRealId = intArrayOf(-1, -1),
            colRealSign = intArrayOf(0, 0),
        )
        val treeA = registry.getOrCreate(keyA, cfg)
        assertTrue(treeA === registry.getOrCreate(keySame, cfg))
        assertTrue(treeA !== registry.getOrCreate(keyExact, cfg))
        assertTrue(treeA !== registry.getOrCreate(keyPermuted, cfg))
    }
}
