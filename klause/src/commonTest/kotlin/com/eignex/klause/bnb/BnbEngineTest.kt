package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.ResumableMinimize
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bnb.BnbNodeLpDriver
import com.eignex.klause.lp.bnb.lpBasis
import com.eignex.klause.lp.bnb.withLpTolerances
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.cut.ModelCutSeparator
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.exactColumn
import com.eignex.klause.lp.engine.exactEntries
import com.eignex.klause.lp.engine.exactModel
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.round
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BnbEngineTest {
    @Test
    fun `restart preserves all open nodes and persistent global dual bound`() {
        val model = binaryKnapsackModel()
        val driver = numericalDriver(model)
        val adapter = SimpleMipAdapter(driver, model)
        val engine = BnbEngine(
            adapter = adapter,
            config = BnbConfig(plungeLimit = 2, rootCutRounds = false).withLpTolerances(),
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
    fun `the trailed and best bound frontiers prove the same integer optimum`() {
        val problem = intProblem(
            Array(2) { IntDomain(0, 4) },
            Linear(intArrayOf(2, 3), intArrayOf(0, 1), LinearOp.GE, 7),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(3, 4))

        val trailed = ResumableMinimize(BacktrackSolver(problem), objective, BacktrackParams(randomSeed = 0L)).use {
            assertIs<MinimizeResult.Optimal>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
        }
        val explicit = finiteSearch(problem, objective, numerical = false).use { it.optimum() }

        assertEquals(10.0, trailed.objective)
        assertEquals(trailed.objective, explicit.objective)
        assertEquals(listOf(2L, 1L), trailed.assignment.ints.toList())
        assertEquals(trailed.assignment.ints.toList(), explicit.assignment.ints.toList())
    }

    @Test
    fun `finite bnb search proves optimum with default root cuts in exact and numerical modes`() {
        // Minimize x0 + x1 + x2 + x3 s.t. 2*x_i + 2*x_j >= 1 (so at least 2 vars must be 1 -> opt = 2),
        // with fractional LP relaxation 0.5 + 0.5 + 0.5 + 0.5 = 2 or knapsack cover cuts.
        val problem = intProblem(
            Array(5) { IntDomain(0, 1) },
            Linear(intArrayOf(3, 3, 3, 2, 2), intArrayOf(0, 1, 2, 3, 4), LinearOp.LE, 5),
            Linear(intArrayOf(2, 2, 2, 3, 3), intArrayOf(0, 1, 2, 3, 4), LinearOp.LE, 5),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(-5, -4, -4, -3, -3))
        for (numerical in listOf(true, false)) {
            finiteSearch(problem, objective, numerical = numerical).use { search ->
                val opt = search.optimum()
                assertEquals(-8.0, opt.objective, 1e-6)
                if (numerical) {
                    assertEquals(0.0, opt.stats.lp.certified.sum)
                    assertEquals(0.0, opt.stats.lp.rationalFallbacks.sum)
                }
            }
        }
    }

    @Test
    fun `finite bnb search pauses when lp work exhausts slice budget and retains work on close`() {
        val factors = buildList {
            for (cycle in 0 until 4) {
                val base = cycle * 7
                for (i in 0 until 7) {
                    add(Linear(intArrayOf(1, 1), intArrayOf(base + i, base + (i + 1) % 7), LinearOp.LE, 1))
                }
            }
        }
        val problem = intProblem(Array(28) { IntDomain(0, 1) }, *factors.toTypedArray()).bake()
        val objective = LinearObjective(intCoefficients = LongArray(28) { -1L })
        val search = FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(
                randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = LpConfig(LpEmphasis.DEFAULT)),
            ),
            lpConfig = LpConfig(LpEmphasis.DEFAULT),
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = BnbConfig(rootCutRounds = false).withLpTolerances(),
        )
        val pausedWork: Long
        val finalResult = search.use {
            val firstSlice = it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 5L) {}
            assertNull(firstSlice, "expected LP work to exhaust the 5-node slice budget before finishing")
            val pausedNodes = it.stats.search.nodes.sum.toLong()
            assertTrue(pausedNodes < 5L, "expected LP work to pause before 5 B&B nodes, got $pausedNodes")
            pausedWork = it.work
            assertTrue(pausedWork >= 5L, "expected charged work ($pausedWork) to reach the 5-node slice budget")
            val opt = it.optimum()
            assertEquals(-12.0, opt.objective, 1e-6)
            opt
        }
        assertTrue(search.work >= pausedWork, "expected retained work (${search.work}) to survive close")
        assertTrue(
            search.work > finalResult.stats.search.nodes.sum.toLong(),
            "expected retained work (${search.work}) to include LP work beyond search nodes",
        )
    }

    @Test
    fun `external cutoff tighter than local incumbent returns ExhaustedByCutoff instead of false Optimal`() {
        var externalCutoff = Double.POSITIVE_INFINITY
        val adapter = object : IntegerNodeAdapter(numColumns = 1, upper = 1.0) {
            override fun externalIncumbentCutoff(): Double = externalCutoff
            override fun relaxation(node: BnbNode): BnbNodeLpResult = when {
                node.depth == 0 -> relaxationOptimum(8.0, doubleArrayOf(0.5))
                node.boundChanges.first().upper -> relaxationOptimum(15.0, doubleArrayOf(0.0))
                else -> relaxationOptimum(12.0, doubleArrayOf(1.0))
            }
            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck {
                if (node.depth == 0) return BnbIncumbentCheck.NeedsBranching()
                // Left child gives local incumbent 15.0, then a peer publishes external cutoff 10.0.
                externalCutoff = 10.0
                return BnbIncumbentCheck.Feasible(result.objective, null, "w")
            }
            override fun children(node: BnbNode): List<BnbBranchChild> = listOf(
                halfChild(0, upper = true).copy(
                    boundChanges = listOf(BnbBoundChange(0, upper = true, 0L)),
                ),
                halfChild(0, upper = false).copy(
                    boundChanges = listOf(BnbBoundChange(0, upper = false, 1L)),
                ),
            )
        }
        val terminal = BnbEngine(adapter, firstFractional).run(ExecutionControl.Never)
        val exhausted = assertIs<BnbTerminal.ExhaustedByCutoff>(terminal)
        assertEquals(10.0, exhausted.cutoff, 1e-9)
        assertEquals(15.0, exhausted.incumbentObjective ?: Double.NaN, 1e-9)
    }

    @Test
    fun `optimality gap prune preserves gapClosed and gapFloor when sibling is infeasible`() {
        val adapter = object : IntegerNodeAdapter(numColumns = 1, upper = 2.0) {
            override fun closesGap(
                incumbent: Double,
                exactIncumbent: BigFraction?,
                bound: Double,
                exactBound: BigFraction?,
            ): Boolean = incumbent - bound <= 2.0
            override fun relaxation(node: BnbNode): BnbNodeLpResult = when (node.depth) {
                0 -> relaxationOptimum(5.0, doubleArrayOf(0.5))
                else -> when (node.branchColumn) {
                    0 -> relaxationOptimum(11.0, doubleArrayOf(0.0))
                    1 -> relaxationOptimum(9.5, doubleArrayOf(1.5))
                    else -> BnbNodeLpResult.Infeasible(exactCertified = false)
                }
            }
            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck = when {
                node.depth == 0 -> BnbIncumbentCheck.NeedsBranching()
                node.branchColumn == 0 -> BnbIncumbentCheck.Feasible(11.0, null, "w11")
                else -> BnbIncumbentCheck.NeedsBranching()
            }
            override fun children(node: BnbNode): List<BnbBranchChild> =
                listOf(halfChild(0, upper = true), halfChild(1, upper = false), halfChild(2, upper = false))
        }
        val opt = assertIs<BnbTerminal.Optimal>(BnbEngine(adapter, firstFractional).run(ExecutionControl.Never))
        assertTrue(opt.gapClosed)
        assertEquals(11.0, opt.objective, 1e-9)
        assertEquals(9.5, opt.dualBound, 1e-9)
    }

    @Test
    fun `accepting incumbent mid node preserves active node bound in global dual bound`() {
        var maxDualObservedDuringRoot = Double.NEGATIVE_INFINITY
        val adapter = object : IntegerNodeAdapter(numColumns = 1, upper = 1.0) {
            override fun onDualBoundImproved(bound: Double, exactBound: BigFraction?) {
                if (bound > maxDualObservedDuringRoot) maxDualObservedDuringRoot = bound
            }
            override fun relaxation(node: BnbNode): BnbNodeLpResult = when {
                node.depth == 0 -> relaxationOptimum(4.0, doubleArrayOf(0.5))
                node.branchUpper -> relaxationOptimum(5.0, doubleArrayOf(0.5))
                else -> relaxationOptimum(8.0, doubleArrayOf(1.0))
            }
            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck = when {
                node.depth == 0 -> BnbIncumbentCheck.NeedsBranching()
                // Node with dualBound=5 finds heuristic incumbent 7.0 while sibling has dualBound=8 (pruned!).
                node.depth == 1 && node.branchUpper -> BnbIncumbentCheck.Feasible(7.0, null, "heur")
                else -> BnbIncumbentCheck.Feasible(result.objective, null, "leaf")
            }
            override fun children(node: BnbNode): List<BnbBranchChild> =
                listOfNotNull(halfChild(0, upper = true), halfChild(0, upper = false).takeIf { node.depth == 0 })
        }
        val engine = BnbEngine(adapter, firstFractional.copy(plungeLimit = 1))
        // Step through root + first child (which accepts heuristic incumbent 7.0 while active dualBound is 5.0).
        engine.runSlice(ExecutionControl.Never, sliceNodes = 2L)
        assertTrue(engine.globalDualBound <= 5.0 + 1e-9, "globalDualBound ${engine.globalDualBound} jumped past 5.0")
        assertTrue(maxDualObservedDuringRoot <= 5.0 + 1e-9)
    }

    @Test
    fun `exhausted tree preserves bound pruning tolerance floor when node pruned below incumbent`() {
        val adapter = object : IntegerNodeAdapter(numColumns = 1, upper = 1.0) {
            override fun relaxation(node: BnbNode): BnbNodeLpResult = when {
                node.depth == 0 -> relaxationOptimum(-10.0, doubleArrayOf(0.5))
                node.branchUpper -> relaxationOptimum(0.0, doubleArrayOf(0.0))
                else -> relaxationOptimum(-5e-5, doubleArrayOf(0.5))
            }
            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck = when {
                node.depth == 0 -> BnbIncumbentCheck.NeedsBranching()
                node.branchUpper -> BnbIncumbentCheck.Feasible(0.0, BigFraction.ZERO, "opt", canCloseLeaf = true)
                else -> BnbIncumbentCheck.NeedsBranching()
            }
            override fun children(node: BnbNode): List<BnbBranchChild> =
                listOf(halfChild(0, upper = true), halfChild(0, upper = false))
        }
        val opt = assertIs<BnbTerminal.Optimal>(
            BnbEngine(adapter, firstFractional.copy(boundPruningTolerance = 1e-4)).run(ExecutionControl.Never),
        )
        assertFalse(opt.gapClosed)
        assertEquals(0.0, opt.objective, 1e-12)
        assertEquals(-5e-5, opt.dualBound, 1e-12)
    }

    @Test
    fun `reduced cost fixing preserves near boundary integer optimum`() {
        // Minimize 1999999 * x0 + 2000000 * x1 s.t. x0 + x1 >= 1, x0, x1 in {0, 1}.
        // If incumbent x0=0, x1=1 (cutoff = 2_000_000) is known, LP bound = 1_999_999,
        // moving x0 from 0 to 1 still achieves 1_999_999 < 2_000_000 (the unique optimum!).
        val problem = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1_999_999L, 2_000_000L))
        val params = BacktrackParams(randomSeed = 0L)
        val search = finiteSearch(problem, objective, params = params, externalBound = 2_000_000.0)
        search.use {
            assertEquals(1_999_999.0, it.optimum().objective, 1e-6)
        }
    }

    @Test
    fun `model cut separator keeps valid points when a mir row has a tiny negative coefficient`() {
        // Row 2 x0 - 1e-12 x1 <= 1 with x0 in [0, 1] int, x1 in [0, 1e12] real.
        // Feasible integer point: x0 = 1, x1 = 1e12 (2*1 - 1e-12*1e12 = 1 <= 1).
        // Any valid cut must be satisfied by (1.0, 1e12).
        val mirModel = exactModel(
            listOf(
                exactColumn(0L, 1L),
                ExactLpColumn(
                    ExactLpBounds(ExactLpSide(ExactLpNumber.of(0L)), ExactLpSide(ExactLpNumber.ofIeee(1e12))),
                    integral = false,
                ),
                exactColumn(0L, integral = false),
            ),
            matrix = listOf(exactEntries(2L), listOf(ExactLpEntry(0, ExactLpNumber.ofIeee(-1e-12)))),
            rhs = longArrayOf(1L),
            costs = longArrayOf(-1L, 0L, 0L),
        )
        val mirCuts = numericalCuts(mirModel, doubleArrayOf(0.5, 0.0))
        for (cut in mirCuts) {
            var lhs = 0.0
            for (i in cut.columns.indices) {
                assertTrue(abs(cut.coefficients[i]) >= 1e-9, "Cut emitted subnormal/tiny coeff ${cut.coefficients[i]}")
                val xVal = if (cut.columns[i] == 0) 1.0 else 1e12
                lhs += cut.coefficients[i] * xVal
            }
            assertTrue(lhs <= cut.rhs + 1e-6, "MIR cut violated by valid point (1, 1e12): $lhs > ${cut.rhs}")
        }
    }

    @Test
    fun `model cut separator emits no subnormal coefficient for a term that rounds to zero`() {
        // Row 4 x0 + x1 + 4 x2 <= 5 with x0,x1,x2 in {0,1} and primal (0.75, 0, 0.5).
        // With d=4, scaled(x1)=0.25 <= f0=0.25 -> fl=0, extra=0: must NOT emit -4.9E-324 on x1.
        val zeroCoeffModel = exactModel(
            listOf(exactColumn(0L, 1L), exactColumn(0L, 1L), exactColumn(0L, 1L), exactColumn(0L, integral = false)),
            matrix = listOf(exactEntries(4L), exactEntries(1L), exactEntries(4L)),
            rhs = longArrayOf(5L),
            costs = longArrayOf(-1L, 0L, -1L, 0L),
        )
        val zeroCuts = numericalCuts(zeroCoeffModel, doubleArrayOf(0.75, 0.0, 0.5))
        assertTrue(zeroCuts.isNotEmpty())
        for (cut in zeroCuts) {
            for (c in cut.coefficients) {
                assertTrue(abs(c) >= 1e-9, "MIR cut emitted subnormal/tiny coeff $c")
            }
        }
    }

    @Test
    fun `model cut separator does not round near integer zero half pairs`() {
        // Two near-integer rows: 0.99999996 x0 + x1 <= 100_000_000 and 0.99999996 x0 + x1 <= 100_000_001.
        // Sum has coeff 1.99999992 on x0 (strictly < 2!). Valid integer point: x0 = 100_000_001, x1 = 0.
        // {0,1/2}-CG must NOT round 1.99999992 up to 2 and cut off (100_000_001, 0).
        val zhModel = exactModel(
            listOf(
                exactColumn(0L, 200_000_000L),
                exactColumn(0L, 200_000_000L),
                exactColumn(0L, integral = false),
                exactColumn(0L, integral = false),
            ),
            matrix = listOf(
                listOf(
                    ExactLpEntry(0, ExactLpNumber.ofIeee(0.99999996)),
                    ExactLpEntry(1, ExactLpNumber.ofIeee(0.99999996)),
                ),
                listOf(ExactLpEntry(0, ExactLpNumber.of(1L)), ExactLpEntry(1, ExactLpNumber.of(1L))),
            ),
            rhs = longArrayOf(100_000_000L, 100_000_001L),
            costs = longArrayOf(-1L, -1L, 0L, 0L),
        )
        val zhCuts = numericalCuts(zhModel, doubleArrayOf(100_000_000.5, 0.0))
        for (cut in zhCuts) {
            var lhs = 0.0
            for (i in cut.columns.indices) {
                val xVal = if (cut.columns[i] == 0) 100_000_001.0 else 0.0
                lhs += cut.coefficients[i] * xVal
            }
            assertTrue(lhs <= cut.rhs + 1e-3, "Cut violated by valid point (100000001, 0): $lhs > ${cut.rhs}")
        }
    }

    @Test
    fun `reduced cost fixing propagating all fractional columns closes leaf and proves optimal`() {
        // min 2 x0 + 100 x1 s.t. 3 x0 + 3 x1 >= 1, x0, x1 in {0, 1}.
        // Root LP opt: x0 = 1/3 (fractional, basic), x1 = 0 (non-basic, rc = 98), obj = 2/3 (ceil = 1 < 2).
        // With cutoff 3.0, RC fixing pins x1 = 0 and CP propagation immediately fixes x0 = 1, so every
        // discrete variable is fixed (obj = 2 > nodeBound = 1) while the pre-fixing LP primal is still [1/3, 0].
        val problem = intProblem(
            arrayOf(IntDomain(0L, 1L), IntDomain(0L, 1L)),
            Linear(longArrayOf(3L, 3L), intArrayOf(0, 1), LinearOp.GE, 1L),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(2L, 100L))
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        finiteSearch(problem, objective, lpConfig, externalBound = 3.0).use { search ->
            val opt = search.optimum("RC fixing propagated all fractional columns")
            assertEquals(2.0, opt.objective, 1e-6)
        }
    }

    @Test
    fun `plunge resumes after non stolen open heap pop once plunge limit is reached`() {
        val visited = ArrayList<String>()
        val adapter = object : IntegerNodeAdapter(numColumns = 1, upper = 1.0) {
            override fun relaxation(node: BnbNode): BnbNodeLpResult {
                val label = node.adapterState as? String ?: "root"
                visited.add(label)
                return when (label) {
                    "root" -> relaxationOptimum(0.0, doubleArrayOf(0.5))
                    "A" -> relaxationOptimum(10.0, doubleArrayOf(0.5))
                    "A1" -> relaxationOptimum(10.0, doubleArrayOf(0.5))
                    "B" -> relaxationOptimum(1.0, doubleArrayOf(0.5))
                    else -> BnbNodeLpResult.Infeasible(exactCertified = false)
                }
            }

            override fun check(node: BnbNode, result: BnbNodeLpResult.Optimal): BnbIncumbentCheck {
                val label = node.adapterState as? String ?: "root"
                val children = when (label) {
                    "root" -> listOf(
                        BnbBranchChild(adapterState = "A", preferred = true, estimatedBound = 10.0),
                        BnbBranchChild(adapterState = "B", preferred = false, estimatedBound = 1.0),
                    )
                    "A" -> listOf(
                        BnbBranchChild(adapterState = "A1", preferred = true, estimatedBound = 10.0),
                        BnbBranchChild(adapterState = "A2", preferred = false, estimatedBound = 10.0),
                    )
                    "A1" -> listOf(
                        BnbBranchChild(adapterState = "A1L", preferred = true, estimatedBound = 10.0),
                        BnbBranchChild(adapterState = "A1R", preferred = false, estimatedBound = 10.0),
                    )
                    "B" -> listOf(
                        BnbBranchChild(adapterState = "B1", preferred = true, estimatedBound = 20.0),
                        BnbBranchChild(adapterState = "B2", preferred = false, estimatedBound = 5.0),
                    )
                    else -> return BnbIncumbentCheck.Infeasible
                }
                return BnbIncumbentCheck.NeedsBranching(BnbBranch(children, BnbBranchSource.ADAPTER))
            }

            override fun children(node: BnbNode): List<BnbBranchChild> = emptyList()
        }

        val config = BnbConfig(
            branchingMode = BnbBranchingMode.FIRST_FRACTIONAL,
            plungeLimit = 2,
            inRootRestarts = false,
            rootCutRounds = false,
        )
        BnbEngine(adapter, config).use { engine ->
            assertIs<BnbTerminal.Infeasible>(engine.run(ExecutionControl.Never))
        }
        val bIndex = visited.indexOf("B")
        val b1Index = visited.indexOf("B1")
        assertTrue(bIndex >= 0, "expected B to be visited, got $visited")
        assertEquals(bIndex + 1, b1Index, "expected B to plunge directly into B1, got $visited")
    }

    private fun numericalCuts(model: ExactLpModel, primal: DoubleArray) = ModelCutSeparator.separate(
        exactModel = model,
        lpModel = null,
        basis = null,
        primal = primal,
        numericalMode = true,
        globalBoundsOnly = true,
    )

    // Minimize the sum of 20 integers in [0, 10] with 2 x_i + x_{i+1} >= 6 around a cycle: the optimum is 40.
    private val cycleCosts = LongArray(20) { 1L }

    private fun cycleProblem(): Problem {
        val n = cycleCosts.size
        val factors = Array<Factor>(n) { row ->
            Linear(intArrayOf(2, 1), intArrayOf(row, (row + 1) % n), LinearOp.GE, 6)
        }
        return intProblem(Array(n) { IntDomain(0, 10) }, *factors)
    }

    @Test
    fun `preempted finite branch and bound root LP resumes across slices without restarting from scratch`() {
        val problem = cycleProblem().bake()
        val objective = LinearObjective(intCoefficients = cycleCosts)
        val params = BacktrackParams(randomSeed = 1L)

        val expected = finiteSearch(problem, objective, LpConfig.AUTO, params).use { search ->
            assertIs<MinimizeResult.Optimal>(
                search.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, -1L)) {},
            )
        }

        val tightSliceConfig = BnbConfig(tuning = BnbTuning(bnbLpWorkPerNode = 200L)).withLpTolerances()
        val sliced = FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = params,
            lpConfig = LpConfig.AUTO,
            solveContext = LpSolveContext.finite(true),
            bnbConfig = tightSliceConfig,
        ).use { search ->
            var pausedSlices = 0
            var done: MinimizeResult? = null
            repeat(200) {
                if (done == null) {
                    // Work-bounded slice of 1 node unit forces multiple mid-LP preemptions at the root.
                    done = search.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, 1L)) {}
                    if (done == null) pausedSlices++
                }
            }
            assertTrue(pausedSlices >= 2, "expected multiple preempted slices, got $pausedSlices")
            assertIs<MinimizeResult.Optimal>(done)
        }

        assertEquals(40.0, expected.objective, 1e-6)
        assertEquals(expected.objective, sliced.objective, 1e-6)
    }

    @Test
    fun `single indeterminate node LP or check keeps searching siblings instead of retiring the tree`() {
        for (mode in listOf("lp", "check", "node-cuts")) {
            var visitedRight = false
            var failedLeft = false
            val adapter = object : BnbLpAdapter {
                override val numColumns = 1
                override val integralObjective = true
                override val numericalMode = true
                override fun columnKind(column: Int) = BnbColumnKind.INTEGER
                override fun columnLower(column: Int) = 0.0
                override fun columnUpper(column: Int) = 1.0
                override fun syncToNode(node: BnbNode, stop: ExecutionControl) = BnbPropagationOutcome.Consistent()

                override fun solveNodeLp(node: BnbNode, warm: Any?, stop: ExecutionControl): BnbNodeLpResult {
                    if (node.depth == 0) {
                        return BnbNodeLpResult.Optimal(0.0, 0.0, null, doubleArrayOf(0.5), doubleArrayOf(), null, 1)
                    }
                    val upper = node.boundChanges.single().upper
                    if (upper) {
                        if (mode == "lp") {
                            failedLeft = true
                            return BnbNodeLpResult.Indeterminate(reason = TerminationReason.RepresentationDeclined)
                        }
                        return BnbNodeLpResult.Optimal(0.0, 0.0, null, doubleArrayOf(0.0), doubleArrayOf(), null, 1)
                    }
                    visitedRight = true
                    return BnbNodeLpResult.Optimal(0.0, 0.0, null, doubleArrayOf(1.0), doubleArrayOf(), null, 1)
                }

                override fun separateNodeCuts(
                    node: BnbNode,
                    initial: BnbNodeLpResult.Optimal,
                    stop: ExecutionControl,
                ): BnbNodeLpResult {
                    if (mode == "node-cuts" && node.depth == 1 && node.boundChanges.single().upper) {
                        failedLeft = true
                        return BnbNodeLpResult.Indeterminate(reason = TerminationReason.RepresentationDeclined)
                    }
                    return initial
                }

                override fun checkPrimalPoint(
                    node: BnbNode,
                    result: BnbNodeLpResult.Optimal,
                    stop: ExecutionControl,
                ): BnbIncumbentCheck {
                    if (node.depth == 0) return BnbIncumbentCheck.NeedsBranching()
                    val upper = node.boundChanges.single().upper
                    if (upper && mode == "check") {
                        failedLeft = true
                        return BnbIncumbentCheck.Indeterminate(TerminationReason.RepresentationDeclined)
                    }
                    return BnbIncumbentCheck.Feasible(0.0, BigFraction.ZERO, doubleArrayOf(result.primal[0]))
                }
            }
            BnbEngine(
                adapter,
                BnbConfig(branchingMode = BnbBranchingMode.FIRST_FRACTIONAL, rootCutRounds = false).withLpTolerances(),
            ).use { engine ->
                val terminal = engine.run(ExecutionControl.Never)
                assertTrue(failedLeft, "expected left child to trigger $mode indeterminate")
                val optimal = assertIs<BnbTerminal.Optimal>(terminal)
                assertEquals(0.0, optimal.objective, 1e-9)
                if (mode != "node-cuts") {
                    assertTrue(visitedRight, "expected sibling to run after $mode indeterminate")
                }
            }
        }
    }

    @Test
    fun `indeterminate non-closed node still explores siblings and retains their incumbent`() {
        var visitedRight = false
        val adapter = object : BnbLpAdapter {
            override val numColumns = 1
            override val integralObjective = true
            override val numericalMode = true
            override fun columnKind(column: Int) = BnbColumnKind.INTEGER
            override fun columnLower(column: Int) = 0.0
            override fun columnUpper(column: Int) = 1.0
            override fun syncToNode(node: BnbNode, stop: ExecutionControl) = BnbPropagationOutcome.Consistent()

            override fun solveNodeLp(node: BnbNode, warm: Any?, stop: ExecutionControl): BnbNodeLpResult {
                if (node.depth == 0) {
                    return BnbNodeLpResult.Optimal(0.0, 0.0, null, doubleArrayOf(0.5), doubleArrayOf(), null, 1)
                }
                if (node.boundChanges.single().upper) {
                    return BnbNodeLpResult.Indeterminate(reason = TerminationReason.RepresentationDeclined)
                }
                visitedRight = true
                return BnbNodeLpResult.Optimal(1.0, 1.0, null, doubleArrayOf(1.0), doubleArrayOf(), null, 1)
            }

            override fun checkPrimalPoint(
                node: BnbNode,
                result: BnbNodeLpResult.Optimal,
                stop: ExecutionControl,
            ): BnbIncumbentCheck {
                if (node.depth == 0) return BnbIncumbentCheck.NeedsBranching()
                return BnbIncumbentCheck.Feasible(1.0, BigFraction.ONE, doubleArrayOf(1.0))
            }
        }
        BnbEngine(
            adapter,
            BnbConfig(branchingMode = BnbBranchingMode.FIRST_FRACTIONAL, rootCutRounds = false).withLpTolerances(),
        )
            .use { engine ->
                val stopped = assertIs<BnbTerminal.Stopped>(engine.run(ExecutionControl.Never))
                assertTrue(visitedRight)
                assertEquals(TerminationReason.RepresentationDeclined, stopped.reason)
                assertEquals(1.0, stopped.incumbentObjective)
                assertEquals(0.0, stopped.dualBound, 1e-9)
            }
    }

    private class SimpleMipAdapter(
        private val driver: BnbNodeLpDriver,
        private val model: ExactLpModel,
    ) : BnbLpAdapter {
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
                null -> BnbPropagationOutcome.Indeterminate(com.eignex.klause.result.TerminationReason.Cancelled)
            }

        override fun solveNodeLp(
            node: BnbNode,
            warm: Any?,
            stop: ExecutionControl,
        ): BnbNodeLpResult {
            val (term, res) = driver.solveCurrentFloat(node, warm as? Basis, stop)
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
        ): BnbProbeResult? = driver.probeColumnFloat(column, floorValue, result.lpBasis, iterationLimit, stop)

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
    }
}
