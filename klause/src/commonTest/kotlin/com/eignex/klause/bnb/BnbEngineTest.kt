package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.evidence.premise
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.cut.ModelCutSeparator
import com.eignex.klause.lp.engine.BnbProbeResult
import com.eignex.klause.lp.engine.BnbProbeSide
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
import com.eignex.klause.lp.engine.exactColumn
import com.eignex.klause.lp.engine.exactEntries
import com.eignex.klause.lp.engine.exactModel
import com.eignex.klause.portfolio.isLinearBnbModel
import com.eignex.klause.propagation.atomIdOf
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.OpenTheoryOptimum
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.prepareSource
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.round
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BnbEngineTest {
    @Test
    fun `pseudocost store retains history past 128 visits and falls back to global average`() {
        val store = PseudocostStore(reliabilityThreshold = 4)
        assertEquals(DEFAULT_PSEUDOCOST, store.globalAvgDown())
        assertEquals(DEFAULT_PSEUDOCOST, store.globalAvgUp())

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
        val x0 = exactColumn(0L, 4L, integral = false)
        val s0 = exactColumn(0L, integral = false)
        val model = exactModel(
            listOf(x0, s0), matrix = listOf(exactEntries(1L)), rhs = longArrayOf(4L), costs = longArrayOf(-1L, 0L),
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
                logical = exactColumn(0L, integral = false),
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
                params = BacktrackParams(randomSeed = 0L, lpConfig = LpConfig(LpEmphasis.DEFAULT)),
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

    private fun conditional(activatorLit: Int, relation: LinearOp, bound: Long): Linear = Linear.exact(
        intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE), relation, BigFraction.ofLong(bound),
        reification = if (activatorLit == Lit.NONE) Linear.Reification.NONE else Linear.Reification.IMPLIED,
        activatorLit = activatorLit,
    )

    private fun bnbOptimum(
        problem: Problem,
        objective: LinearObjective,
        numerical: Boolean,
        accepts: (Sample) -> Boolean,
    ): MinimizeResult.Optimal {
        val config = LpConfig(LpEmphasis.DEFAULT)
        return FiniteBnbSearch(
            problem = problem.bake(),
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = config,
                toleranceCheck = if (numerical) FiniteSourceAcceptance(accepts, true) else null),
            lpConfig = config,
            solveContext = LpSolveContext.finite(numerical),
            readExternalBound = { Double.POSITIVE_INFINITY },
        ).use { search ->
            assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {},
                "numerical = $numerical",
            )
        }
    }

    @Test
    fun `conditional rows of unbounded activity bind on the branch that fixes their Boolean`() {
        // Maximize 10a + x over x >= 1 with a -> x <= 5 and not a -> x <= 8. The root relaxation is unbounded.
        val problem = Problem(
            numBoolVars = 1, numIntVars = 0, intDomains = emptyArray(),
            factors = arrayOf(
                conditional(Lit.NONE, LinearOp.GE, 1),
                conditional(Lit.make(0, true), LinearOp.LE, 5),
                conditional(Lit.make(0, false), LinearOp.LE, 8),
            ),
            numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val objective = LinearObjective(boolWeights = longArrayOf(-10L), realCoefficients = doubleArrayOf(-1.0))
        for (numerical in listOf(true, false)) {
            val optimum = bnbOptimum(problem, objective, numerical) {
                it.approximateRealValue(0) <= (if (it.boolValue(0)) 5.0 else 8.0) + 1e-6
            }
            assertEquals(-15.0, optimum.objective, 1e-6)
            assertEquals(5.0, optimum.assignment.approximateRealValue(0), 1e-6)
        }
    }

    @Test
    fun `a disequality splits into its two sides`() {
        val terms = intArrayOf(0, 1)
        val problem = Problem(
            numBoolVars = 1, numIntVars = 2, intDomains = Array(2) { IntDomain(0, 9) },
            factors = arrayOf(
                Linear(intArrayOf(1, 1), terms, LinearOp.GE, 3),
                Linear(intArrayOf(1, 1), terms, LinearOp.NE, 3),
                Linear.reified(0, intArrayOf(1, 1), terms, LinearOp.EQ, 4),
            ),
        )
        // Reaching the total 4 costs the Boolean, which outweighs the step to 5.
        val objective = LinearObjective(boolWeights = longArrayOf(3L), intCoefficients = longArrayOf(2L, 2L))
        for (numerical in listOf(true, false)) {
            val optimum = bnbOptimum(problem, objective, numerical) {
                it.ints.sum() >= 4L && it.boolValue(0) == (it.ints.sum() == 4L)
            }
            assertEquals(10.0, optimum.objective, 1e-6)
            assertEquals(5L, optimum.assignment.ints.sum())
        }
    }

    @Test
    fun `a binary64 disequality over integers excludes its value`() {
        val problem = Problem(
            numBoolVars = 0, numIntVars = 2, intDomains = Array(2) { IntDomain(0, 9) },
            factors = arrayOf(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 3),
                Linear.real(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), intArrayOf(), doubleArrayOf(), LinearOp.NE, 3.0),
            ),
        )
        for (numerical in listOf(true, false)) {
            val optimum = bnbOptimum(problem, LinearObjective(intCoefficients = longArrayOf(1L, 1L)), numerical) {
                it.ints.sum() >= 4L
            }
            assertEquals(4L, optimum.assignment.ints.sum())
        }
    }

    @Test
    fun `a binary64 conditional row over integers holds at the point that fixes its Boolean`() {
        // Maximize 20a + x + y with a -> 3x + 3y <= 8. The root relaxation takes a with both integers at 9.
        val problem = Problem(
            numBoolVars = 1, numIntVars = 2, intDomains = Array(2) { IntDomain(0, 9) },
            factors = arrayOf(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
                Linear.real(
                    intArrayOf(0, 1), doubleArrayOf(3.0, 3.0), intArrayOf(), doubleArrayOf(), LinearOp.LE, 8.0,
                    reification = Linear.Reification.IMPLIED, activatorLit = Lit.make(0, true),
                ),
            ),
        )
        val objective = LinearObjective(boolWeights = longArrayOf(-20L), intCoefficients = longArrayOf(-1L, -1L))
        for (numerical in listOf(true, false)) {
            val optimum = bnbOptimum(problem, objective, numerical) { !it.boolValue(0) || it.ints.sum() <= 2L }
            assertEquals(-22.0, optimum.objective, 1e-6)
        }
    }

    @Test
    fun `the engine serves conditional rows and integer disequalities but no open real side`() {
        fun model(factor: Linear) = Problem(
            numBoolVars = 1, numIntVars = 1, intDomains = arrayOf(IntDomain(0, 9)), factors = arrayOf(factor),
            numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(9.0),
        )
        val guard = Lit.make(0, true)

        assertTrue(isLinearBnbModel(model(conditional(guard, LinearOp.LE, 5))))
        assertTrue(isLinearBnbModel(model(Linear.implied(guard, longArrayOf(1), intArrayOf(0), LinearOp.LE, 5))))
        assertTrue(isLinearBnbModel(model(Linear(longArrayOf(1), intArrayOf(0), LinearOp.NE, 5))))
        assertFalse(isLinearBnbModel(model(conditional(guard, LinearOp.NE, 5))))
        assertFalse(isLinearBnbModel(model(Linear.exact(intArrayOf(Term.ofRealVar(0)), listOf(BigFraction.ONE),
            LinearOp.LE, BigFraction.ofLong(5), reification = Linear.Reification.EQUIVALENT, activatorLit = guard))))
    }

    @Test
    fun `an unbounded direction no conditional row blocks ends the search without settling the guards`() {
        // Real 0 falls without limit, while every guarded row bounds another real.
        val guards = 20
        val rows = Array<Factor>(guards) { id ->
            Linear.exact(intArrayOf(Term.ofRealVar(id + 1)), listOf(BigFraction.ONE), LinearOp.LE,
                BigFraction.ofLong(5), reification = Linear.Reification.IMPLIED, activatorLit = Lit.make(id, true))
        }
        val total = Linear.exact(IntArray(guards) { Term.ofRealVar(it + 1) }, List(guards) { BigFraction.ONE },
            LinearOp.GE, BigFraction.ONE)
        val problem = Problem(
            numBoolVars = guards, numIntVars = 0, intDomains = emptyArray(), factors = arrayOf(total, *rows),
            numRealVars = guards + 1,
            realLower = DoubleArray(guards + 1) { if (it == 0) Double.NEGATIVE_INFINITY else 0.0 },
            realUpper = DoubleArray(guards + 1) { Double.POSITIVE_INFINITY },
        )
        val config = LpConfig(LpEmphasis.DEFAULT)
        FiniteBnbSearch(
            problem = problem.bake(),
            objective = LinearObjective(realCoefficients = DoubleArray(guards + 1) { if (it == 0) 1.0 else 0.0 }),
            params = BacktrackParams(randomSeed = 0L, lpConfig = config),
            lpConfig = config,
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
        ).use { search ->
            val result = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 200L) {}

            assertIs<MinimizeResult.Unknown>(result)
        }
    }

    @Test
    fun `a disequality beyond double precision ends in a domain split`() {
        val target = 1L shl 54
        val terms = intArrayOf(0, 1)
        val problem = Problem(
            numBoolVars = 0, numIntVars = 2, intDomains = arrayOf(IntDomain(target - 4, target), IntDomain(0, 4)),
            factors = arrayOf(
                Linear(longArrayOf(1, 1), terms, LinearOp.GE, target),
                Linear(longArrayOf(1, 1), terms, LinearOp.NE, target),
            ),
        )

        val optimum = bnbOptimum(problem, LinearObjective(intCoefficients = longArrayOf(1L, 1L)), numerical = true) {
            it.ints.sum() > target
        }

        assertTrue(optimum.assignment.ints.sum() > target)
    }

    @Test
    fun `finite bnb search pauses when lp work exhausts slice budget and retains work on close`() {
        val factors = buildList {
            for (cycle in 0 until 2) {
                val base = cycle * 7
                for (i in 0 until 7) {
                    add(Linear(intArrayOf(1, 1), intArrayOf(base + i, base + (i + 1) % 7), LinearOp.LE, 1))
                }
            }
        }
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 14,
            intDomains = Array(14) { IntDomain(0, 1) },
            factors = factors,
        ).bake()
        val objective = LinearObjective(intCoefficients = LongArray(14) { -1L })
        val search = FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = LpConfig(LpEmphasis.DEFAULT)),
            lpConfig = LpConfig(LpEmphasis.DEFAULT),
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { Double.POSITIVE_INFINITY },
            bnbConfig = BnbConfig(rootCutRounds = false),
        )
        val pausedWork: Long
        val finalResult = search.use {
            val firstSlice = it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 5L) {}
            assertNull(firstSlice, "expected LP work to exhaust the 5-node slice budget before finishing")
            val pausedNodes = it.stats.search.nodes.sum.toLong()
            assertTrue(pausedNodes < 5L, "expected LP work to pause before 5 B&B nodes, got $pausedNodes")
            pausedWork = it.work
            assertTrue(pausedWork >= 5L, "expected charged work ($pausedWork) to reach the 5-node slice budget")
            val done = it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = -1L) {}
            val opt = assertIs<MinimizeResult.Optimal>(done)
            assertEquals(-6.0, opt.objective, 1e-6)
            opt
        }
        assertTrue(search.work >= pausedWork, "expected retained work (${search.work}) to survive close")
        assertTrue(
            search.work > finalResult.stats.search.nodes.sum.toLong(),
            "expected retained work (${search.work}) to include LP work beyond search nodes",
        )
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
        val invocation = prepareSource(
            SourceAttachment(parsed, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
        )
        val result = assertIs<SourceExecutionResult.Linear>(
            SourceSetup.execute(SourceExecutionRequest(invocation)),
        )
        val opt = assertIs<OpenTheoryOptimum.Optimal>(
            assertIs<com.eignex.klause.solver.pipeline.OpenTheoryExecution.Optimize>(result.result).result,
        )
        // R1: 2*(X0+X1+X2) >= 3 requires two of {X0,X1,X2} = 1 (cost 7); R4: 2*X3 + Y0 >= 3 -> Y0=3 (cost 3).
        assertEquals(BigFraction.ofLong(10L), result.linearSource?.incumbent?.objective)
        val stages = opt.stats.smt.completeSearchStages.orEmpty()
        assertTrue((stages["bnbNodes"] ?: 0L) >= 1L)
        assertEquals(0L, opt.stats.smt.sourceLp.boundCertificationWork)
        assertEquals(0L, opt.stats.smt.sourceLp.conflictCertificationWork)
    }

    @Test
    fun `external cutoff tighter than local incumbent returns ExhaustedByCutoff instead of false Optimal`() {
        var externalCutoff = Double.POSITIVE_INFINITY
        val adapter = object : BnbNodeAdapter {
            override val numColumns: Int = 1
            override val integralObjective: Boolean = false
            override val numericalMode: Boolean = true
            override fun columnKind(column: Int) = BnbColumnKind.INTEGER
            override fun columnLower(column: Int) = 0.0
            override fun columnUpper(column: Int) = 1.0
            override fun externalIncumbentCutoff(): Double = externalCutoff
            override fun syncToNode(node: BnbNode, stop: ExecutionControl) = BnbPropagationOutcome.Consistent()
            override fun solveNodeLp(
                node: BnbNode,
                warm: com.eignex.klause.lp.engine.Basis?,
                stop: ExecutionControl,
            ): BnbNodeLpResult = when (node.depth) {
                0 -> BnbNodeLpResult.Optimal(8.0, 8.0, null, doubleArrayOf(0.5), DoubleArray(0), null, 1)
                else -> {
                    val isLeft = node.boundChanges.first().upper
                    val obj = if (isLeft) 15.0 else 12.0
                    val x = if (isLeft) 0.0 else 1.0
                    BnbNodeLpResult.Optimal(obj, obj, null, doubleArrayOf(x), DoubleArray(0), null, 1)
                }
            }
            override fun checkPrimalPoint(
                node: BnbNode,
                result: BnbNodeLpResult.Optimal,
                stop: ExecutionControl,
            ): BnbIncumbentCheck {
                if (node.depth == 0) return BnbIncumbentCheck.NeedsBranching()
                // Left child gives local incumbent 15.0, then a peer publishes external cutoff 10.0.
                externalCutoff = 10.0
                return BnbIncumbentCheck.Feasible(result.objective, null, "w")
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
            ): List<BnbBranchChild> = listOf(
                BnbBranchChild(
                    boundChanges = listOf(BnbBoundChange(0, upper = true, ExactLpNumber.of(0L))),
                    preferred = true,
                    branchColumn = 0,
                    branchUpper = true,
                    branchFraction = 0.5,
                ),
                BnbBranchChild(
                    boundChanges = listOf(BnbBoundChange(0, upper = false, ExactLpNumber.of(1L))),
                    preferred = false,
                    branchColumn = 0,
                    branchUpper = false,
                    branchFraction = 0.5,
                ),
            )
        }
        val engine = BnbEngine(
            adapter = adapter,
            config = BnbConfig(branchingMode = BnbBranchingMode.FIRST_FRACTIONAL, rootCutRounds = false),
        )
        val terminal = engine.run(ExecutionControl.Never)
        val exhausted = assertIs<BnbTerminal.ExhaustedByCutoff>(terminal)
        assertEquals(10.0, exhausted.cutoff, 1e-9)
        assertEquals(15.0, exhausted.incumbentObjective ?: Double.NaN, 1e-9)
    }

    @Test
    fun `optimality gap prune preserves gapClosed and gapFloor when sibling is infeasible`() {
        val adapter = object : BnbNodeAdapter {
            override val numColumns: Int = 1
            override val integralObjective: Boolean = false
            override val numericalMode: Boolean = true
            override fun columnKind(column: Int) = BnbColumnKind.INTEGER
            override fun columnLower(column: Int) = 0.0
            override fun columnUpper(column: Int) = 2.0
            override fun closesGap(
                incumbent: Double,
                exactIncumbent: BigFraction?,
                bound: Double,
                exactBound: BigFraction?,
            ): Boolean = incumbent - bound <= 2.0
            override fun syncToNode(node: BnbNode, stop: ExecutionControl) = BnbPropagationOutcome.Consistent()
            override fun solveNodeLp(
                node: BnbNode,
                warm: com.eignex.klause.lp.engine.Basis?,
                stop: ExecutionControl,
            ): BnbNodeLpResult = when (node.depth) {
                0 -> BnbNodeLpResult.Optimal(5.0, 5.0, null, doubleArrayOf(0.5), DoubleArray(0), null, 1)
                else -> when (node.branchColumn) {
                    0 -> BnbNodeLpResult.Optimal(11.0, 11.0, null, doubleArrayOf(0.0), DoubleArray(0), null, 1)
                    1 -> BnbNodeLpResult.Optimal(9.5, 9.5, null, doubleArrayOf(1.5), DoubleArray(0), null, 1)
                    else -> BnbNodeLpResult.Infeasible(exactCertified = false)
                }
            }
            override fun checkPrimalPoint(
                node: BnbNode,
                result: BnbNodeLpResult.Optimal,
                stop: ExecutionControl,
            ): BnbIncumbentCheck = when {
                node.depth == 0 -> BnbIncumbentCheck.NeedsBranching()
                node.branchColumn == 0 -> BnbIncumbentCheck.Feasible(11.0, null, "w11")
                else -> BnbIncumbentCheck.NeedsBranching()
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
            ): List<BnbBranchChild> = listOf(
                BnbBranchChild(preferred = true, branchColumn = 0, branchUpper = true, branchFraction = 0.5),
                BnbBranchChild(preferred = false, branchColumn = 1, branchUpper = false, branchFraction = 0.5),
                BnbBranchChild(preferred = false, branchColumn = 2, branchUpper = false, branchFraction = 0.5),
            )
        }
        val engine = BnbEngine(
            adapter = adapter,
            config = BnbConfig(branchingMode = BnbBranchingMode.FIRST_FRACTIONAL, rootCutRounds = false),
        )
        val terminal = engine.run(ExecutionControl.Never)
        val opt = assertIs<BnbTerminal.Optimal>(terminal)
        assertTrue(opt.gapClosed)
        assertEquals(11.0, opt.objective, 1e-9)
        assertEquals(9.5, opt.dualBound, 1e-9)
    }

    @Test
    fun `accepting incumbent mid node preserves active node bound in global dual bound`() {
        var maxDualObservedDuringRoot = Double.NEGATIVE_INFINITY
        val adapter = object : BnbNodeAdapter {
            override val numColumns: Int = 1
            override val integralObjective: Boolean = false
            override val numericalMode: Boolean = true
            override fun columnKind(column: Int) = BnbColumnKind.INTEGER
            override fun columnLower(column: Int) = 0.0
            override fun columnUpper(column: Int) = 1.0
            override fun onDualBoundImproved(bound: Double, exactBound: BigFraction?) {
                if (bound > maxDualObservedDuringRoot) maxDualObservedDuringRoot = bound
            }
            override fun syncToNode(node: BnbNode, stop: ExecutionControl) = BnbPropagationOutcome.Consistent()
            override fun solveNodeLp(
                node: BnbNode,
                warm: com.eignex.klause.lp.engine.Basis?,
                stop: ExecutionControl,
            ): BnbNodeLpResult = when (node.depth) {
                0 -> BnbNodeLpResult.Optimal(4.0, 4.0, null, doubleArrayOf(0.5), DoubleArray(0), null, 1)
                else -> if (node.branchUpper) {
                    BnbNodeLpResult.Optimal(5.0, 5.0, null, doubleArrayOf(0.5), DoubleArray(0), null, 1)
                } else {
                    BnbNodeLpResult.Optimal(8.0, 8.0, null, doubleArrayOf(1.0), DoubleArray(0), null, 1)
                }
            }
            override fun checkPrimalPoint(
                node: BnbNode,
                result: BnbNodeLpResult.Optimal,
                stop: ExecutionControl,
            ): BnbIncumbentCheck = when {
                node.depth == 0 -> BnbIncumbentCheck.NeedsBranching()
                // Node with dualBound=5 finds heuristic incumbent 7.0 while sibling has dualBound=8 (pruned!).
                node.depth == 1 && node.branchUpper -> BnbIncumbentCheck.Feasible(7.0, null, "heur")
                else -> BnbIncumbentCheck.Feasible(result.objective, null, "leaf")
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
            ): List<BnbBranchChild> = if (node.depth == 0) {
                listOf(
                    BnbBranchChild(preferred = true, branchColumn = 0, branchUpper = true, branchFraction = 0.5),
                    BnbBranchChild(preferred = false, branchColumn = 0, branchUpper = false, branchFraction = 0.5),
                )
            } else {
                listOf(
                    BnbBranchChild(
                        preferred = true,
                        branchColumn = 0,
                        branchUpper = true,
                        branchFraction = 0.5,
                    ),
                )
            }
        }
        val engine = BnbEngine(
            adapter = adapter,
            config = BnbConfig(
                branchingMode = BnbBranchingMode.FIRST_FRACTIONAL,
                rootCutRounds = false,
                plungeLimit = 1,
            ),
        )
        // Step through root + first child (which accepts heuristic incumbent 7.0 while active dualBound is 5.0).
        engine.runSlice(ExecutionControl.Never, sliceNodes = 2L)
        assertTrue(engine.globalDualBound <= 5.0 + 1e-9, "globalDualBound ${engine.globalDualBound} jumped past 5.0")
        assertTrue(maxDualObservedDuringRoot <= 5.0 + 1e-9)
    }

    @Test
    fun `driver syncs across sibling tree jump that pops and re pushes local linear rows`() {
        val x0 = exactColumn(0L, 4L, integral = false)
        val s0 = exactColumn(0L, integral = false)
        val model = exactModel(
            listOf(x0, s0), matrix = listOf(exactEntries(1L)), rhs = longArrayOf(4L), costs = longArrayOf(-1L, 0L),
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

            // Same caller row id (100L) reused on two siblings -> driver must re-stamp monotonic ids on re-push.
            val rowB1 = LpScopedRow(
                id = 100L,
                terms = ExactLpRowTerms.fromColumns(intArrayOf(0)) { ExactLpNumber.of(1L) },
                rhs = ExactLpNumber.ofIeee(1.5),
                logical = exactColumn(0L, integral = false),
                metadata = ExactLpRow(global = false),
            )
            val rowB2 = LpScopedRow(
                id = 100L,
                terms = ExactLpRowTerms.fromColumns(intArrayOf(0)) { ExactLpNumber.of(1L) },
                rhs = ExactLpNumber.ofIeee(2.5),
                logical = exactColumn(0L, integral = false),
                metadata = ExactLpRow(global = false),
            )
            val b1 = BnbNode(
                id = 2L, parent = root, depth = 1, boundChanges = emptyList(), localRows = listOf(BnbLocalRow(rowB1)),
                dualBound = -4.0, exactDualBound = null, warmBasis = rootRes.basis,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = -4.0, estimate = -4.0,
            )
            val b2 = BnbNode(
                id = 3L, parent = root, depth = 1, boundChanges = emptyList(), localRows = listOf(BnbLocalRow(rowB2)),
                dualBound = -4.0, exactDualBound = null, warmBasis = rootRes.basis,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = -4.0, estimate = -4.0,
            )
            assertEquals(true, driver.syncTo(b1))
            val (_, r1) = driver.solveCurrentFloat(b1, b1.warmBasis, ExecutionControl.Never)
            assertEquals(-1.5, requireNotNull(r1).objective, 1e-6)

            // Jump B1 -> B2 pops rowB1 and pushes rowB2 (same caller id 100L).
            assertEquals(true, driver.syncTo(b2))
            val (_, r2) = driver.solveCurrentFloat(b2, b2.warmBasis, ExecutionControl.Never)
            assertEquals(-2.5, requireNotNull(r2).objective, 1e-6)

            // Jump back B2 -> B1 re-pushes rowB1.
            assertEquals(true, driver.syncTo(b1))
            val (_, r1Again) = driver.solveCurrentFloat(b1, b1.warmBasis, ExecutionControl.Never)
            assertEquals(-1.5, requireNotNull(r1Again).objective, 1e-6)
        }
    }

    @Test
    fun `interrupted node rows leave no partial batch on the driver`() {
        fun variable(upper: Long) = ExactLpColumn(
            ExactLpBounds(ExactLpSide(ExactLpNumber.of(0L)), ExactLpSide(ExactLpNumber.of(upper))),
            integral = false,
        )
        val slack = exactColumn(0L, integral = false)
        val model = exactModel(
            listOf(variable(4L), variable(4L), slack),
            matrix = List(2) { exactEntries(1L) },
            rhs = longArrayOf(8L),
            objective = ExactLpObjective(List(3) { ExactLpNumber.of(if (it < 2) -1L else 0L) }),
        )
        val rows = List(2) { column ->
            BnbLocalRow(
                LpScopedRow(
                    id = 100L,
                    terms = ExactLpRowTerms.fromColumns(intArrayOf(column)) { ExactLpNumber.of(1L) },
                    rhs = ExactLpNumber.of(column + 1L),
                    logical = slack,
                    metadata = ExactLpRow(global = false),
                ),
            )
        }
        val root = BnbNode(
            id = 1L, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
            dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
            branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
            parentLpObjective = Double.NEGATIVE_INFINITY, estimate = Double.NEGATIVE_INFINITY,
        )
        var polls = 0
        do {
            var remaining = polls++
            val applied = BnbNodeLpDriver(
                LpScopedSolver(LpExactState(model), context = LpSolveContext.finite(true)),
            ).use { driver ->
                assertEquals(true, driver.syncTo(root))
                requireNotNull(driver.solveCurrentFloat(root, null, ExecutionControl.Never).second)
                val outcome = driver.applyNodeEdits(emptyList(), rows, ExecutionControl { remaining-- <= 0 })
                assertEquals(if (outcome == true) 3 else 1, driver.solver.state.rows.activeCount)
                if (outcome == true) {
                    val (_, bounded) = driver.solveCurrentFloat(root, null, ExecutionControl.Never)
                    assertEquals(-3.0, requireNotNull(bounded).objective, 1e-6)
                }
                outcome
            }
        } while (applied != true)
    }

    @Test
    fun `reliability brancher does not overwrite strong reliable candidate with weak probed candidate`() {
        val store = PseudocostStore(reliabilityThreshold = 2)
        // Column 0 is reliable with huge gains (100.0 per unit).
        repeat(3) {
            store.observe(column = 0, upper = true, deltaObjective = 50.0, fraction = 0.5)
            store.observe(column = 0, upper = false, deltaObjective = 50.0, fraction = 0.5)
        }
        assertTrue(store.isReliable(0))
        assertFalse(store.isReliable(1))

        val adapter = object : BnbNodeAdapter {
            override val numColumns: Int = 2
            override val integralObjective: Boolean = false
            override val numericalMode: Boolean = true
            override fun columnKind(column: Int) = BnbColumnKind.INTEGER
            override fun columnLower(column: Int) = 0.0
            override fun columnUpper(column: Int) = 1.0
            override fun syncToNode(node: BnbNode, stop: ExecutionControl) = BnbPropagationOutcome.Consistent()
            override fun solveNodeLp(
                node: BnbNode,
                warm: com.eignex.klause.lp.engine.Basis?,
                stop: ExecutionControl,
            ): BnbNodeLpResult = error("unused")
            override fun checkPrimalPoint(
                node: BnbNode,
                result: BnbNodeLpResult.Optimal,
                stop: ExecutionControl,
            ): BnbIncumbentCheck = error("unused")
            override fun createIntegerChildren(
                node: BnbNode,
                column: Int,
                value: Double,
                floorValue: Long,
                result: BnbNodeLpResult.Optimal,
                downEstimate: Double,
                upEstimate: Double,
                preferUpper: Boolean,
            ): List<BnbBranchChild> = emptyList()
            override fun probeColumn(
                node: BnbNode,
                result: BnbNodeLpResult.Optimal,
                column: Int,
                floorValue: Long,
                iterationLimit: Int,
                stop: ExecutionControl,
            ): BnbProbeResult = BnbProbeResult(
                down = BnbProbeSide(objective = result.objective + 1e-9, infeasible = false, iterations = 1),
                up = BnbProbeSide(objective = result.objective + 1e-9, infeasible = false, iterations = 1),
            )
        }
        val brancher = ReliabilityBrancher(store, BnbConfig(reliabilityThreshold = 2))
        val root = BnbNode(
            id = 1L, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
            dualBound = 0.0, exactDualBound = null, warmBasis = null,
            branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
            parentLpObjective = 0.0, estimate = 0.0,
        )
        val lpRes = BnbNodeLpResult.Optimal(
            objective = 0.0,
            certifiedBound = 0.0,
            exactBound = null,
            primal = doubleArrayOf(0.5, 0.5),
            duals = DoubleArray(0),
            basis = null,
            iterations = 1,
        )
        val sel = brancher.select(root, lpRes, adapter, BnbStats(), ExecutionControl.Never)
        val split = assertIs<BranchSelection.Split>(sel)
        assertEquals(0, split.column)
        assertEquals(BnbBranchSource.PSEUDOCOST, split.source)
    }

    @Test
    fun `reduced cost fixing preserves near boundary integer optimum`() {
        // Minimize 1999999 * x0 + 2000000 * x1 s.t. x0 + x1 >= 1, x0, x1 in {0, 1}.
        // If incumbent x0=0, x1=1 (cutoff = 2_000_000) is known, LP bound = 1_999_999,
        // moving x0 from 0 to 1 still achieves 1_999_999 < 2_000_000 (the unique optimum!).
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 1), IntDomain(0, 1)),
            factors = arrayOf(
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            ),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1_999_999L, 2_000_000L))
        val search = FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L),
            lpConfig = LpConfig(emphasis = LpEmphasis.DEFAULT),
            solveContext = LpSolveContext.finite(true),
            readExternalBound = { 2_000_000.0 },
        )
        search.use {
            val res = it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}
            val opt = assertIs<MinimizeResult.Optimal>(res)
            assertEquals(1_999_999.0, opt.objective, 1e-6)
        }
    }

    @Test
    fun `model cut separator preserves negative tiny mir terms and rejects non integer zero half pairs`() {
        // 1. Row 2 x0 - 1e-12 x1 <= 1 with x0 in [0, 1] int, x1 in [0, 1e12] real.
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
        val mirCuts = ModelCutSeparator.separate(
            exactModel = mirModel,
            lpModel = null,
            basis = null,
            primal = doubleArrayOf(0.5, 0.0),
            numericalMode = true,
            globalBoundsOnly = true,
        )
        for (cut in mirCuts) {
            var lhs = 0.0
            for (i in cut.columns.indices) {
                assertTrue(abs(cut.coefficients[i]) >= 1e-9, "Cut emitted subnormal/tiny coeff ${cut.coefficients[i]}")
                val xVal = if (cut.columns[i] == 0) 1.0 else 1e12
                lhs += cut.coefficients[i] * xVal
            }
            assertTrue(lhs <= cut.rhs + 1e-6, "MIR cut violated by valid point (1, 1e12): $lhs > ${cut.rhs}")
        }

        // 1b. Row 4 x0 + x1 + 4 x2 <= 5 with x0,x1,x2 in {0,1} and primal (0.75, 0, 0.5).
        // With d=4, scaled(x1)=0.25 <= f0=0.25 -> fl=0, extra=0: must NOT emit -4.9E-324 on x1.
        val zeroCoeffModel = exactModel(
            listOf(exactColumn(0L, 1L), exactColumn(0L, 1L), exactColumn(0L, 1L), exactColumn(0L, integral = false)),
            matrix = listOf(exactEntries(4L), exactEntries(1L), exactEntries(4L)),
            rhs = longArrayOf(5L),
            costs = longArrayOf(-1L, 0L, -1L, 0L),
        )
        val zeroCuts = ModelCutSeparator.separate(
            exactModel = zeroCoeffModel,
            lpModel = null,
            basis = null,
            primal = doubleArrayOf(0.75, 0.0, 0.5),
            numericalMode = true,
            globalBoundsOnly = true,
        )
        assertTrue(zeroCuts.isNotEmpty())
        for (cut in zeroCuts) {
            for (c in cut.coefficients) {
                assertTrue(abs(c) >= 1e-9, "MIR cut emitted subnormal/tiny coeff $c")
            }
        }

        // 2. Two near-integer rows: 0.99999996 x0 + x1 <= 100_000_000 and 0.99999996 x0 + x1 <= 100_000_001.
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
        val zhCuts = ModelCutSeparator.separate(
            exactModel = zhModel,
            lpModel = null,
            basis = null,
            primal = doubleArrayOf(100_000_000.5, 0.0),
            numericalMode = true,
            globalBoundsOnly = true,
        )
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
    fun `maximize open linear authority solves exact optimum with consistent minimized probe sign`() {
        val x = com.eignex.klause.evidence.SourceCoordinate(
            com.eignex.klause.evidence.SourceCoordinate.Kind.Integer,
            0,
        )
        val y = com.eignex.klause.evidence.SourceCoordinate(
            com.eignex.klause.evidence.SourceCoordinate.Kind.Integer,
            1,
        )
        val scope = com.eignex.klause.evidence.SourceScope(
            com.eignex.klause.evidence.SourceRevision("bnb-max-probe", "exact-affine"),
            objective = com.eignex.klause.evidence.SourceObjective(
                "obj",
                com.eignex.klause.ir.ObjectiveSense.MAXIMIZE,
            ),
        )
        val source = com.eignex.klause.evidence.SourceProofContext(
            scope,
            setOf(x, y),
            linkedMapOf(
                "r1" to premise(4L, x to 2L, y to 1L),
                "r2" to premise(4L, x to 1L, y to 2L),
                "x0" to premise(0L, x to -1L),
                "y0" to premise(0L, y to -1L),
            ),
            mapOf(x to BigFraction.ofLong(3L), y to BigFraction.ofLong(4L)),
        )
        var standing: Pair<com.eignex.klause.solution.Sample, BigFraction>? = null
        lateinit var engine: BnbEngine
        com.eignex.klause.solver.pipeline.LinearAuthorityTraversal(
            source = source,
            budget = com.eignex.klause.lp.SourceLpBudget(),
            cancellation = ExecutionControl.Never,
            onIncumbent = { s ->
                val v = BigFraction.ofLong(3L * s.ints[0] + 4L * s.ints[1])
                if (standing == null || v > standing!!.second) {
                    standing = s to v
                    val minV = v.negated()
                    engine.acceptIncumbent(minV.toDouble(), minV, s)
                }
            },
            incumbent = { standing },
            useGuidance = true,
            inheritBounds = true,
            useCuts = false,
        ).use { adapter ->
            val root = BnbNode(
                id = 1L, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY, estimate = Double.NEGATIVE_INFINITY,
            )
            // First check root LP & probe sign directly on MAXIMIZE (minimized LP objective is negative: -28/3).
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val lpRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            assertTrue(lpRes.objective < 0.0, "Minimized MAXIMIZE LP must be negative, got ${lpRes.objective}")
            val probe = adapter.probeColumn(
                root,
                lpRes,
                column = 0,
                floorValue = 1L,
                iterationLimit = 50,
                ExecutionControl.Never,
            )
            if (probe != null) {
                probe.down.objective?.let {
                    assertTrue(it <= 0.0, "MAXIMIZE down probe must stay in minimized coordinates, got $it")
                }
                probe.up.objective?.let {
                    assertTrue(it <= 0.0, "MAXIMIZE up probe must stay in minimized coordinates, got $it")
                }
            }
            engine = BnbEngine(
                adapter,
                BnbConfig(branchingMode = BnbBranchingMode.RELIABILITY_PSEUDOCOST, boundPruningTolerance = 0.0),
            )
            val terminal = engine.run(ExecutionControl.Never)
            assertIs<BnbTerminal.Optimal>(terminal)
            assertEquals(BigFraction.ofLong(8L), standing?.second)
        }
    }

    @Test
    fun `reduced cost fixing propagating all fractional columns closes leaf and proves optimal`() {
        // min 2 x0 + 100 x1 s.t. 3 x0 + 3 x1 >= 1, x0, x1 in {0, 1}.
        // Root LP opt: x0 = 1/3 (fractional, basic), x1 = 0 (non-basic, rc = 98), obj = 2/3 (ceil = 1 < 2).
        // With cutoff 3.0, RC fixing pins x1 = 0 and CP propagation immediately fixes x0 = 1, so every
        // discrete variable is fixed (obj = 2 > nodeBound = 1) while the pre-fixing LP primal is still [1/3, 0].
        val problem = com.eignex.klause.ir.Problem.of(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(
                com.eignex.klause.ir.IntDomain(0L, 1L),
                com.eignex.klause.ir.IntDomain(0L, 1L),
            ),
            factors = arrayOf(
                com.eignex.klause.factor.arithmetic.Linear(
                    longArrayOf(3L, 3L),
                    intArrayOf(0, 1),
                    com.eignex.klause.ir.LinearOp.GE,
                    1L,
                ),
            ),
        ).bake()
        val objective = com.eignex.klause.solver.objective.LinearObjective(
            intCoefficients = longArrayOf(2L, 100L),
        )
        val lpConfig = com.eignex.klause.lp.bounding.LpConfig(
            overrides = mapOf(com.eignex.klause.lp.bounding.LpTechnique.CUTS to false),
        )
        FiniteBnbSearch(
            problem = problem,
            objective = objective,
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(numerical = true),
            readExternalBound = { 3.0 },
        ).use { search ->
            val result = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}
            val opt = assertIs<com.eignex.klause.result.MinimizeResult.Optimal>(
                result,
                "Expected Optimal after RC fixing propagated all fractional columns, got $result",
            )
            assertEquals(2.0, opt.objective, 1e-6)
        }
    }

    @Test
    fun `reduced cost fixing interrupted while pinning should leave the node undecided`() {
        // min 100 x0 + 100 x1 + x2 s.t. 3 x0 + 3 x1 + 3 x2 >= 1: a cutoff of 3 fixes both x0 and x1 to 0.
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0L, 255L) },
            factors = arrayOf(Linear(longArrayOf(3L, 3L, 3L), intArrayOf(0, 1, 2), LinearOp.GE, 1L)),
        ).bake()
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        var interrupted: () -> Boolean = { false }
        val stop = ExecutionControl { interrupted() }
        val opened = FiniteBnbAdapter.open(
            problem = problem,
            objective = LinearObjective(intCoefficients = longArrayOf(100L, 100L, 1L)),
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(numerical = true),
            sink = SolveStatsSink("bnb", LpRoute.NODE),
            boundSupplier = { 3.0 },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = stop,
        )
        assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter.use { adapter ->
            val state = adapter.session.explanationState
            val watched = List(2) { v -> IntArray(128) { state.atomVarLe(v, it.toLong()) }[15] }
            val root = BnbNode(
                id = 1L, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY, estimate = Double.NEGATIVE_INFINITY,
            )
            adapter.syncToNode(root, stop)
            val relaxed = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, stop))
            interrupted = { watched.any { state.atoms.truth[state.atomIdOf(it)] == 1 } }

            val outcome = adapter.applyReducedCostFixing(root, relaxed, cutoff = 3.0, stop)

            assertIs<BnbPropagationOutcome.Indeterminate>(outcome)
        }
    }

    @Test
    fun `node sync interrupted while pinning multiple bound changes should leave the node undecided`() {
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = Array(2) { IntDomain(0L, 255L) },
            factors = arrayOf(Linear(longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.GE, 1L)),
        ).bake()
        val lpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false))
        var interrupted: () -> Boolean = { false }
        val stop = ExecutionControl { interrupted() }
        val opened = FiniteBnbAdapter.open(
            problem = problem,
            objective = LinearObjective(intCoefficients = longArrayOf(1L, 1L)),
            params = BacktrackParams(randomSeed = 0L, lpConfig = lpConfig),
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(numerical = true),
            sink = SolveStatsSink("bnb", LpRoute.NODE),
            boundSupplier = { Double.POSITIVE_INFINITY },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = stop,
        )
        assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter.use { adapter ->
            val state = adapter.session.explanationState
            val watched = IntArray(128) { state.atomVarLe(0, it.toLong()) }[15]
            val root = BnbNode(
                id = 1L, parent = null, depth = 0, boundChanges = emptyList(), localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = -1, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY, estimate = Double.NEGATIVE_INFINITY,
            )
            adapter.syncToNode(root, stop)
            val child = BnbNode(
                id = 2L,
                parent = root,
                depth = 1,
                boundChanges = listOf(
                    BnbBoundChange(column = 0, upper = true, bound = ExactLpNumber.of(0L)),
                    BnbBoundChange(column = 1, upper = true, bound = ExactLpNumber.of(0L)),
                ),
                localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY,
                exactDualBound = null,
                warmBasis = null,
                branchColumn = 0,
                branchUpper = true,
                branchFraction = 0.5,
                parentLpObjective = Double.NEGATIVE_INFINITY,
                estimate = Double.NEGATIVE_INFINITY,
            )
            interrupted = { state.atoms.truth[state.atomIdOf(watched)] == 1 }

            val outcome = adapter.syncToNode(child, stop)

            assertIs<BnbPropagationOutcome.Indeterminate>(outcome)
        }
    }

    // min -4 x0 - 3 x1 - 3 x2 - 2 x3 s.t. 3 x0 + 2 x1 + 2 x2 + 2 x3 <= 5, x in {0, 1}^4.
    // Optimal integer solution: x0=1, x1=1 (or x2=1) -> obj = -7.
    private fun binaryKnapsackModel(): ExactLpModel {
        val weights = longArrayOf(3L, 2L, 2L, 2L)
        val costs = longArrayOf(-4L, -3L, -3L, -2L)
        val matrix = List(4) { j -> listOf(ExactLpEntry(0, ExactLpNumber.of(weights[j]))) }
        val vars = List(4) {
            exactColumn(0L, 1L)
        } + exactColumn(0L, integral = false)
        val objCosts = List(4) { ExactLpNumber.of(costs[it]) } + ExactLpNumber.of(0L)
        return exactModel(vars, matrix = matrix, rhs = longArrayOf(5L), objective = ExactLpObjective(objCosts))
    }

    @Test
    fun `preempted finite branch and bound root LP resumes across slices without restarting from scratch`() {
        val n = 20
        val factors = Array<Factor>(n) { row ->
            Linear(intArrayOf(2, 1), intArrayOf(row, (row + 1) % n), LinearOp.GE, 6)
        }
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = n,
            intDomains = Array(n) { IntDomain(0, 10) },
            factors = factors,
        ).bake()
        val objective = LinearObjective(intCoefficients = LongArray(n) { 1L })
        val params = BacktrackParams(randomSeed = 1L)
        val context = LpSolveContext.finite(true)

        val expected = FiniteBnbSearch(
            problem, objective, params, LpConfig.AUTO, context, { Double.POSITIVE_INFINITY },
        ).use { search ->
            assertIs<MinimizeResult.Optimal>(
                search.runSliceWithPause(
                    ExecutionControl.Never, Long.MAX_VALUE, -1L, Cancellation.Never,
                ) {},
            )
        }

        val sliced = FiniteBnbSearch(
            problem, objective, params, LpConfig.AUTO, context, { Double.POSITIVE_INFINITY },
        ).use { search ->
            var pausedSlices = 0
            var done: MinimizeResult? = null
            repeat(200) {
                if (done == null) {
                    // Work-bounded slice of 1 node unit forces multiple mid-LP preemptions at the root.
                    done = search.runSliceWithPause(
                        ExecutionControl.Never, Long.MAX_VALUE, 1L, Cancellation.Never,
                    ) {}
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
    fun `deadline preempted root LP resumes from its suspended simplex cursor`() {
        val n = 20
        val factors = Array<Factor>(n) { row ->
            Linear(intArrayOf(2, 1), intArrayOf(row, (row + 1) % n), LinearOp.GE, 6)
        }
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = n,
            intDomains = Array(n) { IntDomain(0, 10) },
            factors = factors,
        ).bake()
        val objective = LinearObjective(intCoefficients = LongArray(n) { 1L })
        val params = BacktrackParams(randomSeed = 1L)
        val context = LpSolveContext.finite(true)
        val sink = SolveStatsSink("bnb", LpRoute.NODE)
        val opened = assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(
            FiniteBnbAdapter.open(
                problem = problem,
                objective = objective,
                params = params,
                lpConfig = LpConfig.AUTO,
                solveContext = context,
                sink = sink,
                boundSupplier = { Double.POSITIVE_INFINITY },
                onLocalIncumbent = { _, _ -> },
                onDualBound = {},
                stop = ExecutionControl.Never,
            ),
        )
        opened.adapter.use { adapter ->
            val engine = BnbEngine(adapter, BnbConfig(rootCutRounds = false))
            var pausedSlices = 0
            var terminal: BnbTerminal? = null
            repeat(200) {
                if (terminal == null) {
                    var polls = 0
                    terminal = engine.runSlice(
                        stop = ExecutionControl.Never,
                        sliceMillis = Long.MAX_VALUE,
                        sliceNodes = -1L,
                        lpPause = { ++polls >= 3 },
                    )
                    if (terminal == null) pausedSlices++
                }
            }
            val opt = assertIs<BnbTerminal.Optimal>(terminal)
            assertTrue(pausedSlices >= 2, "expected multiple paused slices, got $pausedSlices")
            assertEquals(1L, engine.stats.nodeLpSolves)
            assertEquals(40.0, opt.objective, 1e-6)
        }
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
                null -> BnbPropagationOutcome.Indeterminate(com.eignex.klause.result.TerminationReason.Cancelled)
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
