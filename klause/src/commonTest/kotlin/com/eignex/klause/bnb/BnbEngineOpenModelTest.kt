package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.evidence.premise
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.portfolio.isLinearBnbModel
import com.eignex.klause.propagation.atomIdOf
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BnbEngineOpenModelTest {
    @Test
    fun `a theory witness should leave its improving branch open across slices`() {
        val adapter = object : BnbTheoryAdapter {
            override val integralObjective = true
            override fun syncToNode(node: BnbNode, stop: ExecutionControl) = BnbPropagationOutcome.Consistent()

            override fun evaluateNode(node: BnbNode, stop: ExecutionControl, shouldPause: (() -> Boolean)?) =
                object : BnbNodePoint {
                    override val objective = 1.0
                    override val certifiedBound = 1.0

                    override fun check(node: BnbNode, stop: ExecutionControl): BnbIncumbentCheck {
                        if (node.depth > 0) return BnbIncumbentCheck.Feasible(1.0, null, "child", canCloseLeaf = true)
                        val children = listOf(BnbBranchChild(adapterState = 1), BnbBranchChild(adapterState = 2))
                        val split = BnbBranch(children, BnbBranchSource.ADAPTER)
                        return BnbIncumbentCheck.Feasible(2.0, null, "root",
                            followUp = BnbIncumbentCheck.NeedsBranching(split))
                    }
                }
        }

        BnbEngine(adapter).use { engine ->
            assertNull(engine.runSlice(ExecutionControl.Never, sliceNodes = 1))
            assertEquals("root", engine.incumbentWitness)
            assertEquals(1.0, engine.globalDualBound)

            val optimum = assertIs<BnbTerminal.Optimal>(engine.run(ExecutionControl.Never))

            assertEquals("child", optimum.witness)
            assertEquals(1.0, optimum.objective)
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
        val params = BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = config),
            toleranceCheck = if (numerical) FiniteSourceAcceptance(accepts, true) else null)
        return finiteSearch(problem.bake(), objective, config, params, numerical).use { search ->
            search.optimum("numerical = $numerical")
        }
    }

    @Test
    fun `conditional rows of unbounded activity bind on the branch that fixes their Boolean`() {
        // Maximize 10a + x over x >= 1 with a -> x <= 5 and not a -> x <= 8. The root relaxation is unbounded.
        val problem = realProblem(
            conditional(Lit.NONE, LinearOp.GE, 1),
            conditional(Lit.make(0, true), LinearOp.LE, 5),
            conditional(Lit.make(0, false), LinearOp.LE, 8),
            numBoolVars = 1, realLower = doubleArrayOf(0.0),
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
        val problem = intProblem(
            Array(2) { IntDomain(0, 9) },
            Linear(intArrayOf(1, 1), terms, LinearOp.GE, 3),
            Linear(intArrayOf(1, 1), terms, LinearOp.NE, 3),
            Linear.reified(0, intArrayOf(1, 1), terms, LinearOp.EQ, 4),
            numBoolVars = 1,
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
        val problem = intProblem(
            Array(2) { IntDomain(0, 9) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 3),
            Linear.real(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), intArrayOf(), doubleArrayOf(), LinearOp.NE, 3.0),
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
        val problem = intProblem(
            Array(2) { IntDomain(0, 9) },
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
            Linear.real(
                intArrayOf(0, 1), doubleArrayOf(3.0, 3.0), intArrayOf(), doubleArrayOf(), LinearOp.LE, 8.0,
                reification = Linear.Reification.IMPLIED, activatorLit = Lit.make(0, true),
            ),
            numBoolVars = 1,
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
    fun `linear MIP with symmetry handling is admitted to native branch and bound`() {
        val swap = intArrayOf(2, 3, 0, 1) to IntArray(0)
        val symmetry = SymmetryHandling(listOf(swap))
        val symOnly = Problem(0, 4, Array(4) { IntDomain(0, 1) }, arrayOf<Factor>(symmetry))
        assertFalse(isLinearBnbModel(symOnly))

        // Compact b-ball structure: 4 binaries, 3 nonnegative reals (y0, y1, z), minimize -z.
        // 2*y0 = x0 + x1, 2*y1 = x2 + x3, x0 + x2 = 1, x1 + x3 = 1, z <= y0, z <= y1.
        // Optimal z = 0.5 (objective -0.5); symmetry breaking requires (x0, x1) <=lex (x2, x3).
        val problem = realProblem(
            Linear(longArrayOf(-1, -1), intArrayOf(0, 1), doubleArrayOf(2.0), intArrayOf(0), LinearOp.EQ, 0L),
            Linear(longArrayOf(-1, -1), intArrayOf(2, 3), doubleArrayOf(2.0), intArrayOf(1), LinearOp.EQ, 0L),
            Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.EQ, 1),
            Linear(intArrayOf(1, 1), intArrayOf(1, 3), LinearOp.EQ, 1),
            Linear(longArrayOf(), intArrayOf(), doubleArrayOf(-1.0, 1.0), intArrayOf(0, 2), LinearOp.LE, 0L),
            Linear(longArrayOf(), intArrayOf(), doubleArrayOf(-1.0, 1.0), intArrayOf(1, 2), LinearOp.LE, 0L),
            symmetry,
            intDomains = Array(4) { IntDomain(0, 1) },
            realLower = doubleArrayOf(0.0, 0.0, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        assertTrue(isLinearBnbModel(problem))

        val objective = LinearObjective(realCoefficients = doubleArrayOf(0.0, 0.0, -1.0))
        for (numerical in listOf(true, false)) {
            val optimum = bnbOptimum(problem, objective, numerical) { sample ->
                val x = sample.ints
                val y0 = sample.approximateRealValue(0)
                val y1 = sample.approximateRealValue(1)
                val z = sample.approximateRealValue(2)
                x[0] + x[2] == 1L && x[1] + x[3] == 1L &&
                    abs(2.0 * y0 - (x[0] + x[1])) <= 1e-6 &&
                    abs(2.0 * y1 - (x[2] + x[3])) <= 1e-6 &&
                    z <= y0 + 1e-6 && z <= y1 + 1e-6
            }
            assertEquals(-0.5, optimum.objective, 1e-6)
            val x = optimum.assignment.ints
            assertTrue(x[0] < x[2] || (x[0] == x[2] && x[1] <= x[3]), "expected lex-leader witness, got ${x.toList()}")
        }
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
        val problem = realProblem(
            total, *rows, numBoolVars = guards,
            realLower = DoubleArray(guards + 1) { if (it == 0) Double.NEGATIVE_INFINITY else 0.0 },
            realUpper = DoubleArray(guards + 1) { Double.POSITIVE_INFINITY },
        )
        val objective = LinearObjective(realCoefficients = DoubleArray(guards + 1) { if (it == 0) 1.0 else 0.0 })
        finiteSearch(problem.bake(), objective).use { search ->
            val result = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, sliceNodes = 200L) {}

            assertIs<MinimizeResult.Unknown>(result)
        }
    }

    @Test
    fun `a disequality beyond double precision ends in a domain split`() {
        val target = 1L shl 54
        val terms = intArrayOf(0, 1)
        val problem = intProblem(
            arrayOf(IntDomain(target - 4, target), IntDomain(0, 4)),
            Linear(longArrayOf(1, 1), terms, LinearOp.GE, target),
            Linear(longArrayOf(1, 1), terms, LinearOp.NE, target),
        )

        val optimum = bnbOptimum(problem, LinearObjective(intCoefficients = longArrayOf(1L, 1L)), numerical = true) {
            it.ints.sum() > target
        }

        assertTrue(optimum.assignment.ints.sum() > target)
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
        val result = SourceSetup.execute(SourceExecutionRequest(invocation))
        val opt = assertIs<OpenTheoryOptimum.Optimal>(
            assertIs<com.eignex.klause.solver.open.OpenTheoryExecution.Optimize>(assertLinear(result)).result,
        )
        // R1: 2*(X0+X1+X2) >= 3 requires two of {X0,X1,X2} = 1 (cost 7); R4: 2*X3 + Y0 >= 3 -> Y0=3 (cost 3).
        assertEquals(BigFraction.ofLong(10L), result.linearSource?.incumbent?.objective)
        val stages = opt.stats.smt.completeSearchStages.orEmpty()
        assertTrue((stages["bnbNodes"] ?: 0L) >= 1L)
        assertEquals(0L, opt.stats.smt.sourceLp.boundCertificationWork)
        assertEquals(0L, opt.stats.smt.sourceLp.conflictCertificationWork)
    }

    private fun maximizedAffineTraversal(
        onIncumbent: (Sample) -> Unit,
        incumbent: () -> Pair<Sample, BigFraction>?,
    ): com.eignex.klause.bnb.linear.LinearAuthorityTraversal {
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
        return com.eignex.klause.bnb.linear.LinearAuthorityTraversal(
            source = source,
            budget = com.eignex.klause.lp.SourceLpBudget(),
            cancellation = ExecutionControl.Never,
            onIncumbent = onIncumbent,
            incumbent = incumbent,
            useGuidance = true,
            inheritBounds = true,
            useCuts = false,
        )
    }

    @Test
    fun `maximize open linear authority solves its node lp in minimized coordinates`() {
        maximizedAffineTraversal(onIncumbent = {}, incumbent = { null }).use { adapter ->
            val root = rootNode()
            // The minimized LP objective is negative: -28/3.
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val lpRes = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            assertTrue(lpRes.objective < 0.0, "Minimized MAXIMIZE LP must be negative, got ${lpRes.objective}")
        }
    }

    @Test
    fun `maximize open linear authority probes both branches in minimized coordinates`() {
        maximizedAffineTraversal(onIncumbent = {}, incumbent = { null }).use { adapter ->
            val root = rootNode()
            val stop = ExecutionControl.Never
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, stop))
            val result = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, stop))
            val probe = requireNotNull(adapter.probeColumn(root, result, 0, 1L, 50, stop))

            assertEquals(-9.0, requireNotNull(probe.down.objective), 1e-6)
            assertEquals(-6.0, requireNotNull(probe.up.objective), 1e-6)
        }
    }

    @Test
    fun `maximize open linear authority solves exact optimum`() {
        var standing: Pair<Sample, BigFraction>? = null
        lateinit var engine: BnbEngine
        maximizedAffineTraversal(
            onIncumbent = { s ->
                val v = BigFraction.ofLong(3L * s.ints[0] + 4L * s.ints[1])
                if (standing == null || v > standing!!.second) {
                    standing = s to v
                    val minV = v.negated()
                    engine.acceptIncumbent(minV.toDouble(), minV, s)
                }
            },
            incumbent = { standing },
        ).use { adapter ->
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
    fun `reduced cost fixing interrupted while pinning should leave the node undecided`() {
        // min 100 x0 + 100 x1 + x2 s.t. 3 x0 + 3 x1 + 3 x2 >= 1: a cutoff of 3 fixes both x0 and x1 to 0.
        val problem = intProblem(
            Array(3) { IntDomain(0L, 255L) },
            Linear(longArrayOf(3L, 3L, 3L), intArrayOf(0, 1, 2), LinearOp.GE, 1L),
        )
        var interrupted: () -> Boolean = { false }
        val stop = ExecutionControl { interrupted() }
        openAdapter(problem, longArrayOf(100L, 100L, 1L), externalBound = 3.0, stop).use { adapter ->
            val state = adapter.session.explanationState
            val watched = List(2) { v -> IntArray(128) { state.atomVarLe(v, it.toLong()) }[15] }
            val root = rootNode()
            adapter.syncToNode(root, stop)
            val relaxed = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, stop))
            interrupted = { watched.any { state.atoms.truth[state.atomIdOf(it)] == 1 } }

            val outcome = adapter.applyReducedCostFixing(root, relaxed, cutoff = 3.0, stop)

            assertIs<BnbPropagationOutcome.Indeterminate>(outcome)
        }
    }

    @Test
    fun `node sync interrupted while pinning multiple bound changes should leave the node undecided`() {
        val problem = intProblem(
            Array(2) { IntDomain(0L, 255L) },
            Linear(longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.GE, 1L),
        )
        var interrupted: () -> Boolean = { false }
        val stop = ExecutionControl { interrupted() }
        openAdapter(problem, longArrayOf(1L, 1L), externalBound = Double.POSITIVE_INFINITY, stop).use { adapter ->
            val state = adapter.session.explanationState
            val watched = IntArray(128) { state.atomVarLe(0, it.toLong()) }[15]
            val root = rootNode()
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

    private fun openAdapter(
        problem: Problem,
        intCoefficients: LongArray,
        externalBound: Double,
        stop: ExecutionControl,
        lpConfig: LpConfig = LpConfig(overrides = mapOf(LpTechnique.CUTS to false)),
        params: BacktrackParams = BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpConfig = lpConfig)),
    ): FiniteBnbAdapter {
        val opened = FiniteBnbAdapter.opening(
            problem = problem.bake(),
            objective = LinearObjective(intCoefficients = intCoefficients),
            params = params,
            lpConfig = lpConfig,
            solveContext = LpSolveContext.finite(numerical = true),
            sink = SolveStatsSink("bnb", LpRoute.NODE),
            boundSupplier = { externalBound },
            onLocalIncumbent = { _, _ -> },
            onDualBound = {},
            stop = stop,
        ).complete()
        return assertIs<FiniteBnbAdapter.OpenOutcome.Ready>(opened).adapter
    }
}
