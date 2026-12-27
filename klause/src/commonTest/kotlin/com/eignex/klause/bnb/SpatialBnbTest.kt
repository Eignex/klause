package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.intColumns
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.LpEngineFactory
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.PersistentLpSolver
import com.eignex.klause.lp.engine.ProductionLpEngineFactory
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.engine.simplexToleranceFor
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.atomIdOf
import com.eignex.klause.propagation.bake
import com.eignex.klause.simplex.basis.BasisRepair
import com.eignex.klause.simplex.basis.BasisRepairControl
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.BasisUpdate
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.open.resolvedModel
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.check
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.solver.source.workingLinearObjective
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.math.abs
import kotlin.math.cos
import kotlin.math.exp
import kotlin.math.nextUp
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SpatialBnbTest {

    private fun strictlyPositiveAndEqualTo(value: Double) = SpatialExpressionGraph(
        columns = listOf(real("x", 0.0, 10.0)),
        linearRows = listOf(
            SpatialLinearRow(
                columns = intArrayOf(0),
                coefficients = doubleArrayOf(1.0),
                lower = 0.0,
                upper = Double.POSITIVE_INFINITY,
                strictLower = true,
            ),
            SpatialLinearRow(
                columns = intArrayOf(0),
                coefficients = doubleArrayOf(1.0),
                lower = value,
                upper = value,
            ),
        ),
        ops = emptyList(),
        objective = null,
    )

    private fun slackRow(
        column: Int,
        slack: BigFraction,
        lower: Double = Double.NEGATIVE_INFINITY,
        upper: Double = Double.POSITIVE_INFINITY,
    ) = SpatialLinearRow(
        intArrayOf(column), doubleArrayOf(1.0), lower = lower, upper = upper, readsSlack = true, exactRowAbsTol = slack,
    )

    private fun real(name: String, lower: Double, upper: Double) =
        SpatialColumnSpec(name, BnbColumnKind.REAL, lower, upper)

    private val rejecting = SpatialWitnessChecker { _, _, _ -> SpatialWitnessOutcome.Rejected }

    // Accepts a point at the objective `value` gives it and rejects one without.
    private fun accepting(exact: Boolean = true, value: (DoubleArray) -> Double?) =
        SpatialWitnessChecker { point, _, _ ->
            when (val objective = value(point)) {
                null -> SpatialWitnessOutcome.Rejected
                else -> SpatialWitnessOutcome.Accepted(
                    objective, if (exact) BigFraction.ofDouble(objective) else null, point.copyOf(),
                )
            }
        }

    private fun openAdapter(
        graph: SpatialExpressionGraph,
        config: SpatialBnbConfig,
        checker: SpatialWitnessChecker,
        session: PropagationSession? = null,
        exactArithmetic: TranscendentalArithmetic? = null,
    ) = requireNotNull(
        SpatialBnbAdapter.open(graph, config, checker, session = session, exactArithmetic = exactArithmetic),
    )

    private val tightPruning = BnbConfig(boundPruningTolerance = 1e-7)

    private fun assertOneTangentRound(
        graph: SpatialExpressionGraph,
        checker: SpatialWitnessChecker,
        relaxed: BnbNodeLpResult.Optimal,
    ) {
        val root = rootNode(id = 0L)

        var singleRoundPolls = 0
        val singleRound = SpatialBnbConfig(numericalMode = true, maxTangentRoundsPerNode = 1)
        openAdapter(graph, singleRound, checker).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val counting = ExecutionControl {
                singleRoundPolls++
                false
            }
            val refined = assertIs<BnbNodeLpResult.Optimal>(adapter.separateNodeCuts(root, relaxed, counting))
            val outcome = adapter.checkPrimalPoint(root, refined, counting)
            assertIs<BnbIncumbentCheck.Feasible>(outcome)
        }

        var polls = 0
        val threeRounds = SpatialBnbConfig(numericalMode = true, maxTangentRoundsPerNode = 3)
        openAdapter(graph, threeRounds, checker).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val limited = ExecutionControl { ++polls > singleRoundPolls }
            val refined = assertIs<BnbNodeLpResult.Optimal>(adapter.separateNodeCuts(root, relaxed, limited))
            val outcome = adapter.checkPrimalPoint(root, refined, limited)
            assertIs<BnbIncumbentCheck.Feasible>(outcome)
        }
    }

    @Test
    fun `spatial bnb minimizes nonconvex bilinear product and closes optimality gap`() {
        // Minimize z = x * y subject to x in [-2, 3], y in [-1, 2], x + y <= 2.
        // Minimum is at x = -2, y = 2 -> z = -4.
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", -2.0, 3.0), real("y", -1.0, 2.0), real("z", -10.0, 10.0)),
            linearRows = listOf(
                SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), upper = 2.0),
            ),
            ops = listOf(
                SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2),
            ),
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 1.0)),
        )
        val tol = 1e-6
        val checker = accepting { (x, y, z) ->
            z.takeIf {
                x in (-2.0 - tol)..(3.0 + tol) &&
                    y in (-1.0 - tol)..(2.0 + tol) &&
                    x + y <= 2.0 + tol &&
                    abs(z - x * y) <= tol
            }
        }
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = tol, absoluteGap = 1e-4)
        openAdapter(graph, config, checker).use {
            val opt = assertIs<BnbTerminal.Optimal>(BnbEngine(it, tightPruning).run(ExecutionControl.Never))
            assertTrue(abs(opt.objective - (-4.0)) <= 1e-3, "expected -4.0, got ${opt.objective}")
        }
    }

    @Test
    fun `spatial bnb solves nonconvex cosine minimization over bounded interval`() {
        // Minimize y = cos(x) for x in [0, 4]. Global minimum is -1 at x = pi.
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 0.0, 4.0), real("y", -1.0, 1.0)),
            linearRows = emptyList(),
            ops = listOf(
                SpatialOpNode(0, NonlinearOperator.Cos, intArrayOf(0), 1),
            ),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val tol = 1e-6
        val checker = accepting { (x, y) ->
            y.takeIf { x in (-tol)..(4.0 + tol) && abs(y - cos(x)) <= tol }
        }
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = tol, absoluteGap = 1e-3)
        openAdapter(graph, config, checker).use {
            val opt = assertIs<BnbTerminal.Optimal>(BnbEngine(it, tightPruning).run(ExecutionControl.Never))
            assertTrue(abs(opt.objective - (-1.0)) <= 2e-3, "expected -1.0, got ${opt.objective}")
            assertTrue(it.spatialSplits > 0L, "expected spatial splits on cosine interval")
        }
    }

    @Test
    fun `real bound split occurs before finite integer coordinates are pinned`() {
        // Mixed-integer nonlinear problem:
        // x, y in [-2, 2], x - y = 0, w = x * y, w <= -0.5 (infeasible since x*y = x^2 >= 0,
        // yet McCormick on [-2, 2] x [-2, 2] permits w = -0.5 at x = y = 0).
        // Combined with 5 unfixed integer variables z_0..z_4 in [0, 10] with fractional LP point 2*z0 + 2*z1 >= 1:
        // spatial branching splits x or y at 0 without waiting to enumerate 11^5 integer tuples.
        val cols = ArrayList<SpatialColumnSpec>()
        cols.add(real("x", -2.0, 2.0))
        cols.add(real("y", -2.0, 2.0))
        cols.add(real("w", -4.0, -0.5))
        for (i in 0 until 5) {
            cols.add(SpatialColumnSpec("z$i", BnbColumnKind.INTEGER, 0.0, 10.0))
        }
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 0.0, upper = 0.0),
            SpatialLinearRow(intArrayOf(3, 4), doubleArrayOf(2.0, 2.0), lower = 1.0),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2)),
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 0.0, 1.0, 1.0, 1.0, 1.0, 1.0)),
        )
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6)
        openAdapter(graph, config, rejecting).use {
            val engine = BnbEngine(it, tightPruning)
            val terminal = engine.run(ExecutionControl.Never)
            assertIs<BnbTerminal.Infeasible>(terminal)
            assertTrue(
                engine.stats.nodesProcessed < 50L,
                "expected rapid pruning via real splits, got ${engine.stats.nodesProcessed}",
            )
            assertTrue(it.spatialSplits > 0L, "expected spatial real split before integer enumeration")
        }
    }

    @Test
    fun `search interrupted while pinning integer bounds should stop without a verdict`() {
        var interrupted: () -> Boolean = { false }
        val stop = ExecutionControl { interrupted() }
        val session = PropagationSession(intColumns(IntDomain(0, 255), IntDomain(0, 255)), stop)
        val state = session.explanationState
        val thresholds = IntArray(128) { state.atomVarGe(0, it.toLong() + 1) }
        interrupted = { state.atoms.truth[state.atomIdOf(thresholds[15])] == 1 }
        val graph = SpatialExpressionGraph(
            columns = List(2) { SpatialColumnSpec("x$it", BnbColumnKind.INTEGER, 0.0, 255.0, intVarId = it) },
            linearRows = List(2) { SpatialLinearRow(intArrayOf(it), doubleArrayOf(1.0), lower = 129.0) },
            ops = emptyList(),
            objective = SpatialObjective(doubleArrayOf(1.0, 1.0)),
        )
        val adapter = openAdapter(graph, SpatialBnbConfig(), rejecting, session = session)

        val terminal = adapter.use { BnbEngine(it, BnbConfig()).run(stop) }

        assertIs<BnbTerminal.Stopped>(terminal)
    }

    @Test
    fun `purely linear real columns are never spatially branched on`() {
        // x in [0, 2] (nonlinear: y = x^2), w in [0, 100] (purely linear real: w >= y + 1).
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 0.0, 2.0), real("y", 0.0, 4.0), real("w", 0.0, 100.0)),
            linearRows = listOf(
                SpatialLinearRow(intArrayOf(2, 1), doubleArrayOf(1.0, -1.0), lower = 1.0),
            ),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(-2.0, 0.0, 1.0)), // min w - 2x = x^2 - 2x + 1 -> min 0 at x=1
        )
        assertTrue(graph.isNonlinearArgument[0])
        assertFalse(graph.isNonlinearArgument[2])
        val tol = 1e-6
        val checker = accepting(exact = false) { (x, y, w) ->
            (w - 2.0 * x).takeIf { x in (-tol)..(2.0 + tol) && w >= y + 1.0 - tol && abs(y - x * x) <= tol }
        }
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = tol, absoluteGap = 1e-4)
        openAdapter(graph, config, checker).use {
            val opt = assertIs<BnbTerminal.Optimal>(BnbEngine(it).run(ExecutionControl.Never))
            assertTrue(abs(opt.objective - 0.0) <= 1e-3, "expected 0.0, got ${opt.objective}")
        }
    }

    @Test
    fun `tolerance width floor marks unresolved leaf instead of falsely pruning`() {
        // Box on x is already tiny (1e-13), y = x^2, witness checker rejects everything (simulating an
        // unrefuted tiny feasible/infeasible boundary). Engine MUST stop with unresolvedLeaves > 0, never Infeasible.
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 1.0, 1.0 + 1e-13), real("y", 0.0, 2.0)),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6)
        openAdapter(graph, config, rejecting).use {
            val engine = BnbEngine(it)
            val terminal = engine.run(ExecutionControl.Never)
            assertIs<BnbTerminal.Stopped>(terminal)
            assertTrue(engine.stats.unresolvedLeaves > 0L)
        }
    }

    @Test
    fun `node relaxation of a wide product chain does not refute a box holding a root`() {
        // (x + 1)(x + 2)...(x + 12) + 2^-23 x^11 is negative at x = -12 and positive at x = -30.
        val columns = ArrayList<SpatialColumnSpec>()
        val rows = ArrayList<SpatialLinearRow>()
        val ops = ArrayList<SpatialOpNode>()
        fun column(box: RealBox): Int {
            columns.add(SpatialColumnSpec("c${columns.size}", BnbColumnKind.REAL, box.lower, box.upper))
            return columns.lastIndex
        }
        fun product(left: Int, right: Int): Int {
            val factors = listOf(columns[left].numericalBox(), columns[right].numericalBox())
            val result = column(NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Product, factors) {})
            ops.add(SpatialOpNode(ops.size, NonlinearOperator.Product, intArrayOf(left, right), result))
            return result
        }
        val x = column(RealBox(-30.0, 10.0))
        val factors = (1..12).map { shift ->
            column(RealBox(-30.0 + shift, 10.0 + shift)).also { factor ->
                val offset = -shift.toDouble()
                rows.add(
                    SpatialLinearRow(intArrayOf(x, factor), doubleArrayOf(1.0, -1.0), lower = offset, upper = offset),
                )
            }
        }
        val chain = factors.reduce(::product)
        val power = List(11) { x }.reduce(::product)
        val coefficients = doubleArrayOf(1.0, 1.0 / (1 shl 23))
        rows.add(SpatialLinearRow(intArrayOf(chain, power), coefficients, lower = 0.0, upper = 0.0))
        val graph = SpatialExpressionGraph(
            columns = columns,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(DoubleArray(columns.size) { if (it == x) 1.0 else 0.0 }),
        )
        val config = SpatialBnbConfig(feasibilityTolerance = 1e-6, operatorResidualAbsTol = 1e-6)

        openAdapter(graph, config, rejecting).use { adapter ->
            val terminal = BnbEngine(adapter).runSlice(ExecutionControl.Never, sliceNodes = 2L)
            assertFalse(terminal is BnbTerminal.Infeasible)
        }
    }

    @Test
    fun `solution of wide products is reached within a few nodes`() {
        // r + s = 5161 and r^2 + s^2 = 13946281 hold at r = 2020 and s = 3141.
        val pi = 3.141592653589793
        val graph = SpatialExpressionGraph(
            columns = listOf(
                real("r", 0.0, 1e4),
                real("s", 0.0, 1e4),
                real("rr", 0.0, pi * 1e8),
                real("ss", 0.0, pi * 1e8),
                real("pr", 0.0, pi * 1e4),
                real("ps", 0.0, pi * 1e4),
            ),
            linearRows = listOf(
                SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), upper = 0.0),
                SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), lower = 5161.0, upper = 5161.0),
                SpatialLinearRow(
                    intArrayOf(2, 3), doubleArrayOf(1.0, 1.0), lower = 13946281.0 * pi, upper = 13946281.0 * pi,
                ),
                SpatialLinearRow(intArrayOf(0, 4), doubleArrayOf(pi, -1.0), lower = 0.0, upper = 0.0),
                SpatialLinearRow(intArrayOf(1, 5), doubleArrayOf(pi, -1.0), lower = 0.0, upper = 0.0),
            ),
            ops = listOf(
                SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(4, 0), 2),
                SpatialOpNode(1, NonlinearOperator.Product, intArrayOf(5, 1), 3),
            ),
            objective = null,
        )
        val checker = accepting { point ->
            0.0.takeIf {
                abs(point[0] + point[1] - 5161.0) <= 1e-6 &&
                    abs(point[2] + point[3] - 13946281.0 * pi) <= 1e-6 &&
                    abs(point[0] * point[0] * pi - point[2]) <= 1e-6 &&
                    abs(point[1] * point[1] * pi - point[3]) <= 1e-6
            }
        }
        val config = SpatialBnbConfig(feasibilityTolerance = 1e-6, satisfactionOnly = true)

        openAdapter(graph, config, checker).use { adapter ->
            assertIs<BnbTerminal.Optimal>(BnbEngine(adapter).runSlice(ExecutionControl.Never, sliceNodes = 5L))
        }
    }

    @Test
    fun `box beyond the largest finite double is left unresolved without splitting it`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(
                real("x", Double.MAX_VALUE, Double.POSITIVE_INFINITY),
                real("y", 0.0, 1.0),
                SpatialColumnSpec("z", BnbColumnKind.REAL),
            ),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2)),
            objective = null,
        )

        openAdapter(graph, SpatialBnbConfig(), rejecting).use { adapter ->
            assertIs<BnbTerminal.Stopped>(BnbEngine(adapter).runSlice(ExecutionControl.Never, sliceNodes = 3L))
        }
    }

    @Test
    fun `solution at the largest finite double is accepted`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", Double.MAX_VALUE, Double.MAX_VALUE), real("y", 0.0, 0.0), real("z", 0.0, 0.0)),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2)),
            objective = null,
        )
        val checker = accepting { point -> 0.0.takeIf { point[0] == Double.MAX_VALUE } }

        openAdapter(graph, SpatialBnbConfig(satisfactionOnly = true), checker).use {
            assertIs<BnbTerminal.Optimal>(BnbEngine(it).runSlice(ExecutionControl.Never, sliceNodes = 3L))
        }
    }

    @Test
    fun `exact mode refutes infeasible exponential system using certified enclosures`() {
        // x in [0, 1], y = exp(x), y >= 3 -> infeasible since exp(1) < 2.72 < 3.
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 0.0, 1.0), real("y", 3.0, 10.0)),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Exp, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(1.0, 0.0)),
        )
        val arith = TranscendentalArithmetic(ExecutionControl.Never)
        val config = SpatialBnbConfig(numericalMode = false, feasibilityTolerance = 0.0)
        openAdapter(graph, config, rejecting, exactArithmetic = arith).use {
            val engine = BnbEngine(it, BnbConfig(boundPruningTolerance = 0.0))
            assertIs<BnbTerminal.Infeasible>(engine.run(ExecutionControl.Never))
            assertTrue(it.fbbtConflicts > 0L)
        }
    }

    @Test
    fun `logistic direct operator solves affine linked optimization tightly`() {
        // Minimize y - 0.1*x subject to y = logistic(x), x in [-5, 5].
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", -5.0, 5.0), real("y", 0.0, 1.0)),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Logistic, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(-0.1, 1.0)),
        )
        val tol = 1e-6
        val checker = accepting(exact = false) { (x, y) ->
            val expected = 1.0 / (1.0 + exp(-x))
            (y - 0.1 * x).takeIf { x in (-5.0 - tol)..(5.0 + tol) && abs(y - expected) <= tol }
        }
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = tol, absoluteGap = 1e-3)
        openAdapter(graph, config, checker).use {
            val opt = assertIs<BnbTerminal.Optimal>(BnbEngine(it).run(ExecutionControl.Never))
            // Global min of logistic(x) - 0.1*x on [-5, 5] is the interior stationary point where
            // logistic(x)*(1 - logistic(x)) = 0.1 and x < 0: s = (1 - sqrt(0.6))/2, x = ln(s/(1-s)).
            val sStar = 0.5 * (1.0 - kotlin.math.sqrt(0.6))
            val xStar = kotlin.math.ln(sStar / (1.0 - sStar))
            val expectedMin = sStar - 0.1 * xStar
            assertEquals(expectedMin, opt.objective, 2e-3)
        }
    }

    @Test
    fun `spatial bnb solves mps combined quadratic objective with non-monotonic column order`() {
        val mps = """
            NAME QP
            ROWS
             N OBJ
            COLUMNS
                MARK0 'MARKER' 'INTORG'
                X OBJ 1
                Y OBJ -2
                MARK1 'MARKER' 'INTEND'
            BOUNDS
             FX B X 1
             FX B Y 2
            QUADOBJ
                X X 2
                Y X -1
            QMATRIX
                X X 4
                X Y 3
                Y X 3
                Y Y 2
            ENDATA
        """.trimIndent()
        val inv = prepareSource(
            SourceAttachment(Mps.parse(mps), ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
        )
        val poly = assertIs<SourceProblemRoute.Polynomial>(inv.route).request
        val model = poly.resolvedModel()
        val quad = requireNotNull(inv.linearSource)
        val built = SpatialBnbGraphBuilder.build(
            problem = model.source,
            objective = inv.workingLinearObjective,
            maximize = inv.maximizeSourceObjective,
            assumptions = Assumptions.None,
            view = quad.view,
            quadratic = quad.quadratic,
            functionReals = quad.functionReals,
        )
        val ready = assertIs<SpatialBnbGraphResult.Ready>(built)
        val build = ready.build
        val graph = build.graph
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 1e-7,
            absoluteGap = 1e-7,
            relativeGap = 1e-4,
        )
        val adapter = requireNotNull(
            SpatialBnbAdapter.open(
                graph = graph,
                config = config,
                witnessChecker = { pt, _, stop ->
                    val s = build.toSample(pt, config.integralityTolerance)
                    if (s == null) SpatialWitnessOutcome.Rejected
                    else {
                        val chk = quad.check(s, stop)
                        if (chk is LinearSourceCheck.Accepted) {
                            SpatialWitnessOutcome.Accepted(chk.witness.objective!!.toDouble(), chk.witness.objective, s)
                        } else {
                            SpatialWitnessOutcome.Rejected
                        }
                    }
                },
            ),
        )
        adapter.use {
            val opt = assertIs<BnbTerminal.Optimal>(BnbEngine(it).run(ExecutionControl.Never))
            assertEquals(8.0, opt.objective, 1e-6)
        }
    }

    @Test
    fun `strict lower bound followed by interior equality does not report false conflict`() {
        val graph = strictlyPositiveAndEqualTo(1.0)
        val boxes = arrayOf(RealBox(0.0, 10.0))
        val res = SpatialPropagator.propagateNumerical(graph, boxes)
        assertIs<SpatialPropagationResult.Tightened>(res)
        assertEquals(RealBox.point(1.0), boxes[0])
    }

    @Test
    fun `strict lower bound at boundary singleton still reports conflict`() {
        val graph = strictlyPositiveAndEqualTo(0.0)
        val boxes = arrayOf(RealBox(0.0, 10.0))
        val res = SpatialPropagator.propagateNumerical(graph, boxes)
        assertIs<SpatialPropagationResult.Conflict>(res)
    }

    @Test
    fun `exact closesGap preserves rational gap despite binary64 rounding collision`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 0.0, 2.0)),
            linearRows = emptyList(),
            ops = emptyList(),
            objective = SpatialObjective(doubleArrayOf(1.0)),
        )
        val config = SpatialBnbConfig(numericalMode = false, absoluteGap = 0.0, relativeGap = 0.0)
        openAdapter(graph, config, rejecting, exactArithmetic = TranscendentalArithmetic()).use {
            val scale = BigFraction.ofLong(1L shl 54)
            val inc = BigFraction.ONE + scale.reciprocal()
            val bnd = BigFraction.ONE
            assertEquals(1.0, inc.toDouble())
            assertFalse(it.closesGap(inc.toDouble(), inc, bnd.toDouble(), bnd))
            assertTrue(it.closesGap(bnd.toDouble(), bnd, bnd.toDouble(), bnd))
        }
    }

    @Test
    fun `an integer box should split only where both children are smaller`() {
        assertEquals(3L, integerSplit(RealBox(1.0, 6.0), 3.5))
        assertNull(integerSplit(RealBox(9.3e18, Double.POSITIVE_INFINITY), 1.8e19))
        assertNull(integerSplit(RealBox(1.0, 6.0), 6.0))
    }

    @Test
    fun `integer up branch scales pseudocost by distance to ceiling`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(SpatialColumnSpec("x", BnbColumnKind.INTEGER, 0.0, 10.0)),
            linearRows = emptyList(),
            ops = emptyList(),
            objective = SpatialObjective(doubleArrayOf(1.0)),
        )
        val root = rootNode(bound = 0.0, id = 0L, parentLpObjective = Double.NaN)
        val lpResult = relaxationOptimum(objective = 2.25, primal = doubleArrayOf(2.25), iterations = 0)

        val children = openAdapter(graph, SpatialBnbConfig(numericalMode = true), rejecting).use {
            it.createIntegerChildren(root, 0, 2.25, 2L, lpResult, 0.0, 0.0, false)
        }
        val store = PseudocostStore()
        for (child in children) {
            store.observe(child.branchColumn, child.branchUpper, 3.0, child.branchFraction)
        }

        assertEquals(12.0, store.pseudocostDown(0), 1e-12)
        assertEquals(4.0, store.pseudocostUp(0), 1e-12)
    }

    @Test
    fun `spatial bnb proves dual bound on unwidened source rows`() {
        // Minimize y subject to x in [2, 3], y = x^2, y >= 5 with row slack 0.5 -> source optimum is 5, not 4.5.
        val slack = BigFraction.ofLong(2L).reciprocal()
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 2.0, 3.0), real("y", 0.0, 10.0)),
            linearRows = listOf(slackRow(column = 1, slack, lower = 5.0)),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val checker = accepting { (x, y) ->
            y.takeIf { x in 2.0..3.0 && y >= 5.0 - 0.5 && abs(y - x * x) <= 0.5 }
        }
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 0.5)
        openAdapter(graph, config, checker).use {
            val opt = assertIs<BnbTerminal.Optimal>(BnbEngine(it, tightPruning).run(ExecutionControl.Never))
            assertTrue(opt.dualBound >= 5.0 - 1e-6, "Expected source-row dual bound >= 5.0, got ${opt.dualBound}")
            assertEquals(5.0, opt.objective, 1e-5)
        }
    }

    @Test
    fun `spatial bnb keeps slack feasible node when unwidened lp is infeasible`() {
        // Minimize y subject to x in [2, 3], y = x^2, y <= 3.75 with row slack 0.5 -> feasible at x = 2, y = 4.
        val slack = BigFraction.ofLong(2L).reciprocal()
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 2.0, 3.0), real("y", 0.0, 10.0)),
            linearRows = listOf(slackRow(column = 1, slack, upper = 3.75)),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val checker = accepting { (x, y) ->
            y.takeIf { x in 2.0..3.0 && y <= 3.75 + 0.5 && abs(y - x * x) <= 0.5 }
        }
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 0.5, satisfactionOnly = true)
        openAdapter(graph, config, checker).use {
            assertIs<BnbTerminal.Optimal>(BnbEngine(it, tightPruning).run(ExecutionControl.Never))
        }
    }

    @Test
    fun `spatial bnb preserves guarded local row slack through row stamping`() {
        val slack = BigFraction.ofLong(2L).reciprocal()
        val graph = SpatialExpressionGraph(
            columns = listOf(
                SpatialColumnSpec("a", BnbColumnKind.BOOLEAN, 0.0, 1.0),
                real("x", 2.0, 3.0),
                real("y", 0.0, 10.0),
            ),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(1), 2)),
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 1.0)),
            guardedRows = listOf(
                SpatialGuardedRow(
                    activatorColumn = 0,
                    activeWhenTrue = true,
                    row = slackRow(column = 2, slack, upper = 3.75),
                ),
                SpatialGuardedRow(
                    activatorColumn = 0,
                    activeWhenTrue = false,
                    row = slackRow(column = 2, slack, upper = 2.0),
                ),
            ),
        )
        val checker = accepting { (a, x, y) ->
            val okGuard = (a < 0.5 && y <= 2.5) || (a >= 0.5 && y <= 4.25)
            y.takeIf { x in 2.0..3.0 && okGuard && abs(y - x * x) <= 0.5 }
        }
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 0.5, satisfactionOnly = true)
        openAdapter(graph, config, checker).use {
            assertIs<BnbTerminal.Optimal>(BnbEngine(it, tightPruning).run(ExecutionControl.Never))
        }
    }

    @Test
    fun `checkPrimalPoint stops tangent rounds when no cuts are violated`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 0.0, 2.0), real("y", 0.0, 4.0)),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val checker = accepting(exact = false) { pt -> pt[1].takeIf { abs(pt[1] - pt[0] * pt[0]) <= 1e-6 } }
        val satisfied = relaxationOptimum(objective = 1.0, primal = doubleArrayOf(1.0, 1.0))

        assertOneTangentRound(graph, checker, satisfied)
    }

    @Test
    fun `checkPrimalPoint stops tangent rounds on non-optimal refinement`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 0.0, 2.0), real("y", 0.0, 4.0), real("z", Double.NEGATIVE_INFINITY, 0.0)),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 1.0)),
        )
        val checker = accepting(exact = false) { pt -> pt[2].takeIf { abs(pt[1] - pt[0] * pt[0]) <= 1e-6 } }
        val violated = relaxationOptimum(objective = 0.0, primal = doubleArrayOf(1.0, 0.0, 0.0))

        assertOneTangentRound(graph, checker, violated)
    }

    @Test
    fun `exact mode splits sub-ulp rational box to prove infeasibility`() {
        // x in [-h, h] with h = 2^-54 (width 2^-53 = 0.5 ulp of scale 1.0), z = |x|,
        // z >= 3*h/4, z + x <= 5*h/4, z - x <= 5*h/4.
        // Feasible at root (x = 0, z = 3*h/4 under the secant z <= h), infeasible on both halves [-h, 0] and [0, h].
        val h = BigFraction.ofLong(1L shl 54).reciprocal()
        val negH = h.negated()
        val zMin = h * BigFraction.of(3L, 4L)
        val sumMax = h * BigFraction.of(5L, 4L)
        fun exactReal(name: String, lo: BigFraction, hi: BigFraction) =
            SpatialColumnSpec(name, BnbColumnKind.REAL, lo.toOutwardLowerDouble(), hi.toOutwardUpperDouble(), lo, hi)
        val graph = SpatialExpressionGraph(
            columns = listOf(exactReal("x", negH, h), exactReal("z", zMin, h)),
            linearRows = listOf(
                SpatialLinearRow(
                    columns = intArrayOf(1, 0),
                    coefficients = doubleArrayOf(1.0, 1.0),
                    exactCoefficients = listOf(BigFraction.ONE, BigFraction.ONE),
                    upper = sumMax.toOutwardUpperDouble(),
                    exactUpper = sumMax,
                ),
                SpatialLinearRow(
                    columns = intArrayOf(1, 0),
                    coefficients = doubleArrayOf(1.0, -1.0),
                    exactCoefficients = listOf(BigFraction.ONE, BigFraction.MINUS_ONE),
                    upper = sumMax.toOutwardUpperDouble(),
                    exactUpper = sumMax,
                ),
            ),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Abs, intArrayOf(0), 1)),
            objective = null,
        )
        val config = SpatialBnbConfig(numericalMode = false, feasibilityTolerance = 0.0, satisfactionOnly = true)
        assertEquals(0.0, config.minBoxWidth(negH.toOutwardLowerDouble(), h.toOutwardUpperDouble()))

        openAdapter(graph, config, rejecting, exactArithmetic = TranscendentalArithmetic(ExecutionControl.Never)).use {
            val engine = BnbEngine(it, BnbConfig(boundPruningTolerance = 0.0))
            val terminal = engine.run(ExecutionControl.Never)
            assertIs<BnbTerminal.Infeasible>(terminal)
            assertEquals(0L, engine.stats.unresolvedLeaves)
            assertTrue(it.spatialSplits > 0L)
        }
    }

    @Test
    fun `exact mode splits rational box narrower than one binary64 ulp`() {
        val lo = BigFraction.ONE
        val hi = lo + BigFraction.ofLong(1L shl 54).reciprocal()
        val graph = SpatialExpressionGraph(
            columns = listOf(
                SpatialColumnSpec(
                    "x",
                    BnbColumnKind.REAL,
                    lo.toOutwardLowerDouble(),
                    hi.toOutwardUpperDouble(),
                    lo,
                    hi,
                ),
                real("y", 0.0, 4.0),
            ),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = null,
        )
        val config = SpatialBnbConfig(numericalMode = false, feasibilityTolerance = 0.0, satisfactionOnly = true)

        openAdapter(graph, config, rejecting, exactArithmetic = TranscendentalArithmetic(ExecutionControl.Never)).use {
            val engine = BnbEngine(it, BnbConfig(boundPruningTolerance = 0.0))
            assertNull(engine.runSlice(ExecutionControl.Never, sliceNodes = 2L))
            assertEquals(0L, engine.stats.unresolvedLeaves)
            assertTrue(it.spatialSplits > 0L)
        }
    }

    @Test
    fun `exact mode leaves non-dyadic point box unresolved without splitting`() {
        val third = BigFraction.of(1L, 3L)
        val graph = SpatialExpressionGraph(
            columns = listOf(
                SpatialColumnSpec(
                    "x",
                    BnbColumnKind.REAL,
                    third.toOutwardLowerDouble(),
                    third.toOutwardUpperDouble(),
                    third,
                    third,
                ),
                real("y", 0.0, 1.0),
            ),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = null,
        )
        val config = SpatialBnbConfig(numericalMode = false, feasibilityTolerance = 0.0, satisfactionOnly = true)

        openAdapter(graph, config, rejecting, exactArithmetic = TranscendentalArithmetic(ExecutionControl.Never)).use {
            val engine = BnbEngine(it, BnbConfig(boundPruningTolerance = 0.0))
            val terminal = engine.runSlice(ExecutionControl.Never, sliceNodes = 4L)
            assertIs<BnbTerminal.Stopped>(terminal)
            assertEquals(0L, it.spatialSplits)
            assertTrue(engine.stats.unresolvedLeaves > 0L)
        }
    }

    @Test
    fun `graph build toSample should accept integer points within configured integrality tolerance`() {
        val problem = intProblem(arrayOf(IntDomain(0, 10)))
        val ready = assertIs<SpatialBnbGraphResult.Ready>(
            SpatialBnbGraphBuilder.build(problem, null, false, Assumptions.None, null, null, null),
        )
        val build = ready.build
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-4, satisfactionOnly = true)
        assertTrue(config.integralityTolerance > 1e-5)

        val accepted = build.toSample(doubleArrayOf(2.0005), config.integralityTolerance)
        assertEquals(2L, accepted?.intValue(0))
        assertNull(build.toSample(doubleArrayOf(2.002), config.integralityTolerance))
        assertNull(build.toSample(doubleArrayOf(2.0005), 1e-6))

        val checker = SpatialWitnessChecker { pt, _, _ ->
            val sample = build.toSample(pt, config.integralityTolerance)
                ?: return@SpatialWitnessChecker SpatialWitnessOutcome.Rejected
            SpatialWitnessOutcome.Accepted(0.0, BigFraction.ZERO, sample)
        }
        val root = rootNode(id = 0L)
        openAdapter(build.graph, config, checker).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val outcome = adapter.checkPrimalPoint(
                root,
                relaxationOptimum(objective = 0.0, primal = doubleArrayOf(2.0005)),
                ExecutionControl.Never,
            )
            assertIs<BnbIncumbentCheck.Feasible>(outcome)
        }
    }

    @Test
    fun `numerical spatial node lp should yield on per-query restart allowance instead of spinning`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 0.0, 4.0), real("y", 0.0, 16.0)),
            linearRows = listOf(
                SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), lower = 2.0, upper = 20.0),
            ),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 1e-6,
            tuning = BnbTuning.DEFAULT.copy(
                spatialNodeLpMaxRestarts = 2,
                spatialNodeLpPivotFactor = 2,
                spatialNodeLpPivotBase = 10,
            ),
        )
        val context = LpSolveContext.finite(
            true,
            simplexToleranceFor(config.feasibilityTolerance),
            tuning = config.lpEngineTuning,
        ).copy(engineFactory = SingularRestartEngineFactory())
        var polls = 0
        val stop = ExecutionControl { ++polls > 1_000 }
        val root = rootNode(id = 0L)

        requireNotNull(SpatialBnbAdapter.open(graph, config, rejecting, solveContext = context)).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, stop))
            val result = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, stop))

            assertTrue(result.isFallback)
            assertFalse(stop())
        }

        val unboundedConfig = config.copy(
            tuning = config.tuning.copy(
                spatialNodeLpMaxRestarts = 0,
                spatialNodeLpPivotFactor = 0,
                spatialNodeLpPivotBase = 0,
            ),
        )
        var unboundedPolls = 0
        val unboundedStop = ExecutionControl { ++unboundedPolls > 1_000 }
        requireNotNull(
            SpatialBnbAdapter.open(graph, unboundedConfig, rejecting, solveContext = context),
        ).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, unboundedStop))
            assertIs<BnbNodeLpResult.Indeterminate>(adapter.solveNodeLp(root, null, unboundedStop))
            assertTrue(unboundedStop())
        }
    }

    @Test
    fun `unsplittable numerical leaf should finish a yielded node lp under the containing solve budget`() {
        // Pairwise bounds sum to 2(x + y + z) <= 3, contradicting x + y + z >= 2, while FBBT over [0, 1]^3
        // cannot tighten any bound and proving infeasibility takes more than one simplex pivot.
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 0.0, 1.0), real("y", 0.0, 1.0), real("z", 0.0, 1.0)),
            linearRows = listOf(
                SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), lower = 0.0, upper = 1.0),
                SpatialLinearRow(intArrayOf(0, 2), doubleArrayOf(1.0, 1.0), lower = 0.0, upper = 1.0),
                SpatialLinearRow(intArrayOf(1, 2), doubleArrayOf(1.0, 1.0), lower = 0.0, upper = 1.0),
                SpatialLinearRow(intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, 1.0), lower = 2.0, upper = 3.0),
            ),
            ops = emptyList(),
            objective = SpatialObjective(doubleArrayOf(1.0, 1.0, 1.0)),
        )
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 1e-6,
            tuning = BnbTuning.DEFAULT.copy(
                spatialNodeLpPivotFactor = 0,
                spatialNodeLpPivotBase = 1,
                spatialNodeLpMaxRestarts = 0,
            ),
        )
        val root = rootNode(id = 0L)

        openAdapter(graph, config, rejecting).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val initial = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, ExecutionControl.Never))
            assertTrue(initial.isFallback)

            assertEquals(BnbIncumbentCheck.Infeasible, adapter.checkPrimalPoint(root, initial, ExecutionControl.Never))
        }
    }

    @Test
    fun `unsplittable numerical leaf should preserve unbounded confirmation from escalated node lp`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(
                real("x", 0.0, Double.POSITIVE_INFINITY),
                real("y", 0.0, Double.POSITIVE_INFINITY),
            ),
            linearRows = listOf(
                SpatialLinearRow(
                    intArrayOf(0, 1), doubleArrayOf(2.0, 1.0), lower = 8.0, upper = Double.POSITIVE_INFINITY,
                ),
                SpatialLinearRow(
                    intArrayOf(0, 1), doubleArrayOf(1.0, 2.0), lower = 7.0, upper = Double.POSITIVE_INFINITY,
                ),
            ),
            ops = emptyList(),
            objective = SpatialObjective(doubleArrayOf(-1.0, -1.0)),
        )
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 1e-6,
            absoluteGap = 1e-4,
            tuning = BnbTuning.DEFAULT.copy(
                spatialNodeLpPivotFactor = 0,
                spatialNodeLpPivotBase = 1,
                spatialNodeLpMaxRestarts = 0,
            ),
        )
        val rayConfirmed = "unbounded-ray"

        requireNotNull(
            SpatialBnbAdapter.open(
                graph = graph,
                config = config,
                witnessChecker = rejecting,
                checkUnboundedRay = { _, dir, _ -> if (dir.any { it > 0.0 }) rayConfirmed else null },
            ),
        ).use { adapter ->
            val terminal = BnbEngine(adapter, tightPruning).run(ExecutionControl.Never)
            val unbounded = assertIs<BnbTerminal.Unbounded>(terminal)
            assertEquals(rayConfirmed, unbounded.witness)
        }
    }

    @Test
    fun `closesGap checks exact BigFraction optimality tolerance instead of binary64`() {
        val tol = OptimalityTolerance(
            absolute = SemanticRational.of(BIG_ONE, bigIntOf(100_000L)),
            relative = SemanticRational.of(BIG_ONE, bigIntOf(10_000L)),
        )
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 0.0, 4.0)),
            linearRows = emptyList(),
            ops = emptyList(),
            objective = SpatialObjective(doubleArrayOf(1.0)),
        )
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 1e-5,
            absoluteGap = 1e-5,
            relativeGap = 1e-4,
            optimalityTolerance = tol,
        )
        openAdapter(graph, config, rejecting).use { adapter ->
            // In binary64, 1e-5 and 3.0 * 1e-4 round outward past 1/100_000 and 3/10_000, so -1e-5 against 0
            // and 3.0 - 3.0 * 1e-4 against 3 must fail exact BigFraction gap closure.
            assertFalse(adapter.closesGap(0.0, BigFraction.ZERO, -1e-5, null))
            assertTrue(adapter.closesGap(0.0, BigFraction.ZERO, (-1e-5).nextUp(), null))
            val relEdge = 3.0 - 3.0 * 1e-4
            assertFalse(adapter.closesGap(3.0, BigFraction.ofLong(3L), relEdge, null))
            assertTrue(adapter.closesGap(3.0, BigFraction.ofLong(3L), relEdge.nextUp(), null))
        }
    }

    @Test
    fun `float OBBT compensates for row tolerance slack on open columns`() {
        // 10*x - 10*z >= 0 and 10*x + 10*z >= 0 (each with rowAbsTol = 1.0) leave FBBT open on x and z,
        // while LP OBBT gives unrelaxed x >= 0 with duals 0.05 each and slack penalty 0.1 -> x >= -0.1.
        val graph = SpatialExpressionGraph(
            columns = listOf(
                real("x", Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY),
                real("y", 0.0, Double.POSITIVE_INFINITY),
                real("z", Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY),
            ),
            linearRows = listOf(
                SpatialLinearRow(
                    columns = intArrayOf(0, 2),
                    coefficients = doubleArrayOf(10.0, -10.0),
                    lower = 0.0,
                    upper = Double.POSITIVE_INFINITY,
                    readsSlack = true,
                    exactRowAbsTol = BigFraction.ONE,
                ),
                SpatialLinearRow(
                    columns = intArrayOf(0, 2),
                    coefficients = doubleArrayOf(10.0, 10.0),
                    lower = 0.0,
                    upper = Double.POSITIVE_INFINITY,
                    readsSlack = true,
                    exactRowAbsTol = BigFraction.ONE,
                ),
            ),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0, 0.0)),
        )
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6)
        val root = rootNode(id = 0L)
        openAdapter(graph, config, rejecting).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val branch = adapter.onUnboundedRelaxation(
                root,
                BnbNodeLpResult.Unbounded(doubleArrayOf(0.0, 0.0, 0.0), doubleArrayOf(0.0, -1.0, 0.0)),
                ExecutionControl.Never,
            )
            val tightened = assertIs<BnbBranch>(branch)
            val lowerChange = tightened.children.single().boundChanges.first { it.column == 0 && !it.upper }
            assertTrue(
                lowerChange.bound.approximation <= -0.1,
                "OBBT tightened x lower bound to ${lowerChange.bound.approximation}, cutting off -0.1",
            )
        }
    }

    @Test
    fun `integer operand split guards huge bounds without Long wraparound`() {
        val openHuge = SpatialExpressionGraph(
            columns = listOf(
                SpatialColumnSpec("n", BnbColumnKind.INTEGER, 1e19, Double.POSITIVE_INFINITY),
                real("y", 0.0, Double.POSITIVE_INFINITY),
            ),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6, maxTangentRoundsPerNode = 0)
        val root = rootNode(id = 0L)
        openAdapter(openHuge, config, rejecting).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val outcome = adapter.checkPrimalPoint(
                root,
                relaxationOptimum(objective = 0.0, primal = doubleArrayOf(2e19, 0.0)),
                ExecutionControl.Never,
            )
            assertIs<BnbIncumbentCheck.UnresolvedLeaf>(outcome)
        }

        for ((lo, hi, primalVal) in listOf(
            Triple(-6.0e18, 6.0e18, 6.0e18),
            Triple(5.0e18, 6.0e18, 6.0e18),
        )) {
            val boundedHuge = SpatialExpressionGraph(
                columns = listOf(
                    SpatialColumnSpec("n", BnbColumnKind.INTEGER, lo, hi),
                    real("y", 0.0, Double.POSITIVE_INFINITY),
                ),
                linearRows = emptyList(),
                ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
                objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
            )
            openAdapter(boundedHuge, config, rejecting).use { adapter ->
                assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
                val outcome = adapter.checkPrimalPoint(
                    root,
                    relaxationOptimum(objective = 0.0, primal = doubleArrayOf(primalVal, 0.0)),
                    ExecutionControl.Never,
                )
                val branch = assertIs<BnbIncumbentCheck.NeedsBranching>(outcome).branch
                val children = requireNotNull(branch).children
                assertEquals(2, children.size)
                val downBound = children[0].boundChanges.single().bound.value
                val upBound = children[1].boundChanges.single().bound.value
                assertTrue(downBound < upBound, "expected downBound < upBound, got $downBound and $upBound")
            }
        }
    }

    @Test
    fun `infeasible OBBT on huge lower bound produces contradictory child`() {
        val huge = 1e16
        // Pairwise rows 2*(w1+w2+w3) <= 3 contradict w1+w2+w3 >= 2; FBBT cannot refute [0, 1]^3 so OBBT proves it.
        val graph = SpatialExpressionGraph(
            columns = listOf(
                real("x", huge, Double.POSITIVE_INFINITY),
                real("y", 0.0, Double.POSITIVE_INFINITY),
                real("w1", 0.0, 1.0),
                real("w2", 0.0, 1.0),
                real("w3", 0.0, 1.0),
            ),
            linearRows = listOf(
                SpatialLinearRow(intArrayOf(2, 3), doubleArrayOf(1.0, 1.0), upper = 1.0),
                SpatialLinearRow(intArrayOf(2, 4), doubleArrayOf(1.0, 1.0), upper = 1.0),
                SpatialLinearRow(intArrayOf(3, 4), doubleArrayOf(1.0, 1.0), upper = 1.0),
                SpatialLinearRow(intArrayOf(2, 3, 4), doubleArrayOf(1.0, 1.0, 1.0), lower = 2.0),
            ),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0, 0.0, 0.0, 0.0)),
        )
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6)
        val root = rootNode(id = 0L)
        openAdapter(graph, config, rejecting).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val branch = adapter.onUnboundedRelaxation(
                root,
                BnbNodeLpResult.Unbounded(
                    doubleArrayOf(huge, 0.0, 0.5, 0.5, 0.5),
                    doubleArrayOf(0.0, -1.0, 0.0, 0.0, 0.0),
                ),
                ExecutionControl.Never,
            )
            val spec = requireNotNull(branch).children.single()
            val child = BnbNode(
                id = 1L, parent = root, depth = 1,
                boundChanges = spec.boundChanges, localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = 0, branchUpper = false, branchFraction = Double.NaN,
                parentLpObjective = Double.NEGATIVE_INFINITY, estimate = Double.NEGATIVE_INFINITY,
            )
            assertIs<BnbPropagationOutcome.Infeasible>(adapter.syncToNode(child, ExecutionControl.Never))
        }
    }

    @Test
    fun `tryIntegralPrimalCandidates tries zero slack projection before widened slack`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 0.0, 10.0), real("y", 0.0, 10.0)),
            linearRows = listOf(
                SpatialLinearRow(
                    columns = intArrayOf(0, 1),
                    coefficients = doubleArrayOf(1.0, 1.0),
                    upper = 2.0,
                    readsSlack = true,
                    exactRowAbsTol = BigFraction.ONE,
                ),
            ),
            ops = emptyList(),
            objective = SpatialObjective(doubleArrayOf(1.0, 1.0)),
        )
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6, maxTangentRoundsPerNode = 0)
        var acceptedSum = Double.NaN
        val checker = SpatialWitnessChecker { pt, _, _ ->
            val sum = pt[0] + pt[1]
            if (sum <= 3.0) {
                acceptedSum = sum
                SpatialWitnessOutcome.Accepted(sum, BigFraction.ofDouble(sum), pt.copyOf())
            } else {
                SpatialWitnessOutcome.Rejected
            }
        }
        val root = rootNode(id = 0L)
        openAdapter(graph, config, checker).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val outcome = adapter.checkPrimalPoint(
                root,
                relaxationOptimum(objective = 2.0, primal = doubleArrayOf(2.0, 2.0)),
                ExecutionControl.Never,
            )
            assertIs<BnbIncumbentCheck.Feasible>(outcome)
            assertEquals(2.0, acceptedSum, 1e-9)
        }
    }

    @Test
    fun `tangent cut bound improvement propagates through BnbEngine and prunes dominated node`() {
        // x in [-2, 2], y in [0, 4], y = x^2, x + 0.1*y >= 1.028, minimize y.
        // FBBT narrows x to [0.628, 2.0]; initial tangents at endpoints/midpoint give LP bound ~0.78 (< 0.85),
        // while a tangent cut at the LP solution raises the certified dual bound past 0.85 and prunes at the root.
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", -2.0, 2.0), real("y", 0.0, 4.0)),
            linearRows = listOf(
                SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 0.1), lower = 1.028),
            ),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6, maxTangentRoundsPerNode = 3)
        requireNotNull(
            SpatialBnbAdapter.open(
                graph = graph,
                config = config,
                witnessChecker = rejecting,
                externalCutoff = { 0.85 },
            ),
        ).use { adapter ->
            val engine = BnbEngine(adapter, BnbConfig(boundPruningTolerance = 0.0))
            // First slice processes the root and applies tangent cuts; the second finishes empty-tree exhaustion.
            engine.runSlice(ExecutionControl.Never, sliceNodes = 1L)
            assertTrue(
                engine.globalDualBound >= 0.85,
                "expected globalDualBound >= 0.85, got ${engine.globalDualBound}",
            )
            val terminal = engine.runSlice(ExecutionControl.Never, sliceNodes = 1L)
            val exhausted = assertIs<BnbTerminal.ExhaustedByCutoff>(terminal)
            assertEquals(0.85, exhausted.cutoff, 1e-12)
            assertTrue(exhausted.dualBound >= 0.85, "expected dualBound >= 0.85, got ${exhausted.dualBound}")
        }
    }

    @Test
    fun `non-closing incumbent runs worst-violation spatial branch instead of fallback`() {
        // x1 in [0, 100] (wide, zero violation: y1 = x1^2 at 0 = 0),
        // x2 in [0, 2] (narrow, violated: y2 = 0 != x2^2 = 1 at x2 = 1).
        // Forward repair gives a feasible incumbent at (0, 0, 1, 1) with objective 1.0, which does not close bound 0.0.
        val graph = SpatialExpressionGraph(
            columns = listOf(
                real("x1", 0.0, 100.0),
                real("y1", 0.0, 10_000.0),
                real("x2", 0.0, 2.0),
                real("y2", 0.0, 4.0),
            ),
            linearRows = emptyList(),
            ops = listOf(
                SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1),
                SpatialOpNode(1, NonlinearOperator.Square, intArrayOf(2), 3),
            ),
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 0.0, 1.0)),
        )
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6, maxTangentRoundsPerNode = 0)
        val checker = accepting { pt ->
            val ok = abs(pt[1] - pt[0] * pt[0]) <= 1e-6 && abs(pt[3] - pt[2] * pt[2]) <= 1e-6
            if (ok) pt[3] else null
        }
        val root = rootNode(id = 0L)
        openAdapter(graph, config, checker).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val check = adapter.checkPrimalPoint(
                root,
                relaxationOptimum(objective = 0.0, primal = doubleArrayOf(0.0, 0.0, 1.0, 0.0)),
                ExecutionControl.Never,
            )
            val feasible = assertIs<BnbIncumbentCheck.Feasible>(check)
            assertFalse(feasible.canCloseLeaf)
            val followUp = assertIs<BnbIncumbentCheck.NeedsBranching>(feasible.followUp)
            assertEquals(2, requireNotNull(followUp.branch).column)
        }
    }

    @Test
    fun `syncToNode retains FBBT discrete pins on PropagationSession for child nodes`() {
        val problem = intProblem(arrayOf(IntDomain(0, 10), IntDomain(0, 10)))
        val session = PropagationSession(problem.bake(), ExecutionControl.Never)
        // x0 in [0, 10] (intVar 0), x1 in [0, 10] (intVar 1), real y in [0, 4] with y = x0^2 -> FBBT tightens x0 <= 2.
        val graph = SpatialExpressionGraph(
            columns = listOf(
                SpatialColumnSpec("x0", BnbColumnKind.INTEGER, 0.0, 10.0, intVarId = 0),
                SpatialColumnSpec("x1", BnbColumnKind.INTEGER, 0.0, 10.0, intVarId = 1),
                real("y", 0.0, 4.0),
            ),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 2)),
            objective = null,
        )
        val config = SpatialBnbConfig(numericalMode = true, feasibilityTolerance = 1e-6)
        val root = rootNode(id = 0L)
        val child = BnbNode(
            id = 1L, parent = root, depth = 1,
            boundChanges = listOf(BnbBoundChange(1, upper = true, ExactLpNumber.of(5L))),
            localRows = emptyList(),
            dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
            branchColumn = 1, branchUpper = true, branchFraction = 0.5,
            parentLpObjective = Double.NEGATIVE_INFINITY, estimate = Double.NEGATIVE_INFINITY,
        )
        openAdapter(graph, config, rejecting, session = session).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            assertEquals(2L, session.intDomain(0).max)
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(child, ExecutionControl.Never))
            assertEquals(2L, session.intDomain(0).max)
        }
    }

    @Test
    fun `spatial integer branching above 2 to the 53 shrinks both children`() {
        val base = 1L shl 53
        val exactLo = BigFraction.ofLong(base + 1L)
        val exactHi = BigFraction.ofLong(base + 2L)
        val graph = SpatialExpressionGraph(
            columns = listOf(
                SpatialColumnSpec(
                    name = "x",
                    kind = BnbColumnKind.INTEGER,
                    lower = exactLo.toOutwardLowerDouble(),
                    upper = exactHi.toOutwardUpperDouble(),
                    exactLower = exactLo,
                    exactUpper = exactHi,
                ),
                real("y", 0.0, 1e35),
            ),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1)),
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val root = rootNode(id = 0L)
        val lpAtRoundedLower = relaxationOptimum(0.0, doubleArrayOf(base.toDouble(), 0.0))
        openAdapter(graph, SpatialBnbConfig(numericalMode = true), rejecting).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))

            val check = assertIs<BnbIncumbentCheck.NeedsBranching>(
                adapter.checkPrimalPoint(root, lpAtRoundedLower, ExecutionControl.Never),
            )
            val branch = requireNotNull(check.branch)
            assertEquals(2, branch.children.size)
            val downBound = branch.children[0].boundChanges.single()
            val upBound = branch.children[1].boundChanges.single()
            assertTrue(downBound.upper)
            assertFalse(upBound.upper)
            assertEquals(exactLo, downBound.bound.value)
            assertEquals(exactHi, upBound.bound.value)

            val fallback = requireNotNull(adapter.fallbackBranch(root, lpAtRoundedLower, ExecutionControl.Never))
            assertEquals(exactLo, fallback.children[0].boundChanges.single().bound.value)
            assertEquals(exactHi, fallback.children[1].boundChanges.single().bound.value)

            val fixedChild = BnbNode(
                id = 1L, parent = root, depth = 1,
                boundChanges = branch.children[0].boundChanges, localRows = emptyList(),
                dualBound = Double.NEGATIVE_INFINITY, exactDualBound = null, warmBasis = null,
                branchColumn = 0, branchUpper = true, branchFraction = 0.5,
                parentLpObjective = 0.0, estimate = 0.0,
            )
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(fixedChild, ExecutionControl.Never))
            assertNull(adapter.fallbackBranch(fixedChild, lpAtRoundedLower, ExecutionControl.Never))
        }
    }

    @Test
    fun `spatial branching splits finite box whose width overflows double`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(
                real("x", -1e308, 1e308),
                real("z", 0.0, 10.0),
                real("y", -1e308, 1e308),
            ),
            linearRows = emptyList(),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2)),
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 1.0)),
        )
        val root = rootNode(id = 0L)
        val lpPoint = relaxationOptimum(0.0, doubleArrayOf(0.0, 5.0, 1.0))
        openAdapter(graph, SpatialBnbConfig(numericalMode = true), rejecting).use { adapter ->
            adapter.attachPseudocosts(PseudocostStore())
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))

            val check = assertIs<BnbIncumbentCheck.NeedsBranching>(
                adapter.checkPrimalPoint(root, lpPoint, ExecutionControl.Never),
            )
            val branch = requireNotNull(check.branch)
            assertEquals(0, branch.column)
            assertEquals(2, branch.children.size)
            val pivot = branch.children[0].boundChanges.single().bound.value.toDouble()
            assertTrue(pivot.isFinite() && pivot > -1e308 && pivot < 1e308, "expected interior pivot, got $pivot")

            val fallback = requireNotNull(adapter.fallbackBranch(root, lpPoint, ExecutionControl.Never))
            assertEquals(0, fallback.column)
            val fallbackPivot = fallback.children[0].boundChanges.single().bound.value.toDouble()
            assertTrue(
                fallbackPivot.isFinite() && fallbackPivot > -1e308 && fallbackPivot < 1e308,
                "expected interior fallback pivot, got $fallbackPivot",
            )
        }
    }
}

private class SingularRestartEngineFactory : LpEngineFactory by ProductionLpEngineFactory {
    override fun newPersistentSolver(
        model: LpModel,
        cancellation: ExecutionControl,
        refactorUpdateLimit: Int,
        iterationLimit: Int,
        workLimit: Long,
        trackDegeneracy: Boolean,
        pricing: LpPricingOptions,
        feasibilityTolerance: Double,
    ): PersistentLpSolver = RevisedSimplex(
        model = model,
        cancellation = cancellation,
        refactorUpdateLimit = refactorUpdateLimit,
        iterationLimit = iterationLimit,
        workLimit = workLimit,
        trackDegeneracy = trackDegeneracy,
        pricing = pricing,
        feasibilityTolerance = feasibilityTolerance,
        basisSolverFactory = { matrix ->
            val delegate = KotlinBasisSolver(matrix)
            object : BasisSolver by delegate {
                override fun update(
                    pivotRow: Int,
                    entering: Int,
                    spike: IndexedVector,
                    pivotEta: IndexedVector?,
                ): BasisUpdate = BasisUpdate.SINGULAR

                override fun refactorize(basicIndex: IntArray): Boolean =
                    if (basicIndex.any { it < model.n }) false else delegate.refactorize(basicIndex)

                override fun refactorizeRepairing(
                    basicIndex: IntArray,
                    control: BasisRepairControl,
                ): BasisRepair? =
                    if (basicIndex.any { it < model.n }) null else {
                        delegate.refactorizeRepairing(basicIndex, control)
                    }
            }
        },
    )
}
