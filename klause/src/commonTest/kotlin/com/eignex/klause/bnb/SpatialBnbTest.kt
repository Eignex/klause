package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.intColumns
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.atomIdOf
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.open.resolvedModel
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceProblemRoute
import com.eignex.klause.solver.pipeline.check
import com.eignex.klause.solver.pipeline.maximizeSourceObjective
import com.eignex.klause.solver.pipeline.prepareSource
import com.eignex.klause.solver.pipeline.workingLinearObjective
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.cos
import kotlin.math.exp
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
            val outcome = adapter.checkPrimalPoint(
                root,
                relaxed,
                ExecutionControl {
                    singleRoundPolls++
                    false
                },
            )
            assertIs<BnbIncumbentCheck.Feasible>(outcome)
        }

        var polls = 0
        val threeRounds = SpatialBnbConfig(numericalMode = true, maxTangentRoundsPerNode = 3)
        openAdapter(graph, threeRounds, checker).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, ExecutionControl.Never))
            val outcome = adapter.checkPrimalPoint(root, relaxed, ExecutionControl { ++polls > singleRoundPolls })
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
    fun `conflict resting on a real bound declines integer row learning`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(
                real("x", 0.0, 1.0),
                real("y", 3.0, 10.0),
                SpatialColumnSpec("k", BnbColumnKind.INTEGER, 0.0, 5.0),
            ),
            linearRows = listOf(
                SpatialLinearRow(intArrayOf(2), doubleArrayOf(1.0), lower = 0.0, upper = 5.0),
            ),
            ops = listOf(SpatialOpNode(0, NonlinearOperator.Exp, intArrayOf(0), 1)),
            objective = null,
        )
        val boxes = Array(3) { graph.columns[it].numericalBox() }
        val log = SpatialPremiseLog(3, graph)
        log.recordDecision(0, upper = true, ExactLpNumber.of(1L))
        val res = SpatialPropagator.propagateNumerical(graph, boxes, log)
        val conflict = assertIs<SpatialPropagationResult.Conflict>(res)
        assertTrue(conflict.explanation.involvesRealBound)
        assertFalse(conflict.explanation.allowsIntegerRowLearning)

        // Contrast with a purely integer conflict: k >= 4 and k <= 2 -> allowsIntegerRowLearning == true.
        val intGraph = SpatialExpressionGraph(
            columns = listOf(
                SpatialColumnSpec("a", BnbColumnKind.INTEGER, 0.0, 10.0),
                SpatialColumnSpec("b", BnbColumnKind.INTEGER, 0.0, 10.0),
            ),
            linearRows = listOf(
                SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), upper = 3.0),
            ),
            ops = emptyList(),
            objective = null,
        )
        val intBoxes = arrayOf(RealBox(2.0, 10.0), RealBox(2.0, 10.0))
        val intLog = SpatialPremiseLog(2, intGraph)
        intLog.recordDecision(0, upper = false, ExactLpNumber.of(2L))
        intLog.recordDecision(1, upper = false, ExactLpNumber.of(2L))
        val intRes = SpatialPropagator.propagateNumerical(intGraph, intBoxes, intLog)
        val intConflict = assertIs<SpatialPropagationResult.Conflict>(intRes)
        assertFalse(intConflict.explanation.involvesRealBound)
        assertTrue(intConflict.explanation.allowsIntegerRowLearning)
    }

    @Test
    fun `premise log explains deep mutual linear row cycle in linear time`() {
        val graph = SpatialExpressionGraph(
            columns = listOf(real("x", 0.0, 100.0), real("y", 0.0, 100.0)),
            linearRows = listOf(
                SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 1.0),
                SpatialLinearRow(intArrayOf(1, 0), doubleArrayOf(1.0, -1.0), lower = 0.0),
            ),
            ops = emptyList(),
            objective = null,
        )
        val boxes = Array(2) { graph.columns[it].numericalBox() }
        val log = SpatialPremiseLog(2, graph)
        log.recordDecision(0, upper = false, ExactLpNumber.of(0L))
        val res = SpatialPropagator.propagateNumerical(graph, boxes, log)
        val conflict = assertIs<SpatialPropagationResult.Conflict>(res)
        assertTrue(conflict.explanation.involvesRealBound)
        assertEquals(1, conflict.explanation.decisions.size)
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
        val poly = assertIs<SourceProblemRoute.PolynomialTheory>(inv.route).request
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
        val adapter = requireNotNull(
            SpatialBnbAdapter.open(
                graph = graph,
                config = SpatialBnbConfig(
                    numericalMode = true,
                    feasibilityTolerance = 1e-7,
                    absoluteGap = 1e-7,
                    relativeGap = 1e-4,
                ),
                witnessChecker = { pt, _, stop ->
                    val s = build.toSample(pt)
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
}
