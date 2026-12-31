package com.eignex.klause.bnb

import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.intColumns
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.NonlinearOperator
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.lp.bnb.withLpTolerances
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.atomIdOf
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
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.cos
import kotlin.math.exp
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SpatialBnbTest {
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
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = tol,
            optimalityTolerance = OptimalityTolerance(SemanticRational.fromDouble(1e-4)),
        )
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
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = tol,
            optimalityTolerance = OptimalityTolerance(SemanticRational.fromDouble(1e-3)),
        )
        openAdapter(graph, config, checker).use {
            val opt = assertIs<BnbTerminal.Optimal>(BnbEngine(it, tightPruning).run(ExecutionControl.Never))
            assertTrue(abs(opt.objective - (-1.0)) <= 2e-3, "expected -1.0, got ${opt.objective}")
            assertTrue(it.spatialSplits > 0L, "expected spatial splits on cosine interval")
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

        val terminal = adapter.use { BnbEngine(it, BnbConfig().withLpTolerances()).run(stop) }

        assertIs<BnbTerminal.Stopped>(terminal)
    }

    @Test
    fun `tolerance width floor marks unresolved leaf instead of falsely pruning`() {
        // Box on x is already tiny (1e-13), y = x^2, witness checker rejects everything (simulating an
        // unrefuted tiny feasible/infeasible boundary). Engine MUST stop undecided, never Infeasible.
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
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = tol,
            optimalityTolerance = OptimalityTolerance(SemanticRational.fromDouble(1e-3)),
        )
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
            optimalityTolerance = OptimalityTolerance(
                SemanticRational.fromDouble(1e-7), SemanticRational.fromDouble(1e-4),
            ),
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
            val engine = BnbEngine(adapter, BnbConfig().withLpTolerances(numericalMode = false))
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
}
