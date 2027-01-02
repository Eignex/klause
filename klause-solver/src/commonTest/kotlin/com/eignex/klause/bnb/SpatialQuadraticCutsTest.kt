package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.klause.lp.bnb.SpatialQuadraticCuts
import com.eignex.klause.lp.bnb.withLpTolerances
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.cut.RltCut
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.finite.finiteRequest
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.round
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SpatialQuadraticCutsTest {

    @Test
    fun `product cuts carry a bound through a shared sum and retain both source margins`() {
        val margin = requireNotNull(BigFraction.ofDouble(0.0625))
        val graph = SpatialExpressionGraph(
            columns = listOf("x", "y", "z", "a", "b", "xz", "yz").map {
                SpatialColumnSpec(it, BnbColumnKind.REAL, 0.0, 1.0)
            },
            linearRows = listOf(
                SpatialLinearRow(
                    intArrayOf(0, 3, 4), doubleArrayOf(-1.0, 1.0, 1.0), upper = 0.0,
                    readsSlack = true, exactRowAbsTol = margin,
                ),
                SpatialLinearRow(
                    intArrayOf(1, 3, 4), doubleArrayOf(2.0, -1.0, -1.0), lower = 0.0, upper = 0.0,
                    readsSlack = true, exactRowAbsTol = margin,
                ),
            ),
            ops = listOf(
                SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 2), 5, readsSlack = false),
                SpatialOpNode(1, NonlinearOperator.Product, intArrayOf(1, 2), 6, readsSlack = false),
            ),
            objective = null,
        )
        val relaxed = doubleArrayOf(0.5, 0.25, 0.5, 0.25, 0.25, 0.0, 0.25)
        val admitted = doubleArrayOf(0.5, 0.3125, 1.0, 0.25, 0.3125, 0.5, 0.3125)
        val cuts = mutableListOf<RltCut>()
        val separator = SpatialQuadraticCuts.build(graph, hasOperatorSlack = false)
        val tolerance = 1e-7
        val boxes = Array(graph.numColumns) { graph.columns[it].numericalBox() }

        separator.separate(
            relaxed, feasibilityTolerance = tolerance,
            maxCuts = 8, workLimit = 10_000L, stop = ExecutionControl.Never, tuning = CutTuning.DEFAULT,
            bqpSeenKeys = null, rltSeenKeys = null, onBqpCut = {}, onRltCut = { cuts += it },
        ) { separator.numericalTarget(relaxed, boxes, tolerance, ExecutionControl.Never, CutTuning.DEFAULT) }

        fun RltCut.activity(point: DoubleArray) = columns.indices.sumOf { coefficients[it] * point[columns[it]] }
        assertTrue(cuts.any { it.activity(relaxed) > it.rhs })
        assertTrue(cuts.all { it.activity(admitted) <= it.rhs })
    }

    @Test
    fun `root BQP cuts tighten McCormick relaxation bound on binary triangle QUBO with mirror links`() {
        val columns = listOf(
            SpatialColumnSpec("c0", BnbColumnKind.INTEGER, 0.0, 1.0, BigFraction.ZERO, BigFraction.ONE),
            SpatialColumnSpec("c1", BnbColumnKind.INTEGER, 0.0, 1.0, BigFraction.ZERO, BigFraction.ONE),
            SpatialColumnSpec("c2", BnbColumnKind.INTEGER, 0.0, 1.0, BigFraction.ZERO, BigFraction.ONE),
            SpatialColumnSpec("r0", BnbColumnKind.REAL, 0.0, 1.0, BigFraction.ZERO, BigFraction.ONE),
            SpatialColumnSpec("r1", BnbColumnKind.REAL, 0.0, 1.0, BigFraction.ZERO, BigFraction.ONE),
            SpatialColumnSpec("r2", BnbColumnKind.REAL, 0.0, 1.0, BigFraction.ZERO, BigFraction.ONE),
            SpatialColumnSpec("w01", BnbColumnKind.REAL, 0.0, 1.0, BigFraction.ZERO, BigFraction.ONE),
            SpatialColumnSpec("w02", BnbColumnKind.REAL, 0.0, 1.0, BigFraction.ZERO, BigFraction.ONE),
            SpatialColumnSpec("w12", BnbColumnKind.REAL, 0.0, 1.0, BigFraction.ZERO, BigFraction.ONE),
        )
        val eqCoeffs = listOf(BigFraction.ONE, BigFraction.MINUS_ONE)
        val links = listOf(
            SpatialLinearRow(intArrayOf(0, 3), doubleArrayOf(1.0, -1.0), eqCoeffs, 0.0, 0.0),
            SpatialLinearRow(intArrayOf(1, 4), doubleArrayOf(1.0, -1.0), eqCoeffs, 0.0, 0.0),
            SpatialLinearRow(intArrayOf(2, 5), doubleArrayOf(1.0, -1.0), eqCoeffs, 0.0, 0.0),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(3, 4), 6, readsSlack = false),
            SpatialOpNode(1, NonlinearOperator.Product, intArrayOf(3, 5), 7, readsSlack = false),
            SpatialOpNode(2, NonlinearOperator.Product, intArrayOf(4, 5), 8, readsSlack = false),
        )
        val objective = SpatialObjective(doubleArrayOf(-1.0, -1.0, -1.0, 0.0, 0.0, 0.0, 1.0, 1.0, 1.0))
        val graph = SpatialExpressionGraph(columns, links, ops, objective)
        val checker = SpatialWitnessChecker { pt, _, _ ->
            for (c in 0..2) {
                if (abs(pt[c] - round(pt[c])) > 1e-6) return@SpatialWitnessChecker SpatialWitnessOutcome.Rejected
            }
            val x = DoubleArray(3) { round(pt[it]) }
            val obj = -x[0] - x[1] - x[2] + x[0] * x[1] + x[0] * x[2] + x[1] * x[2]
            SpatialWitnessOutcome.Accepted(obj, BigFraction.ofDouble(obj), x)
        }

        val adapter = requireNotNull(NumericalSpatialBnbAdapter.open(graph, SpatialBnbConfig(), checker))
        adapter.use {
            val engine = BnbEngine(it, BnbConfig(rootCutRounds = true).withLpTolerances())
            engine.runSlice(ExecutionControl.Never, sliceNodes = 1L)
            assertEquals(0, engine.tree.openCount)
            val opt = assertIs<BnbTerminal.Optimal>(engine.run(ExecutionControl.Never))
            assertEquals(-1.0, opt.objective, 1e-5)
        }
    }

    @Test
    fun `constrained binary quadratic LP proves exact optimum with BQP and RLT cuts`() {
        val lpText = """
            Minimize
              obj: -3 x1 - 3 x2 - 3 x3 + [ 2 x1 ^ 2 + 4 x1 * x2 + 4 x1 * x3 + 4 x2 * x3 ] / 2
            Subject To
              c1: x1 + x2 + x3 <= 2
            Binaries
              x1 x2 x3
            End
        """.trimIndent()
        val parsed = Lp.parse(lpText)
        val inv = prepareSource(
            SourceAttachment(parsed, ProblemSettings()), ExecutionOperation.OPTIMIZE, FiniteEngine.FIXED,
        )
        val result = SourceSetup.execute(
            SourceExecutionRequest(
                inv,
                finiteRequest = { shape ->
                    finiteRequest(
                        shape,
                        presolveConfig = PresolveConfig.parse("off"),
                        explicitPresolveConfig = true,
                        presolveBudget = PresolveBudget(8_000_000L),
                        randomSeed = 1L,
                        nodeBudget = NodeBudget(1_000L),
                    )
                },
                polynomial = PolynomialTheoryParams(
                    strategy = PolynomialStrategyParams(
                        backtrack = BacktrackParams(randomSeed = 0L, nodeBudget = NodeBudget(1_000L)),
                    ),
                ),
            ),
            SourceExecutionCallbacks(),
        )

        val opt = assertIs<SourceAnswer.Optimal>(result.answer)
        val value = assertIs<SourceValue.Rational>(opt.value).value.toDouble()
        assertTrue(abs(value - (-4.0)) < 1e-5, "Expected -4.0, got $value")
    }
}
