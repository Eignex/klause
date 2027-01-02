package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.klause.lp.bnb.withLpTolerances
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.toOutwardLowerDouble
import com.eignex.klause.util.numeric.toOutwardUpperDouble
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.math.abs
import kotlin.math.nextUp
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class SpatialBnbPrecisionTest {
    private fun real(name: String, lower: Double, upper: Double) =
        SpatialColumnSpec(name, BnbColumnKind.REAL, lower, upper)

    private val rejecting = SpatialWitnessChecker { _, _, _ -> SpatialWitnessOutcome.Rejected }

    private fun accepting(exact: Boolean = true, value: (DoubleArray) -> Double?) =
        SpatialWitnessChecker { point, _, _ ->
            value(point)?.let {
                SpatialWitnessOutcome.Accepted(it, if (exact) BigFraction.ofDouble(it) else null, point.copyOf())
            } ?: SpatialWitnessOutcome.Rejected
        }

    private fun openAdapter(graph: SpatialExpressionGraph, config: SpatialBnbConfig, checker: SpatialWitnessChecker) =
        requireNotNull(NumericalSpatialBnbAdapter.open(graph, config, checker))

    private fun openExactAdapter(
        graph: SpatialExpressionGraph,
        config: ExactSpatialBnbConfig,
        checker: SpatialWitnessChecker,
        exactArithmetic: ExactRationalArithmetic,
    ) = requireNotNull(ExactSpatialBnbAdapter.open(graph, config, checker, exactArithmetic = exactArithmetic))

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

    @Test
    fun `exact root cuts carry a sum bound through a shared nonnegative factor`() {
        val graph = SpatialExpressionGraph(
            columns = listOf("x", "y", "z", "xz", "yz").map { real(it, 0.0, 1.0) },
            linearRows = listOf(SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), upper = 1.0)),
            ops = listOf(
                SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 2), 3),
                SpatialOpNode(1, NonlinearOperator.Product, intArrayOf(1, 2), 4),
            ),
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 1.0, -1.0, -1.0)),
        )
        val root = BnbNode.root()
        val stop = ExecutionControl.Never

        openExactAdapter(graph, ExactSpatialBnbConfig(), rejecting, TranscendentalArithmetic()).use { adapter ->
            assertIs<BnbPropagationOutcome.Consistent>(adapter.syncToNode(root, stop))
            val initial = assertIs<BnbNodeLpResult.Optimal>(adapter.solveNodeLp(root, null, stop))
            val result = assertIs<BnbNodeLpResult.Optimal>(adapter.separateRootCuts(root, initial, stop))

            assertEquals(BigFraction.ZERO, result.exactBound)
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
        val config = ExactSpatialBnbConfig()
        openExactAdapter(graph, config, rejecting, exactArithmetic = arith).use {
            val engine = BnbEngine(it, BnbConfig().withLpTolerances(numericalMode = false))
            assertIs<BnbTerminal.Infeasible>(engine.run(ExecutionControl.Never))
            assertTrue(it.fbbtConflicts > 0L)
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
        val config = ExactSpatialBnbConfig()
        openExactAdapter(graph, config, rejecting, exactArithmetic = TranscendentalArithmetic()).use {
            val scale = BigFraction.ofLong(1L shl 54)
            val inc = BigFraction.ONE + scale.reciprocal()
            val bnd = BigFraction.ONE
            assertEquals(1.0, inc.toDouble())
            assertFalse(it.closesGap(inc.toDouble(), inc, bnd.toDouble(), bnd))
            assertTrue(it.closesGap(bnd.toDouble(), bnd, bnd.toDouble(), bnd))
        }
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
        val config = ExactSpatialBnbConfig(satisfactionOnly = true)

        openExactAdapter(
            graph, config, rejecting, exactArithmetic = TranscendentalArithmetic(ExecutionControl.Never),
        ).use {
            val engine = BnbEngine(it, BnbConfig().withLpTolerances(numericalMode = false))
            val terminal = engine.run(ExecutionControl.Never)
            assertIs<BnbTerminal.Infeasible>(terminal)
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
        val config = ExactSpatialBnbConfig(satisfactionOnly = true)

        openExactAdapter(
            graph, config, rejecting, exactArithmetic = TranscendentalArithmetic(ExecutionControl.Never),
        ).use {
            val engine = BnbEngine(it, BnbConfig().withLpTolerances(numericalMode = false))
            val terminal = engine.runSlice(ExecutionControl.Never, sliceNodes = 4L)
            assertIs<BnbTerminal.Stopped>(terminal)
            assertEquals(0L, it.spatialSplits)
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
            feasibilityTolerance = 1e-5,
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
}
