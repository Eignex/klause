package com.eignex.klause.bnb

import com.eignex.klause.ir.NonlinearOperator
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.lp.bnb.withLpTolerances
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SpatialQuadraticReformulationTest {

    @Test
    fun `PSD objective reformulation replaces bilinear products with convex squares`() {
        // min (x0 - x1)^2 = x0^2 - 2 x0 x1 + x1^2 with x0, x1 free, x0 + x1 = 4 (indirected via objCol).
        val cols = listOf(
            SpatialColumnSpec("x0", BnbColumnKind.REAL),
            SpatialColumnSpec("x1", BnbColumnKind.REAL),
            SpatialColumnSpec("w00", BnbColumnKind.REAL),
            SpatialColumnSpec("w01", BnbColumnKind.REAL),
            SpatialColumnSpec("w11", BnbColumnKind.REAL),
            SpatialColumnSpec("obj", BnbColumnKind.REAL),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), lower = 4.0, upper = 4.0),
            SpatialLinearRow(
                intArrayOf(2, 3, 4, 5),
                doubleArrayOf(1.0, -2.0, 1.0, -1.0),
                lower = 0.0,
                upper = 0.0,
            ),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 2, readsSlack = false),
            SpatialOpNode(1, NonlinearOperator.Product, intArrayOf(0, 1), 3, readsSlack = false),
            SpatialOpNode(2, NonlinearOperator.Square, intArrayOf(1), 4, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 0.0, 0.0, 0.0, 1.0)),
        )

        val direct = assertNotNull(trySolveDirectNumericalConvexQp(graph, 1e-6, ExecutionControl.Never))
        assertTrue(direct.converged)
        assertTrue(abs(direct.primalObjective) <= 1e-10)
        assertNotNull(direct.certifiedDualBound)

        val reformulated = reformulateNumericalQuadratics(graph, ExecutionControl.Never)
        // Rank-1 PSD block collapses 3 quadratic ops into 1 convex Square op.
        assertEquals(1, reformulated.ops.size)
        assertEquals(NonlinearOperator.Square, reformulated.ops[0].operator)
        assertEquals(3, reformulated.eliminatedProducts.size)
    }

    @Test
    fun `direct convex QP dual bound accounts for source row tolerance slack`() {
        // min x^2 on [-10, 10] s.t. x >= 1 with source row absolute slack 1e-3.
        // Tolerance-feasible point x = 0.999 has objective 0.998001, so dual bound must be <= 0.998001.
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, -10.0, 10.0),
            SpatialColumnSpec("x2", BnbColumnKind.REAL),
        )
        val rows = listOf(
            SpatialLinearRow(
                columns = intArrayOf(0),
                coefficients = doubleArrayOf(1.0),
                lower = 1.0,
                upper = Double.POSITIVE_INFINITY,
                readsSlack = true,
                exactRowAbsTol = requireNotNull(BigFraction.ofDouble(1e-3)),
            ),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 1.0)),
        )
        val direct = assertNotNull(trySolveDirectNumericalConvexQp(graph, 1e-3, ExecutionControl.Never))
        val dual = assertNotNull(direct.certifiedDualBound)
        assertTrue(dual <= 0.998001, "Dual bound $dual must not exceed tolerance-feasible objective 0.998001")
    }

    @Test
    fun `non-dyadic quadratic coefficient on unbounded variables declines dual certification and reformulation`() {
        // Exact objective x^2 - 2xy + (1 - 2^-55)y^2 over free x, y is unbounded below along x = y.
        // Its binary64 rounding looks like (x - y)^2, so source-coefficient error must block false certification.
        val two55 = 1L shl 55
        val almostOne = BigFraction.of(bigIntOf(two55 - 1L), bigIntOf(two55))
        val cols = listOf(
            SpatialColumnSpec("x0", BnbColumnKind.REAL),
            SpatialColumnSpec("x1", BnbColumnKind.REAL),
            SpatialColumnSpec("w00", BnbColumnKind.REAL),
            SpatialColumnSpec("w01", BnbColumnKind.REAL),
            SpatialColumnSpec("w11", BnbColumnKind.REAL),
            SpatialColumnSpec("obj", BnbColumnKind.REAL),
        )
        val rows = listOf(
            SpatialLinearRow(
                columns = intArrayOf(2, 3, 4, 5),
                coefficients = doubleArrayOf(1.0, -2.0, almostOne.toDouble(), -1.0),
                exactCoefficients = listOf(BigFraction.ONE, BigFraction.ofLong(-2L), almostOne, BigFraction.MINUS_ONE),
                lower = 0.0,
                upper = 0.0,
            ),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 2, readsSlack = false),
            SpatialOpNode(1, NonlinearOperator.Product, intArrayOf(0, 1), 3, readsSlack = false),
            SpatialOpNode(2, NonlinearOperator.Square, intArrayOf(1), 4, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 0.0, 0.0, 0.0, 1.0)),
        )

        val direct = trySolveDirectNumericalConvexQp(graph, 1e-6, ExecutionControl.Never)
        assertNull(direct?.certifiedDualBound)
        val reformulated = reformulateNumericalQuadratics(graph, ExecutionControl.Never)
        assertEquals(graph, reformulated)
    }

    @Test
    fun `subnormal linear coefficient on unbounded variable is preserved and declines dual certification`() {
        // Indirected objective x^2 - Double.MIN_VALUE * y over free x, y is unbounded below.
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL),
            SpatialColumnSpec("y", BnbColumnKind.REAL),
            SpatialColumnSpec("x2", BnbColumnKind.REAL),
            SpatialColumnSpec("obj", BnbColumnKind.REAL),
        )
        val rows = listOf(
            SpatialLinearRow(
                columns = intArrayOf(2, 1, 3),
                coefficients = doubleArrayOf(1.0, -Double.MIN_VALUE, -1.0),
                lower = 0.0,
                upper = 0.0,
            ),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 2, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 0.0, 1.0)),
        )

        val direct = trySolveDirectNumericalConvexQp(graph, 1e-6, ExecutionControl.Never)
        assertNull(direct?.certifiedDualBound)
    }

    @Test
    fun `coalesced duplicate quadratic terms with rounding loss decline unbounded certification`() {
        // Distinct ops for x*x, x*y, and two copies of y*y with weights 1, -2, 1, -2^-55:
        // exact objective is (x - y)^2 - 2^-55 * y^2 (unbounded below along x = y).
        val tiny = 1.0 / (1L shl 55).toDouble()
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL),
            SpatialColumnSpec("y", BnbColumnKind.REAL),
            SpatialColumnSpec("xx", BnbColumnKind.REAL),
            SpatialColumnSpec("xy", BnbColumnKind.REAL),
            SpatialColumnSpec("yy1", BnbColumnKind.REAL),
            SpatialColumnSpec("yy2", BnbColumnKind.REAL),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 2, readsSlack = false),
            SpatialOpNode(1, NonlinearOperator.Product, intArrayOf(0, 1), 3, readsSlack = false),
            SpatialOpNode(2, NonlinearOperator.Square, intArrayOf(1), 4, readsSlack = false),
            SpatialOpNode(3, NonlinearOperator.Square, intArrayOf(1), 5, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = emptyList(),
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 1.0, -2.0, 1.0, -tiny)),
        )

        val direct = trySolveDirectNumericalConvexQp(graph, 1e-6, ExecutionControl.Never)
        assertNull(direct?.certifiedDualBound)
        val reformulated = reformulateNumericalQuadratics(graph, ExecutionControl.Never)
        assertEquals(graph, reformulated)
    }

    @Test
    fun `binary only product block stays intact for BQP and RLT cuts`() {
        val cols = listOf(
            SpatialColumnSpec("b0", BnbColumnKind.BOOLEAN, 0.0, 1.0),
            SpatialColumnSpec("b1", BnbColumnKind.BOOLEAN, 0.0, 1.0),
            SpatialColumnSpec("r0", BnbColumnKind.REAL, 0.0, 1.0),
            SpatialColumnSpec("r1", BnbColumnKind.REAL, 0.0, 1.0),
            SpatialColumnSpec("w01", BnbColumnKind.REAL),
            SpatialColumnSpec("w00", BnbColumnKind.REAL),
            SpatialColumnSpec("w11", BnbColumnKind.REAL),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 2), doubleArrayOf(1.0, -1.0), lower = 0.0, upper = 0.0),
            SpatialLinearRow(intArrayOf(1, 3), doubleArrayOf(1.0, -1.0), lower = 0.0, upper = 0.0),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(2, 3), 4, readsSlack = false),
            SpatialOpNode(1, NonlinearOperator.Square, intArrayOf(2), 5, readsSlack = false),
            SpatialOpNode(2, NonlinearOperator.Square, intArrayOf(3), 6, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 0.0, 0.0, 2.0, 1.0, 1.0)),
        )

        val reformulated = reformulateNumericalQuadratics(graph, ExecutionControl.Never)
        assertEquals(graph, reformulated)
    }

    @Test
    fun `constraint reformulation preserves products also referenced directly in objective`() {
        // min -w00 - w11 s.t. w00 + 2*w01 + w11 <= 1, x0, x1 in [-1, 1].
        // w00 and w11 appear directly in the objective, so constraint reformulation must not retire them.
        val cols = listOf(
            SpatialColumnSpec("x0", BnbColumnKind.REAL, -1.0, 1.0),
            SpatialColumnSpec("x1", BnbColumnKind.REAL, -1.0, 1.0),
            SpatialColumnSpec("w00", BnbColumnKind.REAL),
            SpatialColumnSpec("w01", BnbColumnKind.REAL),
            SpatialColumnSpec("w11", BnbColumnKind.REAL),
        )
        val rows = listOf(
            SpatialLinearRow(
                intArrayOf(2, 3, 4),
                doubleArrayOf(1.0, 2.0, 1.0),
                lower = Double.NEGATIVE_INFINITY,
                upper = 1.0,
            ),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 2, readsSlack = false),
            SpatialOpNode(1, NonlinearOperator.Product, intArrayOf(0, 1), 3, readsSlack = false),
            SpatialOpNode(2, NonlinearOperator.Square, intArrayOf(1), 4, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, -1.0, 0.0, -1.0)),
        )

        val reformulated = reformulateNumericalQuadratics(graph, ExecutionControl.Never)
        assertEquals(graph, reformulated)
    }

    @Test
    fun `constraint reformulation skips rows with nonzero relative source slack`() {
        // x^2 + 2xy + y^2 <= 0 with relative slack 1e-3: replacing with (x+y)^2 <= 0 would shrink term magnitude.
        val cols = listOf(
            SpatialColumnSpec("x0", BnbColumnKind.REAL, 100.0, 100.0),
            SpatialColumnSpec("x1", BnbColumnKind.REAL, -99.0, -99.0),
            SpatialColumnSpec("w00", BnbColumnKind.REAL),
            SpatialColumnSpec("w01", BnbColumnKind.REAL),
            SpatialColumnSpec("w11", BnbColumnKind.REAL),
        )
        val rows = listOf(
            SpatialLinearRow(
                columns = intArrayOf(2, 3, 4),
                coefficients = doubleArrayOf(1.0, 2.0, 1.0),
                lower = Double.NEGATIVE_INFINITY,
                upper = 0.0,
                readsSlack = true,
                exactRowRelTol = requireNotNull(BigFraction.ofDouble(1e-3)),
            ),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 2, readsSlack = false),
            SpatialOpNode(1, NonlinearOperator.Product, intArrayOf(0, 1), 3, readsSlack = false),
            SpatialOpNode(2, NonlinearOperator.Square, intArrayOf(1), 4, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = null,
        )

        val reformulated = reformulateNumericalQuadratics(graph, ExecutionControl.Never)
        assertEquals(graph, reformulated)
    }

    @Test
    fun `monotonicity filtering classifies objective products and respects protected columns`() {
        val cols = listOf(
            SpatialColumnSpec("x0", BnbColumnKind.REAL, 0.0, 2.0),
            SpatialColumnSpec("x1", BnbColumnKind.REAL, 0.0, 2.0),
            SpatialColumnSpec("wPos", BnbColumnKind.REAL),
            SpatialColumnSpec("wNeg", BnbColumnKind.REAL),
            SpatialColumnSpec("obj", BnbColumnKind.REAL),
        )
        val rows = listOf(
            SpatialLinearRow(
                intArrayOf(2, 3, 4),
                doubleArrayOf(3.0, -5.0, -1.0),
                lower = 0.0,
                upper = 0.0,
            ),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2, readsSlack = false),
            SpatialOpNode(1, NonlinearOperator.Product, intArrayOf(0, 1), 3, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 0.0, 0.0, 1.0)),
        )

        val needs = computeOperatorMonotonicity(graph)
        assertEquals(EstimatorNeed.UNDER_ONLY, needs[0])
        assertEquals(EstimatorNeed.OVER_ONLY, needs[1])

        val protected = IntHashSet().apply { add(2) }
        val needsProtected = computeOperatorMonotonicity(graph, protected)
        assertEquals(EstimatorNeed.BOTH, needsProtected[0])
        assertEquals(EstimatorNeed.OVER_ONLY, needsProtected[1])
    }

    @Test
    fun `dense bounded indefinite block reformulates via eigendecomposition into univariate squares`() {
        // 5x5 dense indefinite symmetric block (15 ops > 2 * 5 = 10) collapses to <= 5 Square ops.
        val cols = ArrayList<SpatialColumnSpec>()
        for (i in 0 until 5) cols.add(SpatialColumnSpec("x$i", BnbColumnKind.REAL, -1.0, 1.0))
        val ops = ArrayList<SpatialOpNode>()
        val objCoeffs = ArrayList<Double>()
        repeat(5) { objCoeffs.add(0.0) }
        for (i in 0 until 5) {
            for (j in i until 5) {
                val w = cols.size
                cols.add(SpatialColumnSpec("w_${i}_$j", BnbColumnKind.REAL))
                val op = if (i == j) {
                    SpatialOpNode(ops.size, NonlinearOperator.Square, intArrayOf(i), w, readsSlack = false)
                } else {
                    SpatialOpNode(ops.size, NonlinearOperator.Product, intArrayOf(i, j), w, readsSlack = false)
                }
                ops.add(op)
                // Indefinite pattern: +1 on even diag, -1 on odd diag, +0.5 on off-diagonals.
                objCoeffs.add(if (i == j) (if (i % 2 == 0) 1.0 else -1.0) else 0.5)
            }
        }
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = emptyList(),
            ops = ops,
            objective = SpatialObjective(DoubleArray(objCoeffs.size) { objCoeffs[it] }),
        )

        val reformulated = reformulateNumericalQuadratics(graph, ExecutionControl.Never, maxEigenDim = 64)
        assertEquals(15, reformulated.eliminatedProducts.size)
        assertTrue(reformulated.ops.size in 1..5)
        assertTrue(reformulated.ops.all { it.operator == NonlinearOperator.Square })
    }

    @Test
    fun `lazy McCormick separation solves bilinear minimization without eager estimator blowup`() {
        // min x0 * x1 s.t. x0 in [1, 3], x1 in [2, 4], x0 + x1 >= 5 => optimum 4.0 at (1, 4).
        // FBBT box alone allows w01 = 2.0 at (1, 4), so lazy McCormick separation must fire at root.
        val cols = listOf(
            SpatialColumnSpec("x0", BnbColumnKind.REAL, 1.0, 3.0),
            SpatialColumnSpec("x1", BnbColumnKind.REAL, 2.0, 4.0),
            SpatialColumnSpec("w01", BnbColumnKind.REAL),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), lower = 5.0, upper = Double.POSITIVE_INFINITY),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Product, intArrayOf(0, 1), 2, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 1.0)),
        )
        val config = SpatialBnbConfig(
            numericalMode = true,
            feasibilityTolerance = 1e-6,
            optimalityTolerance = OptimalityTolerance(
                SemanticRational.fromDouble(1e-5), SemanticRational.fromDouble(1e-5),
            ),
            tuning = BnbTuning(spatialLazyMcCormickThreshold = 0),
        )
        val sink = SolveStatsSink("test-lazy", LpRoute.STANDALONE)
        val checker = SpatialWitnessChecker { pt, _, _ ->
            val x0 = pt[0]
            val x1 = pt[1]
            val w = pt[2]
            if (x0 in 1.0 - 1e-6..3.0 + 1e-6 &&
                x1 in 2.0 - 1e-6..4.0 + 1e-6 &&
                x0 + x1 >= 5.0 - 1e-6 &&
                abs(w - x0 * x1) <= 1e-5
            ) {
                SpatialWitnessOutcome.Accepted(x0 * x1, BigFraction.ofDouble(x0 * x1), pt.copyOf())
            } else {
                SpatialWitnessOutcome.Rejected
            }
        }
        val adapter = assertNotNull(
            SpatialBnbAdapter.open(
                graph = graph,
                config = config,
                witnessChecker = checker,
                solveContext = LpSolveContext.finite(true, 1e-7),
                sink = sink,
            ),
        )
        val terminal = adapter.use {
            BnbEngine(
                it,
                BnbConfig(tuning = config.tuning).withLpTolerances().copy(boundPruningTolerance = 1e-6),
            ).run(ExecutionControl.Never)
        }
        val opt = assertIs<BnbTerminal.Optimal>(terminal)
        assertTrue(abs(opt.objective - 4.0) <= 1e-4)
        assertTrue(adapter.tangentCutsAdded > 0L)
    }

    @Test
    fun `coalesced cross product rounding to zero preserves unbounded variable error edge`() {
        // (x - z)^2 + x*y + 2^-55*x*y - x*y with x, z in [1, 2] and free y is unbounded below.
        // The three x*y weights accumulate as 1 + 2^-55 - 1 = 0 in binary64 with nonzero rounding error;
        // reformulation must keep y connected to the component and decline replacing the block.
        val tiny = 1.0 / (1L shl 55).toDouble()
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, 1.0, 2.0),
            SpatialColumnSpec("z", BnbColumnKind.REAL, 1.0, 2.0),
            SpatialColumnSpec("y", BnbColumnKind.REAL),
            SpatialColumnSpec("xx", BnbColumnKind.REAL),
            SpatialColumnSpec("xz", BnbColumnKind.REAL),
            SpatialColumnSpec("zz", BnbColumnKind.REAL),
            SpatialColumnSpec("xy1", BnbColumnKind.REAL),
            SpatialColumnSpec("xy2", BnbColumnKind.REAL),
            SpatialColumnSpec("xy3", BnbColumnKind.REAL),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 3, readsSlack = false),
            SpatialOpNode(1, NonlinearOperator.Product, intArrayOf(0, 1), 4, readsSlack = false),
            SpatialOpNode(2, NonlinearOperator.Square, intArrayOf(1), 5, readsSlack = false),
            SpatialOpNode(3, NonlinearOperator.Product, intArrayOf(0, 2), 6, readsSlack = false),
            SpatialOpNode(4, NonlinearOperator.Product, intArrayOf(0, 2), 7, readsSlack = false),
            SpatialOpNode(5, NonlinearOperator.Product, intArrayOf(0, 2), 8, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = emptyList(),
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 0.0, 1.0, -2.0, 1.0, 1.0, tiny, -1.0)),
        )

        val direct = trySolveDirectNumericalConvexQp(graph, 1e-6, ExecutionControl.Never)
        assertNull(direct?.certifiedDualBound)
        val reformulated = reformulateNumericalQuadratics(graph, ExecutionControl.Never)
        assertEquals(graph, reformulated)
    }

    @Test
    fun `direct convex QP certifies open-sided linear columns with non-dyadic rational coefficients`() {
        // min 0.2 * x0^2 - 0.4 * x2 s.t. 0.301 * x0 + 0.109 * x1 + 1.06 * x2 <= 2.12, x1 - 0.3 * x2 = 0, x_i >= 0.
        // Non-dyadic rational coefficients in Hessian, linear cost, and linear rows on x >= 0 must still certify.
        val c02 = BigFraction.of(bigIntOf(1L), bigIntOf(5L))
        val cNeg04 = BigFraction.of(bigIntOf(-2L), bigIntOf(5L))
        val c0301 = BigFraction.of(bigIntOf(301L), bigIntOf(1000L))
        val c0109 = BigFraction.of(bigIntOf(109L), bigIntOf(1000L))
        val c106 = BigFraction.of(bigIntOf(106L), bigIntOf(100L))
        val cNeg03 = BigFraction.of(bigIntOf(-3L), bigIntOf(10L))
        val rhs = BigFraction.of(bigIntOf(212L), bigIntOf(100L))
        val cols = listOf(
            SpatialColumnSpec("x0", BnbColumnKind.REAL, 0.0, Double.POSITIVE_INFINITY),
            SpatialColumnSpec("x1", BnbColumnKind.REAL, 0.0, Double.POSITIVE_INFINITY),
            SpatialColumnSpec("x2", BnbColumnKind.REAL, 0.0, Double.POSITIVE_INFINITY),
            SpatialColumnSpec("x0sq", BnbColumnKind.REAL),
        )
        val rows = listOf(
            SpatialLinearRow(
                columns = intArrayOf(0, 1, 2),
                coefficients = doubleArrayOf(c0301.toDouble(), c0109.toDouble(), c106.toDouble()),
                exactCoefficients = listOf(c0301, c0109, c106),
                lower = Double.NEGATIVE_INFINITY,
                upper = rhs.toDouble(),
                exactLower = null,
                exactUpper = rhs,
                readsSlack = true,
                exactRowAbsTol = BigFraction.of(bigIntOf(1L), bigIntOf(10_000_000L)),
            ),
            SpatialLinearRow(
                columns = intArrayOf(1, 2),
                coefficients = doubleArrayOf(1.0, cNeg03.toDouble()),
                exactCoefficients = listOf(BigFraction.ONE, cNeg03),
                lower = 0.0,
                upper = 0.0,
                exactLower = BigFraction.ZERO,
                exactUpper = BigFraction.ZERO,
                readsSlack = true,
                exactRowAbsTol = BigFraction.of(bigIntOf(1L), bigIntOf(10_000_000L)),
            ),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 3, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(
                coefficients = doubleArrayOf(0.0, 0.0, cNeg04.toDouble(), c02.toDouble()),
                exactCoefficients = listOf(BigFraction.ZERO, BigFraction.ZERO, cNeg04, c02),
            ),
        )

        val direct = assertNotNull(trySolveDirectNumericalConvexQp(graph, 1e-7, ExecutionControl.Never))
        // Optimum: x0 = 0, x1 = 0.3 * x2, (0.109 * 0.3 + 1.06) * x2 = 2.12 => x2 = 2.12 / 1.0927, f* = -0.4 * x2.
        val expectedOpt = -0.4 * (2.12 / 1.0927)
        assertTrue(direct.converged)
        assertTrue(abs(direct.primalObjective - expectedOpt) <= 1e-6)
        val dual = assertNotNull(direct.certifiedDualBound)
        assertTrue(dual <= expectedOpt + 1e-6)
        assertTrue(direct.primalObjective - dual <= 1e-5)
    }
}
