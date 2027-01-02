package com.eignex.klause.bnb

import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.klause.lp.bnb.buildBaseLpModel
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SpatialBnbIncrementalPresolveTest {
    @Test
    fun `numerical spatial presolve substitutes exact alias into product and collapses to square`() {
        // x1 = x0, w = x0 * x1, x0 in [-1, 5], x1 in [0, 3] => x0 in [0, 3], w = Square(x0), x1 eliminated.
        val cols = listOf(
            SpatialColumnSpec("x0", BnbColumnKind.REAL, -1.0, 5.0),
            SpatialColumnSpec("x1", BnbColumnKind.REAL, 0.0, 3.0),
            SpatialColumnSpec("w", BnbColumnKind.REAL),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 0.0, upper = 0.0),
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
        val reduced = assertIs<SpatialNumericalPresolveResult.Reduced>(
            SpatialNumericalPresolve.presolve(graph),
        ).graph
        assertEquals(0, reduced.linearRows.size)
        assertEquals(1, reduced.ops.size)
        assertEquals(NonlinearOperator.Square, reduced.ops[0].operator)
        assertEquals(0, reduced.ops[0].arguments[0])
        assertEquals(0.0, reduced.columns[0].lower)
        assertEquals(3.0, reduced.columns[0].upper)
        assertEquals(1, reduced.eliminatedLinearDefs.size)

        val repaired = reduced.repairForwardNumerical(doubleArrayOf(2.0, 0.0, 0.0))
        assertEquals(2.0, repaired[1])
        assertEquals(4.0, repaired[2])
        val ray = reduced.reconstructDirection(doubleArrayOf(1.5, 0.0, 0.0))
        assertEquals(1.5, ray[1])
    }

    @Test
    fun `numerical spatial presolve respects absolute row tolerance when substitution empties a row`() {
        // x0 = x1 together with x0 - x1 >= 2^-20 under absolute tolerance 2^-10 is tolerance-feasible.
        val cols = listOf(
            SpatialColumnSpec("x0", BnbColumnKind.REAL, -5.0, 5.0),
            SpatialColumnSpec("x1", BnbColumnKind.REAL, -5.0, 5.0),
        )
        val smallBound = 1.0 / (1L shl 20).toDouble()
        val absTol = 1.0 / (1L shl 10).toDouble()
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 0.0, upper = 0.0),
            SpatialLinearRow(
                columns = intArrayOf(0, 1),
                coefficients = doubleArrayOf(1.0, -1.0),
                lower = smallBound,
                upper = Double.POSITIVE_INFINITY,
                readsSlack = true,
                exactRowAbsTol = requireNotNull(BigFraction.ofDouble(absTol)),
            ),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = emptyList(),
            objective = null,
        )
        assertIs<SpatialNumericalPresolveResult.Reduced>(SpatialNumericalPresolve.presolve(graph))
    }

    @Test
    fun `numerical spatial presolve does not create self referential op on exp equality`() {
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL),
            SpatialColumnSpec("y", BnbColumnKind.REAL),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 0.0, upper = 0.0),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Exp, intArrayOf(0), 1, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = null,
        )
        val reduced = assertIs<SpatialNumericalPresolveResult.Reduced>(
            SpatialNumericalPresolve.presolve(graph),
        ).graph
        assertEquals(0, reduced.ops[0].arguments[0])
        assertEquals(1, reduced.ops[0].result)
    }

    @Test
    fun `numerical spatial presolve forces guard inactive when alias makes guarded row contradictory`() {
        // x0 = x1 and b => x0 - x1 >= 1 forces b = 0; if b = 1, presolve proves infeasibility.
        val cols = listOf(
            SpatialColumnSpec("x0", BnbColumnKind.REAL, -5.0, 5.0),
            SpatialColumnSpec("x1", BnbColumnKind.REAL, -5.0, 5.0),
            SpatialColumnSpec("b", BnbColumnKind.BOOLEAN, 0.0, 1.0),
        )
        val eqRow = SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 0.0, upper = 0.0)
        val guarded = SpatialGuardedRow(
            activatorColumn = 2,
            activeWhenTrue = true,
            row = SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 1.0),
        )
        val reduced = assertIs<SpatialNumericalPresolveResult.Reduced>(
            SpatialNumericalPresolve.presolve(
                SpatialExpressionGraph(cols, listOf(eqRow), emptyList(), null, listOf(guarded)),
            ),
        ).graph
        assertEquals(0.0, reduced.columns[2].lower)
        assertEquals(0.0, reduced.columns[2].upper)

        val forcedCols = listOf(
            cols[0],
            cols[1],
            SpatialColumnSpec("b", BnbColumnKind.BOOLEAN, 1.0, 1.0),
        )
        assertIs<SpatialNumericalPresolveResult.Infeasible>(
            SpatialNumericalPresolve.presolve(
                SpatialExpressionGraph(forcedCols, listOf(eqRow), emptyList(), null, listOf(guarded)),
            ),
        )
    }

    @Test
    fun `retired products reconstruct before eliminated linear aliases`() {
        // w = x * y (retired product), z = w (eliminated linear alias).
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, 5.0),
            SpatialColumnSpec("y", BnbColumnKind.REAL, 0.0, 5.0),
            SpatialColumnSpec("w", BnbColumnKind.REAL, 0.0, 25.0),
            SpatialColumnSpec("z", BnbColumnKind.REAL, 0.0, 0.0),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = emptyList(),
            ops = emptyList(),
            objective = null,
            eliminatedProducts = listOf(Triple(0, 1, 2)),
            eliminatedLinearDefs = listOf(EliminatedLinearDef(3, intArrayOf(2), doubleArrayOf(1.0), 0.0)),
        )
        val repaired = graph.repairForwardNumerical(doubleArrayOf(2.0, 3.0, 0.0, 0.0))
        assertEquals(6.0, repaired[2])
        assertEquals(6.0, repaired[3])

        val build = SpatialBnbGraphBuild(
            graph = graph, boolOffset = 0, intOffset = 0, realOffset = 0,
            sourceBoolCount = 0, sourceIntCount = 0, sourceRealCount = 4,
        )
        val sample = assertNotNull(build.toSample(doubleArrayOf(2.0, 3.0, 0.0, 0.0), 1e-6))
        assertEquals(6.0, sample.approximateRealValue(2))
        assertEquals(6.0, sample.approximateRealValue(3))
    }

    @Test
    fun `numerical spatial presolve skips substitution into relative slack linear rows`() {
        val cols = listOf(
            SpatialColumnSpec("x0", BnbColumnKind.REAL, -5.0, 5.0),
            SpatialColumnSpec("x1", BnbColumnKind.REAL, -5.0, 5.0),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 0.0, upper = 0.0),
            SpatialLinearRow(
                columns = intArrayOf(0, 1),
                coefficients = doubleArrayOf(1.0, 1.0),
                lower = 2.0,
                upper = 2.0,
                readsSlack = true,
                exactRowRelTol = requireNotNull(BigFraction.ofDouble(1e-3)),
            ),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = emptyList(),
            objective = null,
        )
        val reduced = assertIs<SpatialNumericalPresolveResult.Reduced>(
            SpatialNumericalPresolve.presolve(graph),
        ).graph
        assertEquals(2, reduced.linearRows.size)
        assertTrue(reduced.eliminatedLinearDefs.isEmpty())
    }

    @Test
    fun `numerical spatial presolve preserves free objective epigraph column for direct convex qp`() {
        // min obj s.t. obj - x^2 + 2 x = 0, x in [0, 5], obj free.
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, 5.0),
            SpatialColumnSpec("s", BnbColumnKind.REAL, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY),
            SpatialColumnSpec("obj", BnbColumnKind.REAL, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1, 2), doubleArrayOf(2.0, -1.0, 1.0), lower = 0.0, upper = 0.0),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Square, intArrayOf(0), 1, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = ops,
            objective = SpatialObjective(doubleArrayOf(0.0, 0.0, 1.0)),
        )
        val reduced = assertIs<SpatialNumericalPresolveResult.Reduced>(
            SpatialNumericalPresolve.presolve(graph),
        ).graph
        assertTrue(!reduced.columns[2].lower.isFinite() && !reduced.columns[2].upper.isFinite())
        val qp = assertNotNull(trySolveDirectNumericalConvexQp(reduced, 1e-7, ExecutionControl.Never))
        assertTrue(abs(qp.primalObjective - (-1.0)) <= 1e-4)
    }

    @Test
    fun `numerical spatial presolve omits unrepresentable huge fbbt bounds from column specs`() {
        // y = exp(x), x - y = 0, x >= 0, y >= 0: FBBT drives bounds past 1e100, so presolve must not
        // write unrepresentable LP bounds into the graph before spatial B&B opens.
        val cols = listOf(
            SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, Double.POSITIVE_INFINITY),
            SpatialColumnSpec("y", BnbColumnKind.REAL, 0.0, Double.POSITIVE_INFINITY),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 0.0, upper = 0.0),
        )
        val ops = listOf(
            SpatialOpNode(0, NonlinearOperator.Exp, intArrayOf(0), 1, readsSlack = false),
        )
        val graph = SpatialExpressionGraph(columns = cols, linearRows = rows, ops = ops, objective = null)
        val reduced = assertIs<SpatialNumericalPresolveResult.Reduced>(SpatialNumericalPresolve.presolve(graph))
        assertNotNull(reduced.graph.buildBaseLpModel())
    }

    @Test
    fun `numerical spatial presolve preserves guard fixing on retained alias activator`() {
        // b in {0, 1}, x real in [0, 1], x = b, guarded: b => x - b >= 1.
        // Alias elimination forces b = 0 and must not overwrite that fixing with b's pre-guard bounds.
        val cols = listOf(
            SpatialColumnSpec("b", BnbColumnKind.BOOLEAN, 0.0, 1.0, boolVarId = 0),
            SpatialColumnSpec("x", BnbColumnKind.REAL, 0.0, 1.0),
        )
        val rows = listOf(
            SpatialLinearRow(intArrayOf(0, 1), doubleArrayOf(1.0, -1.0), lower = 0.0, upper = 0.0),
        )
        val guarded = listOf(
            SpatialGuardedRow(
                activatorColumn = 0,
                activeWhenTrue = true,
                row = SpatialLinearRow(intArrayOf(1, 0), doubleArrayOf(1.0, -1.0), lower = 1.0),
            ),
        )
        val graph = SpatialExpressionGraph(
            columns = cols,
            linearRows = rows,
            ops = emptyList(),
            objective = null,
            guardedRows = guarded,
        )
        val reduced = assertIs<SpatialNumericalPresolveResult.Reduced>(
            SpatialNumericalPresolve.presolve(graph),
        ).graph
        assertEquals(0.0, reduced.columns[0].lower)
        assertEquals(0.0, reduced.columns[0].upper)
        assertTrue(reduced.guardedRows.isEmpty())
    }
}
