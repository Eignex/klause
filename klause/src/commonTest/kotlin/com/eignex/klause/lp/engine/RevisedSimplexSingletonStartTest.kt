package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class RevisedSimplexSingletonStartTest {
    @Test
    fun `a prepared singleton opening should retain the checked optimum in either objective direction`() {
        for (cost in listOf(-1L, 1L)) {
            val builder = LpBuilder()
            val x = builder.addVar(0L, 3L)
            val z = builder.addVar(0L, 10L, cost = cost)
            builder.addRow(intArrayOf(x, z), longArrayOf(-1L, 1L), Relation.EQ, 0L)
            builder.addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 2L)
            val bounded = assertNotNull(builder.build(Sense.MINIMIZE).authoritativeModel())
            val exact = bounded.copy(columns = List(bounded.numVars) { column ->
                if (column == z) bounded.column(column).copy(bounds = ExactLpBounds()) else bounded.column(column)
            })
            val model = assertNotNull(LpExactState(exact).toWorkingModel())
            for (singleton in listOf(false, true)) {
                RevisedSimplex(model, singletonStart = singleton).use { solver ->
                    assertNotNull(solver.prepareLogicals(ExecutionControl.Never))

                    val result = assertNotNull(solver.resolveBounds())
                    val checked = verifyExactBasis(model, result.basis)

                    val value = if (cost < 0L) 3L else 2L
                    assertEquals(List(2) { BigFraction.ofLong(value) }, assertNotNull(checked.witness).primal)
                    assertEquals(BigFraction.ofLong(value * cost), assertNotNull(checked.bound).value)
                }
            }
        }
    }

    @Test
    fun `a singleton opening should consume its invocation pivot allowance`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val model = ExactLpModel(listOf(listOf(ExactLpEntry(0, one))), listOf(one),
            listOf(ExactLpColumn(ExactLpBounds()), ExactLpColumn(ExactLpBounds(ExactLpSide(zero), ExactLpSide(zero)))),
            listOf(ExactLpRow()), ExactLpObjective(listOf(one, zero)))
        val working = assertNotNull(LpExactState(model).toWorkingModel())
        RevisedSimplex(working).use { solver ->
            assertNotNull(solver.prepareLogicals(ExecutionControl.Never))

            val result = solver.resolveBounds(LpFloatAllowance(1_000_000L, 1))

            assertNull(result)
            assertEquals(1, solver.lastPivots)
            assertEquals(LpFloatTermination.PIVOTS, solver.lastTermination)
            assertNull(solver.solvedExactState)
        }
    }

    @Test
    fun `a cold compact singleton opening should run dual simplex directly and retain truncated bounds`() {
        for (cost in listOf(-1.0, 1.0)) {
            val builder = LpBuilder()
            val x1 = builder.addVar(0L, 3L)
            val x2 = builder.addVar(0L, 3L)
            val x3 = builder.addVar(0L, 3L)
            val z = builder.addRealVar(lower = null, upper = null, cost = cost)
            builder.addRealRow(intArrayOf(x1, x2, x3, z), doubleArrayOf(-1.0, -1.0, -1.0, 1.0), Relation.EQ, 0.0)
            builder.addRow(intArrayOf(x1), longArrayOf(1L), Relation.GE, 2L)
            builder.addRow(intArrayOf(x2), longArrayOf(1L), Relation.GE, 2L)
            builder.addRow(intArrayOf(x3), longArrayOf(1L), Relation.GE, 2L)
            val model = builder.build(Sense.MINIMIZE)

            val value = if (cost < 0.0) 3.0 else 2.0
            RevisedSimplex(model).use { solver ->
                val result = assertNotNull(solver.solve())
                assertEquals(true, result.optimal)
                assertEquals(value, result.primal[x1], 1e-9)
                assertEquals(value, result.primal[x2], 1e-9)
                assertEquals(value, result.primal[x3], 1e-9)
                assertEquals(3.0 * value, result.primal[z], 1e-9)
                assertEquals(3.0 * value * cost, result.objective, 1e-9)
                assertEquals(1, solver.lastNumericalMetrics.singletonStarts)
            }

            if (cost > 0.0) {
                RevisedSimplex(model, iterationLimit = 3).use { solver ->
                    val truncated = assertNotNull(solver.solve())
                    assertEquals(false, truncated.optimal)
                    assertEquals(1, solver.lastNumericalMetrics.singletonStarts)
                    assertEquals(LpFloatTermination.PIVOTS, solver.lastTermination)
                    assertEquals(2.0, truncated.objective, 1e-9)
                }
            }
        }
    }

    @Test
    fun `a cold compact chained free singleton opening should seat both free columns and run dual simplex`() {
        val builder = LpBuilder()
        val x1 = builder.addVar(0L, 3L)
        val x2 = builder.addVar(0L, 3L)
        val x3 = builder.addVar(0L, 3L)
        val y = builder.addRealVar(lower = null, upper = null, cost = 0.0)
        val z = builder.addRealVar(lower = null, upper = null, cost = 1.0)
        builder.addRealRow(intArrayOf(x1, x2, x3, y), doubleArrayOf(-2.0, -2.0, -2.0, 1.0), Relation.EQ, 0.0)
        builder.addRealRow(intArrayOf(y, z), doubleArrayOf(-1.0, 1.0), Relation.EQ, 0.0)
        builder.addRow(intArrayOf(x1), longArrayOf(1L), Relation.GE, 2L)
        builder.addRow(intArrayOf(x2), longArrayOf(1L), Relation.GE, 2L)
        builder.addRow(intArrayOf(x3), longArrayOf(1L), Relation.GE, 2L)
        val model = builder.build(Sense.MINIMIZE)

        RevisedSimplex(model).use { solver ->
            val result = assertNotNull(solver.solve())
            assertEquals(true, result.optimal)
            assertEquals(2.0, result.primal[x1], 1e-9)
            assertEquals(2.0, result.primal[x2], 1e-9)
            assertEquals(2.0, result.primal[x3], 1e-9)
            assertEquals(12.0, result.primal[y], 1e-9)
            assertEquals(12.0, result.primal[z], 1e-9)
            assertEquals(12.0, result.objective, 1e-9)
            assertEquals(2, solver.lastNumericalMetrics.singletonStarts)
        }

        RevisedSimplex(model, iterationLimit = 4).use { solver ->
            val truncated = assertNotNull(solver.solve())
            assertEquals(false, truncated.optimal)
            assertEquals(2, solver.lastNumericalMetrics.singletonStarts)
            assertEquals(LpFloatTermination.PIVOTS, solver.lastTermination)
            assertEquals(4.0, truncated.objective, 1e-9)
        }
    }
}
