package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkStep
import com.eignex.util.linalg.SparseMatrix
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNotSame
import kotlin.test.assertTrue

class RevisedSimplexPricingTest {

    @Test
    fun `sparse dual pivots should reuse prices and certify with fresh multipliers`() {
        val model = repeatedPricingModel()

        RevisedSimplex(model).use { solver ->
            val result = assertNotNull(solver.solve())

            val certified = certifyLpResult(model, solver, result)
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, certified.verdict)
            assertEquals(BigFraction.ofLong(15L), certified.lowerBound)
            assertEquals(model.m, result.pivots)
            assertTrue(solver.lastMetrics.objectiveTransposeSolves < model.m + 1L)
            assertTrue(solver.lastMetrics.dualEnteringColumnEntries < model.m * (model.m + 1L))
        }
    }

    @Test
    fun `terminal dual pricing should resume after its work allowance is promoted`() {
        val model = repeatedPricingModel()
        val completedWork = RevisedSimplex(model).use { solver ->
            assertNotNull(solver.solve())
            solver.lastMetrics.workOps
        }

        RevisedSimplex(model).use { solver ->
            solver.openSolve(LpFloatAllowance(completedWork - 1L, 100), retainFundingStop = true).use { cursor ->
                assertEquals(WorkStep.Paused, cursor.advance())
                assertEquals(LpFloatTermination.WORK, solver.lastTermination)
                assertTrue(solver.promoteSolve(LpFloatAllowance(completedWork + 1L, 100)))
                val step = assertIs<WorkStep.Completed<FloatLpResult?>>(cursor.advance())

                assertEquals(15.0, assertNotNull(step.value).objective)
            }
        }
    }

    private fun repeatedPricingModel(): LpModel = LpBuilder().apply {
        val shared = addVar(0L, 10L, cost = 100L)
        repeat(6) { position ->
            val dedicated = addVar(0L, 10L, cost = position.toLong())
            addRow(intArrayOf(shared, dedicated), longArrayOf(1L, 1L), Relation.GE, 1L)
        }
    }.build(Sense.MINIMIZE).authorityWorkingModel()

    @Test
    fun `large dual steps on a poorly scaled basis should reprice before the next pivot`() {
        val model = LpBuilder().apply {
            val smallPivot = addRealVar(0.0, 4_194_304.0, cost = 200.0)
            val unitPivot = addRealVar(0.0, 10.0, cost = 1.0)
            addRealRow(intArrayOf(smallPivot), doubleArrayOf(1.0 / 1_048_576.0), Relation.GE, 2.0)
            addRealRow(intArrayOf(unitPivot), doubleArrayOf(1.0), Relation.GE, 1.0)
        }.build(Sense.MINIMIZE).authorityWorkingModel()

        RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false)).use { solver ->
            val result = assertNotNull(solver.solve())

            val certified = certifyLpResult(model, solver, result)
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, certified.verdict)
            assertEquals(BigFraction.ofLong(419_430_401L), certified.lowerBound)
            assertTrue(solver.lastMetrics.objectiveTransposeSolves > result.pivots)
        }
    }

    @Test
    fun `short column pricing should retain stored arithmetic for finite and nonfinite duals`() {
        for (rows in listOf(3, 4, 8)) {
            val builder = LpBuilder()
            builder.addRealVar(0.0, 10.0)
            repeat(rows) { row ->
                builder.addRealRow(intArrayOf(0), doubleArrayOf(if (row == 1) -2.0 else 1.0), Relation.LE, 10.0)
            }
            val model = builder.build(Sense.MINIMIZE)
            assertNotNull(model.doubleView).colVal[2] = 0.0
            val duals = listOf(
                DoubleArray(rows) { row -> if (row == 0) 1e16 else if (row == 1) 5e15 else 1.0 },
                DoubleArray(rows) { row -> if (row == 2) Double.POSITIVE_INFINITY else 1.0 },
                DoubleArray(rows) { row -> if (row == rows - 1) Double.NaN else -0.0 },
            )
            RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false)).use { solver ->
                for (y in duals) {
                    var expected = 0.0
                    model.forEachInColumnD(0) { row, value -> expected += value * y[row] }

                    assertEquals(expected.toBits(), solver.columnDot(y, 0).toBits(), "rows $rows")
                }
            }
        }
    }

    @Test
    fun `short column accumulation should retain stored arithmetic for nonzero and nonfinite multipliers`() {
        for (rows in listOf(3, 4, 8)) {
            val builder = LpBuilder()
            builder.addRealVar(0.0, 10.0)
            repeat(rows) { row ->
                builder.addRealRow(intArrayOf(0), doubleArrayOf(if (row == 1) -2.0 else 1.0), Relation.LE, 10.0)
            }
            val model = builder.build(Sense.MINIMIZE)
            assertNotNull(model.doubleView).colVal[2] = 0.0
            RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false)).use { solver ->
                for (alpha in listOf(2.0, -2.0, Double.POSITIVE_INFINITY, Double.NaN)) {
                    val destination = DoubleArray(rows) { -0.0 }
                    val expected = destination.copyOf()
                    model.forEachInColumnD(0) { row, value -> expected[row] += alpha * value }

                    solver.sparseAxpy(destination, alpha, 0)

                    for (row in destination.indices) {
                        assertEquals(expected[row].toBits(), destination[row].toBits(),
                            "rows $rows alpha $alpha row $row")
                    }
                }
            }
        }
    }

    @Test
    fun `pricing should read current owned coefficients without retaining a column copy`() {
        val model = singleRowLp(longArrayOf(2L), Relation.LE, 10L) { addVar(0L, 10L) }
        lateinit var matrix: SparseMatrix
        RevisedSimplex(
            model.authorityWorkingModel(),
            scalingOptions = LpScalingOptions(enabled = false),
            basisSolverFactory = { columns -> KotlinBasisSolver(columns).also { matrix = columns } },
        ).use { solver ->
            assertNotNull(solver.prepareLogicals(ExecutionControl.Never))
            assertEquals(6.0, solver.columnDot(doubleArrayOf(3.0), 0))

            matrix.values[0] = -4.0

            assertEquals(-12.0, solver.columnDot(doubleArrayOf(3.0), 0))
        }
    }

    @Test
    fun `pricing should follow the replacement matrix after an unscaled retry`() {
        val model = LpBuilder().apply {
            addRealVar(0.0, 10.0, cost = 1.0)
            addRealVar(0.0, 10.0, cost = 2.0)
            addRealRow(intArrayOf(0, 1), doubleArrayOf(1.0, 1024.0), Relation.GE, 3072.0)
        }.build(Sense.MINIMIZE)
        val owners = mutableListOf<SparseMatrix>()
        RevisedSimplex(model, basisSolverFactory = { matrix ->
            owners.add(matrix)
            val scaled = owners.size == 1
            hookedBasisSolvers(onFtran = { solve ->
                solve()
                if (scaled) throw BasisArithmeticException("injected scaled failure")
            })(matrix)
        }).use { solver ->
            val duals = doubleArrayOf(0.5)
            assertTrue(solver.scalingMetrics.applied)
            for (column in 0 until model.n) assertTrue(solver.columnDot(duals, column).isFinite())
            val result = assertNotNull(solver.solve())
            assertEquals(2, owners.size)
            assertNotSame(owners[0], owners[1])
            assertFalse(solver.scalingMetrics.applied)
            owners[0].values.fill(Double.NaN)

            assertEquals(-0.5, solver.columnDot(duals, 0))
            assertEquals(-512.0, solver.columnDot(duals, 1))
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, certifyLpResult(model, solver, result).verdict)
        }
    }

    @Test
    fun `objective adoption should preserve column pricing across a certified basis change`() {
        val model = singleRowLp(longArrayOf(1L, 2L), Relation.GE, 4L) {
            addVar(0L, 10L, cost = 1L)
            addVar(0L, 10L, cost = 1L)
        }
        val trail = LpBoundTrail(assertNotNull(model.authoritativeModel()))
        RevisedSimplex(assertNotNull(trail.state.toWorkingModel())).use { solver ->
            val first = assertNotNull(solver.solve())
            val before = solver.columnDot(doubleArrayOf(0.5), 1)
            assertEquals(BigFraction.ofLong(2L), certifyLpResult(model, solver, first).lowerBound)
            assertTrue(
                trail.replaceObjective(ExactLpObjective(listOf(
                    ExactLpNumber.of(1L), ExactLpNumber.of(3L), ExactLpNumber.of(0L),
                ))),
            )

            assertTrue(solver.adopt(trail.state, ExecutionControl.Never))
            val second = assertNotNull(solver.resolveBounds())
            val certified = certifyLpResult(assertNotNull(trail.state.toWorkingModel()), solver, second)

            assertFalse(first.basis.basicVars.contentEquals(second.basis.basicVars))
            assertEquals(before, solver.columnDot(doubleArrayOf(0.5), 1))
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, certified.verdict)
            assertEquals(BigFraction.ofLong(4L), certified.lowerBound)
        }
    }

    @Test
    fun `zero pivot bound resolves should reuse cached duals without repeating objective transpose solves`() {
        val model = singleRowLp(longArrayOf(1L, 1L), Relation.LE, 10L) {
            addVar(0L, 10L, cost = -1L)
            addVar(0L, 10L, cost = 0L)
        }
        val trail = LpBoundTrail(assertNotNull(model.authoritativeModel()))
        RevisedSimplex(assertNotNull(trail.state.toWorkingModel())).use { solver ->
            val first = assertNotNull(solver.solve())
            assertTrue(solver.lastMetrics.objectiveTransposeSolves > 0L)

            assertTrue(trail.push())
            assertTrue(trail.assertBound(1, true, ExactLpSide(ExactLpNumber.of(5L)), 1L))
            assertTrue(solver.adopt(trail.state, ExecutionControl.Never))
            val tightened = assertNotNull(solver.resolveBounds())
            assertEquals(0, tightened.pivots)
            assertEquals(0L, solver.lastMetrics.objectiveTransposeSolves)
            assertTrue(first.duals.contentEquals(tightened.duals))

            assertTrue(trail.pop(0))
            assertTrue(solver.adopt(trail.state, ExecutionControl.Never))
            val popped = assertNotNull(solver.resolveBounds())
            assertEquals(0, popped.pivots)
            assertEquals(0L, solver.lastMetrics.objectiveTransposeSolves)
            assertTrue(first.duals.contentEquals(popped.duals))
        }
    }

    @Test
    fun `unchanged optimal bound resolves should skip leaving row scans and fall through on violation`() {
        val model = singleRowLp(longArrayOf(1L, 1L), Relation.LE, 10L) {
            addVar(0L, 4L, cost = -1L)
            addVar(0L, 4L, cost = 0L)
        }
        val trail = LpBoundTrail(assertNotNull(model.authoritativeModel()))
        RevisedSimplex(assertNotNull(trail.state.toWorkingModel())).use { solver ->
            val first = assertNotNull(solver.solve())
            assertEquals(-4.0, first.objective)
            assertTrue(solver.lastMetrics.sourceResidualCalls > 0L)

            // Slack column 2 is basic at value 6; tightening slack >= 2 keeps the optimum unchanged.
            assertTrue(trail.push())
            assertTrue(trail.assertBound(2, false, ExactLpSide(ExactLpNumber.of(2L)), 1L))
            assertTrue(solver.adopt(trail.state, ExecutionControl.Never))
            val reused = assertNotNull(solver.resolveBounds())
            assertEquals(0, reused.pivots)
            assertEquals(-4.0, reused.objective)
            assertEquals(0L, solver.lastMetrics.dualLeavingRowsInspected)
            assertEquals(0L, solver.lastMetrics.sourceResidualCalls)
            assertEquals(0L, solver.lastMetrics.objectiveTransposeSolves)

            // Tightening slack >= 8 violates the retained basic value 6 and falls through to dual simplex.
            assertTrue(trail.assertBound(2, false, ExactLpSide(ExactLpNumber.of(8L)), 2L))
            assertTrue(solver.adopt(trail.state, ExecutionControl.Never))
            val tightened = assertNotNull(solver.resolveBounds())
            assertTrue(tightened.pivots > 0)
            val certified = certifyLpResult(assertNotNull(trail.state.toWorkingModel()), solver, tightened)
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, certified.verdict)
            assertEquals(BigFraction.ofLong(-2L), certified.lowerBound)
        }
    }
}
