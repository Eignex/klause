package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.simplex.basis.KotlinBasisSolver
import com.eignex.klause.util.ExecutionControl
import com.eignex.koblas.SparseMatrix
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
    fun `tied finishing columns should prefer the lower index regardless of transpose order`() {
        val source = LpBuilder().apply {
            val lower = addVar(0L, 10L, cost = 1L)
            val higher = addVar(0L, 10L, cost = 1L)
            val free = addFreeVar(null, null)
            val bounded = addVar(0L, 10L)
            addRow(intArrayOf(higher, free), longArrayOf(1L, 1L), Relation.EQ, 0L)
            addRow(intArrayOf(lower, free, bounded), longArrayOf(-1L, 1L, 1L), Relation.EQ, -1L)
        }.build(Sense.MINIMIZE)
        val model = assertNotNull(LpExactState(assertNotNull(source.authoritativeModel())).toWorkingModel())
        val warm = Basis(
            intArrayOf(2, 3),
            arrayOf(VarStatus.AT_LOWER, VarStatus.AT_LOWER, VarStatus.BASIC, VarStatus.BASIC,
                VarStatus.FIXED, VarStatus.FIXED),
        )
        val solver = RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false), basisSolverFactory = {
            val delegate = KotlinBasisSolver(it)
            object : BasisSolver by delegate {
                override fun btran(x: IndexedVector, expectedDensity: Double) {
                    delegate.btran(x, expectedDensity)
                    val first = x[0]
                    val second = x[1]
                    x.clear()
                    if (first != 0.0) x.store(0, first)
                    if (second != 0.0) x.store(1, second)
                }
            }
        })

        solver.use {
            val point = assertNotNull(certifyLpResult(model, it, assertNotNull(it.solve(warm))).exactPrimal)

            assertEquals(listOf(BigFraction.ofLong(1L), BigFraction.ZERO), point.take(2))
        }
    }

    @Test
    fun `sparse dual pivots should reuse prices and certify with fresh multipliers`() {
        val model = repeatedPricingModel()

        RevisedSimplex(model).use { solver ->
            solver.enableProgressTrace()
            val result = assertNotNull(solver.solve())

            val certified = certifyLpResult(model, solver, result)
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, certified.verdict)
            assertEquals(BigFraction.ofLong(15L), certified.lowerBound)
            assertEquals(model.m, result.pivots)
            assertTrue(solver.trialProgress.getValue("DegenerateSteps") > 0L)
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
                assertEquals(LpSolveStep.Paused, cursor.advance())
                assertEquals(LpFloatTermination.WORK, solver.lastTermination)
                assertTrue(solver.promoteSolve(LpFloatAllowance(completedWork + 1L, 100)))
                val step = assertIs<LpSolveStep.Completed<FloatLpResult?>>(cursor.advance())

                assertEquals(15.0, assertNotNull(step.value).objective)
            }
        }
    }

    private fun repeatedPricingModel(): LpModel {
        val source = LpBuilder().apply {
            val shared = addVar(0L, 10L, cost = 100L)
            repeat(6) { position ->
                val dedicated = addVar(0L, 10L, cost = position.toLong())
                addRow(intArrayOf(shared, dedicated), longArrayOf(1L, 1L), Relation.GE, 1L)
            }
        }.build(Sense.MINIMIZE)
        return assertNotNull(LpExactState(assertNotNull(source.authoritativeModel())).toWorkingModel())
    }

    @Test
    fun `large dual steps on a poorly scaled basis should reprice before the next pivot`() {
        val source = LpBuilder().apply {
            val smallPivot = addRealVar(0.0, 4_194_304.0, cost = 4.0)
            val unitPivot = addRealVar(0.0, 10.0, cost = 1.0)
            addRealRow(intArrayOf(smallPivot), doubleArrayOf(1.0 / 1_048_576.0), Relation.GE, 2.0)
            addRealRow(intArrayOf(unitPivot), doubleArrayOf(1.0), Relation.GE, 1.0)
        }.build(Sense.MINIMIZE)
        val model = assertNotNull(LpExactState(assertNotNull(source.authoritativeModel())).toWorkingModel())

        RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false)).use { solver ->
            val result = assertNotNull(solver.solve())

            val certified = certifyLpResult(model, solver, result)
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, certified.verdict)
            assertEquals(BigFraction.ofLong(8_388_609L), certified.lowerBound)
            assertEquals(2, result.pivots)
            assertEquals(4L, solver.lastMetrics.objectiveTransposeSolves)
            assertEquals(0L, solver.lastMetrics.dualTerminalColumnEntries)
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
    fun `column accumulation should leave the destination untouched for a zero multiplier`() {
        val builder = LpBuilder()
        builder.addRealVar(0.0, 10.0)
        repeat(3) { builder.addRealRow(intArrayOf(0), doubleArrayOf(1.0), Relation.LE, 10.0) }
        val model = builder.build(Sense.MINIMIZE)
        RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false)).use { solver ->
            for (alpha in listOf(0.0, -0.0)) {
                val destination = DoubleArray(3) { -0.0 }

                solver.sparseAxpy(destination, alpha, 0)

                assertEquals(DoubleArray(3) { -0.0 }.map { it.toBits() }, destination.map { it.toBits() },
                    "alpha $alpha")
            }
        }
    }

    @Test
    fun `column pricing should match stored entry arithmetic including empty and zero columns`() {
        val builder = LpBuilder()
        repeat(3) { builder.addRealVar(0.0, 10.0) }
        builder.addRealRow(intArrayOf(0, 1), doubleArrayOf(2.0, 1.0), Relation.LE, 10.0)
        builder.addRealRow(intArrayOf(0), doubleArrayOf(-4.0), Relation.LE, 10.0)
        val model = builder.build(Sense.MINIMIZE)
        val view = assertNotNull(model.doubleView)
        view.colVal[view.colPtr[1]] = 0.0
        val duals = listOf(
            doubleArrayOf(0.25, -0.5),
            doubleArrayOf(-8.0, 0.125),
            doubleArrayOf(Double.POSITIVE_INFINITY, 1.0),
            doubleArrayOf(1.0, Double.NaN),
        )

        RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false)).use { solver ->
            for (y in duals) {
                for (j in 0 until model.n) {
                    var expected = 0.0
                    model.forEachInColumnD(j) { row, value -> expected += value * y[row] }
                    assertEquals(expected.toBits(), solver.columnDot(y, j).toBits(), "column $j")
                }
                for (i in 0 until model.m) {
                    assertEquals(y[i].toBits(), solver.columnDot(y, model.n + i).toBits())
                }
            }
        }
    }

    @Test
    fun `pricing should own its coefficient snapshot independently of the input model`() {
        val model = LpBuilder().apply {
            addVar(0L, 10L)
            addRow(intArrayOf(0), longArrayOf(2L), Relation.LE, 10L)
        }.build(Sense.MINIMIZE)
        RevisedSimplex(model, scalingOptions = LpScalingOptions(enabled = false)).use { solver ->
            model.csc.colVal.fill(99L)

            assertEquals(6.0, solver.columnDot(doubleArrayOf(3.0), 0))
        }
    }

    @Test
    fun `pricing should read current owned coefficients without retaining a column copy`() {
        val model = LpBuilder().apply {
            addVar(0L, 10L)
            addRow(intArrayOf(0), longArrayOf(2L), Relation.LE, 10L)
        }.build(Sense.MINIMIZE)
        lateinit var matrix: SparseMatrix
        RevisedSimplex(
            assertNotNull(LpExactState(assertNotNull(model.authoritativeModel())).toWorkingModel()),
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
            val delegate = KotlinBasisSolver(matrix)
            if (owners.size == 1) {
                object : BasisSolver by delegate {
                    override fun ftran(x: IndexedVector, expectedDensity: Double) {
                        delegate.ftran(x, expectedDensity)
                        throw BasisArithmeticException("injected scaled failure")
                    }
                }
            } else {
                delegate
            }
        }).use { solver ->
            val duals = doubleArrayOf(0.5)
            assertTrue(solver.scalingMetrics.applied)
            for (column in 0 until model.n) assertTrue(solver.columnDot(duals, column).isFinite())
            val result = assertNotNull(solver.solve())
            assertEquals(2, owners.size)
            assertNotSame(owners[0], owners[1])
            assertFalse(solver.scalingMetrics.applied)
            assertEquals(1, solver.scalingMetrics.fallbacks)
            owners[0].values.fill(Double.NaN)

            assertEquals(-0.5, solver.columnDot(duals, 0))
            assertEquals(-512.0, solver.columnDot(duals, 1))
            assertEquals(LpVerdict.ATTAINED_OPTIMUM, certifyLpResult(model, solver, result).verdict)
        }
    }

    @Test
    fun `objective adoption should preserve column pricing across a certified basis change`() {
        val model = LpBuilder().apply {
            addVar(0L, 10L, cost = 1L)
            addVar(0L, 10L, cost = 1L)
            addRow(intArrayOf(0, 1), longArrayOf(1L, 2L), Relation.GE, 4L)
        }.build(Sense.MINIMIZE)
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
}
