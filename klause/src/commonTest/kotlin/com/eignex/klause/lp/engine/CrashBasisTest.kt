package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CrashBasisTest {
    @Test
    fun `forward repair should retain a finite move when another projection overflows`() {
        val zero = ExactLpNumber.of(0L)
        val zeroSide = ExactLpSide(zero)
        val model = ExactLpModel(
            listOf(exactEntries(1L, 2L)),
            listOf(ExactLpNumber.ofIeee(1.5e308), ExactLpNumber.ofIeee(1e308)),
            listOf(
                ExactLpColumn(ExactLpBounds(lower = zeroSide)),
                ExactLpColumn(ExactLpBounds(zeroSide, zeroSide)),
                ExactLpColumn(ExactLpBounds(zeroSide, zeroSide)),
            ),
            List(2) { ExactLpRow() },
            ExactLpObjective(List(3) { zero }),
        )
        val working = assertNotNull(LpExactState(model).toWorkingModel())
        val seats = arrayOf(VarStatus.AT_LOWER, VarStatus.BASIC, VarStatus.BASIC)

        val attempt = forwardRepair(working, seats)

        assertContentEquals(intArrayOf(working.slackCol(0), 0), assertNotNull(attempt.basis).basicVars)
    }

    @Test
    fun `forward repair should certify an opening point for coupled ranged rows`() {
        fun exact(value: Long) = ExactLpNumber.of(value)
        fun column(upper: Long) = exactColumn(exact(0L), exact(upper))
        val one = exact(1L)
        val model = ExactLpModel(
            listOf(
                listOf(ExactLpEntry(0, one), ExactLpEntry(1, one)),
                listOf(ExactLpEntry(1, one), ExactLpEntry(2, one), ExactLpEntry(3, one)),
            ),
            listOf(2L, 4L, 3L, 2L).map(::exact),
            listOf(column(2L), column(5L), column(1L), column(1L), column(1L), column(5L)),
            List(4) { ExactLpRow() },
            ExactLpObjective(List(6) { exact(0L) }),
        )
        val working = assertNotNull(LpExactState(model).toWorkingModel())
        val seats = Array(working.numVars) { if (it < working.n) VarStatus.AT_LOWER else VarStatus.BASIC }

        val basis = assertNotNull(forwardRepair(working, seats).basis)
        val witness = assertNotNull(verifyExactBasis(working, basis).witness)

        assertEquals(listOf(BigFraction.ofLong(1L), BigFraction.ofLong(2L)), witness.primal)
    }

    @Test
    fun `forward repair should decline a pivot that merely moves a violation`() {
        val builder = LpBuilder()
        val x = builder.addVar(0L, 1L)
        builder.addRow(intArrayOf(x), longArrayOf(1L), Relation.GE, 1L)
        builder.addRow(intArrayOf(x), longArrayOf(1L), Relation.LE, 0L)
        val model = builder.build(Sense.MINIMIZE)
        val seats = arrayOf(VarStatus.AT_LOWER, VarStatus.BASIC, VarStatus.BASIC)

        val attempt = forwardRepair(model, seats)

        assertNull(attempt.basis)
    }

    @Test
    fun `triangular columns should replace logicals in source row order`() {
        val builder = LpBuilder()
        val first = builder.addVar(0L, 10L)
        val second = builder.addVar(0L, 10L)
        val third = builder.addVar(0L, 10L)
        builder.addRow(intArrayOf(first, second, third), longArrayOf(1L, 1L, 1L), Relation.GE, 1L)
        builder.addRow(intArrayOf(second, third), longArrayOf(1L, 1L), Relation.GE, 1L)
        builder.addRow(intArrayOf(third), longArrayOf(1L), Relation.GE, 1L)

        val attempt = triangularCrashBasis(builder.build(Sense.MINIMIZE))

        assertContentEquals(intArrayOf(first, second, third), assertNotNull(attempt.basis).basicVars)
        assertEquals(3, attempt.metrics.selected)
        assertNull(attempt.metrics.decline)
        assertTrue(attempt.metrics.workOps > 0L)
    }

    @Test
    fun `a violated row can take a structural column shared with a retained logical row`() {
        val builder = LpBuilder()
        val first = builder.addVar(0L, 10L)
        val second = builder.addVar(0L, 10L)
        builder.addRow(intArrayOf(first), longArrayOf(1L), Relation.GE, 1L)
        builder.addRow(intArrayOf(first, second), longArrayOf(1L, 1L), Relation.GE, 0L)
        builder.addRow(intArrayOf(second), longArrayOf(1L), Relation.GE, 1L)
        val model = builder.build(Sense.MINIMIZE)

        val attempt = triangularCrashBasis(model, violatedRows = booleanArrayOf(true, false, true))

        assertContentEquals(intArrayOf(first, model.slackCol(1), second), assertNotNull(attempt.basis).basicVars)
    }

    @Test
    fun `nonbasic seats should follow exact reduced cost signs`() {
        val builder = LpBuilder()
        val basic = builder.addVar(0L, 10L)
        val lower = builder.addVar(0L, 10L, cost = 2L)
        val upper = builder.addVar(0L, 10L, cost = -3L)
        builder.addRow(intArrayOf(basic, lower, upper), longArrayOf(1L, 1L, 1L), Relation.GE, 1L)

        val basis = assertNotNull(triangularCrashBasis(builder.build(Sense.MINIMIZE)).basis)

        assertEquals(VarStatus.BASIC, basis.status[basic])
        assertEquals(VarStatus.AT_LOWER, basis.status[lower])
        assertEquals(VarStatus.AT_UPPER, basis.status[upper])
    }

    @Test
    fun `free and upper only columns should retain native nonbasic seats`() {
        val model = exactModel(
            listOf(
                exactColumn(0L, 1L),
                exactColumn(integral = false),
                exactColumn(upper = 1L, integral = false),
                exactColumn(0L, integral = false),
            ),
            matrix = listOf(exactEntries(1L), emptyList(), emptyList()),
            rhs = longArrayOf(1L),
            costs = longArrayOf(0L, 0L, -1L, 0L),
        )

        val basis = assertNotNull(triangularCrashBasis(assertNotNull(LpExactState(model).toWorkingModel())).basis)

        assertEquals(VarStatus.FREE, basis.status[1])
        assertEquals(VarStatus.AT_UPPER, basis.status[2])
    }

    @Test
    fun `a missing reduced cost side should decline the whole proposal`() {
        val model = exactModel(
            listOf(exactColumn(0L, 1L), exactColumn(upper = 1L, integral = false), exactColumn(0L, integral = false)),
            matrix = listOf(exactEntries(1L), emptyList()),
            rhs = longArrayOf(1L),
            costs = longArrayOf(0L, 1L, 0L),
        )

        val attempt = triangularCrashBasis(assertNotNull(LpExactState(model).toWorkingModel()))

        assertNull(attempt.basis)
        assertEquals(CrashBasisDecline.INVALID_NONBASIC_SEAT, attempt.metrics.decline)
    }

    @Test
    fun `nonzero retained logical cost should decline the proposal`() {
        val model = exactModel(
            listOf(exactColumn(0L, 1L), exactColumn(0L, integral = false), exactColumn(0L, integral = false)),
            matrix = listOf(exactEntries(1L)),
            rhs = longArrayOf(1L, 1L),
            costs = longArrayOf(0L, 0L, 1L),
        )

        val attempt = triangularCrashBasis(assertNotNull(LpExactState(model).toWorkingModel()))

        assertNull(attempt.basis)
        assertEquals(CrashBasisDecline.NONZERO_BASIC_COST, attempt.metrics.decline)
    }

    @Test
    fun `cancellation and work ceilings should decline without a partial basis`() {
        val model = singleRowLp(longArrayOf(1L), Relation.GE, 1L) { addVar(0L, 10L) }

        val cancelled = triangularCrashBasis(model, ExecutionControl { true })
        val exhausted = triangularCrashBasis(model, workLimit = 1L)

        assertNull(cancelled.basis)
        assertEquals(CrashBasisDecline.CANCELLED, cancelled.metrics.decline)
        assertNull(exhausted.basis)
        assertEquals(CrashBasisDecline.RESOURCE_LIMIT, exhausted.metrics.decline)
    }

    @Test
    fun `numerical crash basis should seat columns from binary64 costs and decline nonfinite costs`() {
        val model = exactModel(
            listOf(
                exactColumn(0L, 1L),
                exactColumn(0L, 10L, integral = false),
                exactColumn(0L, 10L, integral = false),
                exactColumn(0L, integral = false),
            ),
            matrix = listOf(exactEntries(1L), emptyList(), emptyList()),
            rhs = longArrayOf(1L),
            costs = longArrayOf(0L, 2L, -3L, 0L),
        )
        val working = assertNotNull(LpExactState(model).toWorkingModel())
        val basis = assertNotNull(triangularCrashBasis(working, numericalMode = true).basis)
        assertEquals(VarStatus.BASIC, basis.status[0])
        assertEquals(VarStatus.AT_LOWER, basis.status[1])
        assertEquals(VarStatus.AT_UPPER, basis.status[2])

        val nonFinite = LpBuilder().apply {
            val basic = addRealVar(0.0, 1.0)
            addRealVar(0.0, 1.0, cost = Double.POSITIVE_INFINITY)
            addRealRow(intArrayOf(basic), doubleArrayOf(1.0), Relation.GE, 1.0)
        }.build(Sense.MINIMIZE)
        val declined = triangularCrashBasis(nonFinite, numericalMode = true)
        assertNull(declined.basis)
        assertEquals(CrashBasisDecline.INVALID_NONBASIC_SEAT, declined.metrics.decline)
    }
}

private fun forwardRepair(model: LpModel, seats: Array<VarStatus>): CrashBasisAttempt {
    val view = LpScalingView.create(model, LpScalingOptions(enabled = false))
    return forwardFeasibilityCrashBasis(
        view, seats, DoubleArray(model.m, view::rhsD), 1e-6, ExecutionControl.Never, 10_000L,
    ) { rhs, delta, structural ->
        view.forEachInColumn(structural) { row, value -> rhs[row] += delta * value }
    }
}
