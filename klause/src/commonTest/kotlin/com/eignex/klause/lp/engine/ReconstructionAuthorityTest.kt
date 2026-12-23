package com.eignex.klause.lp.engine

import com.eignex.klause.util.ArithmeticWorkSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkReservation
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ReconstructionAuthorityTest {
    @Test
    fun `repeated matrix captures should preserve every admission charge`() {
        val source = assertNotNull(LpBuilder().apply {
            addVar(0L, 5L)
            addRow(intArrayOf(0), longArrayOf(3L), Relation.LE, 7L)
        }.build(Sense.MINIMIZE).authoritativeModel())
        val sibling = source.copy()
        val firstMeter = ReconstructionMeter()
        val secondMeter = ReconstructionMeter()

        val first = ReconstructionAuthority(assertNotNull(LpExactState(source).toWorkingModel()), firstMeter)
        val second = ReconstructionAuthority(assertNotNull(LpExactState(sibling).toWorkingModel()), secondMeter)

        assertEquals(first.matrix, second.matrix)
        assertEquals(firstMeter.snapshot(null), secondMeter.snapshot(null))
    }

    @Test
    fun `a retained matrix should preserve tighter admission refusals`() {
        val source = assertNotNull(LpBuilder().apply {
            addVar(0L, 5L)
            addRow(intArrayOf(0), longArrayOf(1L shl 40), Relation.LE, 7L)
        }.build(Sense.MINIMIZE).authoritativeModel())
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        ReconstructionAuthority(model, ReconstructionMeter())
        val limits = listOf(
            ReconstructionLimits(maxWork = 0) to ReconstructionDecline.WORK,
            ReconstructionLimits(maxAllocation = 0) to ReconstructionDecline.ALLOCATION,
            ReconstructionLimits(maxEntries = 0) to ReconstructionDecline.DIMENSION,
            ReconstructionLimits(maxBits = 24) to ReconstructionDecline.BITS,
        )

        for ((limit, reason) in limits) {
            val stopped = assertFailsWith<ReconstructionStop> {
                ReconstructionAuthority(model, ReconstructionMeter(limit))
            }
            assertEquals(reason, stopped.reason)
        }
        val cancelled = assertFailsWith<ReconstructionStop> {
            ReconstructionAuthority(model, ReconstructionMeter(cancellation = ExecutionControl { true }))
        }
        assertEquals(ReconstructionDecline.CANCELLED, cancelled.reason)
    }

    @Test
    fun `a shared matrix should read current bounds origins and objective`() {
        val source = assertNotNull(LpBuilder().apply {
            addVar(0L, 5L, cost = 2L)
            addRow(intArrayOf(0), longArrayOf(3L), Relation.LE, 7L)
        }.build(Sense.MINIMIZE).authoritativeModel())
        ReconstructionAuthority(assertNotNull(LpExactState(source).toWorkingModel()), ReconstructionMeter())
        val changed = source.copy(
            columns = listOf(source.column(0).copy(bounds = ExactLpBounds(
                ExactLpSide(ExactLpNumber.of(1L)), ExactLpSide(ExactLpNumber.of(4L)),
            )), source.column(1)),
            objective = ExactLpObjective(listOf(ExactLpNumber.of(5L), ExactLpNumber.of(0L))),
        ).recentered(listOf(ExactLpNumber.of(1L)))

        val current = ReconstructionAuthority(assertNotNull(LpExactState(changed).toWorkingModel()),
            ReconstructionMeter())

        assertEquals(BigFraction.ZERO, current.bounds[0].lower?.number?.value)
        assertEquals(BigFraction.ofLong(3L), current.bounds[0].upper?.number?.value)
        assertEquals(listOf(BigFraction.ofLong(4L)), current.rhs)
        assertEquals(listOf(BigFraction.ONE), current.origins)
        assertEquals(BigFraction.ofLong(5L), current.costs[0])
        assertEquals(BigFraction.ofLong(5L), current.constant)
    }

    @Test
    fun `an interrupted capture should leave later full admission intact`() {
        val source = assertNotNull(LpBuilder().apply {
            addVar(0L, 5L)
            addRow(intArrayOf(0), longArrayOf(3L), Relation.LE, 7L)
            addRow(intArrayOf(0), longArrayOf(2L), Relation.LE, 5L)
        }.build(Sense.MINIMIZE).authoritativeModel())
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        assertFailsWith<ReconstructionStop> {
            ReconstructionAuthority(model, ReconstructionMeter(ReconstructionLimits(maxEntries = 1)))
        }

        val completed = ReconstructionAuthority(model, ReconstructionMeter())

        assertEquals(listOf(0 to BigFraction.ofLong(3L), 1 to BigFraction.ofLong(2L)), completed.matrix[0])
        assertEquals(listOf(0 to BigFraction.ONE), completed.matrix[1])
        assertEquals(listOf(1 to BigFraction.ONE), completed.matrix[2])
    }

    @Test
    fun `an appended row should read its new matrix after an earlier capture`() {
        val source = assertNotNull(LpBuilder().apply { addVar(0L, 5L) }
            .build(Sense.MINIMIZE).authoritativeModel())
        ReconstructionAuthority(assertNotNull(LpExactState(source).toWorkingModel()), ReconstructionMeter())
        val appended = source.appendScopedRow(LpScopedRow(
            1L, listOf(0 to ExactLpNumber.of(3L)), ExactLpNumber.of(7L),
            ExactLpColumn(ExactLpBounds(ExactLpSide(ExactLpNumber.of(0L)))),
        ))

        val current = ReconstructionAuthority(assertNotNull(LpExactState(appended).toWorkingModel()),
            ReconstructionMeter())

        assertEquals(listOf(listOf(0 to BigFraction.ofLong(3L)), listOf(0 to BigFraction.ONE)), current.matrix)
    }

    @Test
    fun `oversized matrix entries should decline on dimension before allocation`() {
        val source = assertNotNull(LpBuilder().apply {
            addVar(0L, 5L)
            addRow(intArrayOf(0), longArrayOf(3L), Relation.LE, 7L)
            addRow(intArrayOf(0), longArrayOf(2L), Relation.LE, 5L)
        }.build(Sense.MINIMIZE).authoritativeModel())
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        val meter = ReconstructionMeter(ReconstructionLimits(maxEntries = 2, maxAllocation = 0L))

        val stopped = assertFailsWith<ReconstructionStop> {
            ReconstructionAuthority(model, meter)
        }

        assertEquals(ReconstructionDecline.DIMENSION, stopped.reason)
    }

    @Test
    fun `a model above 4096 coordinates should size limits without declining on dimension`() {
        val count = 2049
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val minusOne = ExactLpNumber.of(-1L)
        val source = ExactLpModel(
            List(count) { i -> listOf(ExactLpEntry(i, minusOne)) },
            List(count) { minusOne },
            List(count * 2) { ExactLpColumn(ExactLpBounds(ExactLpSide(zero)), integral = false) },
            List(count) { ExactLpRow() },
            ExactLpObjective(List(count) { one } + List(count) { zero }),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        val limits = LpSolveContext.Production.reconstructionLimits(model, work = 500_000L)

        val authority = ReconstructionAuthority(model, ReconstructionMeter(limits))

        assertEquals(count * 2, authority.size)
        assertEquals(500_000L, limits.maxWork)
        assertTrue(limits.maxAllocation >= 500_000L * 64L)
    }

    @Test
    fun `solve certification work should follow the remaining solve and quota budgets`() {
        assertNull(solveCertificationWork(workLimit = 0L, spentWork = 100L, ExecutionControl.Never))
        assertEquals(
            400_000L,
            solveCertificationWork(workLimit = 500_000L, spentWork = 100_000L, ExecutionControl.Never),
        )
        assertEquals(0L, solveCertificationWork(workLimit = 50L, spentWork = 100L, ExecutionControl.Never))

        val quota = object : ExecutionControl() {
            override fun isCancelled(): Boolean = false
            override val admission: ArithmeticWorkSource = object : ArithmeticWorkSource {
                override val quotaRemaining: Long = 10_000L
                override val exhausted: Boolean = false
                override fun reserve(maximum: Int): WorkReservation? = null
            }
        }
        assertEquals(10_000L, solveCertificationWork(workLimit = 0L, spentWork = 0L, quota))
        assertEquals(10_000L, solveCertificationWork(workLimit = 500_000L, spentWork = 100_000L, quota))
        assertEquals(4_000L, solveCertificationWork(workLimit = 6_000L, spentWork = 2_000L, quota))
    }
}
