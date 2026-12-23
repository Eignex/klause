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
    fun `a model above 4096 coordinates should certify a bound under default limits`() {
        val columns = 4097
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val minusOne = ExactLpNumber.of(-1L)
        val minusThree = ExactLpNumber.of(-3L)
        val source = ExactLpModel(
            listOf(listOf(ExactLpEntry(0, minusThree))) + List(columns - 1) { emptyList() },
            listOf(minusOne),
            listOf(ExactLpColumn(ExactLpBounds(), integral = false)) +
                List(columns) { ExactLpColumn(ExactLpBounds(ExactLpSide(zero)), integral = false) },
            listOf(ExactLpRow()),
            ExactLpObjective(listOf(one) + List(columns) { zero }),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        val limits = LpSolveContext.Production.reconstructionLimits(model)

        val checked = certifyLpBoundOnly(model, doubleArrayOf(-1.0 / 3.0), limits, ExecutionControl.Never)

        assertEquals(BigFraction.of(1L, 3L), assertNotNull(checked.bound).value)
    }

    @Test
    fun `bound certification should follow remaining solve and execution quota budgets`() {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        val minusOne = ExactLpNumber.of(-1L)
        val minusThree = ExactLpNumber.of(-3L)
        val source = ExactLpModel(
            listOf(listOf(ExactLpEntry(0, minusThree))),
            listOf(minusOne),
            listOf(
                ExactLpColumn(ExactLpBounds(), integral = false),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero)), integral = false),
            ),
            listOf(ExactLpRow()),
            ExactLpObjective(listOf(one, zero)),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())
        val duals = doubleArrayOf(-1.0 / 3.0)
        fun quota(remaining: Long): ExecutionControl = object : ExecutionControl() {
            override fun isCancelled(): Boolean = false
            override val admission: ArithmeticWorkSource = object : ArithmeticWorkSource {
                override val quotaRemaining: Long = remaining
                override val exhausted: Boolean = false
                override fun reserve(maximum: Int): WorkReservation? = null
            }
        }

        val exhaustedQuota = quota(0L)
        val starvedByQuota = certifyLpBoundOnly(
            model,
            duals,
            LpSolveContext.Production.reconstructionLimits(model, solveCertificationWork(0L, 0L, exhaustedQuota)),
            exhaustedQuota,
        )
        assertNull(starvedByQuota.bound)

        val fundedQuota = quota(50_000L)
        val starvedBySolve = certifyLpBoundOnly(
            model,
            duals,
            LpSolveContext.Production.reconstructionLimits(model, solveCertificationWork(100L, 100L, fundedQuota)),
            fundedQuota,
        )
        assertNull(starvedBySolve.bound)

        val certified = certifyLpBoundOnly(
            model,
            duals,
            LpSolveContext.Production.reconstructionLimits(model, solveCertificationWork(0L, 0L, fundedQuota)),
            fundedQuota,
        )
        assertEquals(BigFraction.of(1L, 3L), assertNotNull(certified.bound).value)
    }
}
