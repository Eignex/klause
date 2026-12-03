package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ReconstructionAuthorityTest {
    @Test
    fun `a paid branch bound should require the same exact child box`() {
        val source = assertNotNull(LpBuilder().apply {
            addVar(0L, 7L, cost = 1L)
        }.build(Sense.MINIMIZE).authoritativeModel())
        val opening = LpExactState(source)
        val child = assertNotNull(opening.probeBound(0, upper = true, endpoint = 4L, meter = LpProjectionMeter()))
        val proof = LpPaidBranchBound(
            LpProbeBranch(0, 4L, true), child.model, CertifiedLpBound(BigFraction.ZERO),
        )

        assertTrue(proof.match(child.model.copy(), ExecutionControl.Never) { true })
        assertFalse(proof.match(opening.model, ExecutionControl.Never) { true })
    }

    @Test
    fun `a checked paid dual should retain its accepted exact row weights`() {
        val model = LpBuilder().apply {
            addRealVar(0.0, 4.0)
            addRealRow(intArrayOf(0), doubleArrayOf(-0.125), Relation.LE, 0.0)
        }.build(Sense.MINIMIZE)

        val checked = checkLpProbeBound(model, doubleArrayOf(-1.0), ReconstructionLimits(), ExecutionControl.Never,
            basis = null, matrix = ProbeReconstructionMatrix())

        assertEquals(listOf(BigFraction.MINUS_ONE), checked.multipliers)
    }

    @Test
    fun `a paid dual should price a fractional residual at the selected upper bound`() {
        val model = LpBuilder().apply {
            addRealVar(0.0, 4.0)
            addRealRow(intArrayOf(0), doubleArrayOf(-0.125), Relation.LE, 0.0)
        }.build(Sense.MINIMIZE)
        val multiplier = listOf(BigFraction.ofLong(-1L))
        val wide = ReconstructionAuthority(model, ReconstructionMeter(), ProbeReconstructionMatrix())
        val narrow = ReconstructionAuthority(
            model, ReconstructionMeter(ReconstructionLimits(maxBits = 127)), ProbeReconstructionMatrix(),
        )

        assertEquals(BigFraction.of(bigIntOf(-1L), bigIntOf(2L)), scaledProbeBound(narrow, multiplier))
        assertEquals(scaledProbeBound(narrow, multiplier), scaledProbeBound(wide, multiplier))
    }

    @Test
    fun `a paid dual should reject a fractional residual requiring an open side`() {
        val model = LpBuilder().apply {
            addRealVar(0.0, null)
            addRealRow(intArrayOf(0), doubleArrayOf(-0.125), Relation.LE, 0.0)
        }.build(Sense.MINIMIZE)
        val meter = ReconstructionMeter()
        val authority = ReconstructionAuthority(model, meter, ProbeReconstructionMatrix())

        assertNull(scaledProbeBound(authority, listOf(BigFraction.ofLong(-1L))))
        assertEquals(
            ReconstructionDualRejection(0, true, BigFraction.of(bigIntOf(-1L), bigIntOf(8L))),
            meter.dualRejection,
        )
    }

    @Test
    fun `a paid dual should check wide products with a combined scale beyond one word`() {
        val model = LpBuilder().apply {
            addRealVar(0.0, 4.0)
            addRealRow(intArrayOf(0), doubleArrayOf(-1.0 / (1L shl 46)), Relation.LE, 0.0)
        }.build(Sense.MINIMIZE)
        val meter = ReconstructionMeter()
        val authority = ReconstructionAuthority(model, meter, ProbeReconstructionMatrix())
        val multiplier = listOf(BigFraction.of(bigIntOf(-1L), bigIntOf(1L shl 20)))

        assertEquals(BigFraction.of(bigIntOf(-1L), bigIntOf(1L) shl 64), scaledProbeBound(authority, multiplier))
        assertTrue(meter.wideProbeColumns > 0)
    }

    @Test
    fun `a paid child should reuse the exact scale of retained coefficients`() {
        val source = assertNotNull(LpBuilder().apply {
            addRealVar(0.0, null)
            addRealRow(intArrayOf(0), doubleArrayOf(0.5), Relation.LE, 1.0)
            addRealRow(intArrayOf(0), doubleArrayOf(-0.125), Relation.LE, 0.0)
        }.build(Sense.MINIMIZE).authoritativeModel())
        val parent = assertNotNull(LpExactState(source).toWorkingModel())
        ReconstructionAuthority(parent, ReconstructionMeter())
        val child = assertNotNull(LpExactState(source.copy()).toWorkingModel())
        val meter = ReconstructionMeter()
        val authority = ReconstructionAuthority(child, meter, ProbeReconstructionMatrix())

        assertEquals(bigIntOf(8L), authority.probeCoefficientScale())

        assertTrue(meter.snapshot(null).matrixScaleReused)
    }

    @Test
    fun `a paid child should reuse a previously admitted matrix within its grant`() {
        fun newSource() = assertNotNull(LpBuilder().apply {
            addVar(0L, 5L)
            addRow(intArrayOf(0), longArrayOf(3L), Relation.LE, 7L)
        }.build(Sense.MINIMIZE).authoritativeModel())
        fun child(source: ExactLpModel) =
            assertNotNull(LpExactState(source.recentered(listOf(ExactLpNumber.of(1L)))).toWorkingModel())
        val source = newSource()
        val parent = assertNotNull(LpExactState(source).toWorkingModel())
        val coldMeter = ReconstructionMeter()
        val cold = ReconstructionAuthority(child(newSource()), coldMeter, ProbeReconstructionMatrix())
        ReconstructionAuthority(parent, ReconstructionMeter())
        val limited = ReconstructionMeter(ReconstructionLimits(maxWork = coldMeter.spentWork - 1L))

        val warm = ReconstructionAuthority(child(source), limited, ProbeReconstructionMatrix())

        assertTrue(limited.snapshot(null).parentMatrixReused)
        assertEquals(cold.rhs, warm.rhs)
    }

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
}
