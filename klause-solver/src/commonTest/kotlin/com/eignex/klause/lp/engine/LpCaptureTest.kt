package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LpCaptureTest {
    @Test
    fun `row authority should distinguish identity lifetime tombstones and retired high water`() {
        val source = exactModel(listOf(exactColumn(), exactColumn()), rhs = longArrayOf(0L))
        val original = LpExactState(source)
        val variants = listOf(
            LpExactState(source, rows = LpScopedRows(listOf(LpRowIdentity(1, null)), 1)),
            LpExactState(source, rows = LpScopedRows(listOf(LpRowIdentity(0, 0)), 0)),
            LpExactState(source, rows = LpScopedRows(listOf(LpRowIdentity(0, null, false)), 0)),
            LpExactState(source, rows = LpScopedRows(listOf(LpRowIdentity(0, null)), 2)),
            LpExactState(source, rowRevision = 1),
        )
        for (variant in variants) assertFalse(original.fullAuthorityEquals(variant))
    }

    @Test
    fun `exact authority should distinguish weaker witnesses and restored revisions`() {
        val model = exactModel(listOf(exactColumn(0L)))
        val trail = LpBoundTrail(model)
        val first = trail.state
        assertTrue(trail.push(ExecutionControl.Never))
        assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(-1L)), 1L, ExecutionControl.Never))
        assertTrue(trail.state.model.sameAuthority(model))
        assertFalse(first.fullAuthorityEquals(trail.state))
        assertTrue(trail.pop(0, ExecutionControl.Never))
        assertTrue(trail.state.model.sameAuthority(model))
        assertFalse(first.fullAuthorityEquals(trail.state))
    }

    @Test
    fun `a different changed-column set should not reuse checked evidence`() {
        val model = exactModel(listOf(exactColumn(0L)))
        val first = assertNotNull(LpExactState(model).ownerWorkingModel())
        val changed = assertNotNull(LpExactState(model, changedColumns = listOf(0)).ownerWorkingModel())
        val cache = LpCounterResults()
        val point = ExactLpWitness(listOf(BigFraction.ZERO), BigFraction.ZERO)
        cache.remember(first, CertifiedLpResult(witness = point), ProductionLpCertificationPolicy)

        assertSame(point, cache.read(first, ProductionLpCertificationPolicy)?.witness)
        assertNull(cache.read(changed, ProductionLpCertificationPolicy))
    }

    @Test
    fun `the checked package should decline oversized rational bytes below the value budget`() {
        val model = exactModel(List(150) { exactColumn(0L) })
        val working = assertNotNull(LpExactState(model).ownerWorkingModel())
        val cache = LpCounterResults()
        val large = BigFraction.ofInteger(BIG_ONE shl 4096)
        for (value in listOf(BigFraction.ZERO, large)) {
            val point = ExactLpWitness(List(model.n) { value }, BigFraction.ZERO)
            cache.remember(working, CertifiedLpResult(witness = point), ProductionLpCertificationPolicy)

            val result = cache.read(working, ProductionLpCertificationPolicy)
            if (value.isZero) assertSame(point, result?.witness) else assertNull(result)
        }
    }

    @Test
    fun `a model state key should distinguish every authoritative field`() {
        val edits = listOf<(LpModel) -> Unit>(
            { it.csc.rowIdx[2] = 0 },
            { it.csc.colVal[0]-- },
            { it.rhs[0]-- },
            { it.cost[0]-- },
            { it.lower[0]-- },
            { it.hasLower[0] = true },
            { it.upper[0]-- },
            { it.hasUpper[0] = false },
            { it.tag[0]-- },
            { it.rowGlobal[0] = true },
            { it.rowStrict[0] = false },
            { it.colContinuous[0] = false },
            { assertNotNull(it.rowPremises[0]).thresholds[0]-- },
            { assertNotNull(it.rowPremises[0]).boolLits[0]-- },
            { assertNotNull(it.doubleView).colVal[0] = Double.fromBits(0x7ff8000000000043L) },
            { assertNotNull(it.doubleView).colVal[2] = 0.0 },
            { assertNotNull(it.doubleView).rhs[0] = 1.0 },
            { assertNotNull(it.doubleView).cost[0] = 0.0 },
            { assertNotNull(it.doubleView).lower[1] = 0.0 },
            { assertNotNull(it.doubleView).upper[1] = 0.0 },
            { assertNotNull(it.doubleView).hasLower[0] = true },
            { assertNotNull(it.doubleView).hasUpper[0] = true },
            { assertNotNull(it.doubleView).objConstant = 0.0 },
            { assertNotNull(it.doubleView).shifts.value.rows[0] = 1 },
            { assertNotNull(it.doubleView).shifts.value.columns[0] = 1 },
            { assertNotNull(it.doubleView).shifts.value.lowerColumns[0] = 1 },
        )
        for ((index, edit) in edits.withIndex()) {
            val model = mixedAuthorityModel()
            val key = assertNotNull(LpStateKey.capture(model))
            assertSame(key, LpStateKey.capture(mixedAuthorityModel(), key))
            edit(model)
            assertNotNull(LpStateKey.capture(model, key), "edit $index")
            assertFalse(key.matches(model), "edit $index")
        }
    }

    private fun mixedAuthorityModel(): LpModel {
        val large = (1L shl 53) + 19L
        val nanBits = 0x7ff8000000000042L
        return LpModel(
            n = 2,
            m = 2,
            csc = Csc(intArrayOf(0, 2, 3), intArrayOf(0, 1, 1), longArrayOf(large, -7L, 11L)),
            rhs = longArrayOf(large + 1L, Long.MIN_VALUE + 41L),
            cost = longArrayOf(large + 2L, -13L, 0L, 0L),
            upper = longArrayOf(large + 3L, 0L, 0L, Long.MAX_VALUE),
            hasUpper = booleanArrayOf(true, false, false, true),
            objConstant = large + 4L,
            sense = Sense.MAXIMIZE,
            tag = intArrayOf(31, -9),
            rowGlobal = booleanArrayOf(false, true),
            rowStrict = booleanArrayOf(true, false),
            rowPremises = arrayOf(
                LpRowPremises(
                    intArrayOf(8, 3),
                    booleanArrayOf(true, false),
                    longArrayOf(large + 5L, -large),
                    intArrayOf(71, -72),
                ),
                null,
            ),
            lower = longArrayOf(-large, 1L, 0L, 0L),
            hasLower = booleanArrayOf(false, true, true, true),
            colContinuous = booleanArrayOf(true, false),
            doubleView = LpDoubleView(
                intArrayOf(0, 1, 3),
                intArrayOf(1, 0, 1),
                doubleArrayOf(Double.fromBits(nanBits), Double.POSITIVE_INFINITY, -0.0),
                doubleArrayOf(Double.NEGATIVE_INFINITY, Double.fromBits(nanBits)),
                doubleArrayOf(-0.0, Double.POSITIVE_INFINITY, 0.0, Double.NaN),
                doubleArrayOf(Double.POSITIVE_INFINITY, -0.0, 0.0, Double.NEGATIVE_INFINITY),
                booleanArrayOf(false, true, false, true),
                Double.fromBits(nanBits),
                shifts = lazyOf(LpExactShifts(
                    intArrayOf(0), listOf(BigFraction.ONE), intArrayOf(0), listOf(BigFraction.ONE),
                    intArrayOf(0), listOf(BigFraction.ZERO),
                )),
                lower = doubleArrayOf(Double.NEGATIVE_INFINITY, -0.0, 0.0, Double.POSITIVE_INFINITY),
                hasLower = booleanArrayOf(false, true, true, true),
            ),
        )
    }
}
