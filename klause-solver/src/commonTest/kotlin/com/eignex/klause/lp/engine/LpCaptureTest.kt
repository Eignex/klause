package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpCaptureTest {
    @Test
    fun `row state keys should distinguish identity lifetime tombstones and retired high water`() {
        val source = exactModel(listOf(exactColumn(), exactColumn()), rhs = longArrayOf(0L))
        val original = LpExactState(source)
        val key = assertNotNull(LpExactCapture.stateKey(original))
        val variants = listOf(
            LpExactState(source, rows = LpScopedRows(listOf(LpRowIdentity(1, null)), 1)),
            LpExactState(source, rows = LpScopedRows(listOf(LpRowIdentity(0, 0)), 0)),
            LpExactState(source, rows = LpScopedRows(listOf(LpRowIdentity(0, null, false)), 0)),
            LpExactState(source, rows = LpScopedRows(listOf(LpRowIdentity(0, null)), 2)),
            LpExactState(source, rowRevision = 1),
        )
        for (variant in variants) {
            assertFalse(original.fullAuthorityEquals(variant))
            assertFalse(key.contentEquals(assertNotNull(LpExactCapture.stateKey(variant))))
        }
    }

    @Test
    fun `exact state keys should distinguish weaker witnesses and restored revisions`() {
        val model = exactModel(listOf(exactColumn(0L)))
        val trail = LpBoundTrail(model)
        val first = assertNotNull(LpExactCapture.stateKey(trail.state))
        assertTrue(trail.push(ExecutionControl.Never))
        assertTrue(trail.assertBound(0, false, ExactLpSide(ExactLpNumber.of(-1L)), 1L, ExecutionControl.Never))
        val weak = assertNotNull(LpExactCapture.stateKey(trail.state))
        assertTrue(trail.state.model.sameAuthority(model))
        assertFalse(first.contentEquals(weak))
        assertTrue(trail.pop(0, ExecutionControl.Never))
        val popped = assertNotNull(LpExactCapture.stateKey(trail.state))
        assertTrue(trail.state.model.sameAuthority(model))
        assertFalse(first.contentEquals(popped))
        assertContentEquals(popped, LpExactCapture.stateKey(trail.state))
    }

    @Test
    fun `the exact state key should decline oversized rational bytes below the value budget`() {
        val large = ExactLpNumber.of(BigFraction.ofInteger(BIG_ONE shl 4096))
        val model = exactModel(List(40) { ExactLpColumn(ExactLpBounds(), origin = large) })

        assertNull(LpExactCapture.stateKey(LpExactState(model)))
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
            { it.loShift[0]-- },
            { it.tag[0]-- },
            { it.rowGlobal[0] = true },
            { it.rowStrict[0] = false },
            { it.flippedRhs[0]-- },
            { it.colContinuous[0] = false },
            { assertNotNull(it.rowPremises[0]).thresholds[0]-- },
            { assertNotNull(it.rowPremises[0]).boolLits[0]-- },
            { assertNotNull(it.doubleView).colVal[0] = Double.fromBits(0x7ff8000000000043L) },
            { assertNotNull(it.doubleView).colVal[2] = 0.0 },
            { assertNotNull(it.doubleView).rhs[0] = 1.0 },
            { assertNotNull(it.doubleView).cost[0] = 0.0 },
            { assertNotNull(it.doubleView).lower[1] = 0.0 },
            { assertNotNull(it.doubleView).upper[1] = 0.0 },
            { assertNotNull(it.doubleView).loShift[0] = 0.0 },
        )
        val key = assertNotNull(exactLpStateKey(mixedAuthorityModel()))

        assertContentEquals(key, exactLpStateKey(mixedAuthorityModel()))
        for ((index, edit) in edits.withIndex()) {
            val edited = assertNotNull(exactLpStateKey(mixedAuthorityModel().also(edit)), "edit $index")
            assertFalse(key.contentEquals(edited), "edit $index")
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
            loShift = longArrayOf(-large, 17L),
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
            flippedRhs = longArrayOf(large + 6L, -23L),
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
                doubleArrayOf(-0.0, Double.NEGATIVE_INFINITY),
                lower = doubleArrayOf(Double.NEGATIVE_INFINITY, -0.0, 0.0, Double.POSITIVE_INFINITY),
                hasLower = booleanArrayOf(false, true, true, true),
            ),
        )
    }
}
