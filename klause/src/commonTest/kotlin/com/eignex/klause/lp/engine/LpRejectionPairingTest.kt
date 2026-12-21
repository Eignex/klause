package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class LpRejectionPairingTest {
    @Test
    fun `the first coordinate rejection should distinguish strict endpoints from ordinary violations`() {
        for ((value, lowerStrict, expected) in listOf(
            Triple(0L, true, LpPointRejection.STRICT_COLUMN_ENDPOINT),
            Triple(-1L, true, LpPointRejection.COLUMN_BOUND),
            Triple(2L, false, LpPointRejection.COLUMN_BOUND),
        )) {
            val zero = ExactLpNumber.of(0L)
            val one = ExactLpNumber.of(1L)
            val source = ExactLpModel(
                listOf(emptyList()),
                emptyList(),
                listOf(ExactLpColumn(ExactLpBounds(ExactLpSide(zero, lowerStrict), ExactLpSide(one)))),
                emptyList(),
                ExactLpObjective(listOf(zero)),
            )
            val model = assertNotNull(LpExactState(source).toWorkingModel())

            val result = verifyRationalCertificate(model, sourcePrimal = listOf(BigFraction.ofLong(value)))

            assertNull(result.witness)
            assertEquals(expected, result.pointRejection)
        }
    }

    @Test
    fun `logical side rejection should remain distinct from a coordinate bound`() {
        for ((strict, value, expected) in listOf(
            Triple(true, 1L, LpPointRejection.STRICT_LOGICAL_ENDPOINT),
            Triple(false, 2L, LpPointRejection.LOGICAL_BOUND),
        )) {
            val zero = ExactLpNumber.of(0L)
            val one = ExactLpNumber.of(1L)
            val source = ExactLpModel(
                listOf(listOf(ExactLpEntry(0, one))),
                listOf(one),
                listOf(ExactLpColumn(ExactLpBounds()), ExactLpColumn(ExactLpBounds(ExactLpSide(zero)))),
                listOf(ExactLpRow(strict = strict)),
                ExactLpObjective(listOf(zero, zero)),
            )
            val model = assertNotNull(LpExactState(source).toWorkingModel())

            val result = verifyRationalCertificate(model, sourcePrimal = listOf(BigFraction.ofLong(value)))

            assertNull(result.witness)
            assertEquals(expected, result.pointRejection)
        }
    }

    @Test
    fun `wide verification should report the completed lane rejection`() {
        val huge = BigFraction.of(BIG_ONE shl 140, BIG_ONE)
        val zero = ExactLpNumber.of(0L)
        val source = ExactLpModel(
            listOf(emptyList()),
            emptyList(),
            listOf(ExactLpColumn(ExactLpBounds(ExactLpSide(zero), ExactLpSide(ExactLpNumber.of(huge), strict = true)))),
            emptyList(),
            ExactLpObjective(listOf(zero)),
        )
        val model = assertNotNull(LpExactState(source).toWorkingModel())

        val result = verifyRationalCertificate(model, sourcePrimal = listOf(huge))

        assertNull(result.witness)
        assertEquals(1, result.metrics.verificationRestarts)
        assertEquals(LpPointRejection.STRICT_COLUMN_ENDPOINT, result.pointRejection)
    }
}
