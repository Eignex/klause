package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class LpColdPointProjectionTest {
    @Test
    fun `free logical projection should preserve the exact objective in original coordinates`() {
        val source = ExactLpModel(
            listOf(listOf(ExactLpEntry(0, ExactLpNumber.of(10L)), ExactLpEntry(1, ExactLpNumber.of(2L)))),
            listOf(ExactLpNumber.of(1L), ExactLpNumber.of(9L)),
            listOf(
                ExactLpColumn(ExactLpBounds(), origin = ExactLpNumber.of(2L), integral = false),
                ExactLpColumn(ExactLpBounds(), integral = false),
                ExactLpColumn(ExactLpBounds(), integral = false),
            ),
            listOf(ExactLpRow(), ExactLpRow()),
            ExactLpObjective(listOf(ExactLpNumber.of(2L), ExactLpNumber.of(0L), ExactLpNumber.of(1L))),
        )
        val primal = listOf(BigFraction.ofLong(3L))

        val projected = assertNotNull(source.projectFreeLogicalRows(LpProjectionMeter()))
        val compactPoint = assertNotNull(checkedLpWitness(assertNotNull(LpExactState(projected).ownerWorkingModel()), primal))
        val fullPoint = assertNotNull(checkedLpWitness(assertNotNull(LpExactState(source).ownerWorkingModel()), primal))

        assertEquals(1, projected.m)
        assertEquals(fullPoint.objective, compactPoint.objective)
    }

    @Test
    fun `free logical projection should preserve rejection on a strict row boundary`() {
        val source = ExactLpModel(
            listOf(listOf(ExactLpEntry(1, ExactLpNumber.of(1L)))),
            listOf(ExactLpNumber.of(0L), ExactLpNumber.of(1L)),
            List(3) { ExactLpColumn(ExactLpBounds(), integral = false) },
            listOf(ExactLpRow(), ExactLpRow(strict = true)),
            ExactLpObjective(List(3) { ExactLpNumber.of(0L) }),
        )
        val primal = listOf(BigFraction.ofLong(1L))

        val projected = assertNotNull(source.projectFreeLogicalRows(LpProjectionMeter()))
        val result = checkedLpWitness(assertNotNull(LpExactState(projected).ownerWorkingModel()), primal)

        assertNull(result)
    }
}
