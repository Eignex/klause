package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpColdPointProjectionTest {
    @Test
    fun `projected root should preserve an omitted row when it gains a bound`() {
        LpScopedSolver(LpExactState(boundedSource())).use { owner ->
            val root = assertNotNull(owner.solve(claim = LpClaim.FEASIBLE_COMPLETION, projectedRootPoint = { true }))
            assertNull(root.float)
            assertEquals(listOf(BigFraction.ofLong(2L)), root.exactPrimal)

            assertTrue(owner.assertBound(1, false, ExactLpSide(ExactLpNumber.of(4L)), 1L))
            val tightened = assertNotNull(owner.solve(claim = LpClaim.FEASIBLE_COMPLETION))

            assertEquals(listOf(BigFraction.ofLong(1L)), tightened.exactPrimal)
        }
    }

    @Test
    fun `a declined projected point should fall back to the full root solve`() {
        LpScopedSolver(LpExactState(boundedSource())).use { owner ->
            val result = owner.solve(claim = LpClaim.FEASIBLE_COMPLETION, projectedRootPoint = { false })

            assertEquals(listOf(BigFraction.ofLong(2L)), result?.exactPrimal)
            assertNotNull(result?.float)
        }
    }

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
        val compact = assertNotNull(LpExactState(projected.model).ownerWorkingModel())
        val compactPoint = assertNotNull(checkedLpWitness(compact, primal))
        val fullPoint = assertNotNull(checkedLpWitness(assertNotNull(LpExactState(source).ownerWorkingModel()), primal))

        assertEquals(1, projected.model.m)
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
        val compact = assertNotNull(LpExactState(projected.model).ownerWorkingModel())
        val result = checkedLpWitness(compact, primal)

        assertNull(result)
    }

    private fun boundedSource(): ExactLpModel {
        val zero = ExactLpNumber.of(0L)
        val one = ExactLpNumber.of(1L)
        return ExactLpModel(
            listOf(listOf(ExactLpEntry(0, one), ExactLpEntry(1, one))),
            listOf(ExactLpNumber.of(5L), ExactLpNumber.of(2L)),
            listOf(
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero)), integral = false),
                ExactLpColumn(ExactLpBounds(), integral = false),
                ExactLpColumn(ExactLpBounds(ExactLpSide(zero)), integral = false),
            ),
            listOf(ExactLpRow(), ExactLpRow()),
            ExactLpObjective(listOf(ExactLpNumber.of(-1L), zero, zero)),
        )
    }
}
