package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MultiplierSupportTest {
    // Row i states a(i) x(i) - b(i) x(i+1) + s(i) = 0, so x(i+1) >= a(i)/b(i) x(i) along free columns. The last row
    // caps x(4) plus the unit-boxed margin column. The last free column touches only the unrelated final row.
    private fun chain(cap: Long, start: Long = 1L, marginCost: Long = 0L): LpModel {
        val zero = ExactLpNumber.of(0L)
        val rows = NUMERATORS.size + 2
        val columns = List(NUMERATORS.size + 1) { column ->
            buildList {
                if (column > 0) add(ExactLpEntry(column - 1, ExactLpNumber.of(-DENOMINATORS[column - 1])))
                if (column < NUMERATORS.size) add(ExactLpEntry(column, ExactLpNumber.of(NUMERATORS[column])))
                else add(ExactLpEntry(column, ExactLpNumber.of(1L)))
            }
        } + listOf(
            listOf(ExactLpEntry(NUMERATORS.size, ExactLpNumber.of(1L))),
            listOf(ExactLpEntry(rows - 1, ExactLpNumber.of(1L))),
        )
        val margin = NUMERATORS.size + 1
        val source = ExactLpModel(
            columns,
            List(rows) { ExactLpNumber.of(if (it == NUMERATORS.size) cap else 0L) },
            List(columns.size) {
                ExactLpColumn(when (it) {
                    0 -> ExactLpBounds(ExactLpSide(ExactLpNumber.of(start)))
                    margin -> ExactLpBounds(ExactLpSide(zero), ExactLpSide(ExactLpNumber.of(1L)))
                    else -> ExactLpBounds()
                })
            } +
                List(rows) { ExactLpColumn(ExactLpBounds(ExactLpSide(zero))) },
            List(rows) { ExactLpRow() },
            ExactLpObjective(List(columns.size + rows) { if (it == margin) ExactLpNumber.of(marginCost) else zero }),
        )
        return assertNotNull(LpExactState(source).toWorkingModel())
    }

    // The float multipliers that cancel every free chain column, with solve noise on the unrelated row.
    private fun floatRay(): DoubleArray {
        val ray = DoubleArray(NUMERATORS.size + 2)
        ray[NUMERATORS.size] = -1.0
        for (row in NUMERATORS.indices.reversed()) {
            val next = if (row == NUMERATORS.lastIndex) 1.0 else NUMERATORS[row + 1].toDouble()
            ray[row] = ray[row + 1] * next / DENOMINATORS[row]
        }
        ray[ray.lastIndex] = 1e-14
        return ray
    }

    @Test
    fun `a noisy ray with wide denominators should certify over its nonzero support`() {
        val model = chain(cap = 0L)

        val checked = assertNotNull(exactStateConflict(model, floatRay(), LpScanCount(model)))

        assertTrue(checkedLpConflict(model, checked.conflict))
        assertEquals((0..NUMERATORS.size).toList(), checked.conflict.rows.toList())
        val support = checked.support()
        assertEquals(checked.conflict.rows.toList(), support.rows.map { it.first })
    }

    @Test
    fun `a ray over satisfiable rows should not certify`() {
        val model = chain(cap = 2L)

        assertNull(exactStateConflict(model, floatRay(), LpScanCount(model)))
    }

    @Test
    fun `a ray that leaves a free column uncancelled should not certify`() {
        val model = chain(cap = 0L)
        val ray = floatRay().also { it[0] *= 1.5 }

        assertNull(exactStateConflict(model, ray, LpScanCount(model)))
    }

    @Test
    fun `an exhausted allowance should publish no support candidate`() {
        val model = chain(cap = 0L)
        val meter = ReconstructionMeter(ReconstructionLimits(maxWork = 8L))

        assertNull(exactStateConflict(model, floatRay(), LpScanCount(model), meter))
    }

    @Test
    fun `noisy duals should certify the optimum that rounding misses`() {
        val model = chain(cap = 0L, start = 0L, marginCost = -1L)
        val result = optimum(model)
        val rounded = certifyLpBound(model, result.duals)
        assertTrue(rounded == null || rounded.value < BigFraction.ZERO)

        val bound = assertNotNull(boundAtZero(model, result, rounded))

        assertEquals(BigFraction.ZERO, bound.value)
        assertEquals((0..NUMERATORS.size).toList(), assertNotNull(bound.support).rows.map { it.first })
    }

    @Test
    fun `duals below the requested value should not certify it`() {
        val model = chain(cap = 1L, start = 0L, marginCost = -1L)

        val bound = boundAtZero(model, optimum(model), rounded = null)

        assertTrue(bound == null || bound.value < BigFraction.ZERO)
    }

    private fun optimum(model: LpModel) = FloatLpResult(
        Basis(IntArray(model.m) { model.n + it }, Array(model.numVars) { VarStatus.AT_LOWER }),
        objective = 0.0,
        duals = floatRay(),
        primal = DoubleArray(model.n),
    )

    private fun boundAtZero(model: LpModel, result: FloatLpResult, rounded: CertifiedLpBound?) =
        certifyLpBoundAtTarget(
            model, result, rounded, BigFraction.ZERO, ReconstructionLimits(), ExecutionControl.Never, null,
            ProductionLpCertificationPolicy,
        )

    private companion object {
        // Pairwise coprime, so the exact multipliers share no denominator a rounded vector can represent.
        val NUMERATORS = longArrayOf(65521L, 65519L, 65497L, 65479L)
        val DENOMINATORS = longArrayOf(65449L, 65447L, 65437L, 65423L)
    }
}
