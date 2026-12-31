package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNotNull

class CutProvenanceTest {
    @Test
    fun `remapped input rows should canonicalize terms and retain rational right sides`() {
        val columns = intArrayOf(0, 2, 0, 1)
        val coefficients = longArrayOf(3, -1, 2, 0)
        val rhs = BigFraction.ofLong(3L).reciprocal()
        val row = CutInputRow(6, false, -2, rhs, Relation.LE, columns, coefficients, null)
        columns.fill(4)
        coefficients.fill(9)

        assertContentEquals(intArrayOf(0, 2), row.terms.copyColumns())
        assertContentEquals(longArrayOf(5, -1), row.terms.copyCoefficients())

        val lifted = row.remap(8) { 4 - it }

        assertEquals(8, lifted.index)
        assertContentEquals(intArrayOf(2, 4), lifted.terms.copyColumns())
        assertContentEquals(longArrayOf(-1, 5), lifted.terms.copyCoefficients())
        assertEquals(rhs, lifted.rhs)
    }

    @Test
    fun `remapped input rows should retain premise snapshots in source coordinates`() {
        val premises = LpRowPremises(intArrayOf(5), booleanArrayOf(false), longArrayOf(2), intArrayOf(7))
        val row = CutInputRow(1, false, 1, BigFraction.ONE, Relation.GE, intArrayOf(0), longArrayOf(1), premises)
        premises.vars[0] = 9
        assertNotNull(row.premises).boolLits[0] = 0

        val lifted = row.remap(2) { it + 3 }
        val snapshot = assertNotNull(lifted.premises)

        assertEquals(5, snapshot.vars.single())
        assertEquals(false, snapshot.isUpper.single())
        assertEquals(2L, snapshot.thresholds.single())
        assertEquals(7, snapshot.boolLits.single())
    }
}
