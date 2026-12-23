package com.eignex.klause.lp.lattice

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class DoubleBoundedReductionTest {

    @Test
    fun `reduction should preserve every source activity through recovery`() {
        val original = listOf(
            row(longArrayOf(2, 3), -100, 100),
            row(longArrayOf(1, -1), -100, 100),
        )
        val reduced = assertNotNull(doubleBoundedReduction(original, 2))
        val y = arrayOf(bigIntOf(-3), bigIntOf(4))
        val x = reduced.transform.recover(y)

        for (index in original.indices) {
            val sourceActivity = activity(original[index], x)
            val transformedActivity = activity(reduced.rows[index], y)
            assertEquals(sourceActivity, transformedActivity)
            assertTrue(sourceActivity >= checkNotNull(original[index].lower) &&
                sourceActivity <= checkNotNull(original[index].upper))
        }
    }

    @Test
    fun `cancelled reduction should not return a partial transform`() {
        assertNull(doubleBoundedReduction(listOf(row(longArrayOf(1, 1), 0, 2)), 2, ExecutionControl { true }))
    }

    @Test
    fun `a transformed row should retain both exact sides`() {
        val source = row(longArrayOf(2L, 3L), -9L, 14L)

        val result = assertNotNull(doubleBoundedReduction(listOf(source), 2)).rows.single()

        assertEquals(source.lower to source.upper, result.lower to result.upper)
    }

    private fun row(coefficients: LongArray, lower: Long, upper: Long): SparseIntRow =
        sparseIntRow(coefficients.indices.associateWith { bigIntOf(coefficients[it]) })
            .withInterval(bigIntOf(lower), bigIntOf(upper))

    private fun activity(row: SparseIntRow, values: Array<BigInt>): BigInt {
        var sum = BIG_ZERO
        for (index in row.index.indices) sum += row.value[index] * values[row.index[index]]
        return sum
    }
}
