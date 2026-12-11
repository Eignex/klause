package com.eignex.klause.lp.bounding

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class SparseSourceRowOverlapTest {
    @Test
    fun `a sparse suffix can recover the overlap limit at equality`() {
        val screen = SparseSourceRowOverlap(3)

        screen.include(row(10))
        screen.include(row(10))
        screen.include(row(4))

        assertTrue(screen.permitsDefault)
    }

    @Test
    fun `an unrecoverable dense prefix skips the remaining rows`() {
        val screen = SparseSourceRowOverlap(2)

        screen.include(row(11))
        screen.include(row(4))

        assertFalse(screen.permitsDefault)
        assertEquals(1, screen.inspectedRows)
    }

    private fun row(width: Int): Linear =
        Linear(IntArray(width) { 1 }, IntArray(width) { it }, LinearOp.GE, 1)
}
