package com.eignex.klause.propagation

import com.eignex.klause.util.ContiguousColumnPromotion
import kotlin.test.Test
import kotlin.test.assertSame

class NativeBoolAntecedentsTest {
    @Test
    fun `contiguous storage preserves the assigned antecedent reference`() {
        val column = NativeBoolAntecedents(257, ContiguousColumnPromotion { true })
        val reason = intArrayOf(3, 5)
        column[0] = reason

        column[256] = intArrayOf(7)

        assertSame(reason, column[0])
    }
}
