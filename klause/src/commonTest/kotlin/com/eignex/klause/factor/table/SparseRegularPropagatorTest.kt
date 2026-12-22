package com.eignex.klause.factor.table

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SparseRegularPropagatorTest {
    @Test
    fun `sibling branches should restore both sparse reachability layers`() {
        val regular = SparseRegular(
            intArrayOf(0, 1), 4, intArrayOf(1, 1, 2, 3), longArrayOf(-2, 5, 5, -2),
            intArrayOf(2, 3, 4, 4), 1, intArrayOf(4),
        )
        val session = PropagationSession(Problem(0, 2, Array(2) { IntDomain(-2, 5) }, listOf(regular)))
        assertIs<PropagationResult.Implied>(session.pinInt(0, -2))
        assertEquals(IntDomain(5, 5), session.intDomain(1))

        session.popToLevel(0)
        assertIs<PropagationResult.Implied>(session.pinInt(1, -2))

        assertEquals(IntDomain(5, 5), session.intDomain(0))
    }
}
