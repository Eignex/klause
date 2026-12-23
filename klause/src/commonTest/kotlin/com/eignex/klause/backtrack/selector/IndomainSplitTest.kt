package com.eignex.klause.backtrack.selector

import com.eignex.klause.intColumns
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals

class IndomainSplitTest {

    private val rng = Random(1)

    @Test
    fun `indomain split midpoint should not overflow on a full long span`() {
        val problem = intColumns(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE))
        val session = PropagationSession(problem)
        assertEquals(-1L, IndomainSplit.values(session, VarRef.IntVar(0), rng).first())
    }

    @Test
    fun `indomain split should take the floor midpoint on negative bounds`() {
        val problem = intColumns(IntDomain(-9, -4))
        val session = PropagationSession(problem)
        assertEquals(-7L, IndomainSplit.values(session, VarRef.IntVar(0), rng).first())
    }
}
