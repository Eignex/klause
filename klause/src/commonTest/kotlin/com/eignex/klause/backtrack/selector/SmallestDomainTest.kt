package com.eignex.klause.backtrack.selector

import com.eignex.klause.intColumns
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals

class SmallestDomainTest {

    @Test
    fun `smallest domain should discriminate between wide domains past int saturation`() {
        val problem = intColumns(IntDomain(0, 6_000_000_000L), IntDomain(0, 5_000_000_000L))
        val session = PropagationSession(problem)
        assertEquals(VarRef.IntVar(1), SmallestDomain.pick(session, Random(1)))
        assertEquals(VarRef.IntVar(0), LargestDomain.pick(session, Random(1)))
    }

    @Test
    fun `first-fail should order a column whose span exceeds a Long`() {
        val problem = intColumns(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE), IntDomain(0, 9))
        val session = PropagationSession(problem)

        assertEquals(VarRef.IntVar(1), SmallestDomain.pick(session, Random(1)))
        assertEquals(VarRef.IntVar(0), LargestDomain.pick(session, Random(1)))
    }
}
