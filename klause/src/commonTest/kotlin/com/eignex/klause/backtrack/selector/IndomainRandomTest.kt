package com.eignex.klause.backtrack.selector

import com.eignex.klause.intColumns
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.VarRef
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertTrue

class IndomainRandomTest {

    @Test
    fun `random head on a non-enumerable domain should be drawn from the full bounds`() {
        val problem = intColumns(IntDomain(Long.MIN_VALUE, Long.MAX_VALUE))
        val session = PropagationSession(problem)
        // Positional sampling could only ever reach [MIN, MIN + 2^31); over a handful of draws a
        // bounds-uniform head lands outside that window with overwhelming probability.
        val rng = Random(7)
        val heads = List(8) { IndomainRandom.values(session, VarRef.IntVar(0), rng).first() }
        assertTrue(heads.any { it > Long.MIN_VALUE + Int.MAX_VALUE.toLong() })
    }
}
