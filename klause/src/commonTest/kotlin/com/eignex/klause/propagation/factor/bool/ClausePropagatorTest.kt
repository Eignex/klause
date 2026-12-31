package com.eignex.klause.propagation.factor.bool

import com.eignex.klause.boolProblem
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class ClausePropagatorTest {

    @Test
    fun `clause with two of three literals false should force the last to true`() {
        val problem = boolProblem(3, Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true), Lit.make(2, true))))
        val session = PropagationSession(problem)
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        assertEquals(true, session.boolValue(2))
    }
}
