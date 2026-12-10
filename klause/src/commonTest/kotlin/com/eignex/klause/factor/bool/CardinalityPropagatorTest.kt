package com.eignex.klause.factor.bool

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PbAccumulator
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class CardinalityPropagatorTest {
    @Test
    fun `cardinality should select its reason by the signed count of a mixed polarity pivot`() {
        val positive = Lit.make(0, true)
        val negative = Lit.negate(positive)
        val factor = Cardinality(intArrayOf(positive, negative, negative, negative), min = 3, max = 3)
        val state = PropagationState(Problem(1, 0, emptyArray(), arrayOf(factor)), Assumptions.None)
        val reason = PbAccumulator()

        assertTrue((state.factorAt(0) as CardinalityPropagator).loadReason(reason, negative, state))

        assertEquals(bigIntOf(-2), reason.coefOf(0))
    }


    @Test
    fun `remapping a cardinality should preserve collapsed Boolean variables`() {
        val factor = Cardinality(intArrayOf(Lit.make(0, true), Lit.make(1, true)), min = 0, max = 1)

        val remapped = factor.remap(VarRemap(intArrayOf(0, 0), intArrayOf())) as Cardinality

        assertContentEquals(intArrayOf(Lit.make(0, true), Lit.make(0, true)), remapped.literals)
    }

    @Test
    fun `at-least boundary should force remaining unassigned to true`() {
        val problem = Problem(
            numBoolVars = 4,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(Cardinality(IntArray(4) { Lit.make(it, true) }, min = 2, max = 4)),
        )
        val session = PropagationSession(problem)
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertIs<PropagationResult.Implied>(session.pinBool(1, false))
        assertEquals(true, session.boolValue(2))
        assertEquals(true, session.boolValue(3))
    }
}
