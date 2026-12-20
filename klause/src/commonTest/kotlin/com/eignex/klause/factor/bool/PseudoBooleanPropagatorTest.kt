package com.eignex.klause.factor.bool

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.arithmetic.ReifiedPseudoBoolean
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PbAccumulator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.propagatorProjection
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.unaryMinus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class PseudoBooleanPropagatorTest {
    @Test
    fun `equality should select its reason by the signed weight of a mixed polarity pivot`() {
        val positive = Lit.make(0, true)
        val negative = Lit.negate(positive)
        val factor = PseudoBoolean(longArrayOf(1, 3), intArrayOf(positive, negative), PbOp.EQ, 3)
        val state = PropagationState(Problem(1, 0, emptyArray(), arrayOf(factor)), Assumptions.None)
        val reason = PbAccumulator()

        assertTrue((factor.propagatorProjection() as PseudoBooleanPropagator).loadReason(reason, negative, state))

        assertEquals(bigIntOf(-2), reason.coefOf(0))
    }

    @Test
    fun `signed word activity overflow should retain Boolean deductions`() {
        val factor = PseudoBoolean(longArrayOf(Long.MAX_VALUE, 1), IntArray(2) { Lit.make(it, true) },
            PbOp.LE, Long.MAX_VALUE)
        val problem = Problem(2, 0, emptyArray(), arrayOf(factor))
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0
        assertTrue(state.pinBool(0, true))

        assertTrue(state.factorAt(0).propagate(state, 0))

        assertEquals(false, state.boolValues[1])
    }

    @Test
    fun `minimum signed coefficient should retain its negated literal semantics`() {
        val factor = PseudoBoolean(longArrayOf(Long.MIN_VALUE), intArrayOf(Lit.make(0, false)),
            PbOp.EQ, Long.MIN_VALUE)
        val problem = Problem(1, 0, emptyArray(), arrayOf(factor))
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))

        assertEquals(false, state.boolValues[0])
    }

    @Test
    fun `wide cancelling aliases should refute an impossible equality without branching`() {
        val wide = parseBigInt("18446744073709551616")
        val factor = PseudoBoolean(arrayOf(wide, -wide), IntArray(2) { Lit.make(0, true) }, PbOp.EQ, bigIntOf(1))
        val problem = Problem(1, 0, emptyArray(), arrayOf(factor))
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        assertFalse(state.factorAt(0).propagate(state, 0))
    }

    @Test
    fun `wide reification should enforce each comparison in both indicator directions`() {
        val wide = parseBigInt("18446744073709551616")
        for (op in PbOp.entries) {
            for (indicator in listOf(false, true)) {
                val bound = if (op == PbOp.LE) BIG_ZERO else wide
                val factor = ReifiedPseudoBoolean(0, arrayOf(wide), intArrayOf(Lit.make(1, true)), op, bound)
                val problem = Problem(2, 0, emptyArray(), arrayOf(factor))
                val state = PropagationState(problem, Assumptions.None)
                state.currentFactor = 0
                assertTrue(state.pinBool(0, indicator))

                assertTrue(state.factorAt(0).propagate(state, 0))

                assertEquals(if (op == PbOp.LE) !indicator else indicator, state.boolValues[1], "$op $indicator")
            }
        }
    }

    @Test
    fun `wide reified deductions should retain entailed source Boolean reasons`() {
        val wide = parseBigInt("18446744073709551616")
        val literals = intArrayOf(Lit.make(1, true), Lit.make(2, false), Lit.make(3, true))
        for (op in PbOp.entries) {
            val factor = ReifiedPseudoBoolean(0, arrayOf(wide, -wide, wide), literals, op, BIG_ZERO)
            val problem = Problem(4, 0, emptyArray(), arrayOf(factor))

            val deduction = PropagationReasonOracle.assertReasonsImply(problem, "wide-pb-$op-deduction") { state ->
                when (op) {
                    PbOp.LE, PbOp.EQ -> state.pinBool(0, true) && state.pinBool(1, true)
                    PbOp.GE -> state.pinBool(0, true) && state.pinBool(1, false) && state.pinBool(2, false)
                }
            }
            assertEquals(Outcome.DEDUCTION, deduction, "$op deduction")

            val conflict = PropagationReasonOracle.assertReasonsImply(problem, "wide-pb-$op-conflict") { state ->
                when (op) {
                    PbOp.LE, PbOp.EQ -> state.pinBool(0, true) && state.pinBool(1, true) && state.pinBool(2, true)
                    PbOp.GE ->
                        state.pinBool(0, true) && state.pinBool(1, false) &&
                            state.pinBool(2, false) && state.pinBool(3, false)
                }
            }
            assertEquals(Outcome.CONFLICT, conflict, "$op conflict")
        }
    }

    @Test
    fun `pseudo boolean propagation and conflicts should omit harmless-side literals and lift slack`() {
        // 3*(~b0) + 4*(~b1) + 2*(~b2) + 5*(~b3) >= 8  (i.e. 3*b0 + 4*b1 + 2*b2 + 5*b3 <= 6)
        val lits = IntArray(4) { Lit.make(it, false) }
        val factor = PseudoBoolean(longArrayOf(3L, 4L, 2L, 5L), lits, PbOp.GE, 8L)
        val problem = Problem(4, 0, emptyArray(), arrayOf(factor))
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0
        // b0 = false (harmless, helps GE), b1 = true (level 1, weight 4), b2 = true (level 2, weight 2).
        // sumHi = 3 + 0 + 0 + 5 = 8 >= 8 (consistent); otherHi for b3 = 3 < 8 (slack = 4);
        // lifting highest-level b2 (weight 2 <= 4) leaves only b1 (otherHi = 3 + 2 = 5 < 8).
        state.currentLevel = 1
        assertTrue(state.pinBool(0, false))
        assertTrue(state.pinBool(1, true))
        state.currentLevel = 2
        assertTrue(state.pinBool(2, true))

        assertTrue(state.factorAt(0).propagate(state, 0))

        assertEquals(false, state.boolValues[3])
        val reason = state.boolAntecedentsAt(3)?.toList().orEmpty()
        assertEquals(listOf(Lit.make(1, false)), reason)
    }

    @Test
    fun `pseudo boolean conflict reasons should be directional and slack lifted`() {
        // 3*b0 + 4*b1 + 2*b2 + 5*b3 <= 4
        val lits = IntArray(4) { Lit.make(it, true) }
        val factor = PseudoBoolean(longArrayOf(3L, 4L, 2L, 5L), lits, PbOp.LE, 4L)
        val problem = Problem(4, 0, emptyArray(), arrayOf(factor))
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0
        state.currentLevel = 1
        assertTrue(state.pinBool(0, false))
        assertTrue(state.pinBool(3, true))
        state.currentLevel = 2
        assertTrue(state.pinBool(2, true))

        assertFalse(state.factorAt(0).propagate(state, 0))

        // sumLo = 5 + 2 = 7 > 4 (slack = 2); b0=false is harmless, b2=true (level 2, weight 2 <= slack) lifts out.
        val conflict = state.factorAt(0).conflictReason(state, 0)?.toList().orEmpty()
        assertEquals(listOf(Lit.make(3, false)), conflict)
    }

    @Test
    fun `directional lifted pseudo boolean reasons should remain entailed across signs and operators`() {
        val coeffs = longArrayOf(4L, -3L, 2L, -5L, 1L)
        val distinctLits = intArrayOf(
            Lit.make(0, true), Lit.make(1, false), Lit.make(2, true), Lit.make(3, false), Lit.make(4, true),
        )
        for (op in PbOp.entries) {
            val problem = Problem(5, 0, emptyArray(), arrayOf(PseudoBoolean(coeffs, distinctLits, op, 2L)))

            val deduction = PropagationReasonOracle.assertReasonsImply(problem, "pb-lifted-$op-deduction") { state ->
                when (op) {
                    PbOp.LE, PbOp.EQ -> {
                        if (!state.pinBool(0, true)) return@assertReasonsImply false
                        state.currentLevel = 2
                        state.pinBool(1, true) && state.pinBool(2, true)
                    }
                    PbOp.GE -> {
                        if (!state.pinBool(1, false)) return@assertReasonsImply false
                        state.currentLevel = 2
                        state.pinBool(2, false) && state.pinBool(3, true) && state.pinBool(4, true)
                    }
                }
            }
            assertEquals(Outcome.DEDUCTION, deduction, "$op deduction")

            val conflict = PropagationReasonOracle.assertReasonsImply(problem, "pb-lifted-$op-conflict") { state ->
                when (op) {
                    PbOp.LE, PbOp.EQ -> {
                        if (!state.pinBool(0, true)) return@assertReasonsImply false
                        state.currentLevel = 2
                        state.pinBool(1, true) && state.pinBool(3, true)
                    }
                    PbOp.GE -> {
                        if (!state.pinBool(3, false)) return@assertReasonsImply false
                        state.currentLevel = 2
                        state.pinBool(1, false)
                    }
                }
            }
            assertEquals(Outcome.CONFLICT, conflict, "$op conflict")
        }

        val aliasedLits = intArrayOf(
            Lit.make(0, true), Lit.make(1, false), Lit.make(2, true), Lit.make(3, false), Lit.make(0, false),
        )
        val aliasedProblem = Problem(4, 0, emptyArray(), arrayOf(PseudoBoolean(coeffs, aliasedLits, PbOp.LE, 2L)))
        val aliasedDeduction = PropagationReasonOracle.assertReasonsImply(
            aliasedProblem, "pb-lifted-aliased-deduction",
        ) { state ->
            if (!state.pinBool(0, true)) return@assertReasonsImply false
            state.currentLevel = 2
            state.pinBool(1, true) && state.pinBool(2, true)
        }
        assertEquals(Outcome.DEDUCTION, aliasedDeduction)

        val aliasedConflict = PropagationReasonOracle.assertReasonsImply(
            aliasedProblem, "pb-lifted-aliased-conflict",
        ) { state ->
            if (!state.pinBool(0, true)) return@assertReasonsImply false
            state.currentLevel = 2
            state.pinBool(1, true) && state.pinBool(3, true)
        }
        assertEquals(Outcome.CONFLICT, aliasedConflict)
    }
}
