package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.internals.CountedLiterals
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull

class ReifiedCardinalityPropagatorTest {

    @Test
    fun `reified cardinality deductions should be implied by their reasons with the indicator on variable zero`() {
        val problem = Problem(
            numBoolVars = 5,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(
                ReifiedCardinality(
                    auxBoolVar = 0,
                    literals = intArrayOf(
                        Lit.make(1, true),
                        Lit.make(2, false),
                        Lit.make(3, true),
                        Lit.make(4, false),
                    ),
                    min = 1,
                    max = 2,
                ),
            ),
        )
        val deduction = PropagationReasonOracle.assertReasonsImply(problem, "reified-card-deduction") { state ->
            state.pinBool(0, true) && state.pinBool(1, true) && state.pinBool(2, false)
        }
        assertEquals(Outcome.DEDUCTION, deduction)

        val conflict = PropagationReasonOracle.assertReasonsImply(problem, "reified-card-conflict") { state ->
            state.pinBool(0, true) && state.pinBool(1, true) && state.pinBool(2, false) && state.pinBool(3, true)
        }
        assertEquals(Outcome.CONFLICT, conflict)
    }

    @Test
    fun `false aux should conflict with a body that must hold`() {
        val problem = Problem(
            numBoolVars = 3,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(
                Clause(intArrayOf(Lit.make(0, true))),
                Clause(intArrayOf(Lit.make(1, true))),
                ReifiedCardinality(
                    auxBoolVar = 2,
                    literals = intArrayOf(Lit.make(0, true), Lit.make(1, true)),
                    min = 1,
                    max = 2,
                ),
            ),
        )
        val session = PropagationSession(problem)
        val r = session.pinBool(2, false)
        assertIs<PropagationResult.Unsat>(r)
    }

    @Test
    fun `a false at least one selector alone explains the remaining pins`() {
        val selector = Lit.make(0, true)
        val previouslyFalse = Lit.make(1, true)
        val pending = Lit.make(2, false)
        val row = ReifiedCardinality(0, intArrayOf(previouslyFalse, pending), min = 1, max = 2)
        val session = PropagationSession(Problem(3, 0, emptyArray(), listOf(row)))
        session.pinBool(1, false)

        assertIs<PropagationResult.Implied>(session.pinBool(0, false))

        assertEquals(true, session.boolValue(2))
        assertContentEquals(intArrayOf(selector), session.explanationState.boolAntecedentsAt(2))
    }

    @Test
    fun `a false selector cites each true input once through retraction`() {
        val selector = Lit.make(0, true)
        val positive = Lit.make(1, true)
        val negative = Lit.negate(positive)
        val literals = intArrayOf(positive, negative, Lit.negate(selector), positive, negative, Lit.make(2, true),
            Lit.make(3, false), Lit.make(4, true))
        val row = ReifiedCardinality(0, literals, min = 4, max = literals.size)
        val session = PropagationSession(Problem(5, 0, emptyArray(), listOf(row)))
        session.pinBool(2, false)
        val baseline = session.decisionLevel
        val state = session.explanationState

        session.pinBool(1, false)
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))
        assertEquals(true, session.boolValue(3))
        val firstReason = state.boolAntecedentsAt(3)
        session.popToLevel(baseline)
        assertNull(session.boolValue(3))
        session.pinBool(1, true)
        assertIs<PropagationResult.Implied>(session.pinBool(0, false))

        assertContentEquals(intArrayOf(selector, positive), firstReason)
        assertContentEquals(intArrayOf(selector, negative), state.boolAntecedentsAt(3))
    }

    @Test
    fun `a bounded false selector keeps premises that rule out the upper branch`() {
        val selector = Lit.make(0, true)
        val trueInput = Lit.make(1, true)
        val falseInput = Lit.make(2, true)
        val literals = intArrayOf(trueInput, falseInput, Lit.make(3, true), Lit.make(4, false))
        val row = ReifiedCardinality(0, literals, min = 2, max = 3)
        val session = PropagationSession(Problem(5, 0, emptyArray(), listOf(row)))
        session.pinBool(1, true)
        session.pinBool(2, false)

        assertIs<PropagationResult.Implied>(session.pinBool(0, false))

        assertEquals(false, session.boolValue(3))
        assertContentEquals(intArrayOf(selector, Lit.negate(trueInput), falseInput),
            session.explanationState.boolAntecedentsAt(3))
    }

    @Test
    fun `weighted reified cardinality deductions are implied by their reasons above 65536`() {
        val aux = 0
        val terms = CountedLiterals.ofWeighted(
            literals = intArrayOf(Lit.make(0, false), Lit.make(1, true), Lit.make(2, true), Lit.make(3, false)),
            weights = longArrayOf(10_000L, 50_000L, 25_000L, 15_000L),
            count = 100_000,
        )
        val factor = ReifiedCardinality(aux, terms, min = 30_000, max = 70_000)
        val problem =
            Problem(numBoolVars = 4, numIntVars = 0, intDomains = emptyArray(), factors = arrayOf<Factor>(factor))
        val deduction = PropagationReasonOracle.assertReasonsImply(
            problem,
            "weighted-reified-card-deduction",
        ) { state ->
            state.pinBool(0, true) && state.pinBool(2, true)
        }
        assertEquals(Outcome.DEDUCTION, deduction)

        val conflict = PropagationReasonOracle.assertReasonsImply(
            problem,
            "weighted-reified-card-conflict",
        ) { state ->
            state.pinBool(0, true) && state.pinBool(1, true) && state.pinBool(2, true)
        }
        assertEquals(Outcome.CONFLICT, conflict)
    }
}
