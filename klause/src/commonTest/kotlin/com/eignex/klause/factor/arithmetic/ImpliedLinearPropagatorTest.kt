package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.pinBoolAsDecision
import com.eignex.klause.propagation.undoTo
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ImpliedLinearPropagatorTest {

    @Test
    fun `active guard should tighten integer bounds with valid lazy reasons for both polarities`() {
        for (positive in listOf(true, false)) {
            for (op in listOf(LinearOp.LE, LinearOp.GE, LinearOp.EQ, LinearOp.NE)) {
                val guard = Lit.make(0, positive)
                val problem = Problem(
                    1,
                    2,
                    arrayOf(IntDomain(0L, 6L), IntDomain(0L, 6L)),
                    arrayOf<Factor>(Linear.implied(guard, longArrayOf(2L, 1L), intArrayOf(0, 1), op, 4L)),
                )

                PropagationReasonOracle.assertReasonsImply(problem, "$op positive=$positive active") { state ->
                    state.pinBool(0, positive) && (op != LinearOp.NE || state.tightenIntMax(0, 0L))
                }
            }
        }
    }

    @Test
    fun `inactive guard should leave integer domains unconstrained`() {
        for (positive in listOf(true, false)) {
            for (op in listOf(LinearOp.LE, LinearOp.GE, LinearOp.EQ, LinearOp.NE)) {
                val guard = Lit.make(0, positive)
                val problem = Problem(
                    1,
                    1,
                    arrayOf(IntDomain(0L, 5L)),
                    arrayOf<Factor>(Linear.implied(guard, longArrayOf(1L), intArrayOf(0), op, 2L)),
                )
                val state = PropagationState(problem, Assumptions.None)
                assertIs<ImpliedLinearPropagator>(state.factorAt(0))
                assertTrue(state.pinBool(0, !positive))

                assertNull(state.runToFixpoint(allFactors = true))

                assertEquals(IntDomain(0L, 5L), state.intDomains[0])
            }
        }
    }

    @Test
    fun `always holding body should not pin an unassigned guard`() {
        for (positive in listOf(true, false)) {
            val guard = Lit.make(0, positive)
            val problem = Problem(
                1,
                1,
                arrayOf(IntDomain(0L, 2L)),
                arrayOf<Factor>(Linear.implied(guard, longArrayOf(1L), intArrayOf(0), LinearOp.LE, 5L)),
            )
            val state = PropagationState(problem, Assumptions.None)

            assertNull(state.runToFixpoint(allFactors = true))

            assertNull(state.boolValues[0])
        }
    }

    @Test
    fun `unsatisfiable body should falsify the guard with a sound reason`() {
        for (positive in listOf(true, false)) {
            for (op in listOf(LinearOp.LE, LinearOp.GE, LinearOp.EQ, LinearOp.NE)) {
                val guard = Lit.make(0, positive)
                val problem = Problem(
                    1,
                    2,
                    arrayOf(IntDomain(0L, 4L), IntDomain(0L, 4L)),
                    arrayOf<Factor>(Linear.implied(guard, longArrayOf(1L, 1L), intArrayOf(0, 1), op, 4L)),
                )

                PropagationReasonOracle.assertReasonsImply(problem, "$op positive=$positive falsify") { state ->
                    when (op) {
                        LinearOp.LE -> state.tightenIntMin(0, 3L) && state.tightenIntMin(1, 2L)
                        LinearOp.GE -> state.tightenIntMax(0, 1L) && state.tightenIntMax(1, 2L)
                        LinearOp.EQ -> state.tightenIntMin(0, 3L) && state.tightenIntMin(1, 2L)
                        LinearOp.NE -> state.tightenIntMin(0, 2L) && state.tightenIntMax(0, 2L) &&
                            state.tightenIntMin(1, 2L) && state.tightenIntMax(1, 2L)
                    }
                }
            }
        }
    }

    @Test
    fun `single variable equality hole should falsify an unassigned guard`() {
        val problem = Problem(
            1,
            1,
            arrayOf(IntDomain(0L, 4L)),
            arrayOf<Factor>(Linear.implied(Lit.make(0, true), longArrayOf(1L), intArrayOf(0), LinearOp.EQ, 2L)),
        )

        PropagationReasonOracle.assertReasonsImply(problem, "single eq hole") { state ->
            state.excludeIntValue(0, 2L)
        }
        val state = PropagationState(problem, Assumptions.None)
        assertTrue(state.excludeIntValue(0, 2L))
        assertNull(state.runToFixpoint(allFactors = true))
        assertEquals(false, state.boolValues[0])
    }

    @Test
    fun `binary equality fast path should tighten when active and falsify on mismatch`() {
        for (positive in listOf(true, false)) {
            val guard = Lit.make(0, positive)
            val problem = Problem(
                1,
                1,
                arrayOf(IntDomain(0L, 1L)),
                arrayOf<Factor>(Linear.implied(guard, longArrayOf(1L), intArrayOf(0), LinearOp.EQ, 1L)),
            )

            PropagationReasonOracle.assertReasonsImply(problem, "binary active $positive") { state ->
                state.pinBool(0, positive)
            }
            PropagationReasonOracle.assertReasonsImply(problem, "binary mismatch $positive") { state ->
                state.tightenIntMax(0, 0L)
            }
        }
    }

    @Test
    fun `active conflict should return a sound conflict reason and restore cleanly on undo`() {
        val guard = Lit.make(0, false)
        val problem = Problem(
            1,
            2,
            arrayOf(IntDomain(0L, 5L), IntDomain(0L, 5L)),
            arrayOf<Factor>(Linear.implied(guard, longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.LE, 3L)),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true
        val mark = state.mark()
        assertTrue(state.pinBoolAsDecision(0, false))
        assertTrue(state.tightenIntMin(0, 2L))
        assertTrue(state.tightenIntMin(1, 3L))

        val conflict = state.runToFixpoint(allFactors = true)

        assertNotNull(conflict)
        val reason = assertNotNull(state.factorAt(0).conflictReason(state, 0))
        assertTrue(Lit.make(0, true) in reason)
        state.undoTo(mark)
        assertNull(state.boolValues[0])
        assertEquals(IntDomain(0L, 5L), state.intDomains[0])
    }

    @Test
    fun `wide implied linear row should propagate when active and falsify guard when violated`() {
        val wideCoeff = BigFraction.ofLong(Long.MAX_VALUE) * BigFraction.ofLong(4L)
        val wideBound = wideCoeff * BigFraction.ofLong(2L)
        val factor = Linear.exact(
            refs = intArrayOf(Term.ofIntVar(0)),
            coefficients = listOf(wideCoeff),
            op = LinearOp.LE,
            rhs = wideBound,
            reification = Linear.Reification.IMPLIED,
            activatorLit = Lit.make(0, true),
        )
        val problem = Problem(1, 1, arrayOf(IntDomain(0L, 5L)), arrayOf<Factor>(factor))

        val activeState = PropagationState(problem, Assumptions.None)
        assertIs<WideImpliedLinearPropagator>(activeState.factorAt(0))
        assertTrue(activeState.pinBool(0, true))
        assertNull(activeState.runToFixpoint(allFactors = true))
        assertEquals(2L, activeState.intDomains[0].max)

        val falsifyState = PropagationState(problem, Assumptions.None)
        assertTrue(falsifyState.tightenIntMin(0, 3L))
        assertNull(falsifyState.runToFixpoint(allFactors = true))
        assertEquals(false, falsifyState.boolValues[0])

        val inactiveState = PropagationState(problem, Assumptions.None)
        assertTrue(inactiveState.pinBool(0, false))
        assertNull(inactiveState.runToFixpoint(allFactors = true))
        assertEquals(5L, inactiveState.intDomains[0].max)
    }

    @Test
    fun `empty violated implied row should falsify its guard`() {
        val guard = Lit.make(0, true)
        val factor = Linear.implied(guard, longArrayOf(1L, -1L), intArrayOf(0, 0), LinearOp.LE, -1L)
        val problem = Problem(1, 1, arrayOf(IntDomain(0L, 3L)), arrayOf<Factor>(factor))

        val state = PropagationState(problem, Assumptions.None)
        assertNull(state.runToFixpoint(allFactors = true))
        assertEquals(false, state.boolValues[0])

        val conflictState = PropagationState(problem, Assumptions.None)
        assertTrue(conflictState.pinBool(0, true))
        assertFalse(conflictState.factorAt(0).propagate(conflictState, 0))
        assertEquals(listOf(Lit.negate(guard)), conflictState.factorAt(0).conflictReason(conflictState, 0)?.toList())
    }
}
