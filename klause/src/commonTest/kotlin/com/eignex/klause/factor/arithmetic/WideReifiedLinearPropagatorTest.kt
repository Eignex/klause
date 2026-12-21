package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.undoTo
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class WideReifiedLinearPropagatorTest {

    private val w = parseBigInt("18446744073709551616")

    private fun problem(factor: Factor, xHi: Long = 5, yHi: Long = 5) = Problem(
        numBoolVars = 1,
        numIntVars = 2,
        intDomains = arrayOf(IntDomain(0, xHi), IntDomain(0, yHi)),
        factors = arrayOf(factor),
    )

    @Test
    fun `incremental wide reification should follow interior target membership through rollback`() {
        for (op in listOf(LinearOp.EQ, LinearOp.NE)) {
            for (coefficient in listOf(w, -w)) {
                val problem = problem(
                    Linear.reified(
                        Lit.make(0, true),
                        intArrayOf(0),
                        arrayOf(coefficient),
                        op,
                        coefficient * bigIntOf(2L),
                    ),
                    xHi = 4L,
                    yHi = 0L,
                )
                val state = PropagationState(problem, Assumptions.None)
                state.undoLogging = true
                assertNull(state.runToFixpoint(allFactors = true))
                val root = state.mark()
                state.currentLevel = 1
                assertTrue(state.excludeIntValue(0, 1L))
                assertNull(state.runToFixpoint(allFactors = false))
                assertNull(state.boolValues[0])

                assertTrue(state.excludeIntValue(0, 2L))
                assertNull(state.runToFixpoint(allFactors = false))

                assertEquals(op == LinearOp.NE, state.boolValues[0])
                assertEquals(0L, state.intDomains[0].min)
                assertEquals(4L, state.intDomains[0].max)
                assertEquals(listOf(Lit.make(state.atomVarEq(0, 2L), true)), state.boolAntecedents[0]?.toList())
                state.undoTo(root)
                assertNull(state.boolValues[0])
                assertTrue(2L in state.intDomains[0])
                state.currentLevel = 1
                assertTrue(state.tightenIntMin(0, 2L))
                assertTrue(state.tightenIntMax(0, 2L))
                assertNull(state.runToFixpoint(allFactors = false))
                assertEquals(op == LinearOp.EQ, state.boolValues[0])
            }
        }
    }

    @Test
    fun `nonintegral wide single term targets should decide both reification polarities`() {
        for (op in listOf(LinearOp.EQ, LinearOp.NE)) {
            val factor = Linear.reified(Lit.make(0, true), intArrayOf(0), arrayOf(w), op, w * bigIntOf(2L) + BIG_ONE)
            val session = PropagationSession(problem(factor, xHi = 4L, yHi = 0L))

            assertEquals(op == LinearOp.NE, session.boolValue(0))
        }
    }

    @Test
    fun `wide reified linear deductions should be implied by their reasons under carved holes`() {
        for (op in LinearOp.entries) {
            val factor = Linear.reified(Lit.make(0, true), intArrayOf(0, 1, 2), arrayOf(w, -w, w), op, w)
            val problem = Problem(1, 3, Array(3) { IntDomain(0, 3) }, listOf(factor))
            fun check(expected: Outcome, f: PropagationState.() -> Boolean) {
                val res = PropagationReasonOracle.assertReasonsImply(problem, "wide-reified-$op-$expected") { state ->
                    state.pinBool(0, true) && state.f()
                }
                assertEquals(expected, res, "$op $expected")
            }
            fun ded(f: PropagationState.() -> Boolean) = check(Outcome.DEDUCTION, f)
            fun con(f: PropagationState.() -> Boolean) = check(Outcome.CONFLICT, f)
            when (op) {
                LinearOp.LE, LinearOp.EQ -> {
                    ded { tightenIntMin(0, 2L) && excludeIntValue(1, 2L) && tightenIntMax(2, 1L) }
                    con { tightenIntMin(0, 2L) && tightenIntMax(1, 0L) && excludeIntValue(2, 1L) }
                }
                LinearOp.GE -> {
                    ded { tightenIntMax(0, 1L) && excludeIntValue(1, 2L) && tightenIntMax(2, 1L) }
                    con { tightenIntMax(0, 0L) && tightenIntMin(1, 1L) && tightenIntMax(2, 0L) }
                }
                LinearOp.NE -> {
                    ded { setInt(0, 2L) && setInt(1, 1L) && excludeIntValue(2, 2L) }
                    con { setInt(0, 2L) && setInt(1, 1L) && setInt(2, 0L) }
                }
            }
        }
    }
}
