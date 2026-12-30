package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.pinBoolAsDecision
import com.eignex.klause.propagation.propagate
import com.eignex.klause.propagation.propagatorProjection
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solution.Assumptions
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ReifiedLinearPropagatorTest {
    @Test
    fun `signed limit comparisons derive the indicator from exact activity`() {
        val edge = 1L shl 62
        for ((op, bound, domain) in listOf(
            Triple(LinearOp.LE, Long.MAX_VALUE, IntDomain(edge, edge + 1L)),
            Triple(LinearOp.GE, Long.MIN_VALUE, IntDomain(-edge - 2L, -edge - 1L)),
        )) {
            val problem = intProblem(
                arrayOf(domain),
                Linear.reified(Lit.make(0, true), longArrayOf(2L), intArrayOf(0), op, bound),
                numBoolVars = 1,
            )

            val session = PropagationSession(problem)

            assertEquals(false, session.boolValue(0))
        }
    }

    @Test
    fun `a fixed binary integer should imply its equality indicator with a valid bound reason`() {
        for (op in listOf(LinearOp.EQ, LinearOp.NE)) {
            for (target in listOf(0L, 1L)) {
                for (value in listOf(0L, 1L)) {
                    val problem = intProblem(
                        arrayOf(IntDomain(0L, 1L)),
                        Linear.reified(Lit.make(0, true), longArrayOf(1L), intArrayOf(0), op, target),
                        numBoolVars = 1,
                    )

                    val outcome = PropagationReasonOracle.assertReasonsImply(problem, "$op $target $value") { state ->
                        if (value == 1L) state.tightenIntMin(0, value) else state.tightenIntMax(0, value)
                    }

                    assertEquals(Outcome.DEDUCTION, outcome)
                }
            }
        }
    }

    @Test
    fun `binary equality channels should imply the integer value for either indicator polarity`() {
        for (op in listOf(LinearOp.EQ, LinearOp.NE)) {
            for (target in listOf(0L, 1L)) {
                for (indicator in listOf(false, true)) {
                    val problem = intProblem(
                        arrayOf(IntDomain(0L, 1L)),
                        Linear.reified(Lit.make(0, true), longArrayOf(-2L), intArrayOf(0), op, -2L * target),
                        numBoolVars = 1,
                    )

                    val outcome = PropagationReasonOracle.assertReasonsImply(problem, "$op $target $indicator") {
                        it.pinBool(0, indicator)
                    }

                    assertEquals(Outcome.DEDUCTION, outcome)
                }
            }
        }
    }

    @Test
    fun `a negated equality over a wider domain should retain values outside the binary interval`() {
        val problem = intProblem(
            arrayOf(IntDomain(0L, 2L)),
            Linear.reified(Lit.make(0, true), longArrayOf(1L), intArrayOf(0), LinearOp.EQ, 1L),
            numBoolVars = 1,
        )
        val state = PropagationState(problem, Assumptions.None)
        assertTrue(state.pinBool(0, false))

        assertNull(state.runToFixpoint(allFactors = true))

        assertEquals(listOf(0L, 2L), (0L..2L).filter { it in state.intDomains[0] })
    }

    @Test
    fun `single sided indicator reasons should imply the pin for signed rows`() {
        for (op in listOf(LinearOp.LE, LinearOp.GE, LinearOp.EQ, LinearOp.NE)) {
            for (coefficient in listOf(-1L, 1L)) {
                val problem = intProblem(
                    arrayOf(IntDomain(0L, 3L), IntDomain(0L, 3L)),
                    Linear.reified(
                        Lit.make(0, true),
                        longArrayOf(coefficient, coefficient),
                        intArrayOf(0, 1),
                        op,
                        3L * coefficient,
                    ),
                    numBoolVars = 1,
                )

                val outcome = PropagationReasonOracle.assertReasonsImply(problem, "$op $coefficient") { state ->
                    state.tightenIntMin(0, 2L) && state.tightenIntMin(1, 2L)
                }

                assertEquals(Outcome.DEDUCTION, outcome)
            }
        }
    }

    @Test
    fun `settled inequality indicator reasons should cite the bounds at the pin through rollback`() {
        for (value in listOf(false, true)) {
            val problem = intProblem(
                arrayOf(IntDomain(0L, 10L)),
                Linear.reified(Lit.make(0, true), longArrayOf(1L), intArrayOf(0), LinearOp.LE, 5L),
                numBoolVars = 1,
            )
            val state = recordingState(problem)
            assertNull(state.runToFixpoint(allFactors = true))
            val root = state.mark()
            state.currentLevel = 1
            if (value) assertTrue(state.tightenIntMax(0, 5L)) else assertTrue(state.tightenIntMin(0, 6L))
            assertNull(state.runToFixpoint(allFactors = false))
            val reason = state.booleanReasons.antecedentsAt(0)
            state.currentLevel = 2
            if (value) assertTrue(state.tightenIntMax(0, 3L)) else assertTrue(state.tightenIntMin(0, 8L))

            val explained = state.reasonOf(reason)

            val atom = if (value) state.atomVarLe(0, 5L) else state.atomVarGe(0, 6L)
            assertEquals(value, state.boolValues[0])
            assertEquals(listOf(Lit.make(atom, false)), explained?.toList())
            state.undoTo(root)
            assertNull(state.boolValues[0])
            state.currentLevel = 1
            if (value) assertTrue(state.tightenIntMin(0, 6L)) else assertTrue(state.tightenIntMax(0, 5L))
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(!value, state.boolValues[0])
            val siblingAtom = if (value) state.atomVarGe(0, 6L) else state.atomVarLe(0, 5L)
            val siblingReason = state.reasonOf(state.booleanReasons.antecedentsAt(0))
            assertEquals(listOf(Lit.make(siblingAtom, false)), siblingReason?.toList())
        }
    }

    @Test
    fun `incremental reification should follow interior target membership through rollback`() {
        for (op in listOf(LinearOp.EQ, LinearOp.NE)) {
            for (target in listOf(2L, Int.MAX_VALUE.toLong() + 1L)) {
                val problem = intProblem(
                    arrayOf(IntDomain(target - 2L, target + 2L)),
                    Linear.reified(Lit.make(0, true), longArrayOf(1L), intArrayOf(0), op, target),
                    numBoolVars = 1,
                )
                val state = recordingState(problem)
                assertNull(state.runToFixpoint(allFactors = true))
                val root = state.mark()
                state.currentLevel = 1
                assertTrue(state.excludeIntValue(0, target - 1L))
                assertNull(state.runToFixpoint(allFactors = false))
                assertNull(state.boolValues[0])

                assertTrue(state.excludeIntValue(0, target))
                assertNull(state.runToFixpoint(allFactors = false))

                assertEquals(op == LinearOp.NE, state.boolValues[0])
                assertEquals(target - 2L, state.intDomains[0].min)
                assertEquals(target + 2L, state.intDomains[0].max)
                assertEquals(
                    listOf(Lit.make(state.atomVarEq(0, target), true)),
                    state.booleanReasons.antecedentsAt(0)?.toList(),
                )
                state.undoTo(root)
                assertNull(state.boolValues[0])
                assertTrue(target in state.intDomains[0])
                state.currentLevel = 1
                assertTrue(state.tightenIntMin(0, target))
                assertTrue(state.tightenIntMax(0, target))
                assertNull(state.runToFixpoint(allFactors = false))
                assertEquals(op == LinearOp.EQ, state.boolValues[0])
            }
        }
    }

    @Test
    fun `nonintegral single term targets should decide both reification polarities`() {
        for (op in listOf(LinearOp.EQ, LinearOp.NE)) {
            for (coefficient in listOf(2L, -2L)) {
                val bound = if (coefficient > 0L) 1L else -1L
                val session = PropagationSession(
                    intProblem(
                        arrayOf(IntDomain(0L, 2L)),
                        Linear.reified(Lit.make(0, true), longArrayOf(coefficient), intArrayOf(0), op, bound),
                        numBoolVars = 1,
                    ),
                )

                assertEquals(op == LinearOp.NE, session.boolValue(0))
            }
        }
    }

    @Test
    fun `compact and wide reified linear deductions should be implied by their reasons under carved holes`() {
        val aux = Lit.make(0, true)
        val variables = intArrayOf(0, 1, 2)
        for (op in LinearOp.entries) {
            for ((label, factor) in listOf(
                "reified-lin" to Linear.reified(aux, intArrayOf(1, -1, 1), variables, op, 1),
                "wide-reified" to
                    Linear.reified(aux, variables, arrayOf(wideUnit, -wideUnit, wideUnit), op, wideUnit),
            )) {
                val problem = Problem(1, 3, Array(3) { IntDomain(0, 3) }, listOf(factor))
                fun check(expected: Outcome, f: PropagationState.() -> Boolean) {
                    val res = PropagationReasonOracle.assertReasonsImply(problem, "$label-$op-$expected") { state ->
                        state.pinBool(0, true) && state.f()
                    }
                    assertEquals(expected, res, "$label $op $expected")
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

    @Test
    fun `body conflict reason should be false and contain the indicator literal`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 9)),
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 5),
            numBoolVars = 1,
        )
        val state = recordingState(problem, level = 1)
        state.pinBoolAsDecision(0, true)
        assertTrue(state.tightenIntMax(0, 4))
        assertFalse(PropagationProblem(problem).propagators[0].propagate(state, 0))

        val reason = assertNotNull(PropagationProblem(problem).propagators[0].conflictReason(state, 0))

        assertTrue(reason.isNotEmpty() && reason.all { state.litFalse(it) })
        assertTrue(Lit.make(0, false) in reason)
    }

    @Test
    fun `equality reification conflict reason should be sound over a search-time hole`() {
        val problem = Problem(1, 1, arrayOf(IntDomain(0, 3)), arrayOf())
        val state = recordingState(problem, level = 1)
        check(state.pinBool(0, true))
        state.currentLevel = 2
        check(state.excludeIntValue(0, 2, null))
        val reif = Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.EQ, 2)

        val reason = assertNotNull(reif.propagatorProjection().conflictReason(state, 0))

        assertTrue(reason.any { lit -> holdsAtAuxTrueXTwo(state, lit) == Lit.isPositive(lit) })
    }

    private fun holdsAtAuxTrueXTwo(state: PropagationState, lit: Int): Boolean {
        val atom = Lit.variable(lit) - state.problem.numBoolVars
        if (atom < 0) return true
        return when (state.atoms.kind[atom]) {
            AtomKind.GE -> 2 >= state.atoms.threshold[atom]
            AtomKind.LE -> 2 <= state.atoms.threshold[atom]
            AtomKind.EQ -> 2L == state.atoms.threshold[atom]
        }
    }

    private fun wideProblem(factor: Factor, xHi: Long = 5, yHi: Long = 5) = intProblem(
        arrayOf(IntDomain(0, xHi), IntDomain(0, yHi)),
        factor,
        numBoolVars = 1,
    )

    @Test
    fun `incremental wide reification should follow interior target membership through rollback`() {
        for (op in listOf(LinearOp.EQ, LinearOp.NE)) {
            for (coefficient in listOf(wideUnit, -wideUnit)) {
                val problem = wideProblem(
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
                val state = recordingState(problem)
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
                assertEquals(
                    listOf(Lit.make(state.atomVarEq(0, 2L), true)),
                    state.booleanReasons.antecedentsAt(0)?.toList(),
                )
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
            val factor = Linear.reified(
                Lit.make(0, true),
                intArrayOf(0),
                arrayOf(wideUnit),
                op,
                wideUnit * bigIntOf(2L) + BIG_ONE,
            )
            val session = PropagationSession(wideProblem(factor, xHi = 4L, yHi = 0L))

            assertEquals(op == LinearOp.NE, session.boolValue(0))
        }
    }

    // Runs [check] on `x - y` and `x + y` equalities and disequalities over `[0, 4]`, reified by Boolean 0.
    private fun forEachReifiedPairEquality(check: (op: LinearOp, bound: Int, problem: Problem) -> Unit) {
        for (op in listOf(LinearOp.EQ, LinearOp.NE)) {
            for ((coeffs, bound) in listOf(intArrayOf(1, -1) to 0, intArrayOf(1, 1) to 4)) {
                val problem = intProblem(
                    arrayOf(IntDomain(0L, 4L), IntDomain(0L, 4L)),
                    Linear.reified(Lit.make(0, true), coeffs, intArrayOf(0, 1), op, bound),
                    numBoolVars = 1,
                )
                check(op, bound, problem)
            }
        }
    }

    @Test
    fun `two variable reified equality should explain settling its indicator on hole disjoint domains`() {
        forEachReifiedPairEquality { op, bound, problem ->
            assertEquals(
                Outcome.DEDUCTION,
                PropagationReasonOracle.assertReasonsImply(problem, "reif $op $bound hole disjoint") { state ->
                    state.tightenIntMin(0, 1L) && state.tightenIntMax(0, 3L) &&
                        state.excludeIntValue(0, 2L) &&
                        state.tightenIntMin(1, 2L) && state.tightenIntMax(1, 2L)
                },
            )
        }
    }

    @Test
    fun `active two variable reified equality should explain the holes it mirrors`() {
        forEachReifiedPairEquality { op, bound, problem ->
            assertEquals(
                Outcome.DEDUCTION,
                PropagationReasonOracle.assertReasonsImply(problem, "reif $op $bound active mirror") { state ->
                    state.pinBool(0, op == LinearOp.EQ) && state.excludeIntValue(0, 2L)
                },
            )
        }
    }

    @Test
    fun `active two variable reified equality should explain a conflict on hole disjoint domains`() {
        forEachReifiedPairEquality { op, bound, problem ->
            assertEquals(
                Outcome.CONFLICT,
                PropagationReasonOracle.assertReasonsImply(
                    problem,
                    "reif $op $bound active hole conflict",
                ) { state ->
                    state.pinBool(0, op == LinearOp.EQ) &&
                        state.tightenIntMin(0, 1L) && state.tightenIntMax(0, 3L) &&
                        state.excludeIntValue(0, 2L) &&
                        state.tightenIntMin(1, 2L) && state.tightenIntMax(1, 2L)
                },
            )
        }
    }

    @Test
    fun `two variable reified equality should settle incrementally and mirror holes after rollback`() {
        forEachReifiedPairEquality { op, _, problem ->
            val state = recordingState(problem)
            assertNull(state.runToFixpoint(allFactors = true))
            val root = state.mark()
            state.currentLevel = 1
            assertTrue(state.tightenIntMin(0, 1L) && state.tightenIntMax(0, 3L))
            assertTrue(state.tightenIntMin(1, 1L) && state.tightenIntMax(1, 3L))
            assertTrue(state.excludeIntValue(0, 2L))
            assertNull(state.runToFixpoint(allFactors = false))
            assertNull(state.boolValues[0])

            assertTrue(state.excludeIntValue(1, 1L) && state.excludeIntValue(1, 3L))
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(op == LinearOp.NE, state.boolValues[0])

            state.undoTo(root)
            assertNull(state.boolValues[0])
            state.currentLevel = 1
            assertTrue(state.pinBool(0, op == LinearOp.EQ))
            assertNull(state.runToFixpoint(allFactors = false))
            assertTrue(state.excludeIntValue(1, 2L))
            assertNull(state.runToFixpoint(allFactors = false))
            assertFalse(2L in state.intDomains[0])
        }
    }

    @Test
    fun `active two variable disequality should ignore interior holes while still excluding fixed values`() {
        val problem = intProblem(
            arrayOf(IntDomain(0L, 4L), IntDomain(0L, 4L)),
            Linear.reified(Lit.make(0, true), intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.NE, 0),
            numBoolVars = 1,
        )
        val state = recordingState(problem)
        assertNull(state.runToFixpoint(allFactors = true))
        state.currentLevel = 1
        assertTrue(state.pinBool(0, true))
        assertNull(state.runToFixpoint(allFactors = false))
        assertTrue(state.excludeIntValue(0, 2L))
        assertNull(state.runToFixpoint(allFactors = false))
        assertTrue(2L in state.intDomains[1])

        assertTrue(state.setInt(0, 3L))
        assertNull(state.runToFixpoint(allFactors = false))
        assertFalse(3L in state.intDomains[1])
    }

    @Test
    fun `wide equal magnitude two variable reified equality should mirror holes and settle when disjoint`() {
        val factor = Linear.reified(
            Lit.make(0, true),
            intArrayOf(0, 1),
            arrayOf(wideUnit, -wideUnit),
            LinearOp.EQ,
            wideUnit,
        )
        val problem = wideProblem(factor, xHi = 4L, yHi = 4L)
        val state = recordingState(problem)
        assertNull(state.runToFixpoint(allFactors = true))
        val root = state.mark()
        state.currentLevel = 1
        assertTrue(state.pinBool(0, true))
        assertNull(state.runToFixpoint(allFactors = false))
        assertTrue(state.excludeIntValue(0, 3L))
        assertNull(state.runToFixpoint(allFactors = false))
        assertFalse(2L in state.intDomains[1])

        state.undoTo(root)
        state.currentLevel = 1
        assertTrue(state.tightenIntMin(0, 1L) && state.tightenIntMax(0, 4L))
        assertTrue(state.tightenIntMin(1, 2L) && state.tightenIntMax(1, 2L))
        assertTrue(state.excludeIntValue(0, 3L))
        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(false, state.boolValues[0])
    }
}
