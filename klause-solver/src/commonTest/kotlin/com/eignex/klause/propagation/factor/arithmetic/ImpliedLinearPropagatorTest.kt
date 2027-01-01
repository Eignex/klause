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
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.holeReasonFor
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.pinBoolAsDecision
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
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
                val problem = intProblem(
                    arrayOf(IntDomain(0L, 6L), IntDomain(0L, 6L)),
                    Linear.implied(guard, longArrayOf(2L, 1L), intArrayOf(0, 1), op, 4L),
                    numBoolVars = 1,
                )

                val outcome = PropagationReasonOracle.assertReasonsImply(problem, "$op $positive active") { state ->
                    state.pinBool(0, positive) && when (op) {
                        LinearOp.LE, LinearOp.EQ -> true
                        LinearOp.GE -> state.tightenIntMax(0, 1L)
                        LinearOp.NE -> state.tightenIntMax(0, 0L)
                    }
                }

                assertEquals(Outcome.DEDUCTION, outcome)
            }
        }
    }

    @Test
    fun `inactive guard should leave integer domains unconstrained`() {
        for (positive in listOf(true, false)) {
            for (op in listOf(LinearOp.LE, LinearOp.GE, LinearOp.EQ, LinearOp.NE)) {
                val guard = Lit.make(0, positive)
                val problem = intProblem(
                    arrayOf(IntDomain(0L, 5L)),
                    Linear.implied(guard, longArrayOf(1L), intArrayOf(0), op, 2L),
                    numBoolVars = 1,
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
    fun `unsatisfiable body should falsify the guard with a sound reason`() {
        for (positive in listOf(true, false)) {
            for (op in listOf(LinearOp.LE, LinearOp.GE, LinearOp.EQ, LinearOp.NE)) {
                val guard = Lit.make(0, positive)
                val problem = intProblem(
                    arrayOf(IntDomain(0L, 4L), IntDomain(0L, 4L)),
                    Linear.implied(guard, longArrayOf(1L, 1L), intArrayOf(0, 1), op, 4L),
                    numBoolVars = 1,
                )

                val outcome = PropagationReasonOracle.assertReasonsImply(problem, "$op $positive falsify") { state ->
                    when (op) {
                        LinearOp.LE -> state.tightenIntMin(0, 3L) && state.tightenIntMin(1, 2L)
                        LinearOp.GE -> state.tightenIntMax(0, 1L) && state.tightenIntMax(1, 2L)
                        LinearOp.EQ -> state.tightenIntMin(0, 3L) && state.tightenIntMin(1, 2L)
                        LinearOp.NE -> state.tightenIntMin(0, 2L) && state.tightenIntMax(0, 2L) &&
                            state.tightenIntMin(1, 2L) && state.tightenIntMax(1, 2L)
                    }
                }

                assertEquals(Outcome.DEDUCTION, outcome)
            }
        }
    }

    @Test
    fun `single variable equality hole should falsify an unassigned guard`() {
        val problem = intProblem(
            arrayOf(IntDomain(0L, 4L)),
            Linear.implied(Lit.make(0, true), longArrayOf(1L), intArrayOf(0), LinearOp.EQ, 2L),
            numBoolVars = 1,
        )

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "single eq hole") { state ->
            state.excludeIntValue(0, 2L)
        }
        assertEquals(Outcome.DEDUCTION, outcome)
        val state = PropagationState(problem, Assumptions.None)
        assertTrue(state.excludeIntValue(0, 2L))
        assertNull(state.runToFixpoint(allFactors = true))
        assertEquals(false, state.boolValues[0])
    }

    @Test
    fun `binary equality fast path should tighten when active and falsify on mismatch`() {
        for (positive in listOf(true, false)) {
            val guard = Lit.make(0, positive)
            val problem = intProblem(
                arrayOf(IntDomain(0L, 1L)),
                Linear.implied(guard, longArrayOf(1L), intArrayOf(0), LinearOp.EQ, 1L),
                numBoolVars = 1,
            )

            val active = PropagationReasonOracle.assertReasonsImply(problem, "binary active $positive") { state ->
                state.pinBool(0, positive)
            }
            val mismatch = PropagationReasonOracle.assertReasonsImply(problem, "binary mismatch $positive") { state ->
                state.tightenIntMax(0, 0L)
            }

            assertEquals(Outcome.DEDUCTION, active)
            assertEquals(Outcome.DEDUCTION, mismatch)
        }
    }

    @Test
    fun `active conflict should return a sound conflict reason and restore cleanly on undo`() {
        val guard = Lit.make(0, false)
        val problem = intProblem(
            arrayOf(IntDomain(0L, 5L), IntDomain(0L, 5L)),
            Linear.implied(guard, longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.LE, 3L),
            numBoolVars = 1,
        )
        val state = recordingState(problem)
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
        assertTrue(assertIs<ImpliedLinearPropagator>(activeState.factorAt(0)).isWide)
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
    fun `two variable equality should mirror holes bidirectionally with sharp explanations`() {
        val cases = listOf(
            Triple(longArrayOf(1L, -1L), 0L, 2L to 2L),
            Triple(longArrayOf(1L, -1L), 1L, 3L to 2L),
            Triple(longArrayOf(1L, 1L), 5L, 2L to 3L),
        )
        for (positive in listOf(true, false)) {
            val guard = Lit.make(0, positive)
            val cause = Lit.negate(guard)
            for ((coeffs, bound, holePair) in cases) {
                val (holeX, holeY) = holePair
                val problem = intProblem(
                    arrayOf(IntDomain(0L, 5L), IntDomain(0L, 5L)),
                    Linear.implied(guard, coeffs, intArrayOf(0, 1), LinearOp.EQ, bound),
                    numBoolVars = 1,
                )
                assertEquals(
                    Outcome.DEDUCTION,
                    PropagationReasonOracle.assertReasonsImply(problem, "mirror x->y $bound $positive") { state ->
                        state.pinBool(0, positive) && state.excludeIntValue(0, holeX)
                    },
                )
                assertEquals(
                    Outcome.DEDUCTION,
                    PropagationReasonOracle.assertReasonsImply(problem, "mirror y->x $bound $positive") { state ->
                        state.pinBool(0, positive) && state.excludeIntValue(1, holeY)
                    },
                )

                val state = recordingState(problem)
                assertNull(state.runToFixpoint(allFactors = true))
                assertTrue(state.pinBoolAsDecision(0, positive))
                assertNull(state.runToFixpoint(allFactors = false))
                state.currentLevel = 1
                assertTrue(state.excludeIntValue(0, holeX))
                assertNull(state.runToFixpoint(allFactors = false))

                assertFalse(holeY in state.intDomains[1])
                assertEquals(
                    listOf(cause, Lit.make(state.atomVarEq(0, holeX), true)),
                    state.reasonOf(state.holeReasonFor(1, holeY))?.toList(),
                )
            }
        }
    }

    @Test
    fun `two variable equality mirroring should omit root hole atoms from explanations`() {
        val guard = Lit.make(0, true)
        val problem = intProblem(
            arrayOf(IntDomain(0L, 4L).excludeValue(1L).excludeValue(3L), IntDomain(0L, 4L)),
            Linear.implied(guard, longArrayOf(1L, -1L), intArrayOf(0, 1), LinearOp.EQ, 0L),
            numBoolVars = 1,
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "root hole mirror") { state ->
                state.pinBool(0, true)
            },
        )
        val state = recordingState(problem)
        assertNull(state.runToFixpoint(allFactors = true))
        assertTrue(state.pinBoolAsDecision(0, true))
        assertNull(state.runToFixpoint(allFactors = false))

        assertFalse(1L in state.intDomains[1])
        assertFalse(3L in state.intDomains[1])
        assertEquals(listOf(Lit.negate(guard)), state.holeReasonFor(1, 1L)?.toList())
        assertEquals(listOf(Lit.negate(guard)), state.holeReasonFor(1, 3L)?.toList())
    }

    private fun impliedPairEquality(coeffs: LongArray, bound: Long): Problem = intProblem(
        arrayOf(IntDomain(0L, 4L), IntDomain(0L, 4L)),
        Linear.implied(Lit.make(0, true), coeffs, intArrayOf(0, 1), LinearOp.EQ, bound),
        numBoolVars = 1,
    )

    @Test
    fun `two variable hole disjoint domains should explain the falsified guard`() {
        val cases = listOf(
            Triple(longArrayOf(1L, -1L), 0L, Pair(longArrayOf(1L, 3L), longArrayOf(2L))),
            Triple(longArrayOf(1L, -1L), 1L, Pair(longArrayOf(2L, 4L), longArrayOf(2L))),
            Triple(longArrayOf(1L, 1L), 4L, Pair(longArrayOf(1L, 3L), longArrayOf(2L))),
        )
        for ((coeffs, bound, holes) in cases) {
            val (xHoles, yHoles) = holes
            val problem = impliedPairEquality(coeffs, bound)
            assertEquals(
                Outcome.DEDUCTION,
                PropagationReasonOracle.assertReasonsImply(problem, "pair disjoint $bound") { state ->
                    val narrowedBounds = when {
                        coeffs[1] == -1L && bound == 1L ->
                            state.tightenIntMin(0, 1L) && state.tightenIntMax(0, 4L) &&
                                state.tightenIntMin(1, 1L) && state.tightenIntMax(1, 3L) &&
                                state.excludeIntValue(0, 2L) && state.excludeIntValue(0, 3L) &&
                                state.excludeIntValue(1, 1L) && state.excludeIntValue(1, 3L)
                        else ->
                            state.tightenIntMin(0, 1L) && state.tightenIntMax(0, 3L) &&
                                state.tightenIntMin(1, 1L) && state.tightenIntMax(1, 3L) &&
                                xHoles.all { state.excludeIntValue(0, it) } &&
                                yHoles.all { state.excludeIntValue(1, it) }
                    }
                    narrowedBounds
                },
            )
        }
    }

    @Test
    fun `two variable hole disjoint domains should falsify unassigned guard incrementally through rollback`() {
        val cases = listOf(longArrayOf(1L, -1L) to 0L, longArrayOf(1L, -1L) to 1L, longArrayOf(1L, 1L) to 4L)
        for ((coeffs, bound) in cases) {
            val problem = impliedPairEquality(coeffs, bound)
            val state = recordingState(problem)
            assertNull(state.runToFixpoint(allFactors = true))
            val mark = state.mark()
            state.currentLevel = 1
            assertTrue(state.tightenIntMin(0, 1L) && state.tightenIntMax(0, 3L))
            assertTrue(state.tightenIntMin(1, 1L) && state.tightenIntMax(1, 3L))
            assertNull(state.runToFixpoint(allFactors = false))
            assertNull(state.boolValues[0])

            if (coeffs[1] == -1L && bound == 1L) {
                assertTrue(state.excludeIntValue(0, 2L))
                assertNull(state.runToFixpoint(allFactors = false))
                assertNull(state.boolValues[0])
                assertTrue(state.excludeIntValue(1, 2L))
                assertNull(state.runToFixpoint(allFactors = false))
                assertEquals(false, state.boolValues[0])
            } else {
                // Carve x=2 while x=1,3 still overlap y=1,3, then remove y=1,3 via bounds/holes.
                assertTrue(state.excludeIntValue(0, 2L))
                assertNull(state.runToFixpoint(allFactors = false))
                assertNull(state.boolValues[0])
                assertTrue(state.excludeIntValue(1, 1L) && state.excludeIntValue(1, 3L))
                assertNull(state.runToFixpoint(allFactors = false))
                assertEquals(false, state.boolValues[0])
            }

            state.undoTo(mark)
            assertNull(state.boolValues[0])
            state.currentLevel = 1
            // After rollback, carving a single hole leaves witnesses intact and does not falsify the guard.
            assertTrue(state.excludeIntValue(0, 2L))
            assertNull(state.runToFixpoint(allFactors = false))
            assertNull(state.boolValues[0])
        }
    }

    @Test
    fun `two variable hole disjoint conflict under active guard should produce sound conflict reason`() {
        val guard = Lit.make(0, true)
        val problem = intProblem(
            arrayOf(IntDomain(0L, 6L), IntDomain(0L, 6L)),
            Linear.implied(guard, longArrayOf(1L, -1L), intArrayOf(0, 1), LinearOp.EQ, 0L),
            numBoolVars = 1,
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "active hole disjoint conflict") { state ->
                state.pinBool(0, true) &&
                    state.tightenIntMin(0, 1L) && state.tightenIntMax(0, 5L) &&
                    state.excludeIntValue(0, 2L) && state.excludeIntValue(0, 4L) &&
                    state.tightenIntMin(1, 2L) && state.tightenIntMax(1, 4L) &&
                    state.excludeIntValue(1, 3L)
            },
        )
    }

    @Test
    fun `nonintegral equal magnitude two variable implied equality should falsify guard`() {
        val problem = intProblem(
            arrayOf(IntDomain(0L, 5L), IntDomain(0L, 5L)),
            Linear.implied(Lit.make(0, true), longArrayOf(2L, -2L), intArrayOf(0, 1), LinearOp.EQ, 1L),
            numBoolVars = 1,
        )
        val state = PropagationState(problem, Assumptions.None)
        assertNull(state.runToFixpoint(allFactors = true))
        assertEquals(false, state.boolValues[0])
    }

    @Test
    fun `wide disjoint pair domains past walk cap should falsify guard across pause and resume`() {
        val count = 5000
        val evens = intDomainFromSurvivors(LongArray(count + 1) { it * 2L })
        val odds = intDomainFromSurvivors(LongArray(count) { it * 2L + 1L })
        val problem = intProblem(
            arrayOf(evens, odds),
            Linear.implied(Lit.make(0, true), longArrayOf(1L, -1L), intArrayOf(0, 1), LinearOp.EQ, 0L),
            numBoolVars = 1,
        )

        val direct = PropagationState(problem, Assumptions.None)
        assertNull(direct.runToFixpoint(allFactors = true))
        assertEquals(false, direct.boolValues[0])

        val paused = PropagationState(problem, Assumptions.None)
        val prep = paused.beginRootFixpoint()
        while (prep.hasNext()) prep.next()
        var slices = 0
        while (paused.rootFixpointPending && slices < 8) {
            var polls = 0
            assertNull(paused.advanceRootFixpoint(ExecutionControl { ++polls >= 30 }))
            slices++
        }
        assertTrue(slices > 1)
        assertFalse(paused.rootFixpointPending)
        assertEquals(false, paused.boolValues[0])
    }

    @Test
    fun `lazy hole disjoint guard reason should cite only holes present when pinned`() {
        val problem = intProblem(
            arrayOf(IntDomain(0L, 5L), IntDomain(0L, 5L)),
            Linear.implied(Lit.make(0, true), longArrayOf(1L, -1L), intArrayOf(0, 1), LinearOp.EQ, 0L),
            numBoolVars = 2,
        )
        val state = recordingState(problem)
        assertNull(state.runToFixpoint(allFactors = true))
        assertTrue(state.pinBoolAsDecision(1, true))
        state.currentLevel = 1
        assertTrue(state.tightenIntMin(0, 1L) && state.tightenIntMax(0, 4L))
        assertTrue(state.excludeIntValue(0, 2L))
        assertTrue(state.setInt(1, 2L))
        assertNull(state.runToFixpoint(allFactors = false))
        assertEquals(false, state.boolValues[0])
        val reasonMarker = state.booleanReasons.antecedentsAt(0)

        // Carve another hole in x at a deeper level; expanding the lazy reason must not cite it.
        state.currentLevel = 2
        assertTrue(state.excludeIntValue(0, 3L))
        val explained = assertNotNull(state.reasonOf(reasonMarker))

        assertTrue(Lit.make(state.atomVarEq(0, 2L), true) in explained)
        assertFalse(Lit.make(state.atomVarEq(0, 3L), true) in explained)
    }

    @Test
    fun `resuming offset hole mirroring should preserve scan strategy after destination shrinks`() {
        val xSurvivors = LongArray(301) { if (it == 0) 10_000L else 10_700L + it }
        val problem = intProblem(
            arrayOf(intDomainFromSurvivors(xSurvivors), IntDomain(0L, 1_000L)),
            Linear.implied(Lit.make(0, true), longArrayOf(1L, -1L), intArrayOf(0, 1), LinearOp.EQ, 10_000L),
            numBoolVars = 1,
        )
        val state = PropagationState(problem, Assumptions.None)
        assertTrue(state.pinBool(0, true))
        val prep = state.beginRootFixpoint()
        while (prep.hasNext()) prep.next()
        var slices = 0
        while (state.rootFixpointPending && slices < 16) {
            var polls = 0
            // 6 polls ≈ 384 steps > 301 exclusions, so dDst.valueCount drops below dSrc.holeCount mid-mirror.
            assertNull(state.advanceRootFixpoint(ExecutionControl { ++polls >= 6 }))
            slices++
        }

        assertTrue(slices > 1)
        assertFalse(state.rootFixpointPending)
        assertEquals(301L, state.intDomains[1].valueCount)
        assertTrue(0L in state.intDomains[1])
        assertFalse(1L in state.intDomains[1])
        assertFalse(700L in state.intDomains[1])
        assertTrue(701L in state.intDomains[1])
    }
}
