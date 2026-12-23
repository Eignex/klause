package com.eignex.klause.propagation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.internals.linearLazyReason
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MutatorsTest {

    @Test
    fun `pending maintenance should preserve an unrelated cancellation latch`() {
        val state = freshState(255)
        state.finiteMutationInterruptible = true
        state.finiteWork.cancellation = ExecutionControl {
            state.pendingFiniteMutation != null && state.holeHistHas(0, 16)
        }
        assertFailsWith<FinitePropagationInterrupted> {
            state.excludeInteriorIntValues(0, LongArray(128) { it.toLong() + 1 }) { null }
        }
        state.runCancelled = true

        assertNull(state.runToFixpoint(allFactors = false))

        assertTrue(state.runCancelled)
        assertNotNull(state.pendingFiniteMutation)
        assertEquals(false, state.holeHistHas(0, 128))
    }

    @Test
    fun `interrupted batched hole history should complete before later propagation`() {
        for (logging in listOf(false, true)) {
            val state = freshState(255)
            state.undoLogging = logging
            state.finiteMutationInterruptible = true
            state.finiteWork.cancellation = ExecutionControl {
                state.pendingFiniteMutation != null && state.holeHistHas(0, 16)
            }

            assertFailsWith<FinitePropagationInterrupted> {
                state.excludeInteriorIntValues(0, LongArray(128) { it.toLong() + 1 }) { null }
            }
            assertNotNull(state.pendingFiniteMutation)
            state.finiteWork.cancellation = ExecutionControl.Never
            assertNull(state.runToFixpoint(allFactors = false))

            assertNull(state.pendingFiniteMutation)
            for (value in 1L..128L) assertTrue(state.holeHistHas(0, value))
            assertEquals(129L, state.intDomains[0].withMinAtLeast(1).min)
        }
    }

    @Test
    fun `undoing an interrupted hole batch should discard its pending completion`() {
        val state = freshState(255)
        val root = state.mark()
        state.currentLevel = 1
        state.finiteMutationInterruptible = true
        state.finiteWork.cancellation = ExecutionControl {
            state.pendingFiniteMutation != null && state.holeHistHas(0, 16)
        }
        assertFailsWith<FinitePropagationInterrupted> {
            state.excludeInteriorIntValues(0, LongArray(128) { it.toLong() + 1 }) { null }
        }

        state.undoTo(root)
        state.finiteWork.cancellation = ExecutionControl.Never
        assertNull(state.runToFixpoint(allFactors = false))

        assertNull(state.pendingFiniteMutation)
        assertEquals(IntDomain(0, 255), state.intDomains[0])
        assertEquals(false, state.holeHistHas(0, 16))
    }

    private fun freshState(hi: Int): PropagationState {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, hi.toLong())),
            factors = arrayOf<Factor>(),
        )
        return PropagationState(problem, Assumptions.None).also { it.undoLogging = true }
    }

    @Test
    fun `an equality decision should be its eq literal and explain both bounds by it`() {
        val s = freshState(hi = 5)
        val ge = s.atomVarGe(0, 3)
        val le = s.atomVarLe(0, 3)

        check(s.setIntAsDecision(0, 3))

        val eq = s.atomVarEq(0, 3)
        val byEq = listOf(Lit.make(eq, false))
        assertNull(s.atomAntecedentsDerived(eq - s.problem.numBoolVars))
        assertEquals(1, s.atomLevelForConflict(eq - s.problem.numBoolVars))
        assertEquals(byEq, s.atomAntecedentsDerived(ge - s.problem.numBoolVars)?.toList())
        assertEquals(byEq, s.atomAntecedentsDerived(le - s.problem.numBoolVars)?.toList())
    }

    @Test
    fun `a bound decision that snaps past a hole should be the only unexplained literal at its level`() {
        // 3 is carved at level 1, so deciding v >= 3 at level 2 lands the bound on 4. The landed bound must rest on
        // the decision and the hole, and the decision on nothing; were they to cite each other, no literal at the
        // level would be left for 1UIP to stop at.
        val s = freshState(hi = 5)
        s.levelToDecisionVar.add(s.problem.numBoolVars)
        s.currentLevel = s.levelToDecisionVar.size
        check(s.excludeIntValue(0, 3, null))

        check(s.setIntMinAsDecision(0, 3))

        val decided = s.atomVarGe(0, 3)
        val landed = s.atomVarGe(0, 4)
        assertEquals(4L, s.intDomains[0].min)
        assertNull(s.atomAntecedentsDerived(decided - s.problem.numBoolVars))
        assertEquals(
            setOf(Lit.make(decided, false), Lit.make(s.atomVarEq(0, 3), true)),
            s.atomAntecedentsDerived(landed - s.problem.numBoolVars)?.toSet(),
        )
    }

    @Test
    fun `a bound across many holes should defer work until its reason is requested`() {
        val source = Problem(0, 2, Array(2) { IntDomain(0, 5000) },
            arrayOf(Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.GE, 0)))
        val state = PropagationState(source, Assumptions.None)
        state.undoLogging = true
        check(state.excludeInteriorIntValues(0, LongArray(4097) { it.toLong() + 1 }) { null })
        check(state.setIntMinAsDecision(1, 1))
        state.currentFactor = 0
        val reason = linearLazyReason(state, 0, excludeIdx = 0, useLo = false, slack = 0,
            extraLit = Lit.NONE, includeExtraLit = false)
        check(state.tightenIntMin(0, 1, reason))
        val beforeExplanation = state.work

        val antecedents = state.reasonOf(state.intMinAntecedents[0])

        assertEquals(4098L, state.intDomains[0].min)
        assertTrue(state.work > beforeExplanation)
        assertEquals(setOf(Lit.make(state.atomVarGe(1, 1), false)), antecedents?.toSet())
    }

    @Test
    fun `an unexplained exclusion of the lower bound should leave the raised bound unexplained`() {
        val s = freshState(hi = 5)
        check(s.setIntMinAsDecision(0, 2))

        check(s.excludeIntValue(0, 2))

        val raised = s.atomVarGe(0, 3)
        assertEquals(3L, s.intDomains[0].min)
        assertNull(s.atomAntecedentsDerived(raised - s.problem.numBoolVars))
    }

    @Test
    fun `an unexplained batch exclusion of the lower bound should leave the raised bound unexplained`() {
        val s = freshState(hi = 5)
        check(s.setIntMinAsDecision(0, 2))

        check(s.excludeIntValues(0, longArrayOf(2, 3), null))

        val raised = s.atomVarGe(0, 4)
        assertEquals(4L, s.intDomains[0].min)
        assertNull(s.atomAntecedentsDerived(raised - s.problem.numBoolVars))
    }

    @Test
    fun `an unexplained tightening that snaps past a hole should leave the requested bound unexplained`() {
        val s = freshState(hi = 5)
        s.levelToDecisionVar.add(s.problem.numBoolVars)
        s.currentLevel = s.levelToDecisionVar.size
        check(s.excludeIntValue(0, 3, null))
        s.levelToDecisionVar.add(s.problem.numBoolVars)
        s.currentLevel = s.levelToDecisionVar.size

        check(s.tightenIntMin(0, 3, null))

        val requested = s.atomVarGe(0, 3)
        assertEquals(4L, s.intDomains[0].min)
        assertNull(s.atomAntecedentsDerived(requested - s.problem.numBoolVars))
    }

    @Test
    fun `a value a bound decision sweeps past should cite the decided bound`() {
        val s = freshState(hi = 5)
        val eq = s.atomVarEq(0, 2)

        check(s.setIntMinAsDecision(0, 3))

        val decided = s.atomVarGe(0, 3)
        assertEquals(
            listOf(Lit.make(decided, false)),
            s.atomAntecedentsDerived(eq - s.problem.numBoolVars)?.toList(),
        )
    }
}
