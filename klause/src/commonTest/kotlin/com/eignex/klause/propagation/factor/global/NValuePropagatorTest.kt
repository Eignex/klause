package com.eignex.klause.propagation.factor.global

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.citedAtoms
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.propagate
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class NValuePropagatorTest {

    @Test
    fun `removing the first value should shift the forced representatives of later domains`() {
        val problem = nvalueProblem(
            arrayOf(IntDomain(1, 2), IntDomain(2, 3), IntDomain(3, 4)),
            IntDomain(3, 3),
            NValue.Mode.AtLeast,
        )
        val state = PropagationState(problem, Assumptions.None)
        assertNull(state.runToFixpoint(allFactors = true))

        check(state.setInt(0, 2))
        assertNull(state.runToFixpoint(allFactors = false))

        assertEquals(IntDomain(4, 4), state.intDomains[2])
    }

    @Test
    fun `a smaller distinct count matching should force its own unique representative`() {
        val problem = intProblem(
            arrayOf(
                IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 3), IntDomain(4, 4),
                IntDomain(5, 6), IntDomain(5, 6), IntDomain(5, 7), IntDomain(3, 3),
            ),
            NValue(4, intArrayOf(0, 1, 2, 3), NValue.Mode.AtLeast),
            NValue(8, intArrayOf(5, 6, 7), NValue.Mode.AtLeast),
        )
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0
        check(state.factorAt(0).propagate(state, 0))

        state.currentFactor = 1
        assertTrue(state.factorAt(1).propagate(state, 1))
        assertEquals(7L, state.intDomains[7].min)
    }

    private fun nvalueProblem(xsDomains: Array<IntDomain>, nDomain: IntDomain, mode: NValue.Mode): Problem {
        val k = xsDomains.size
        return intProblem(NValue(n = k, xs = IntArray(k) { it }, mode = mode), *xsDomains, nDomain)
    }

    @Test
    fun `excepted values should not contribute to count bounds`() {
        for (mode in NValue.Mode.entries) {
            val problem = intProblem(
                NValue(3, intArrayOf(0, 1, 2), mode, exceptSet = longArrayOf(0)),
                IntDomain(0, 0), IntDomain(2, 2), IntDomain(2, 2), IntDomain(0, 3),
            )
            val state = PropagationState(problem, Assumptions.None)
            state.currentFactor = 0

            assertTrue(problem.propagators[0].propagate(state, 0))
            assertEquals(if (mode == NValue.Mode.AtLeast) 0L else 1L, state.intDomains[3].min)
            assertEquals(if (mode == NValue.Mode.AtMost) 3L else 1L, state.intDomains[3].max)
        }
    }

    @Test
    fun `an optional or excepted value should not force a positive count`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(2, 2), IntDomain(0, 0)),
            NValue(2, intArrayOf(0, 1), presents = intArrayOf(
                Lit.make(0, true), Lit.make(0, false),
            ), exceptSet = longArrayOf(0, 1, 2)),
            numBoolVars = 1,
        )
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        assertTrue(problem.propagators[0].propagate(state, 0))
        assertEquals(0L, state.intDomains[2].max)
    }

    @Test
    fun `excepted count deductions should retain their domain premises`() {
        for (mode in NValue.Mode.entries) {
            val problem = intProblem(
                NValue(2, intArrayOf(0, 1), mode, exceptSet = longArrayOf(0)),
                IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2),
            )
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, "excepted-$mode") { state ->
                state.setInt(0, 1) && state.setInt(1, 0)
            }

            assertEquals(Outcome.DEDUCTION, outcome, "$mode")
        }
    }

    @Test
    fun `equal minimum signed word values should require only one distinct value`() {
        for (mode in listOf(NValue.Mode.Eq, NValue.Mode.AtMost)) {
            val problem = nvalueProblem(
                xsDomains = Array(2) { IntDomain(Long.MIN_VALUE, Long.MIN_VALUE) },
                nDomain = IntDomain(1, 1),
                mode = mode,
            )
            val state = PropagationState(problem, Assumptions.None)
            state.currentFactor = 0

            assertTrue(problem.propagators[0].propagate(state, 0), "mode=$mode")
        }
    }

    @Test
    fun `two distinct values should exclude a third value beside the minimum signed word endpoint`() {
        val problem = nvalueProblem(
            xsDomains = arrayOf(IntDomain(Long.MIN_VALUE, Long.MIN_VALUE), IntDomain(0, 0), IntDomain(0, 1)),
            nDomain = IntDomain(2, 2),
            mode = NValue.Mode.AtMost,
        )
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        assertTrue(problem.propagators[0].propagate(state, 0))
        assertEquals(0L, state.intDomains[2].max)
    }

    @Test
    fun `atmost independent-set lower bound should be hole-aware`() {
        val problem = intProblem(
            NValue(n = 3, xs = intArrayOf(0, 1, 2), mode = NValue.Mode.AtMost),
            IntDomain(0, 2).excludeValue(1),
            IntDomain(1, 1),
            IntDomain(3, 5).excludeValue(4),
            IntDomain(2, 2),
        )
        assertIs<SolveResult.Unsat>(BacktrackSolver(problem.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `a kernel count should cite only the bounds that keep its windows apart`() {
        val problem = nvalueProblem(Array(3) { IntDomain(0, 4) }, IntDomain(0, 3), NValue.Mode.AtMost)
        val state = recordingState(problem, level = 1)
        check(state.tightenIntMax(0, 1) && state.tightenIntMin(1, 3) && state.excludeIntValue(2, 2))
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))

        val cited = state.citedAtoms(state.intMinAntecedents[3])
        assertEquals(setOf(Triple(0, AtomKind.LE, 1L), Triple(1, AtomKind.GE, 3L)), cited.toSet())
    }

    @Test
    fun `nvalue deductions should be implied by their reasons under carved holes`() {
        fun verify(mode: NValue.Mode, expected: Outcome, narrow: (PropagationState) -> Boolean) {
            val problem = nvalueProblem(Array(4) { IntDomain(0, 3) }, IntDomain(0, 4L), mode)
            assertEquals(expected, PropagationReasonOracle.assertReasonsImply(problem, "$mode", false, narrow))
        }
        verify(NValue.Mode.Eq, Outcome.DEDUCTION) { state ->
            state.setInt(0, 0) && state.setInt(1, 1) &&
                state.excludeIntValue(2, 2) && state.excludeIntValue(2, 3) && state.excludeIntValue(3, 3)
        }
        verify(NValue.Mode.AtMost, Outcome.DEDUCTION) { state ->
            state.setInt(0, 0) && state.setInt(1, 1) && state.setInt(2, 2)
        }
        for (mode in listOf(NValue.Mode.Eq, NValue.Mode.AtMost)) {
            verify(mode, Outcome.CONFLICT) { state ->
                state.setInt(0, 0) && state.setInt(1, 1) && state.setInt(2, 2) && state.setInt(4, 1)
            }
        }
    }

    @Test
    fun `nvalue at least deductions should be implied by their reasons under narrow value windows`() {
        val problem = nvalueProblem(Array(4) { IntDomain(0, 3) }, IntDomain(0, 4L), NValue.Mode.AtLeast)
        val d = PropagationReasonOracle.assertReasonsImply(problem, "nvalue-AtLeast-deduction") { state ->
            state.tightenIntMax(0, 1) && state.tightenIntMax(1, 1) && state.tightenIntMin(4, 4)
        }
        assertEquals(Outcome.DEDUCTION, d)
        val c = PropagationReasonOracle.assertReasonsImply(problem, "nvalue-AtLeast-conflict") { state ->
            state.tightenIntMax(0, 1) && state.tightenIntMax(1, 1) &&
                state.tightenIntMax(2, 1) && state.tightenIntMin(4, 4)
        }
        assertEquals(Outcome.CONFLICT, c)
    }

    @Test
    fun `the count bound should cite both deficient groups and omit unrelated variables`() {
        val problem = nvalueProblem(Array(5) { IntDomain(0, 3) }, IntDomain(0, 5), NValue.Mode.AtLeast)
        val state = recordingState(problem, level = 1)
        check(state.setInt(0, 0) && state.setInt(1, 3) && state.setInt(2, 0) && state.setInt(3, 3))
        check(state.tightenIntMax(4, 2))
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))

        val cited = state.citedAtoms(state.intMaxAntecedents[5])
        assertEquals(setOf(0, 1, 2, 3), cited.map { it.first }.toSet())
    }

    @Test
    fun `identical domains should tighten the distinct count within quadratic work`() {
        val count = 96
        val xsDomains = Array(count) { IntDomain(1, count.toLong()) }
        val problem = nvalueProblem(xsDomains, IntDomain(0, count + 1L), NValue.Mode.AtLeast)
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0
        state.workLimit = state.work + 6L * count * count

        assertTrue(state.factorAt(0).propagate(state, 0))

        assertEquals(count.toLong(), state.intDomains[count].max)
    }

    @Test
    fun `long augmenting path chain should tighten the distinct count without overflowing the stack`() {
        val chainLength = 40_000
        val xsDomains = Array(chainLength + 1) { i ->
            if (i < chainLength) IntDomain(i.toLong(), i + 1L) else IntDomain(0, 0)
        }
        val problem = nvalueProblem(xsDomains, IntDomain(0, chainLength + 2L), NValue.Mode.AtLeast)
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals((chainLength + 1).toLong(), state.intDomains[chainLength + 1].max)
    }

    @Test
    fun `many disjoint two value domains should match every variable in linear time`() {
        val count = 20_000
        val xsDomains = Array(count) { i -> IntDomain(2L * i, 2L * i + 1L) }
        val problem = nvalueProblem(xsDomains, IntDomain(0, count + 5L), NValue.Mode.AtLeast)
        val state = PropagationState(problem, Assumptions.None)
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(count.toLong(), state.intDomains[count].max)
    }

    @Test
    fun `interrupted matching rebuild should pause on cancellation and tighten after resuming`() {
        val count = 256
        val xsDomains = Array(count) { i -> IntDomain(2L * i, 2L * i + 1L) }
        val problem = nvalueProblem(xsDomains, IntDomain(0, count + 5L), NValue.Mode.AtLeast)
        val state = PropagationState(problem, Assumptions.None)
        state.beginRootFixpoint().forEach { }
        var polls = 0

        assertNull(state.advanceRootFixpoint(ExecutionControl { ++polls >= 2 }))
        assertTrue(state.rootFixpointPending)
        while (state.rootFixpointPending) assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        assertEquals(count.toLong(), state.intDomains[count].max)
    }

    @Test
    fun `overlapping at most windows with a slack count should pause and finish across small grants`() {
        val size = 192
        val problem = nvalueProblem(Array(size) { IntDomain(0, 10) }, IntDomain(1, 2), NValue.Mode.AtMost)
        val state = PropagationState(problem, Assumptions.None)
        state.beginRootFixpoint().forEach { }

        state.workLimit = state.work + 2L * size
        assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        assertTrue(state.rootFixpointPending)
        repeat(256) {
            if (!state.rootFixpointPending) return
            state.workLimit = state.work + 64
            assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        }
        assertFalse(state.rootFixpointPending)
    }

    @Test
    fun `successive cancellations should preserve both window directions through a hole to fixpoint`() {
        val groups = 32
        val domains = Array(groups * 2) { i ->
            val start = (i / 2) * 10L
            if (i % 2 == 0) IntDomain(start, start + 5).excludeValue(start + 1) else IntDomain(start + 1, start + 4)
        }
        val problem = nvalueProblem(domains, IntDomain(0, groups.toLong()), NValue.Mode.AtMost)
        val state = PropagationState(problem, Assumptions.None)
        state.beginRootFixpoint().forEach { }

        var polls = 0
        assertNull(state.advanceRootFixpoint(ExecutionControl { ++polls >= 2 }))
        assertEquals(0L, state.intDomains[domains.size].min)
        var slices = 0
        while (state.rootFixpointPending && slices++ < 256) {
            val start = state.work
            assertNull(state.advanceRootFixpoint(ExecutionControl { state.work - start >= 64 }))
        }

        assertFalse(state.rootFixpointPending)
        for (i in domains.indices) {
            val start = (i / 2) * 10L
            assertEquals(IntDomain(start + 2, start + 4), state.intDomains[i])
        }
    }

    @Test
    fun `a sibling should discard a paused kernel with disjoint windows`() {
        val problem = nvalueProblem(Array(32) { IntDomain(0, 1) }, IntDomain(1, 1), NValue.Mode.AtMost)
        val state = recordingState(problem, level = 1)
        val mark = state.mark()
        check(state.setInt(0, 0) && state.setInt(1, 1))
        state.currentFactor = 0
        state.workLimit = state.work + 48
        assertFailsWith<FinitePropagationInterrupted> { state.factorAt(0).propagate(state, 0) }

        state.undoTo(mark)
        state.currentLevel = 1
        check(state.setInt(0, 1))
        state.currentFactor = 0
        state.workLimit = Long.MAX_VALUE
        assertTrue(state.factorAt(0).propagate(state, 0))

        assertEquals(IntDomain(1, 1), state.intDomains[1])
    }

    private fun assertLowerFrontierDeductionReason(mode: NValue.Mode) {
        val problem = nvalueProblem(
            xsDomains = arrayOf(IntDomain(0, 1), IntDomain(0, 3), IntDomain(1, 3), IntDomain(2, 4)),
            nDomain = IntDomain(2, 2),
            mode = mode,
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "lower-deduction-$mode") { state ->
                state.tightenIntMin(3, 4)
            },
        )
    }

    private fun assertUpperFrontierDeductionReason(mode: NValue.Mode) {
        val problem = nvalueProblem(
            xsDomains = arrayOf(IntDomain(3, 4), IntDomain(1, 4), IntDomain(1, 3), IntDomain(0, 2)),
            nDomain = IntDomain(2, 2),
            mode = mode,
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "upper-deduction-$mode") { state ->
                state.tightenIntMax(3, 0)
            },
        )
    }

    private fun assertLowerFrontierConflictReason(mode: NValue.Mode) {
        val problem = intProblem(
            NValue(n = 1, xs = intArrayOf(0, 1, 2, 3), mode = mode),
            IntDomain(2, 2), IntDomain(2, 3), IntDomain(3, 4), IntDomain(4, 7),
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "lower-conflict-$mode") { state ->
                state.tightenIntMin(2, 4) && state.tightenIntMin(3, 5)
            },
        )
    }

    @Test
    fun `lower pass kernel squeeze deduction should cite the next window representative for eq`() =
        assertLowerFrontierDeductionReason(NValue.Mode.Eq)

    @Test
    fun `lower pass kernel squeeze deduction should cite the next window representative for at most`() =
        assertLowerFrontierDeductionReason(NValue.Mode.AtMost)

    @Test
    fun `upper pass kernel squeeze deduction should cite the next window representative for eq`() =
        assertUpperFrontierDeductionReason(NValue.Mode.Eq)

    @Test
    fun `upper pass kernel squeeze deduction should cite the next window representative for at most`() =
        assertUpperFrontierDeductionReason(NValue.Mode.AtMost)

    @Test
    fun `lower pass kernel squeeze conflict should cite the next window representative for eq`() =
        assertLowerFrontierConflictReason(NValue.Mode.Eq)

    @Test
    fun `lower pass kernel squeeze conflict should cite the next window representative for at most`() =
        assertLowerFrontierConflictReason(NValue.Mode.AtMost)
}
