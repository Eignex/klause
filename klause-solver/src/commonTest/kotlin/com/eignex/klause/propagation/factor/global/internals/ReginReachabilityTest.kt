package com.eignex.klause.propagation.factor.global.internals

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.citedAtoms
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.global.translatedDistinct
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ReginReachabilityTest {

    private fun nestedChainDomains(n: Int, reversed: Boolean = false): Array<IntDomain> = Array(n) { i ->
        val slot = if (reversed) n - 1 - i else i
        if (slot < 2) IntDomain(0, 1) else IntDomain(slot - 1L, slot.toLong())
    }

    private fun distinctFactor(n: Int, affine: Boolean): AllDifferent =
        if (affine) translatedDistinct(*LongArray(n)) else AllDifferent(IntArray(n) { it })

    private fun narrowNestedChain(state: PropagationState, n: Int, reversed: Boolean = false) {
        for (i in 0 until n) {
            val slot = if (reversed) n - 1 - i else i
            if (slot < 2) {
                check(state.tightenIntMax(i, 1))
            } else {
                check(state.tightenIntMin(i, slot - 1L) && state.tightenIntMax(i, slot.toLong()))
            }
        }
    }

    @Test
    fun `nested Hall chain should prune linearly and finish across small work grants`() {
        fun solveChain(n: Int): Pair<Long, PropagationState> {
            val problem = Problem(0, n, nestedChainDomains(n), arrayOf(distinctFactor(n, affine = false)))
            val state = PropagationState(problem, Assumptions.None)
            state.beginRootFixpoint().forEach { }
            var grants = 0
            while (state.rootFixpointPending && grants++ < 512) {
                state.workLimit = state.work + 64
                assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            }
            assertFalse(state.rootFixpointPending)
            return state.work to state
        }

        val (smallWork, _) = solveChain(128)
        val (largeWork, largeState) = solveChain(256)

        assertTrue(
            largeWork < smallWork * 3L,
            "expected linear work scaling: n=128 used $smallWork, n=256 used $largeWork",
        )
        assertEquals(IntDomain(0, 1), largeState.intDomains[0])
        assertEquals(IntDomain(0, 1), largeState.intDomains[1])
        for (i in 2 until 256) {
            assertEquals(IntDomain(i.toLong(), i.toLong()), largeState.intDomains[i])
        }
    }

    @Test
    fun `paused nested Hall cuts should charge work and complete on resume`() {
        for (affine in listOf(false, true)) {
            val n = 256
            val problem = Problem(0, n, Array(n) { IntDomain(0, n - 1L) }, arrayOf(distinctFactor(n, affine)))
            val state = recordingState(problem, level = 1)
            narrowNestedChain(state, n)
            state.currentFactor = 0
            val propagator = state.factorAt(0)
            state.workLimit = state.work + 1_650L
            assertFailsWith<FinitePropagationInterrupted> { propagator.propagate(state, 0) }
            val workAfterPause = state.work
            assertTrue(state.intDomains[2].isFixed)
            assertFalse(state.intDomains[n - 1].isFixed)

            state.workLimit = Long.MAX_VALUE
            assertTrue(propagator.propagate(state, 0))
            assertTrue(state.work > workAfterPause)
            assertEquals(IntDomain(n - 1L, n - 1L), state.intDomains[n - 1])
        }
    }

    @Test
    fun `backtracking out of paused nested Hall cuts should discard them for a sibling branch`() {
        for (affine in listOf(false, true)) {
            val n = 256
            val problem = Problem(0, n, Array(n) { IntDomain(0, n - 1L) }, arrayOf(distinctFactor(n, affine)))
            val state = recordingState(problem, level = 1)
            val mark = state.mark()
            narrowNestedChain(state, n)
            state.currentFactor = 0
            val propagator = state.factorAt(0)
            state.workLimit = state.work + 1_650L
            assertFailsWith<FinitePropagationInterrupted> { propagator.propagate(state, 0) }

            state.undoTo(mark)
            state.currentLevel = 1
            state.currentFactor = 0
            state.workLimit = Long.MAX_VALUE
            check(state.tightenIntMin(0, n - 2L) && state.tightenIntMin(1, n - 2L))
            for (i in 2 until n) {
                val lo = n - 1L - i
                check(state.tightenIntMin(i, lo) && state.tightenIntMax(i, lo + 1L))
            }

            assertTrue(propagator.propagate(state, 0))
            assertEquals(IntDomain(0, 0), state.intDomains[n - 1])
        }
    }

    @Test
    fun `nested Hall chain should pause on a logical cancellation token and complete on resume`() {
        val n = 256
        val problem = Problem(0, n, nestedChainDomains(n), arrayOf(distinctFactor(n, affine = false)))
        val state = PropagationState(problem, Assumptions.None)
        state.beginRootFixpoint().forEach { }

        var polls = 0
        assertNull(state.advanceRootFixpoint(ExecutionControl { ++polls >= 3 }))
        assertTrue(state.rootFixpointPending)
        while (state.rootFixpointPending) {
            assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        }

        assertEquals(IntDomain(n - 1L, n - 1L), state.intDomains[n - 1])
    }

    @Test
    fun `nested Hall chain should keep lazy and eager explanation sizes linear in both orders`() {
        fun explainChain(n: Int, affine: Boolean, reversed: Boolean): Pair<Long, Int> {
            val problem = Problem(0, n, Array(n) { IntDomain(0, n - 1L) }, arrayOf(distinctFactor(n, affine)))
            val state = recordingState(problem, level = 1)
            narrowNestedChain(state, n, reversed)
            state.currentFactor = 0
            assertTrue(state.factorAt(0).propagate(state, 0))
            var totalCited = 0
            for (i in 0 until n) {
                val slot = if (reversed) n - 1 - i else i
                if (slot < 2) continue
                assertEquals(IntDomain(slot.toLong(), slot.toLong()), state.intDomains[i])
                totalCited += state.citedAtoms(state.intMinAntecedents[i]).size
            }
            return state.work to totalCited
        }

        for (affine in listOf(false, true)) {
            for (reversed in listOf(false, true)) {
                val (work64, cited64) = explainChain(64, affine, reversed)
                val (work256, cited256) = explainChain(256, affine, reversed)
                assertTrue(
                    work256 < work64 * 6L,
                    "affine=$affine reversed=$reversed work scaled super-linearly: $work64 vs $work256",
                )
                assertTrue(
                    cited256 < cited64 * 6,
                    "affine=$affine reversed=$reversed reasons scaled super-linearly: $cited64 vs $cited256",
                )
            }
        }
    }

    @Test
    fun `nested and reversed Hall chains should imply every deduction for eager and lazy reasons`() {
        for (affine in listOf(false, true)) {
            for (reversed in listOf(false, true)) {
                val n = 5
                val problem = intProblem(distinctFactor(n, affine), *Array(n) { IntDomain(0, 4) })
                val label = "chain affine=$affine reversed=$reversed"
                val outcome = PropagationReasonOracle.assertReasonsImply(problem, label) { state ->
                    (0 until n).all { i ->
                        val slot = if (reversed) n - 1 - i else i
                        if (slot < 2) {
                            state.tightenIntMax(i, 1)
                        } else {
                            state.tightenIntMin(i, slot - 1L) && state.tightenIntMax(i, slot.toLong())
                        }
                    }
                }
                assertEquals(Outcome.DEDUCTION, outcome, label)
            }
        }
    }

    @Test
    fun `nested non singleton SCC chain should imply every deduction for eager and lazy reasons`() {
        for (affine in listOf(false, true)) {
            val problem = intProblem(distinctFactor(5, affine), *Array(5) { IntDomain(0, 4) })
            val label = "scc chain affine=$affine"
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, label) { state ->
                state.tightenIntMax(0, 1) && state.tightenIntMax(1, 1) &&
                    state.tightenIntMin(2, 1) && state.tightenIntMax(2, 3) &&
                    state.tightenIntMin(3, 1) && state.tightenIntMax(3, 3) &&
                    state.tightenIntMin(4, 3)
            }
            assertEquals(Outcome.DEDUCTION, outcome, label)
        }
    }

    @Test
    fun `disjoint SCCs should imply every lazy and eager Hall deduction`() {
        for (affine in listOf(false, true)) {
            val problem = intProblem(
                distinctFactor(6, affine),
                IntDomain(0, 2),
                IntDomain(0, 2),
                IntDomain(1, 3),
                IntDomain(1, 3),
                IntDomain(0, 4),
                IntDomain(0, 5),
            )
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, "disjoint $affine") { s ->
                s.tightenIntMax(0, 1) && s.tightenIntMax(1, 1) &&
                    s.tightenIntMin(2, 2) && s.tightenIntMin(3, 2)
            }
            assertEquals(Outcome.DEDUCTION, outcome)
        }
    }

    @Test
    fun `overlapping diamond SCCs should imply every lazy and eager Hall deduction`() {
        for (affine in listOf(false, true)) {
            val problem = intProblem(
                distinctFactor(7, affine),
                IntDomain(0, 2),
                IntDomain(0, 2),
                IntDomain(1, 3),
                IntDomain(1, 3),
                IntDomain(1, 5),
                IntDomain(1, 5),
                IntDomain(3, 6),
            )
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, "diamond $affine") { s ->
                s.tightenIntMax(0, 1) && s.tightenIntMax(1, 1) &&
                    s.tightenIntMin(2, 2) && s.tightenIntMin(3, 2) &&
                    s.excludeIntValue(4, 3) && s.excludeIntValue(5, 3) &&
                    s.tightenIntMin(6, 4)
            }
            assertEquals(Outcome.DEDUCTION, outcome)
        }
    }

    @Test
    fun `incremental delta splitting an SCC should produce sound nested Hall cuts`() {
        for (affine in listOf(false, true)) {
            val problem = intProblem(
                distinctFactor(6, affine),
                IntDomain(0, 1),
                IntDomain(0, 1),
                *Array(4) { IntDomain(2, 5) },
            )
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, "delta split $affine") { s ->
                s.currentFactor = 0
                check(s.factorAt(0).propagate(s, 0))
                s.currentFactor = -1
                s.tightenIntMax(2, 3) && s.tightenIntMax(3, 3) &&
                    s.tightenIntMin(4, 3) && s.tightenIntMax(4, 4) &&
                    s.tightenIntMin(5, 4)
            }
            assertEquals(Outcome.DEDUCTION, outcome)
        }
    }

    @Test
    fun `incremental delta dropping a free value path should produce sound Hall cuts`() {
        for (affine in listOf(false, true)) {
            val problem = intProblem(
                distinctFactor(4, affine),
                IntDomain(0, 1),
                IntDomain(0, 1),
                IntDomain(1, 4).excludeValue(3),
                IntDomain(2, 3),
            )
            val outcome = PropagationReasonOracle.assertReasonsImply(problem, "delta free $affine") { s ->
                s.currentFactor = 0
                check(s.factorAt(0).propagate(s, 0))
                s.currentFactor = -1
                s.excludeIntValue(2, 4)
            }
            assertEquals(Outcome.DEDUCTION, outcome)
        }
    }
}
