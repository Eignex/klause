package com.eignex.klause.factor.scheduling

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CumulativePropagatorProfileTest {
    @Test
    fun `short grants should finish a feasible root with distinct completions`() {
        val n = 32
        val factor = Cumulative(IntArray(n) { it }, LongArray(n) { 1 }, LongArray(n) { 1 }, 32)
        val state = recordingState(intProblem(Array(n) { IntDomain(0, 100L + it) }, factor))
        state.beginRootFixpoint().forEach { }

        repeat(128) {
            state.workLimit = state.work + 8
            assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            if (!state.rootFixpointPending) return
        }
        error("The feasible root never reached a fixpoint")
    }

    @Test
    fun `a shave should cross more compulsory parts than fit in a grant`() {
        val n = 16
        val factor = Cumulative(IntArray(n) { it }, LongArray(n) { 1 }, LongArray(n) { 2 }, 3)
        val state = recordingState(intProblem(Array(n) {
            if (it == n - 1) IntDomain(0, 20) else IntDomain(it.toLong(), it.toLong())
        }, factor))
        state.beginRootFixpoint().forEach { }

        repeat(256) {
            state.workLimit = state.work + 5
            assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            if (!state.rootFixpointPending) {
                assertEquals(15L, state.intDomains[n - 1].min)
                return
            }
        }
        error("The blocked starts never cleared the profile")
    }

    @Test
    fun `a wake for an absent start should cost less than the first sweep`() {
        val n = 16
        val factor = Cumulative(
            IntArray(n) { it }, LongArray(n) { 1 }, LongArray(n) { 1 }, 3,
            presents = IntArray(n) { Lit.make(0, it != 0) },
        )
        val state = recordingState(intProblem(Array(n) { IntDomain(0, 100L + it) }, factor, numBoolVars = 1))
        check(state.pinBool(0, true))
        val before = state.work
        check(state.factorAt(0).propagate(state, 0))
        val sweep = state.work - before
        check(state.tightenIntMax(0, 50))

        val wake = state.work
        assertTrue(state.factorAt(0).propagate(state, 0))

        assertTrue(state.work - wake < sweep)
    }

    @Test
    fun `a smaller common window that still holds all energy should spare the edge sweeps`() {
        val factor = Cumulative(intArrayOf(0, 1, 2), LongArray(3) { 2 }, longArrayOf(2, 2, 3), 3)
        val state = recordingState(intProblem(Array(3) { IntDomain(0, 10) }, factor))
        val before = state.work
        check(state.factorAt(0).propagate(state, 0))
        val sweep = state.work - before
        check(state.tightenIntMax(1, 9))

        val wake = state.work
        assertTrue(state.factorAt(0).propagate(state, 0))

        assertTrue(state.work - wake < sweep)
    }

    @Test
    fun `losing common slack should resume forward edge finding without compulsory parts`() {
        val factor = Cumulative(intArrayOf(0, 1, 2), LongArray(3) { 2 }, longArrayOf(2, 2, 3), 3)
        val state = recordingState(intProblem(Array(3) { IntDomain(0, 10) }, factor))
        check(state.factorAt(0).propagate(state, 0))
        check(state.tightenIntMax(0, 2) && state.tightenIntMax(1, 2))

        repeat(64) {
            state.workLimit = state.work + 3
            try {
                assertTrue(state.factorAt(0).propagate(state, 0))
            } catch (_: FinitePropagationInterrupted) {
                return@repeat
            }
            assertEquals(3L, state.intDomains[2].min)
            return
        }
        error("The forward sweep never completed")
    }

    @Test
    fun `a changed start should invalidate the scanned prefix during a pause`() {
        val n = 12
        val factor = Cumulative(IntArray(n) { it }, LongArray(n) { 1 }, LongArray(n) { 2 }, 3)
        val state = recordingState(intProblem(Array(n) {
            if (it == 0) IntDomain(0, 1) else IntDomain(1, 100L + it)
        }, factor))
        state.workLimit = state.work + 3 * n + 4
        assertFailsWith<FinitePropagationInterrupted> { state.factorAt(0).propagate(state, 0) }

        check(state.setInt(0, 1))
        check(state.setInt(1, 1))
        state.workLimit = Long.MAX_VALUE

        assertFalse(state.factorAt(0).propagate(state, 0))
    }

    @Test
    fun `undo of a partial profile should let short grants filter the opposite edge`() {
        val factor = Cumulative(intArrayOf(0, 1, 2), LongArray(3) { 2 }, longArrayOf(2, 2, 3), 3)
        val state = recordingState(intProblem(Array(3) { IntDomain(0, 10) }, factor))
        val root = state.mark()
        check(state.tightenIntMax(0, 2) && state.tightenIntMax(1, 2))
        state.workLimit = state.work + 10
        assertFailsWith<FinitePropagationInterrupted> { state.factorAt(0).propagate(state, 0) }

        state.undoTo(root)
        check(state.tightenIntMin(0, 8) && state.tightenIntMin(1, 8))
        repeat(128) {
            state.workLimit = state.work + 2
            try {
                assertTrue(state.factorAt(0).propagate(state, 0))
            } catch (_: FinitePropagationInterrupted) {
                return@repeat
            }
            assertEquals(IntDomain(0, 7), state.intDomains[2])
            return
        }
        error("The reverse sweep never completed")
    }

    @Test
    fun `alternating edge finding demands should match grouped work and finish under short grants`() {
        val base = 256
        val tail = 128
        val n = base + tail
        val domains = Array(n) { i ->
            if (i < base) IntDomain(0, 127) else IntDomain(0, (384 + (i - base)).toLong())
        }
        val grouped = Cumulative(
            starts = IntArray(n) { it },
            durations = LongArray(n) { 1L },
            resources = LongArray(n) { i ->
                when {
                    i < base -> 1L
                    i < base + tail / 2 -> 1L
                    else -> 2L
                }
            },
            capacity = 2L,
        )
        val alternating = Cumulative(
            starts = IntArray(n) { it },
            durations = LongArray(n) { 1L },
            resources = LongArray(n) { i ->
                if (i < base || (i - base) % 2 == 0) 1L else 2L
            },
            capacity = 2L,
        )

        val groupedState = recordingState(intProblem(domains, grouped))
        val groupedStart = groupedState.work
        assertTrue(groupedState.factorAt(0).propagate(groupedState, 0))
        val groupedWork = groupedState.work - groupedStart

        val altState = recordingState(intProblem(domains, alternating))
        val altStart = altState.work
        assertTrue(altState.factorAt(0).propagate(altState, 0))
        val altWork = altState.work - altStart
        assertTrue(
            altWork <= groupedWork + 64,
            "expected alternating demands ($altWork) to match grouped demands ($groupedWork)",
        )
        for (i in base until n) assertEquals(128L, altState.intDomains[i].min)

        val granted = recordingState(intProblem(domains, alternating))
        granted.beginRootFixpoint().forEach { }
        var grants = 0
        while (granted.rootFixpointPending && grants < 50_000) {
            granted.workLimit = granted.work + 16
            assertNull(granted.advanceRootFixpoint(ExecutionControl.Never))
            grants++
        }
        assertFalse(granted.rootFixpointPending)
        for (i in base until n) assertEquals(128L, granted.intDomains[i].min)
    }

    @Test
    fun `alternating edge finding should advance under one work unit grants`() {
        val unitBase = 8
        val unitTail = 4
        val unitN = unitBase + unitTail
        val unitDomains = Array(unitN) { i ->
            if (i < unitBase) IntDomain(0, 3) else IntDomain(0, (12 + (i - unitBase)).toLong())
        }
        val unitFactor = Cumulative(
            starts = IntArray(unitN) { it },
            durations = LongArray(unitN) { 1L },
            resources = LongArray(unitN) { i -> if (i < unitBase || (i - unitBase) % 2 == 0) 1L else 2L },
            capacity = 2L,
        )
        val unitState = recordingState(intProblem(unitDomains, unitFactor))
        var unitGrants = 0
        var finished = false
        while (unitGrants < 2_000) {
            unitGrants++
            unitState.workLimit = unitState.work + 1
            try {
                assertTrue(unitState.factorAt(0).propagate(unitState, 0))
                finished = true
                break
            } catch (_: FinitePropagationInterrupted) {
                continue
            }
        }
        assertTrue(finished, "alternating edge finding did not finish under one work unit grants")
        assertTrue(unitGrants > 1)
        for (i in unitBase until unitN) assertEquals(4L, unitState.intDomains[i].min)
    }

    @Test
    fun `alternating edge finding deductions should be implied by their reasons`() {
        val factor = Cumulative(
            starts = intArrayOf(0, 1, 2, 3, 4, 5),
            durations = longArrayOf(1, 1, 1, 1, 1, 1),
            resources = longArrayOf(3, 3, 1, 2, 1, 2),
            capacity = 3,
        )
        val problem = intProblem(
            arrayOf(
                IntDomain(0, 2), IntDomain(0, 2),
                IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 3),
            ),
            factor,
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "alternating-edge-deduction") { state ->
                state.cumulativeUnarySubsets = false
                state.tightenIntMax(0, 1) && state.tightenIntMax(1, 1)
            },
        )
    }

    @Test
    fun `profile height pruning over many segments should respect short grants and tighten bounds`() {
        val m = 64
        val n = 2 * m
        val starts = IntArray(n) { it }
        val durations = LongArray(n) { if (it < m) 1L else m.toLong() }
        val resources = LongArray(n) { 2L }
        val resourceVars = IntArray(n) { n + it }
        val domains = Array(2 * n) { idx ->
            when {
                idx < m -> IntDomain(idx.toLong(), idx.toLong())
                idx < n -> IntDomain(0, 0)
                else -> IntDomain(1, 2)
            }
        }
        val active = Cumulative(starts, durations, resources, (m + 1).toLong(), resourceVars = resourceVars)
        val state = recordingState(intProblem(domains, active))
        state.beginRootFixpoint().forEach { }

        var polls = 0
        val limit = 12
        assertNull(state.advanceRootFixpoint(ExecutionControl { ++polls >= limit }))
        assertTrue(state.rootFixpointPending)
        assertFalse(state.runCancelled)
        assertEquals(limit, polls)

        var grants = 0
        while (state.rootFixpointPending && grants < 5_000) {
            state.workLimit = state.work + 12
            assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            grants++
        }
        assertFalse(state.rootFixpointPending)
        for (i in 0 until n) assertEquals(1L, state.intDomains[n + i].max)

        val slack = Cumulative(starts, durations, resources, (m + 2).toLong(), resourceVars = resourceVars)
        val slackState = recordingState(intProblem(domains, slack))
        val before = slackState.work
        assertTrue(slackState.factorAt(0).propagate(slackState, 0))
        val slackWork = slackState.work - before
        assertTrue(slackWork < m * m, "expected sub-quadratic work on slack profile, got $slackWork")
        for (i in 0 until n) assertEquals(2L, slackState.intDomains[n + i].max)
    }

    @Test
    fun `profile height pruning should advance under one work unit grants`() {
        val smallM = 8
        val smallN = 2 * smallM
        val smallFactor = Cumulative(
            starts = IntArray(smallN) { it },
            durations = LongArray(smallN) { if (it < smallM) 1L else smallM.toLong() },
            resources = LongArray(smallN) { 2L },
            capacity = (smallM + 1).toLong(),
            resourceVars = IntArray(smallN) { smallN + it },
        )
        val smallDomains = Array(2 * smallN) { idx ->
            when {
                idx < smallM -> IntDomain(idx.toLong(), idx.toLong())
                idx < smallN -> IntDomain(0, 0)
                else -> IntDomain(1, 2)
            }
        }
        val smallState = recordingState(intProblem(smallDomains, smallFactor))
        var smallGrants = 0
        var finished = false
        while (smallGrants < 2_000) {
            smallGrants++
            smallState.workLimit = smallState.work + 1
            try {
                assertTrue(smallState.factorAt(0).propagate(smallState, 0))
                finished = true
                break
            } catch (_: FinitePropagationInterrupted) {
                continue
            }
        }
        assertTrue(finished, "profile height pruning did not finish under one work unit grants")
        assertTrue(smallGrants > 1)
        for (i in 0 until smallN) assertEquals(1L, smallState.intDomains[smallN + i].max)
    }

    @Test
    fun `multi segment height pruning deductions should be implied by their reasons`() {
        val factor = Cumulative(
            starts = intArrayOf(0, 1, 2, 3),
            durations = longArrayOf(3, 1, 1, 1),
            resources = longArrayOf(3, 3, 3, 3),
            capacity = 4,
            resourceVars = intArrayOf(4, 5, 6, 7),
        )
        val problem = intProblem(
            arrayOf(
                IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2),
                IntDomain(1, 3), IntDomain(1, 3), IntDomain(1, 3), IntDomain(1, 3),
            ),
            factor,
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "multi-segment-height-deduction") { state ->
                state.setInt(0, 0) &&
                    state.setInt(1, 0) &&
                    state.setInt(2, 1) &&
                    state.setInt(3, 2) &&
                    state.tightenIntMin(6, 2)
            },
        )
    }

    @Test
    fun `start aliased to duration should keep every solution when shaving both bounds`() {
        val problem = Problem(
            numBoolVars = 0,
            intDomains = arrayOf(
                IntDomain(0, 2),
                IntDomain(1, 4),
                IntDomain(2, 6),
                IntDomain(0, 6),
                IntDomain(1, 1),
            ),
            factors = listOf(
                Cumulative(
                    starts = intArrayOf(0, 1, 3),
                    durations = longArrayOf(2, 1, 6),
                    resources = longArrayOf(3, 3, 1),
                    capacity = 3,
                    durationVars = intArrayOf(0, 4, 3),
                ),
                Linear(intArrayOf(-1, 1), intArrayOf(1, 2), LinearOp.LE, -2),
            ),
        )

        val solutions = BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { listOf(it.ints[0], it.ints[1], it.ints[2], it.ints[3]) }
            .toSet()

        assertEquals(13, solutions.size)
    }

    @Test
    fun `height pruning should not subtract a negative demand lower bound`() {
        val problem = intProblem(
            arrayOf(IntDomain(0, 0), IntDomain(-2, 3), IntDomain(0, 3)),
            Cumulative(
                starts = intArrayOf(0, 0),
                durations = longArrayOf(2, 2),
                resources = longArrayOf(3, 3),
                capacity = 3,
                resourceVars = intArrayOf(1, 2),
            ),
        )

        val solutions = BacktrackSolver(problem.bake()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.ints[1] to it.ints[2] }
            .toSet()

        assertEquals(18, solutions.size)
    }
}
