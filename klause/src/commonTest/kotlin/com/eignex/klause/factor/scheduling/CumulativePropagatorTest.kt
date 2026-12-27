package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.ConflictReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.propagate
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CumulativePropagatorTest {

    @Test
    fun `equal task counts should use the current resource capacity after undo`() {
        val factor = Cumulative(
            starts = intArrayOf(0, 1, 2),
            durations = longArrayOf(2, 2, 2),
            resources = longArrayOf(2, 2, 3),
            capacity = 7,
            capacityVar = 3,
        )
        val problem = intProblem(factor, IntDomain(5, 7), IntDomain(5, 7), IntDomain(5, 15), IntDomain(3, 7))
        val state = recordingState(problem)
        val root = state.mark()
        state.currentLevel = 1
        check(state.setInt(3, 7))
        state.currentFactor = 0
        check(state.factorAt(0).propagate(state, 0))
        assertEquals(5L, state.intDomains[2].min)

        state.undoTo(root)
        state.currentLevel = 1
        check(state.setInt(3, 3))
        state.currentFactor = 0
        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(8L, state.intDomains[2].min)
    }

    @Test
    fun `a high demand subset should conflict without compulsory parts`() {
        val problem = Problem(0, 4, arrayOf(
            IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 2), IntDomain(100, 100),
        ), arrayOf<Factor>(Cumulative(
            intArrayOf(0, 1, 2, 3), longArrayOf(2, 2, 2, 1), longArrayOf(2, 2, 2, 1), 3,
        )))

        val session = PropagationSession(PropagationProblem(problem), cumulativeUnarySubsets = true)

        assertTrue(session.isUnsatAtRoot)
    }

    @Test
    fun `a subset start bound should reach a linked row`() {
        val problem = Problem(0, 6, arrayOf(
            IntDomain(0, 5), IntDomain(0, 4), IntDomain(0, 3), IntDomain(0, 6),
            IntDomain(100, 100), IntDomain(0, 10),
        ), arrayOf(
            Cumulative(intArrayOf(4, 0, 1, 2, 3), longArrayOf(1, 1, 2, 3, 2), longArrayOf(1, 2, 2, 2, 2), 3),
            Linear(intArrayOf(1, 1), intArrayOf(3, 5), LinearOp.LE, 10),
        ))

        val session = PropagationSession(PropagationProblem(problem), cumulativeUnarySubsets = true)

        assertEquals(IntDomain(0, 4), session.intDomain(5))
    }

    @Test
    fun `the general capacity should still enforce low demand tasks`() {
        val problem = Problem(0, 5, arrayOf(
            IntDomain(0, 0), IntDomain(0, 4), IntDomain(0, 4), IntDomain(0, 0), IntDomain(0, 0),
        ), arrayOf<Factor>(Cumulative(
            intArrayOf(0, 1, 2, 3, 4), longArrayOf(2, 2, 2, 2, 2), longArrayOf(2, 2, 2, 1, 1), 3,
        )))

        val session = PropagationSession(PropagationProblem(problem), cumulativeUnarySubsets = true)

        assertTrue(session.isUnsatAtRoot)
    }

    @Test
    fun `subset deductions should exclude zero load tasks`() {
        val problem = Problem(0, 6, arrayOf(
            IntDomain(0, 4), IntDomain(0, 4), IntDomain(0, 4), IntDomain(1, 1),
            IntDomain(1, 1), IntDomain(100, 100),
        ), arrayOf<Factor>(Cumulative(
            intArrayOf(0, 1, 2, 3, 4, 5), longArrayOf(2, 2, 2, 0, 2, 1), longArrayOf(2, 2, 2, 2, 0, 1), 3,
        )))

        val session = PropagationSession(PropagationProblem(problem), cumulativeUnarySubsets = true)

        assertFalse(session.isUnsatAtRoot)
    }

    @Test
    fun `subset filtering should decline wide and unsafe time windows`() {
        for ((offset, upper) in listOf(0L to 10000L, (1L shl 40) + 1 to 6L)) {
            val problem = Problem(0, 5, arrayOf(
                IntDomain(offset, offset + 4), IntDomain(offset, offset + 4), IntDomain(offset, offset + 4),
                IntDomain(offset, offset + upper), IntDomain(100, 100),
            ), arrayOf<Factor>(Cumulative(
                intArrayOf(0, 1, 2, 3, 4), longArrayOf(2, 2, 2, 2, 1), longArrayOf(2, 2, 2, 2, 1), 3,
            )))

            val session = PropagationSession(PropagationProblem(problem), cumulativeUnarySubsets = true)

            assertFalse(session.isUnsatAtRoot)
            assertEquals(offset, session.intDomain(3).min)
        }
    }

    @Test
    fun `subset reasons should imply their bounds through aliases and holes`() {
        for (lower in listOf(false, true)) {
            for (offset in listOf(-4L, 0L)) {
                for (alias in listOf(false, true)) {
                    val highMax = offset + if (lower) 3 else 4
                    val candidateMax = offset + if (lower) 4 else 3
                    val problem = Problem(0, 5, arrayOf(
                        IntDomain(offset, highMax), IntDomain(offset, highMax), IntDomain(offset, highMax),
                        IntDomain(offset, candidateMax), IntDomain(offset + 20, offset + 20),
                    ), arrayOf<Factor>(Cumulative(
                        intArrayOf(if (alias) 0 else 4, 2, 0, 1, 3), LongArray(5) { 1 }, longArrayOf(1, 2, 2, 2, 2), 3,
                    )))

                    PropagationReasonOracle.assertReasonsImply(problem, "subset $lower $offset $alias") { state ->
                        state.cumulativeUnarySubsets = true
                        (0 until 3).all {
                            if (lower) state.tightenIntMax(it, offset + 2) else state.tightenIntMin(it, offset + 2)
                        } && state.excludeIntValue(3, offset + 1)
                    }
                }
            }
        }
    }

    private fun highDemandSubset() = Problem(0, 5, arrayOf(
        IntDomain(0, 9), IntDomain(0, 9), IntDomain(0, 9), IntDomain(0, 8), IntDomain(100, 100),
    ), arrayOf<Factor>(Cumulative(
        intArrayOf(4, 0, 1, 2, 3), longArrayOf(1, 2, 2, 2, 2), longArrayOf(1, 2, 2, 2, 2), 3,
    )))

    @Test
    fun `subset reasons should retain historical start bounds`() {
        val problem = highDemandSubset()
        val state = recordingState(problem, level = 1)
        state.cumulativeUnarySubsets = true
        check((0 until 3).all { state.tightenIntMax(it, 4) })
        state.currentFactor = 0
        check(state.factorAt(0).propagate(state, 0))
        val recorded = state.intMinAntecedents[3]
        state.currentFactor = -1
        state.currentLevel = 2
        check(state.tightenIntMax(0, 2))

        val reason = requireNotNull(state.reasonOf(recorded))

        val bounds = reason.map { lit ->
            val atom = Lit.variable(lit) - problem.numBoolVars
            "${state.atoms.intVar[atom]} ${state.atoms.kind[atom]} ${state.atoms.threshold[atom]}"
        }
        assertTrue("0 LE 4" in bounds)
        assertFalse("0 LE 2" in bounds)
    }

    @Test
    fun `undo should discard interrupted subset deductions and filter a sibling`() {
        val problem = highDemandSubset()
        val state = PropagationState(problem, Assumptions.None)
        state.cumulativeUnarySubsets = true
        state.beginRootFixpoint().forEach { }
        while (state.rootFixpointPending) assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        state.undoLogging = true
        val root = state.mark()
        state.currentLevel = 1
        check((0 until 3).all { state.tightenIntMax(it, 4) })
        state.beginSeedFixpoint().forEach { }
        val token = ExecutionControl(Cancellation { state.intDomains[3].min == 6L }, WorkMeter { })

        assertNull(state.advanceRootFixpoint(token))

        assertTrue(state.rootFixpointPending)
        assertEquals(6L, state.intDomains[3].min)
        state.undoTo(root)
        state.currentLevel = 1
        check((0 until 3).all { state.tightenIntMin(it, 4) })
        assertNull(state.runToFixpoint(allFactors = false))
        assertFalse(state.runCancelled)
        assertEquals(IntDomain(0, 3), state.intDomains[3])
    }

    @Test
    fun `unrepresentable energy windows should leave demand bounds unchanged`() {
        for ((duration, capacity) in listOf(2L to Long.MAX_VALUE, Long.MAX_VALUE to 1L)) {
            val problem = Problem(0, 3, arrayOf(IntDomain(0, 4), IntDomain(0, 4), IntDomain(0, 1)),
                arrayOf<Factor>(Cumulative(
                    intArrayOf(0, 1), longArrayOf(duration, duration), longArrayOf(1, 1), capacity,
                    resourceVars = intArrayOf(2, 2),
                )))
            val state = PropagationState(problem, Assumptions.None)

            assertTrue(problem.propagators[0].propagate(state, 0))

            assertEquals(IntDomain(0, 1), state.intDomains[2])
        }
    }

    @Test
    fun `capacity ceilings should not overflow when the prefix surface fits its window`() {
        val problem = Problem(0, 3, arrayOf(
            IntDomain(0, 0), IntDomain(Long.MAX_VALUE - 1L, Long.MAX_VALUE - 1L), IntDomain(0, 1),
        ), arrayOf<Factor>(Cumulative(
            intArrayOf(0, 1), longArrayOf(Long.MAX_VALUE, 1), longArrayOf(1, 0), 1, capacityVar = 2,
        )))
        val state = PropagationState(problem, Assumptions.None)

        assertTrue(problem.propagators[0].propagate(state, 0))

        assertEquals(IntDomain(1, 1), state.intDomains[2])
    }

    @Test
    fun `interrupted cumulative windows should rebuild before completing their root`() {
        for (limit in listOf(4, 10, 30)) {
            val n = 50
            val problem = Problem(0, n, Array(n) { IntDomain(0, 100L + it) }, arrayOf<Factor>(
                Cumulative(IntArray(n) { it }, LongArray(n) { 1L }, LongArray(n) { 1L }, n.toLong()),
            ))
            val state = PropagationState(problem, Assumptions.None)
            state.beginRootFixpoint().forEach { }
            var polls = 0

            assertNull(state.advanceRootFixpoint(ExecutionControl { ++polls >= limit }))

            assertTrue(state.rootFixpointPending)
            assertFalse(state.runCancelled)
            assertEquals(limit, polls)
            while (state.rootFixpointPending) assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            for (v in 0 until n) assertEquals(IntDomain(0, 100L + v), state.intDomains[v])
        }
    }

    @Test
    fun `undo should discard an interrupted cumulative bound and preserve sibling filtering`() {
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 4) }, arrayOf<Factor>(
            Cumulative(intArrayOf(0, 1, 2), longArrayOf(2, 2, 2), longArrayOf(1, 1, 1), 2),
        ))
        val state = PropagationState(problem, Assumptions.None)
        state.beginRootFixpoint().forEach { }
        while (state.rootFixpointPending) assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        state.undoLogging = true
        val root = state.mark()
        state.currentLevel = 1
        check(state.tightenIntMax(0, 0))
        check(state.tightenIntMax(1, 0))
        state.beginSeedFixpoint().forEach { }
        val token = ExecutionControl(Cancellation { state.intDomains[2].min == 2L }, WorkMeter { })

        assertNull(state.advanceRootFixpoint(token))

        assertTrue(state.rootFixpointPending)
        assertEquals(2L, state.intDomains[2].min)
        state.undoTo(root)
        state.currentLevel = 1
        check(state.tightenIntMin(0, 3))
        check(state.tightenIntMin(1, 3))
        assertNull(state.runToFixpoint(allFactors = false))
        assertFalse(state.runCancelled)
        assertEquals(IntDomain(0, 2), state.intDomains[2])
    }

    @Test
    fun `cumulative deductions over optional tasks should be implied by their reasons`() {
        val n = 3
        val problem = intProblem(
            Array(n) { IntDomain(0, 4) },
            Cumulative(
                starts = IntArray(n) { it },
                durations = longArrayOf(2L, 2L, 3L),
                resources = longArrayOf(1L, 2L, 1L),
                capacity = 2L,
                presents = IntArray(n) { Lit.make(it, true) },
            ),
            numBoolVars = n,
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "cumulative-deduction") { state ->
                state.pinBool(0, true) && state.pinBool(1, true) && state.setInt(1, 2) && state.tightenIntMax(0, 3)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "cumulative-conflict") { state ->
                state.pinBool(0, true) && state.pinBool(1, true) && state.setInt(1, 1) && state.tightenIntMax(0, 2)
            },
        )
    }

    @Test
    fun `energetic reasoning should cap a resource height that cannot fit the shared window`() {
        // Window energy 3 * 3 minus task 0's 2 * 2 leaves 5 over 3 units, so height1 <= 1.
        val problem = intProblem(
            Cumulative(
                starts = intArrayOf(0, 1),
                durations = longArrayOf(2, 3),
                resources = longArrayOf(2, 3),
                capacity = 3,
                resourceVars = intArrayOf(2, 3),
            ),
            IntDomain(0, 0), IntDomain(0, 0), IntDomain(2, 2), IntDomain(0, 3),
        )
        val state = recordingState(problem)
        state.currentFactor = 0
        assertTrue(problem.propagators[0].propagate(state, 0))
        assertEquals(1, state.intDomains[3].max)
    }

    @Test
    fun `profile height pruning should beat the energetic area bound at a compulsory peak`() {
        // A height-3 peak under capacity 5 caps height0 at 2; the energetic bound alone gives 4.
        val problem = intProblem(
            Cumulative(
                starts = intArrayOf(0, 1, 2, 3),
                durations = longArrayOf(4, 1, 1, 1),
                resources = longArrayOf(5, 1, 1, 1),
                capacity = 5,
                resourceVars = intArrayOf(4, 5, 6, 7),
            ),
            IntDomain(0, 0), IntDomain(0, 0), IntDomain(0, 0), IntDomain(0, 0),
            IntDomain(0, 5), IntDomain(1, 1), IntDomain(1, 1), IntDomain(1, 1),
        )
        val state = recordingState(problem)
        state.currentFactor = 0
        assertTrue(problem.propagators[0].propagate(state, 0))
        assertEquals(2, state.intDomains[4].max)
    }

    @Test
    fun `cumulative deductions over variable demands and capacity should be implied by their reasons`() {
        val n = 2
        val problem = intProblem(
            Cumulative(
                starts = IntArray(n) { it },
                durations = LongArray(n) { 1L },
                resources = LongArray(n) { 1L },
                capacity = 3,
                durationVars = IntArray(n) { n + it },
                resourceVars = IntArray(n) { 2 * n + it },
                capacityVar = 3 * n,
            ),
            *Array(3 * n + 1) {
                when {
                    it < n -> IntDomain(0, 3)
                    it < 2 * n -> IntDomain(1, 3)
                    else -> IntDomain(1, 2)
                }
            },
        )
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "cumulative-vars-deduction") { state ->
                state.setInt(0, 0) && state.setInt(2, 2) && state.setInt(1, 1) && state.setInt(3, 2)
            },
        )
        assertEquals(
            Outcome.CONFLICT,
            PropagationReasonOracle.assertReasonsImply(problem, "cumulative-vars-conflict") { state ->
                state.setInt(0, 0) &&
                    state.setInt(2, 2) &&
                    state.setInt(1, 1) &&
                    state.setInt(3, 2) &&
                    state.setInt(4, 2) &&
                    state.setInt(6, 2)
            },
        )
    }

    @Test
    fun `a height bound should cite only the compulsory parts stacked on its peak`() {
        val problem = intProblem(
            Cumulative(
                starts = intArrayOf(0, 1, 2, 3),
                durations = longArrayOf(4, 1, 1, 1),
                resources = longArrayOf(1, 1, 1, 1),
                capacity = 5,
                resourceVars = intArrayOf(4, 5, 6, 7),
            ),
            *Array(8) { if (it < 4) IntDomain(0, 9) else IntDomain(1, 5) },
        )
        val state = recordingState(problem, level = 1)
        check(state.tightenIntMax(0, 0) && state.tightenIntMax(1, 0) && state.tightenIntMax(2, 0))
        check(state.tightenIntMin(5, 2) && state.tightenIntMin(6, 1) && state.tightenIntMin(3, 6))
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))

        assertEquals(2, state.intDomains[4].max)
        val cited = state.reasonOf(state.intMaxAntecedents[4])!!.map { state.atoms.intVar[Lit.variable(it)] }.toSet()
        assertEquals(setOf(0, 1, 2, 5), cited)
    }

    @Test
    fun `time table domain wipeout should cite the tasks blocking every start`() {
        val problem = intProblem(
            Cumulative(
                starts = intArrayOf(0, 1, 2),
                durations = longArrayOf(5, 1, 1),
                resources = longArrayOf(2, 3, 3),
                capacity = 4,
            ),
            IntDomain(0, 4), IntDomain(0, 6), IntDomain(0, 6),
        )
        val state = recordingState(problem, level = 1)
        assertTrue(state.setInt(1, 3) && state.setInt(2, 5))
        state.currentFactor = 0

        assertFalse(state.factorAt(0).propagate(state, 0))

        val reason = assertNotNull(state.factorAt(0).conflictReason(state, 0))
        for (starts in listOf(longArrayOf(4, 3, 0), longArrayOf(0, 6, 5))) {
            val solution = Sample(BooleanArray(0), starts)
            assertTrue(reason.any { ConflictReasonOracle.litTrueUnder(problem, state, it, solution) })
        }
    }

    @Test
    fun `profile-overload reason should be a sound witness that omits non-covering tasks`() {
        val factor = Cumulative(
            starts = intArrayOf(0, 1, 2),
            durations = longArrayOf(2, 2, 2),
            resources = longArrayOf(2, 2, 2),
            capacity = 2,
        )
        val problem = intProblem(factor, IntDomain(0, 10), IntDomain(0, 10), IntDomain(0, 10))
        val state = recordingState(problem, level = 1)
        assertTrue(state.setInt(0, 0) && state.setInt(1, 0) && state.setInt(2, 8))
        state.currentFactor = 0
        assertFalse(state.factorAt(0).propagate(state, 0))

        val reason = state.factorAt(0).conflictReason(state, 0)
        assertTrue(reason != null && reason.isNotEmpty())
        for (lit in reason) {
            assertTrue(state.litFalse(lit), "lit=$lit")
        }
        assertEquals(2, reason.size)
    }

    @Test
    fun `overload check should detect energy infeasibility that time-tabling misses`() {
        val factor = Cumulative(
            starts = intArrayOf(0, 1, 2),
            durations = longArrayOf(3, 3, 3),
            resources = longArrayOf(1, 1, 1),
            capacity = 1,
        )
        val p = intProblem(factor, IntDomain(0, 3), IntDomain(0, 3), IntDomain(0, 3))
        val baked = p.propagate()
        assertTrue(baked is PropagationResult.Unsat, "$baked")
    }

    @Test
    fun `propagator should shave a start that would overlap a mandatory part`() {
        val factor = Cumulative(
            starts = intArrayOf(0, 1),
            durations = longArrayOf(4, 2),
            resources = longArrayOf(1, 1),
            capacity = 1,
        )
        val problem = intProblem(factor, IntDomain(0, 0), IntDomain(0, 4))
        val result = problem.propagate()
        assertTrue(result is PropagationResult.Implied, "$result")
        assertEquals(4, result.ints[1])
    }

    @Test
    fun `overlapping demands that sum past the long range should conflict`() {
        val factor = Cumulative(
            starts = intArrayOf(0, 1),
            durations = longArrayOf(1, 1),
            resources = longArrayOf(1L shl 62, 1L shl 62),
            capacity = Long.MAX_VALUE,
        )
        val problem = intProblem(factor, IntDomain(0, 0), IntDomain(0, 0))

        assertIs<PropagationResult.Unsat>(problem.propagate())
    }

    @Test
    fun `tasks that overlap while running past the long range should conflict`() {
        for (start in longArrayOf(Long.MAX_VALUE - 1, Long.MAX_VALUE)) {
            val factor = Cumulative(
                starts = intArrayOf(0, 1),
                durations = longArrayOf(5, 5),
                resources = longArrayOf(2, 2),
                capacity = 3,
            )
            val problem = intProblem(factor, IntDomain(start, start), IntDomain(start, start))

            assertIs<PropagationResult.Unsat>(problem.propagate(), "start $start")
        }
    }

    @Test
    fun `an overload at the lowest starts should conflict`() {
        val first = Long.MIN_VALUE + 1
        val factor = Cumulative(
            starts = intArrayOf(0, 1),
            durations = longArrayOf(9, 9),
            resources = longArrayOf(2, 2),
            capacity = 3,
        )
        val problem = intProblem(factor, IntDomain(first, first + 4), IntDomain(first, first + 4))

        assertIs<PropagationResult.Unsat>(problem.propagate())
    }

    @Test
    fun `a task of negative duration should keep its start inside another task`() {
        val factor = Cumulative(
            starts = intArrayOf(0, 1),
            durations = longArrayOf(5, 6),
            resources = longArrayOf(2, 2),
            capacity = 3,
            durationVars = intArrayOf(2, 3),
        )
        val problem = intProblem(
            factor, IntDomain(10, 20), IntDomain(5, 6), IntDomain(-3, -3), IntDomain(6, 6),
        )

        val result = problem.propagate()

        assertIs<PropagationResult.Implied>(result)
        assertNull(result.deductions.intMinOrNull(0))
    }

    @Test
    fun `edge finding should retain original task ids across zero demand gaps`() {
        val factor = Cumulative(
            starts = intArrayOf(0, 1, 2, 3),
            durations = longArrayOf(2, 2, 2, 2),
            resources = longArrayOf(2, 0, 2, 3),
            capacity = 3,
        )
        val problem = intProblem(factor, IntDomain(0, 2), IntDomain(0, 10), IntDomain(0, 2), IntDomain(0, 10))

        val result = assertIs<PropagationResult.Implied>(problem.propagate())

        assertEquals(3, result.deductions.intMinOrNull(3))
        assertNull(result.deductions.intMinOrNull(1))
    }

    @Test
    fun `edge-finding should tighten a start past where time-tabling can reach`() {
        // No task has a compulsory part; theta = {A, B} has envelope 8, so est(C) >= ceil(8 / 3) = 3.
        val factor = Cumulative(
            starts = intArrayOf(0, 1, 2),
            durations = longArrayOf(2, 2, 2),
            resources = longArrayOf(2, 2, 3),
            capacity = 3,
        )
        val problem = intProblem(factor, IntDomain(0, 2), IntDomain(0, 2), IntDomain(0, 10))
        val result = problem.propagate()
        assertTrue(result is PropagationResult.Implied, "$result")
        assertEquals(3, result.deductions.intMinOrNull(2))
    }

    @Test
    fun `edge-finding should tighten a latest start without compulsory parts`() {
        val problem = intProblem(
            Cumulative(
                starts = intArrayOf(0, 1, 2),
                durations = longArrayOf(2, 2, 2),
                resources = longArrayOf(2, 2, 3),
                capacity = 3,
            ),
            IntDomain(8, 10), IntDomain(8, 10), IntDomain(0, 10),
        )

        val result = problem.propagate()

        assertIs<PropagationResult.Implied>(result)
        assertEquals(7, result.deductions.intMaxOrNull(2))
    }

    @Test
    fun `edge-finding should not push a task that can run before the cluster`() {
        val factor = Cumulative(
            starts = intArrayOf(0, 1),
            durations = longArrayOf(1, 1),
            resources = longArrayOf(1, 1),
            capacity = 1,
        )
        val problem = intProblem(factor, IntDomain(1, 1), IntDomain(0, 3))
        val ok = problem.propagate(Assumptions(ints = mapOf(1 to 0)))
        assertTrue(ok is PropagationResult.Implied, "$ok")
    }

    @Test
    fun `edge-finding should not push a task past a subset with no leftover energy`() {
        val factor = Cumulative(
            starts = intArrayOf(0, 1, 2),
            durations = longArrayOf(16, 5, 4),
            resources = longArrayOf(2, 10, 11),
            capacity = 13,
        )
        val problem = intProblem(factor, IntDomain(1, 30), IntDomain(1, 30), IntDomain(1, 30))

        val result = problem.propagate(Assumptions(ints = mapOf(1 to 5L, 2 to 1L)))

        assertIs<PropagationResult.Implied>(result)
        assertEquals(null, result.deductions.intMinOrNull(0))
    }

    @Test
    fun `edge-finding should accept a satisfiable model whose window energy exceeds the long range`() {
        // Four tasks fill the resource and the fifth has room at any other time.
        val factor = Cumulative(
            starts = intArrayOf(0, 1, 2, 3, 4),
            durations = longArrayOf(1, 1, 1, 1, 1),
            resources = LongArray(5) { 1L shl 30 },
            capacity = 1L shl 32,
        )
        val problem = intProblem(factor, *Array(5) { IntDomain(0, 1L shl 31) })

        assertIs<PropagationResult.Implied>(problem.propagate())
    }

    @Test
    fun `edge-finding should accept a satisfiable model at far negative starts`() {
        val origin = -(1L shl 60)
        val factor = Cumulative(
            starts = intArrayOf(0, 1),
            durations = longArrayOf(1, 1),
            resources = longArrayOf(2, 2),
            capacity = 4,
        )
        val problem = intProblem(
            factor, IntDomain(origin - 20, origin + 50), IntDomain(origin - 10, origin - 5),
        )

        assertIs<PropagationResult.Implied>(problem.propagate())
    }

    @Test
    fun `edge finding reasons should cite omega windows on tied earliest starts`() {
        val factor = Cumulative(
            starts = intArrayOf(0, 1, 2, 3, 4),
            durations = longArrayOf(2, 2, 2, 10, 9),
            resources = longArrayOf(2, 3, 3, 2, 3),
            capacity = 5,
        )
        val problem = intProblem(
            factor,
            IntDomain(4, 10),
            IntDomain(0, 9),
            IntDomain(0, 9),
            IntDomain(0, 2),
            IntDomain(0, 8),
        )

        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "cumulative-tied-est-edge") { state ->
                state.tightenIntMin(1, 4) && state.tightenIntMax(1, 6) &&
                    state.tightenIntMin(2, 4) && state.tightenIntMax(2, 6)
            },
        )
    }

    @Test
    fun `edge finding reasons should stay sound after earlier tasks tighten in the same pass`() {
        val factor = Cumulative(
            starts = intArrayOf(0, 1, 2, 3, 4, 5, 6, 7, 8, 9),
            durations = longArrayOf(3, 10, 5, 5, 5, 5, 2, 2, 1, 12),
            resources = longArrayOf(6, 3, 1, 1, 1, 1, 3, 2, 1, 1),
            capacity = 6,
        )
        val problem = intProblem(
            factor,
            IntDomain(0, 12),
            IntDomain(0, 5),
            IntDomain(0, 10),
            IntDomain(0, 10),
            IntDomain(0, 10),
            IntDomain(0, 10),
            IntDomain(0, 13),
            IntDomain(0, 13),
            IntDomain(0, 14),
            IntDomain(0, 30),
        )
        val state = recordingState(problem, level = 1)
        check(state.setInt(0, 2))
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))

        assertEquals(5L, state.intDomains[9].min)
        val reason = assertNotNull(state.reasonOf(state.intMinAntecedents[9]))
        val solution = Sample(BooleanArray(0), longArrayOf(0, 5, 5, 5, 10, 10, 3, 3, 3, 4))
        assertTrue(reason.any { ConflictReasonOracle.litTrueUnder(problem, state, it, solution) })
    }

    @Test
    fun `time-tabling should shave starts while durations demands and capacity are unfixed`() {
        val factor = Cumulative(
            starts = intArrayOf(0, 1),
            durations = longArrayOf(3, 2),
            resources = longArrayOf(2, 2),
            capacity = 3,
            durationVars = intArrayOf(2, 3),
            resourceVars = intArrayOf(4, 5),
            capacityVar = 6,
        )
        val problem = intProblem(
            factor,
            IntDomain(0, 5), IntDomain(0, 5),
            IntDomain(3, 5), IntDomain(2, 4),
            IntDomain(2, 3), IntDomain(2, 3),
            IntDomain(2, 3),
        )
        val state = recordingState(problem, level = 1)
        check(state.tightenIntMax(0, 1))
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(3L, state.intDomains[1].min)
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "cumulative-unfixed-tt") { s ->
                s.tightenIntMax(0, 1)
            },
        )
    }

    @Test
    fun `reverse edge finding reasons should cite only the mirrored subset and stay sound`() {
        val factor = Cumulative(
            starts = intArrayOf(0, 1, 2, 3),
            durations = longArrayOf(4, 4, 3, 1),
            resources = longArrayOf(3, 3, 3, 1),
            capacity = 4,
        )
        val problem = intProblem(
            factor,
            IntDomain(0, 12),
            IntDomain(0, 12),
            IntDomain(0, 12),
            IntDomain(0, 20),
        )
        val state = recordingState(problem, level = 1)
        check(state.tightenIntMin(0, 4) && state.tightenIntMax(0, 8))
        check(state.tightenIntMin(1, 4) && state.tightenIntMax(1, 8))
        check(state.tightenIntMax(2, 9) && state.tightenIntMin(3, 15))
        state.currentFactor = 0

        assertTrue(state.factorAt(0).propagate(state, 0))
        assertEquals(3L, state.intDomains[2].max)
        val reason = assertNotNull(state.reasonOf(state.intMaxAntecedents[2]))
        val citedVars = reason.map { state.atoms.intVar[Lit.variable(it)] }.toSet()
        assertFalse(3 in citedVars, "unrelated task 3 must not be cited in reverse edge reason")
        assertEquals(
            Outcome.DEDUCTION,
            PropagationReasonOracle.assertReasonsImply(problem, "cumulative-reverse-edge") { s ->
                s.tightenIntMin(0, 4) && s.tightenIntMax(0, 8) &&
                    s.tightenIntMin(1, 4) && s.tightenIntMax(1, 8) && s.tightenIntMax(2, 9)
            },
        )
    }

    @Test
    fun `cumulative time-tabling should skip shaving when peak compulsory load fits every task`() {
        val fixed = 24
        val count = fixed + 100
        val domains = Array(2 * count) { idx ->
            when {
                idx < fixed -> IntDomain(idx * 4L, idx * 4L)
                idx < count -> IntDomain(0, 100)
                idx < count + fixed -> IntDomain(2, 4)
                else -> IntDomain(96, 100)
            }
        }
        val problem = Problem(
            0,
            domains.size,
            domains,
            arrayOf<Factor>(
                Cumulative(
                    starts = IntArray(count) { it },
                    durations = LongArray(count) { if (it < fixed) 2L else 96L },
                    resources = LongArray(count) { 10L },
                    capacity = 1000L,
                    durationVars = IntArray(count) { count + it },
                ),
            ),
        )
        var polls = 0
        val session = PropagationSession(problem, ExecutionControl { ++polls >= 25 }, propagationCancelFloor = 0)

        val result = session.seed(Assumptions.None)

        assertIs<PropagationResult.Implied>(result)
    }
}
