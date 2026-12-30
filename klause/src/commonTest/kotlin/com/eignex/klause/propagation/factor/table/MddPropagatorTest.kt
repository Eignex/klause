package com.eignex.klause.propagation.factor.table

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.citedAtoms
import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.AtomKind
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.excludeIntValues
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.holeReasonFor
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.rootPropagatedState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MddPropagatorTest {

    private val diagonal = Mdd(
        seq = intArrayOf(0, 1),
        numStatesPerLayer = intArrayOf(1, 4, 1),
        layerStarts = intArrayOf(0, 12, 24),
        transitions = longArrayOf(
            0, 0, 0, 0, 1, 1, 0, 2, 2, 0, 3, 3,
            0, 0, 0, 1, 1, 0, 2, 2, 0, 3, 3, 0,
        ),
        initial = 0,
        accepting = intArrayOf(0),
        recordStride = 3,
    )

    @Test
    fun `dead interval edges should share one interruptible history scan`() {
        val edges = 64
        val transitions = LongArray(3 * (edges + 3))
        for (i in 0 until edges) transitions[3 * i + 1] = 1L
        longArrayOf(0, 0, 1, 0, 1, 0, 1, 0, 0).copyInto(transitions, 3 * edges)
        val diagram = Mdd(
            seq = intArrayOf(0, 1),
            numStatesPerLayer = intArrayOf(1, 2, 1),
            layerStarts = intArrayOf(0, 3 * (edges + 1), transitions.size),
            transitions = transitions,
            initial = 0,
            accepting = intArrayOf(0),
            recordStride = 3,
            symbolHi = LongArray(edges) { 2L } + longArrayOf(1025, 1, 0),
        )
        val state = rootPropagatedState(intProblem(diagram, IntDomain(0, 1025), IntDomain(0, 1)))
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        check(state.excludeIntValues(0, LongArray(512) { it + 1L }, null))
        assertNull(state.runToFixpoint(allFactors = false))
        val marker = assertNotNull(state.intMaxAntecedents[1])
        state.workLimit = state.work + 400

        assertNull(state.reasonOf(marker))

        assertTrue(state.runCancelled)
        state.runCancelled = false
        state.workLimit = state.work + 16_384
        assertEquals(
            listOf(Triple(0, AtomKind.EQ, 1L), Triple(0, AtomKind.EQ, 2L)),
            state.citedAtoms(marker),
        )
    }

    @Test
    fun `interrupted incremental mdd filtering should resume and restore sibling reachability`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 3) }, arrayOf<Factor>(diagonal))
        val state = rootPropagatedState(problem, resumable = true)
        val root = state.mark()
        state.currentLevel = 1
        check(state.excludeIntValue(0, 1))
        state.beginSeedFixpoint().forEach { }
        state.workLimit = state.work + 4

        assertNull(state.advanceRootFixpoint(ExecutionControl.Never))

        assertTrue(state.rootFixpointPending)
        state.workLimit = Long.MAX_VALUE
        while (state.rootFixpointPending) assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        assertFalse(1L in state.intDomains[1])
        state.undoTo(root)
        state.currentLevel = 1
        check(state.excludeIntValue(0, 2))
        assertNull(state.runToFixpoint(allFactors = false))
        assertTrue(1L in state.intDomains[1])
        assertFalse(2L in state.intDomains[1])
    }

    @Test
    fun `interior removals should propagate in both directions without moving bounds`() {
        for (source in 0..1) {
            val problem = Problem(0, 2, Array(2) { IntDomain(0, 3) }, arrayOf<Factor>(diagonal))
            val state = rootPropagatedState(problem)
            state.currentLevel = 1
            check(state.excludeIntValue(source, 1))

            assertNull(state.runToFixpoint(allFactors = false))

            assertFalse(1L in state.intDomains[1 - source])
            assertEquals(0L, state.intDomains[1 - source].min)
            assertEquals(3L, state.intDomains[1 - source].max)
        }
    }

    @Test
    fun `delayed mdd reasons should retain historical holes across sibling branches`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 3) }, arrayOf<Factor>(diagonal))
        val state = rootPropagatedState(problem)
        val mark = state.mark()
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        check(state.excludeIntValue(0, 1))
        assertNull(state.runToFixpoint(allFactors = false))
        val reason = assertNotNull(state.holeReasonFor(1, 1))
        check(state.excludeIntValue(0, 2) && state.tightenIntMax(0, 2))

        val cited = state.citedAtoms(reason)

        assertEquals(listOf(Triple(0, AtomKind.EQ, 1L)), cited)
        state.undoTo(mark)
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        check(state.excludeIntValue(0, 2))
        assertNull(state.runToFixpoint(allFactors = false))
        assertTrue(1L in state.intDomains[1])
        val sibling = state.citedAtoms(state.holeReasonFor(1, 2))
        assertEquals(listOf(Triple(0, AtomKind.EQ, 2L)), sibling)
    }

    @Test
    fun `cost bounds should exclude weighted paths cut by an interior hole`() {
        val factor = Mdd(
            seq = intArrayOf(0),
            numStatesPerLayer = intArrayOf(1, 1),
            layerStarts = intArrayOf(0, 12),
            transitions = longArrayOf(0, 0, 0, 4, 0, 1, 0, 1, 0, 2, 0, 7),
            initial = 0,
            accepting = intArrayOf(0),
            recordStride = 4,
            cost = 1,
        )
        val problem = Problem(0, 2, arrayOf(IntDomain(0, 2), IntDomain(0, 9)), arrayOf<Factor>(factor))
        val state = rootPropagatedState(problem)
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        check(state.excludeIntValue(0, 1))

        assertNull(state.runToFixpoint(allFactors = false))

        assertEquals(4L, state.intDomains[1].min)
        val cited = state.citedAtoms(state.intMinAntecedents[1])
        assertEquals(listOf(Triple(0, AtomKind.EQ, 1L)), cited)
    }

    @Test
    fun `mdd deductions should be implied by their reasons under carved holes`() {
        val transitions = longArrayOf(
            0, 0, 0, 0, 1, 1, 0, 2, 2,
            0, 0, 0, 1, 1, 0, 2, 2, 1,
            0, 0, 0, 0, 2, 0, 1, 1, 0,
        )
        val mdd = Mdd(
            intArrayOf(0, 1, 2), intArrayOf(1, 3, 2, 1), intArrayOf(0, 9, 18, 27),
            transitions, initial = 0, accepting = intArrayOf(0), recordStride = 3,
        )
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 2) }, listOf(mdd))
        val d = PropagationReasonOracle.assertReasonsImply(problem, "mdd-deduction") { state ->
            state.excludeIntValue(0, 1) && state.tightenIntMax(2, 1)
        }
        assertEquals(Outcome.DEDUCTION, d)
        val c = PropagationReasonOracle.assertReasonsImply(problem, "mdd-conflict") { state ->
            state.excludeIntValue(0, 1) && state.tightenIntMax(2, 1) &&
                state.excludeIntValue(0, 0) && state.excludeIntValue(2, 1)
        }
        assertEquals(Outcome.CONFLICT, c)
    }

    @Test
    fun `cost mdd deductions should be implied by their reasons`() {
        val transitions = longArrayOf(
            0, 0, 0, 1, 0, 1, 1, 3, 0, 2, 1, 4,
            0, 0, 0, 1, 0, 1, 1, 2, 1, 1, 0, 2, 1, 2, 1, 3,
            0, 0, 0, 1, 1, 2, 0, 3,
        )
        val mdd = Mdd(
            intArrayOf(0, 1, 2), intArrayOf(1, 2, 2, 1), intArrayOf(0, 12, 28, 36),
            transitions, initial = 0, accepting = intArrayOf(0), recordStride = 4, cost = 3,
        )
        val domains = Array(4) { if (it == 3) IntDomain(0, 9) else IntDomain(0, 2) }
        val problem = Problem(0, 4, domains, listOf(mdd))
        val d = PropagationReasonOracle.assertReasonsImply(problem, "cost-mdd-deduction") { state ->
            state.tightenIntMax(3, 5)
        }
        assertEquals(Outcome.DEDUCTION, d)
        val c = PropagationReasonOracle.assertReasonsImply(problem, "cost-mdd-conflict") { state ->
            state.tightenIntMax(3, 2)
        }
        assertEquals(Outcome.CONFLICT, c)
    }

    @Test
    fun `an mdd prune should cite only the bounds its cut of the diagram crosses`() {
        val problem = intProblem(
            Mdd(
                seq = intArrayOf(0, 1, 2),
                numStatesPerLayer = intArrayOf(1, 3, 1, 1),
                layerStarts = intArrayOf(0, 9, 18, 27),
                transitions = longArrayOf(
                    0, 0, 0, 0, 1, 1, 0, 2, 2,
                    0, 0, 0, 1, 1, 0, 2, 2, 0,
                    0, 0, 0, 0, 1, 0, 0, 2, 0,
                ),
                initial = 0,
                accepting = intArrayOf(0),
                recordStride = 3,
            ),
            *Array(3) { IntDomain(0, 2) },
        )
        val state = recordingState(problem, level = 1)
        check(state.tightenIntMax(0, 1L) && state.tightenIntMin(2, 1L))
        state.currentFactor = 0

        check(state.factorAt(0).propagate(state, 0))

        val cited = state.citedAtoms(state.intMaxAntecedents[1])
        assertEquals(listOf(Triple(0, AtomKind.LE, 1L)), cited)
    }

    @Test
    fun `weighted mdd propagation should reject unattainable fixed cost between path extrema`() {
        val factor = Mdd(
            seq = intArrayOf(0),
            numStatesPerLayer = intArrayOf(1, 1),
            layerStarts = intArrayOf(0, 8),
            transitions = longArrayOf(0, 7, 0, 0, 0, 7, 0, 2),
            initial = 0,
            accepting = intArrayOf(0),
            recordStride = 4,
            cost = 1,
        )
        val problem = intProblem(factor, IntDomain(7, 7), IntDomain(1, 1))
        val state = PropagationState(problem, Assumptions.None)

        val conflict = state.runToFixpoint(allFactors = true)

        assertNotNull(conflict)
        assertIs<SolveResult.Unsat>(BacktrackSolver(problem.bake()).solve(BacktrackParams(randomSeed = 0L)))
    }

    @Test
    fun `weighted mdd unattainable cost conflict should produce sound learning reasons`() {
        val factor = Mdd(
            seq = intArrayOf(0),
            numStatesPerLayer = intArrayOf(1, 1),
            layerStarts = intArrayOf(0, 12),
            transitions = longArrayOf(0, 7, 0, 0, 0, 7, 0, 2, 0, 8, 0, 1),
            initial = 0,
            accepting = intArrayOf(0),
            recordStride = 4,
            cost = 1,
        )
        val problem = intProblem(factor, IntDomain(7, 8), IntDomain(0, 2))

        val outcome = PropagationReasonOracle.assertReasonsImply(problem, "unattainable-cost-conflict") { state ->
            state.setInt(0, 7L) && state.setInt(1, 1L)
        }

        assertEquals(Outcome.CONFLICT, outcome)
    }

    @Test
    fun `weighted mdd propagation should accept large reachable weights without infinity confusion`() {
        val weight = Long.MAX_VALUE / 4
        val factor = Mdd(
            seq = intArrayOf(0),
            numStatesPerLayer = intArrayOf(1, 1),
            layerStarts = intArrayOf(0, 4),
            transitions = longArrayOf(0, 7, 0, weight),
            initial = 0,
            accepting = intArrayOf(0),
            recordStride = 4,
            cost = 1,
        )
        val problem = intProblem(factor, IntDomain(7, 7), IntDomain(weight, weight))
        val state = PropagationState(problem, Assumptions.None)

        val conflict = state.runToFixpoint(allFactors = true)

        assertNull(conflict)
        assertEquals(weight, state.intDomains[1].min)
        assertEquals(weight, state.intDomains[1].max)
    }
}
