package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.ClausePropagator
import com.eignex.klause.factor.litVars
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.SharingMemoryObservation
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class BoolWatcherIndexTest {
    @Test
    fun `empty staged watch capacity counts one backing across all literals`() {
        val problem = Problem(16, 0, emptyArray(), emptyArray())
        val state = PropagationState.preparation(PropagationProblem(problem), pbLearning = false)
            .asSequence().filterNotNull().last()
        val observation = SharingMemoryObservation(65_536L, 1_024, { false }, {})

        val snapshot = observation.snapshot { state.sharingMemory(observation) }
        val capacity = assertNotNull(snapshot.completeValues)
            .getValue("sessionWatchCapacityBytes")

        assertEquals(state.watches.pos.primitiveCapacityBytes + Int.SIZE_BYTES, capacity)
    }

    @Test
    fun `compaction preserves staged watcher blockers and reverse positions`() {
        val problem = Problem(4, 0, emptyArray(), emptyArray())
        val state = PropagationState.preparation(PropagationProblem(problem), pbLearning = false)
            .asSequence().filterNotNull().last()
        fun learn(first: Int, second: Int) {
            val literals = intArrayOf(first, second)
            state.addLearnedClause(ClausePropagator(literals.litVars(), IntArray(0), literals), 2)
        }
        learn(0, 2)
        learn(0, 4)

        assertTrue(state.forgetLearnedClauses { index, _ -> index == 1 })
        learn(0, 6)

        assertEquals(listOf(0, 1), state.watches.byLit[0].toIntArray().toList())
        assertEquals(listOf(4, 6), state.watches.blockersByLit[0].toIntArray().toList())
        assertEquals(1, state.watches.pos.getOrDefault(packWatch(1, 0), -1))
        assertEquals(0, state.watches.pos.getOrDefault(packWatch(1, 6), -1))
        assertEquals(0, state.watches.byLit[1].size)
        assertEquals(0, state.watches.blockersByLit[1].size)
    }

    @Test
    fun `one shot root should fire moved watches in posting order`() {
        val firstSeed = Lit.make(0, true)
        val secondSeed = Lit.make(1, true)
        val implied = Lit.make(2, true)
        val wake = Lit.make(3, true)
        val projection = PropagationProblem(
            Problem(
                4, 1, arrayOf(IntDomain(0, 0)),
                arrayOf<Factor>(
                    Clause(intArrayOf(firstSeed, implied, wake)),
                    Clause(intArrayOf(secondSeed, implied, wake)),
                    Clause(intArrayOf(Lit.negate(wake))),
                ),
            ),
        )
        val state = PropagationState.root(projection, Assumptions(bools = mapOf(0 to false, 1 to false)))

        assertEquals(null, state.runToFixpoint(allFactors = true))

        assertEquals(0, state.boolReasonAt(Lit.variable(implied)))
    }

    @Test
    fun `paired retirement should preserve blockers and moved learned positions`() {
        val literals = IntArray(2) { Lit.make(it, true) }
        val problem = Problem(2, 0, emptyArray(), arrayOf<Factor>(Clause(literals)))
        val state = PropagationState(problem, Assumptions.None)
        val learned = ClausePropagator(literals.litVars(), IntArray(0), literals.copyOf())
        val factor = state.addLearnedClause(learned, 2)
        val blockers = literals.map { state.watches.blockersByLit[it][1] }

        assertTrue(state.removeInlineBoolWatches(0, true))

        for (i in literals.indices) {
            val literal = literals[i]
            assertEquals(1, state.watches.byLit[literal].size)
            assertEquals(factor, state.watches.byLit[literal][0])
            assertEquals(blockers[i], state.watches.blockersByLit[literal][0])
            assertEquals(0, state.watches.pos.getOrDefault(packWatch(factor, literal), -1))
            assertEquals(-1, state.watches.pos.getOrDefault(packWatch(0, literal), -1))
        }
        state.removeBoolWatch(factor, literals[0])
        state.removeBoolWatch(factor, literals[1])
        assertEquals(0, state.watches.pos.size)
        for (literal in literals) {
            assertEquals(0, state.watches.byLit[literal].size)
            assertEquals(0, state.watches.blockersByLit[literal].size)
        }
    }

    @Test
    fun `blocker lists should stay aligned with watcher lists across watch moves`() {
        val clause = Clause(IntArray(4) { Lit.make(it, true) })
        val problem = Problem(4, 0, emptyArray(), arrayOf<Factor>(clause))
        val state = PropagationState(problem, Assumptions.None)
        state.undoLogging = true

        assertTrue(state.pinBoolAsDecision(0, false))
        assertEquals(null, state.runToFixpoint(allFactors = false))
        assertTrue(state.pinBoolAsDecision(1, false))
        assertEquals(null, state.runToFixpoint(allFactors = false))

        for (lit in state.watches.byLit.indices) {
            assertEquals(state.watches.byLit[lit].size, state.watches.blockersByLit[lit].size)
        }
    }
}
