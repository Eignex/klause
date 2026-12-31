package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class BoolWatcherIndexTest {
    @Test
    fun `staged compaction keeps remapped postings aligned with blockers`() {
        val problem = Problem(4, 0, emptyArray(), arrayOf(Clause(intArrayOf(0, 2))))
        val state = PropagationState.preparation(PropagationProblem(problem), pbLearning = false)
            .asSequence().filterNotNull().last()
        val wide = bigIntOf(Long.MAX_VALUE) + bigIntOf(1)
        for (second in listOf(4, 6)) state.addLearnedPb(arrayOf(wide, wide), intArrayOf(0, second), wide, 2)

        assertTrue(state.forgetLearnedClauses { index, _ -> index == 1 })

        val watches = state.watches
        assertEquals(listOf(0, 1), (0 until watches.postingSize(0)).map { watches.factorAt(0, it) })
        assertEquals(listOf(2, NO_BLOCKER), (0 until watches.postingSize(0)).map { watches.blockerAt(0, it) })
        assertEquals(1, watches.pos.getOrDefault(packWatch(1, 0), -1))
        assertEquals(0, watches.pos.getOrDefault(packWatch(1, 6), -1))
        assertEquals(0, watches.postingSize(4))
    }

    @Test
    fun `paired retirement should preserve blockers and moved learned positions`() {
        val literals = IntArray(2) { Lit.make(it, true) }
        val problem = Problem(2, 0, emptyArray(), arrayOf<Factor>(Clause(literals)))
        val state = PropagationState(problem, Assumptions.None)
        val wide = bigIntOf(Long.MAX_VALUE) + bigIntOf(1)
        val factor = state.addLearnedPb(arrayOf(wide, wide), literals.copyOf(), wide, 2)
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
        val state = recordingState(problem)

        assertTrue(state.pinBoolAsDecision(0, false))
        assertEquals(null, state.runToFixpoint(allFactors = false))
        assertTrue(state.pinBoolAsDecision(1, false))
        assertEquals(null, state.runToFixpoint(allFactors = false))

        for (lit in state.watches.byLit.indices) {
            assertEquals(state.watches.byLit[lit].size, state.watches.blockersByLit[lit].size)
        }
    }
}
