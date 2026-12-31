package com.eignex.klause.propagation.factor.global.internals

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.rootPropagatedState
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ReginIncrementalTest {

    private fun permutationProblem(n: Int): Problem =
        Problem(0, n, Array(n) { IntDomain(0, (n - 1).toLong()) }, listOf(AllDifferent(IntArray(n) { it })))

    @Test
    fun `permutation AllDifferent should certify fixpoint via fast path after a direct matched swap`() {
        val n = 8
        val vars = IntArray(n) { it }
        val state = rootPropagatedState(permutationProblem(n))
        val cache = state.refPayload[0] as ReginCache
        val inc = assertNotNull(cache.existingIncremental(vars))
        assertEquals(n, inc.valueCap)
        assertEquals(1, inc.labelsValid.value)

        val hitsBefore = cache.fastPathHits
        // Force variable 0 to a value held by another variable, breaking two matched edges.
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        val target = (inc.matchVar[0] + 1) % n
        val targetVal = assertNotNull(cache.sourceValueForRowOrNull(0, target))
        val displaced = inc.matchVal[target]
        check(state.setInt(0, targetVal))

        assertNull(state.runToFixpoint(allFactors = false))

        assertTrue(cache.fastPathHits > hitsBefore)
        assertEquals(1, inc.labelsValid.value)
        assertEquals(target, inc.matchVar[0])
        assertEquals(0, inc.sccId[0])
        assertEquals(0, inc.sccId[n + target])
        assertEquals(1, inc.sccId[1])
        assertTrue(targetVal !in state.intDomains[displaced])
    }

    @Test
    fun `permutation AllDifferent should certify fixpoint via fast path with a two-hop matching relay`() {
        val n = 8
        val vars = IntArray(n) { it }
        val state = rootPropagatedState(permutationProblem(n))
        val cache = state.refPayload[0] as ReginCache
        val inc = assertNotNull(cache.existingIncremental(vars))

        val hitsBefore = cache.fastPathHits
        // Exclude variable 0's old value from the displaced variable so repair requires a 2-hop relay.
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        val oldVal0 = inc.matchVar[0]
        val oldRaw0 = assertNotNull(cache.sourceValueForRowOrNull(0, oldVal0))
        val val1 = (oldVal0 + 1) % n
        val raw1 = assertNotNull(cache.sourceValueForRowOrNull(0, val1))
        val holder1 = inc.matchVal[val1]
        check(state.excludeIntValue(holder1, oldRaw0))
        check(state.setInt(0, raw1))

        assertNull(state.runToFixpoint(allFactors = false))

        assertTrue(cache.fastPathHits > hitsBefore)
        assertEquals(1, inc.labelsValid.value)
        assertEquals(val1, inc.matchVar[0])
        assertEquals(0, inc.sccId[0])
        assertEquals(1, inc.sccId[1])
        val matched = HashSet<Int>()
        for (i in 0 until n) {
            val m = inc.matchVar[i]
            val raw = assertNotNull(cache.sourceValueForRowOrNull(i, m))
            assertTrue(m in 0 until n && matched.add(m))
            assertTrue(raw in state.intDomains[i])
        }
    }

    @Test
    fun `blocked row-zero permutation AllDifferent should still use single-word fast path`() {
        val n = 8
        val vars = IntArray(n) { it }
        // Exclude value 0 from row 0 so value-id discovery order differs from sorted value order.
        val domains = Array(n) { i ->
            if (i == 0) IntDomain(1, (n - 1).toLong()) else IntDomain(0, (n - 1).toLong())
        }
        val problem = Problem(0, n, domains, listOf(AllDifferent(vars)))
        val state = rootPropagatedState(problem)
        val cache = state.refPayload[0] as ReginCache
        val inc = assertNotNull(cache.existingIncremental(vars))
        assertNotNull(cache.wordMapOrNull(n))

        val hitsBefore = cache.fastPathHits
        state.levelToDecisionVar.add(0)
        state.currentLevel = 1
        val cur0 = assertNotNull(cache.sourceValueForRowOrNull(0, inc.matchVar[0]))
        val targetRaw = if (cur0 == 1L) 2L else 1L
        check(state.setInt(0, targetRaw))

        assertNull(state.runToFixpoint(allFactors = false))

        assertTrue(cache.fastPathHits > hitsBefore)
        assertEquals(1, inc.labelsValid.value)
    }

    @Test
    fun `permutation AllDifferent should fall back to Tarjan pruning and keep Hall deduction reasons sound`() {
        val outcome = PropagationReasonOracle.assertReasonsImply(
            permutationProblem(6),
            "perm-hall-deduction",
        ) { state ->
            state.tightenIntMax(0, 1) && state.tightenIntMax(1, 1)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `permutation AllDifferent should fall back to Tarjan matching and keep Hall conflict reasons sound`() {
        val outcome = PropagationReasonOracle.assertReasonsImply(
            permutationProblem(6),
            "perm-hall-conflict",
        ) { state ->
            state.tightenIntMax(0, 1) && state.tightenIntMax(1, 1) && state.tightenIntMax(2, 1)
        }

        assertEquals(Outcome.CONFLICT, outcome)
    }

    @Test
    fun `permutation AllDifferent should restore matching and pruning cleanly across sibling branches`() {
        val session = PropagationSession(permutationProblem(6))

        assertIs<PropagationResult.Implied>(session.pinInt(0, 2))
        assertIs<PropagationResult.Implied>(session.pinInt(1, 4))
        assertTrue(2L !in session.intDomain(3) && 4L !in session.intDomain(3))
        session.popToLevel(0)

        assertIs<PropagationResult.Implied>(session.pinInt(0, 5))
        assertTrue(2L in session.intDomain(3) && 4L in session.intDomain(3) && 5L !in session.intDomain(3))
    }
}
