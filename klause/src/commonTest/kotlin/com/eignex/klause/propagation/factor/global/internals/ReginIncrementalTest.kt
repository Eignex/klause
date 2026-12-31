package com.eignex.klause.propagation.factor.global.internals

import com.eignex.klause.factor.PropagationReasonOracle
import com.eignex.klause.factor.PropagationReasonOracle.Outcome
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

class ReginIncrementalTest {

    private fun permutationProblem(n: Int): Problem =
        Problem(0, n, Array(n) { IntDomain(0, (n - 1).toLong()) }, listOf(AllDifferent(IntArray(n) { it })))

    @Test
    fun `permutation AllDifferent should keep Hall deduction reasons sound`() {
        val outcome = PropagationReasonOracle.assertReasonsImply(
            permutationProblem(6),
            "perm-hall-deduction",
        ) { state ->
            state.tightenIntMax(0, 1) && state.tightenIntMax(1, 1)
        }

        assertEquals(Outcome.DEDUCTION, outcome)
    }

    @Test
    fun `permutation AllDifferent should keep Hall conflict reasons sound`() {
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
