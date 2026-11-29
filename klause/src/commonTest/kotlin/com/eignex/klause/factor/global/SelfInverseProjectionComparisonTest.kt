package com.eignex.klause.factor.global

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.propagate
import com.eignex.klause.propagation.propagatorProjection
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class SelfInverseProjectionComparisonTest {
    @Test
    fun `both self-inverse spellings should use dedicated propagation`() {
        for (factor in factors(0)) {
            assertIs<SymmetricAllDifferentPropagator>(factor.propagatorProjection())
        }
    }

    @Test
    fun `distinct inverse lists should keep inverse propagation`() {
        val factor = Inverse(intArrayOf(0, 1), intArrayOf(2, 3))

        assertIs<InversePropagator>(factor.propagatorProjection())
    }

    @Test
    fun `both self-inverse spellings should accept the wide identity`() {
        val offset = Int.MAX_VALUE.toLong()
        for (factor in factors(Int.MAX_VALUE)) {
            val problem = Problem(0, 2, arrayOf(IntDomain(offset, offset), IntDomain(offset + 1, offset + 1)),
                arrayOf(factor))

            assertIs<PropagationResult.Implied>(problem.propagate())
        }
    }

    @Test
    fun `both self-inverse spellings should reject a wrapped image`() {
        val valid = Int.MAX_VALUE.toLong()
        val wrapped = Int.MIN_VALUE.toLong()
        for (factor in factors(Int.MAX_VALUE)) {
            val problem = Problem(0, 2, arrayOf(IntDomain(valid, valid), IntDomain(wrapped, wrapped)), arrayOf(factor))

            assertIs<PropagationResult.Unsat>(problem.propagate())
        }
    }

    @Test
    fun `propagation choice should retain the source violation scores`() {
        val offset = Int.MAX_VALUE.toLong()
        val scores = factors(Int.MAX_VALUE).map { factor ->
            val problem = Problem(0, 2, Array(2) { IntDomain(offset, offset + 1) }, arrayOf(factor))
            val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
            state.assignment.setInt(0, offset)
            state.assignment.setInt(1, offset)
            state.recompute()
            state.cost
        }

        assertEquals(listOf(1L, 2L), scores)
    }

    private fun factors(offset: Int): List<Factor> {
        val xs = intArrayOf(0, 1)
        return listOf(SymmetricAllDifferent(xs, offset), Inverse(xs, xs.copyOf(), offset, offset))
    }
}
