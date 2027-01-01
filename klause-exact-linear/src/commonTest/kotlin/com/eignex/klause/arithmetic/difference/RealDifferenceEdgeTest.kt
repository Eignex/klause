package com.eignex.klause.arithmetic.difference

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RealDifferenceEdgeTest {
    // The constraints of `first * x0 + second * x1 <op> bound`, or null when it is not a difference.
    private fun fragmentOf(
        op: LinearOp,
        bound: BigFraction,
        strict: Boolean = false,
        coefficients: List<Long> = listOf(1L, -1L),
        guard: Int = RealDifferenceEdge.ALWAYS,
    ): RealDifferenceFragment? {
        val edges = ArrayList<RealDifferenceEdge>()
        val disequalities = ArrayList<RealDifferenceDisequality>()
        val accepted = appendRealDifferenceEdges(
            intArrayOf(0, 1), { BigFraction.ofLong(coefficients[it]) }, op, bound, strict, guard, edges, disequalities,
        )
        return if (accepted) RealDifferenceFragment(edges, disequalities) else null
    }

    @Test
    fun `scaled difference coefficients should normalize to exact rational bounds`() {
        val edge = assertNotNull(
            fragmentOf(LinearOp.LE, BigFraction.ONE, strict = true, coefficients = listOf(2L, -2L)),
        ).edges.single()

        assertEquals(1, edge.source)
        assertEquals(0, edge.target)
        assertEquals(BigFraction.of(1L, 2L), edge.bound)
        assertTrue(edge.strict)
    }

    @Test
    fun `a lower side should become the reversed negated edge under its guard`() {
        val guard = Lit.make(4, false)
        val edge = assertNotNull(fragmentOf(LinearOp.GE, BigFraction.of(3L, 2L), guard = guard)).edges.single()

        assertEquals(0, edge.source)
        assertEquals(1, edge.target)
        assertEquals(BigFraction.of(-3L, 2L), edge.bound)
        assertEquals(guard, edge.guard)
        assertFalse(edge.strict)
    }

    @Test
    fun `an equality should bound both directions`() {
        val fragment = assertNotNull(fragmentOf(LinearOp.EQ, BigFraction.ofLong(2L)))

        assertEquals(setOf(1 to 0, 0 to 1), fragment.edges.map { it.source to it.target }.toSet())
        assertEquals(setOf(BigFraction.ofLong(2L), BigFraction.ofLong(-2L)), fragment.edges.map { it.bound }.toSet())
    }

    @Test
    fun `a disequality should exclude its value without bounding the difference`() {
        val fragment = assertNotNull(fragmentOf(LinearOp.NE, BigFraction.ofLong(5L)))

        assertTrue(fragment.edges.isEmpty())
        assertEquals(BigFraction.ofLong(5L), fragment.disequalities.single().bound)
    }

    @Test
    fun `coefficients that do not cancel should not form a difference`() {
        assertNull(fragmentOf(LinearOp.LE, BigFraction.ONE, coefficients = listOf(2L, -3L)))
    }

    @Test
    fun `a wide rational bound should stay exact while declining a long scale`() {
        val huge = BigFraction.ofInteger(parseBigInt("1000000000000000000000000000000000000000000001"))
        val fragment = assertNotNull(fragmentOf(LinearOp.LE, huge, strict = true))

        assertNull(fragment.longScale())
        assertEquals(huge, fragment.edges.single().bound)
    }
}
