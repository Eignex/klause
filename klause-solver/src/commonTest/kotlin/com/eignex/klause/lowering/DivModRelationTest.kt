package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.factor.arithmetic.DivisionConvention
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.PropagationSession
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs

class DivModRelationTest {
    @Test
    fun `repeated constant divisors should reuse both outputs without allocation`() {
        for (divisor in listOf(Long.MIN_VALUE, -3L, 3L, Long.MAX_VALUE)) {
            val builder = ProblemBuilder()
            val index = DivModRelationIndex(builder)
            val a = builder.newInt(-7, 7)
            val first = index.retain(a, builder.newInt(divisor, divisor))
            val alias = builder.newInt(divisor, divisor)
            val before = builder.numIntVars

            val reused = index.retain(a, alias, remainder = first.remainder)

            assertEquals(first.quotient, reused.quotient)
            assertEquals(first.remainder, reused.remainder)
            assertEquals(before, builder.numIntVars)
            assertIs<DivMod>(builder.factors.single())
        }
    }

    @Test
    fun `repeated variable divisors should reuse both outputs without allocation`() {
        val builder = ProblemBuilder()
        val index = DivModRelationIndex(builder)
        val a = builder.newInt(-7, 7)
        val b = builder.newInt(-3, 3)
        val first = index.retain(a, b)
        val before = builder.numIntVars

        val reused = index.retain(a, b)

        assertEquals(first.quotient, reused.quotient)
        assertEquals(first.remainder, reused.remainder)
        assertEquals(before, builder.numIntVars)
        assertIs<DivMod>(builder.factors.single())
    }

    @Test
    fun `relation keys should separate operand identities constant values and conventions`() {
        val builder = ProblemBuilder()
        val index = DivModRelationIndex(builder)
        val x = builder.newInt(-7, 7)
        val y = builder.newInt(2, 4)
        val z = builder.newInt(2, 4)
        val cases = listOf(x to y, x to z, y to z, x to builder.newInt(3, 3), x to builder.newInt(-3, -3))

        for (convention in DivisionConvention.entries) {
            for ((a, b) in cases) {
                val domain = builder.intDomains[b]
                val start = builder.factors.size

                index.retain(a, b, convention = convention)

                val factor = assertIs<DivMod>(builder.factors[start])
                assertEquals(a, factor.dividend)
                assertEquals(convention, factor.convention)
                if (domain.min == domain.max) {
                    assertEquals(bigIntOf(domain.min), factor.constantDivisor)
                } else {
                    assertEquals(b, factor.divisor)
                }
            }
        }
    }

    @Test
    fun `reused signed relation outputs should channel every requested alias`() {
        for ((convention, expected) in listOf(
            DivisionConvention.TRUNCATING to (2L to -1L),
            DivisionConvention.EUCLIDEAN to (3L to 2L),
        )) {
            val builder = ProblemBuilder()
            val index = DivModRelationIndex(builder)
            val a = builder.newInt(-7, -7)
            val b = builder.newInt(-3, -3)
            index.retain(a, b, builder.newInt(-8, 8), builder.newInt(-3, 3), convention)
            val q = builder.newInt(-8, 8)
            val r = builder.newInt(-3, 3)
            index.retain(a, b, q, r, convention)

            val session = PropagationSession(builder.build())

            assertFalse(session.isUnsatAtRoot)
            assertEquals(IntDomain(expected.first, expected.first), session.intDomain(q))
            assertEquals(IntDomain(expected.second, expected.second), session.intDomain(r))
        }
    }

    @Test
    fun `remainder only relation should preserve zero remainder for minimum signed word by minus one`() {
        for (convention in DivisionConvention.entries) {
            val builder = ProblemBuilder()
            val a = builder.newInt(Long.MIN_VALUE, Long.MIN_VALUE)
            val b = builder.newInt(-1, -1)
            val r = builder.newInt(-1, 1)
            DivModRelationIndex(builder).retain(a, b, remainder = r, convention = convention)

            val session = PropagationSession(builder.build())

            assertFalse(session.isUnsatAtRoot)
            assertEquals(IntDomain(0L, 0L), session.intDomain(r))
        }
    }
}
