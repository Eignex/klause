package com.eignex.klause.lowering

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import kotlin.test.Test
import kotlin.test.assertTrue

class IntCombTest {
    @Test
    fun `cancelled variable terms should produce a constant combination`() {
        val terms = listOf(
            intVariableTerm(0),
            IntComb.Wide(mapOf(0 to BIG_ONE), BIG_ZERO),
        )

        for (term in terms) {
            val difference = sumIntCombs(listOf(term, term), negateTail = true)

            assertTrue(difference.isConstant())
        }
    }
}
