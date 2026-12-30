package com.eignex.klause.solver.objective

import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

@RunWith(Parameterized::class)
class ObjectiveNegationTest(
    private val slot: String,
    private val unrepresentable: LinearObjective,
    private val representable: LinearObjective,
) {
    @Test
    fun `negated should reject Long MIN_VALUE`() {
        assertFailsWith<ArithmeticException>(slot) { unrepresentable.negated() }

        val negated = representable.negated()
        assertEquals(representable.boolWeights.size, negated.boolWeights.size)
        assertEquals(representable.intCoefficients.size, negated.intCoefficients.size)
    }

    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "slot={0}")
        fun parameters(): List<Array<Any>> = listOf(
            arrayOf(
                "boolWeight",
                LinearObjective(boolWeights = longArrayOf(Long.MIN_VALUE)),
                LinearObjective(boolWeights = longArrayOf(Long.MIN_VALUE + 1L)),
            ),
            arrayOf(
                "intCoefficient",
                LinearObjective(intCoefficients = longArrayOf(Long.MIN_VALUE)),
                LinearObjective(intCoefficients = longArrayOf(Long.MIN_VALUE + 1L)),
            ),
            arrayOf(
                "constant",
                LinearObjective(constant = Long.MIN_VALUE),
                LinearObjective(constant = Long.MIN_VALUE + 1L),
            ),
        )
    }
}
