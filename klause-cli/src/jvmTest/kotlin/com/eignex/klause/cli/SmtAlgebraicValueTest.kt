package com.eignex.klause.cli

import com.eignex.klause.formats.smtlib.smtRootTerm
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.unaryMinus
import kotlin.test.Test
import kotlin.test.assertEquals

class SmtAlgebraicValueTest {
    @Test
    fun `rational defining coefficients should render the same exact selected real root`() {
        val coefficients = listOf(
            BigFraction.of(bigIntOf(-2), bigIntOf(3)),
            BigFraction.ZERO,
            BigFraction.of(bigIntOf(1), bigIntOf(3)),
        )

        val value = smtRootTerm(coefficients, rootIndex = 2)

        assertEquals("(root-obj (+ (- 2) (* 1 (^ x 2))) 2)", value)
    }

    @Test
    fun `root coefficients should preserve integers beyond machine precision`() {
        val coefficient = parseBigInt("123456789012345678901234567890")

        val value = smtRootTerm(
            listOf(BigFraction.of(-coefficient, BIG_ONE), BigFraction.ZERO, BigFraction.ONE),
            rootIndex = 2,
        )

        assertEquals("(root-obj (+ (- 123456789012345678901234567890) (* 1 (^ x 2))) 2)", value)
    }
}
